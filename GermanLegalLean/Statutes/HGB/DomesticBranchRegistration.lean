import GermanLegalLean.Statutes.HGB.CommercialRegisterFiling

namespace GermanLegalLean.HGB.DomesticBranchRegistration

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev establishmentSource := "hgb.13.1.1.report-domestic-branch-establishment"
abbrev courtSource := "hgb.13.1.1.competent-court-of-head-office-or-seat"
abbrev detailsSource := "hgb.13.1.1.application-branch-details"
abbrev changesSource := "hgb.13.1.2.report-subsequent-registrable-changes"
abbrev entrySource := "hgb.13.2.1.record-branch-on-primary-sheet"
abbrev exclusionSource := "hgb.13.2.1.obvious-non-establishment-bars-entry"
abbrev closureSource := "hgb.13.3.1.apply-branch-rules-to-closure"

def addressRequirementStart : Moment := ⟨date("2008-11-01"),0⟩

inductive OwnerKind where
  | individualMerchant | legalPerson | commercialCompany | other | unresolved
  deriving Repr

structure Forum where
  court : String
  registerSheet : String
  deriving Repr

structure BranchOffice where
  assessment : Assessment
  ownerId : String
  ownerKind : OwnerKind
  branchId : String
  headOffice : Option Forum
  companySeat : Option Forum
  domesticOwner : Evidence := .unknown
  domesticBranch : Evidence := .unknown
  separatedOperation : Evidence := .unknown
  lastingBusinessAutonomy : Evidence := .unknown
  hasRequiredOrganisation : Evidence := .unknown
  partOfSameOwner : Evidence := .unknown
  deriving Repr

def BranchOffice.scope (b : BranchOffice) (source : String) : Guard := .all [
  b.assessment.scope source,
  .check "Der geprüfte Registerstand mit inländischer Geschäftsanschrift ist zeitlich anwendbar"
    (addressRequirementStart.noLaterThan b.assessment.asOf),
  .check "Das Unternehmen und die konkrete Zweigniederlassung sind bezeichnet" (!b.ownerId.isEmpty && !b.branchId.isEmpty),
  .fact "Die maßgebliche Hauptniederlassung oder der Sitz liegt im Inland" b.domesticOwner [source],
  .fact "Die Zweigniederlassung befindet sich im Inland" b.domesticBranch [source],
  match b.ownerKind with
  | .individualMerchant | .legalPerson | .commercialCompany => .top
  | .other => .bottom
  | .unresolved => .fact "Rechtsform des inländischen Unternehmens" .unknown [source]]

def BranchOffice.branchCharacter (b : BranchOffice) : Guard := .all [
  .fact "Die Zweigniederlassung ist räumlich getrennt" b.separatedOperation [establishmentSource],
  .fact "Der Betrieb ist auf Dauer zur eigenständigen Geschäftstätigkeit eingerichtet" b.lastingBusinessAutonomy [establishmentSource],
  .fact "Die personelle und sachliche Organisation ist dafür vorhanden" b.hasRequiredOrganisation [establishmentSource],
  .fact "Die Zweigniederlassung bleibt Teil desselben Unternehmens" b.partOfSameOwner [establishmentSource]]

def BranchOffice.competentForum (b : BranchOffice) : Option Forum :=
  match b.ownerKind with
  | .individualMerchant | .legalPerson => b.headOffice
  | .commercialCompany => b.companySeat
  | _ => none

structure BranchDetails where
  location : String
  serviceAddress : String
  domesticServiceAddress : Evidence := .unknown
  nameSuffix : Option String := none
  suffixReported : Evidence := .unknown
  deriving Repr

def BranchDetails.complete (d : BranchDetails) (source : String) : Guard := .all [
  .check "Ort und Geschäftsanschrift der Zweigniederlassung sind angegeben"
    (!d.location.isEmpty && !d.serviceAddress.isEmpty),
  .fact "Die angegebene Geschäftsanschrift liegt im Inland und gehört zur Zweigniederlassung"
    d.domesticServiceAddress [source],
  match d.nameSuffix with
  | none => .top
  | some suffix => .all [
    .check "Der der Firma tatsächlich beigefügte Zusatz ist bezeichnet" (!suffix.isEmpty),
    .fact "Der verwendete Zusatz ist für diese Zweigniederlassung angegeben" d.suffixReported [source]]]

inductive BranchEvent where
  | establishment | change (isRegistrable : Evidence) (sameRegisteredBranch : Evidence)
  | closure (sameRegisteredBranch : Evidence)
  deriving Repr

structure Report where
  branch : BranchOffice
  event : BranchEvent
  occurred : Observation
  filing : CommercialRegisterFiling.RegisterApplication
  details : BranchDetails
  submittedForOwner : Evidence := .unknown
  deriving Repr

def Report.eventKnown (r : Report) (source : String) : Guard :=
  r.occurred.seen r.branch.assessment.asOf "Das konkrete Zweigniederlassungsereignis ist erfolgt" [source]

def Report.reportable (r : Report) : Guard :=
  match r.event with
  | .establishment => .all [r.branch.scope establishmentSource,r.eventKnown establishmentSource,r.branch.branchCharacter]
  | .change registrable sameBranch => .all [
    r.branch.scope changesSource,r.eventKnown changesSource,
    .fact "Änderung einer einzutragenden Tatsache" registrable [changesSource],
    .fact "Die Änderung betrifft genau die eingetragene Zweigniederlassung" sameBranch [changesSource]]
  | .closure sameBranch => .all [
    r.branch.scope closureSource,r.eventKnown closureSource,
    .fact "Die Aufhebung betrifft genau die eingetragene Zweigniederlassung" sameBranch [closureSource]]

def Report.correctCourt (r : Report) : Guard := .all [
  r.branch.scope courtSource,
  match r.branch.competentForum with
  | some forum => .check "Anmeldung beim Gericht der Hauptniederlassung oder des Gesellschaftssitzes"
      (!forum.court.isEmpty && forum.court == r.filing.filing.register.collection.keeper)
  | none => .fact "Zuständiges Gericht der Hauptniederlassung oder des Gesellschaftssitzes" .unknown [courtSource]]

def Report.applicationForm (r : Report) : Guard := .all [
  r.correctCourt,
  r.details.complete detailsSource,
  r.filing.electronic, r.filing.authenticated,
  .fact "Anmeldung für genau dieses Unternehmen durch die anmeldebefugte Person" r.submittedForOwner [detailsSource]]

structure Registration where
  report : Report
  targetSheet : String
  obviouslyNotEstablished : Evidence := .unknown
  otherEntryConditions : Evidence := .unknown
  deriving Repr

def Registration.onPrimarySheet (r : Registration) (source : String) : Guard := .all [
  r.report.applicationForm,
  .fact "Die gebotene gesellschafts- und firmenrechtliche Prüfung ist für die konkrete Eintragung erfüllt"
    r.otherEntryConditions [source],
  match r.report.branch.competentForum with
  | some forum => .check "Eintragung erfolgt auf dem Registerblatt der Hauptniederlassung oder des Sitzes"
      (!r.targetSheet.isEmpty && r.targetSheet == forum.registerSheet)
  | none => .fact "Das Registerblatt der Hauptniederlassung oder des Sitzes ist zugewiesen" .unknown [source]]

def Registration.nonEstablishment (r : Registration) : Guard :=
  .fact "Die Zweigniederlassung ist offensichtlich nicht errichtet worden"
    r.obviouslyNotEstablished [exclusionSource]

def Registration.refuseForObviousNonEstablishment (r : Registration) : Guard :=
  match r.report.event with
  | .establishment => .all [r.report.branch.scope exclusionSource,r.report.correctCourt,r.nonEstablishment]
  | _ => .bottom

def Registration.enter (r : Registration) : Guard :=
  match r.report.event with
  | .establishment => .all [r.onPrimarySheet entrySource,.deny r.nonEstablishment]
  | .change .. => .all [r.onPrimarySheet changesSource,r.report.reportable]
  | .closure _ => .all [r.onPrimarySheet closureSource,r.report.reportable]

end GermanLegalLean.HGB.DomesticBranchRegistration
