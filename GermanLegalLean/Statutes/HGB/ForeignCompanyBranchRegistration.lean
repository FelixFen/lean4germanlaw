import GermanLegalLean.Statutes.HGB.DomesticBranchRegistration

namespace GermanLegalLean.HGB.ForeignCompanyBranchRegistration

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)
open DomesticBranchRegistration (BranchDetails Forum)

abbrev venueSource := "hgb.13d.1.1.court-at-domestic-branch"
abbrev addressSource := "hgb.13d.2.1.branch-location-and-domestic-address"
abbrev suffixSource := "hgb.13d.2.2.record-firm-suffix"
abbrev correspondingSource := "hgb.13d.3.1.corresponding-head-office-rules"
abbrev specialisedSource := "hgb.13d.3.1.capital-company-exceptions"
abbrev deviationSource := "hgb.13d.3.1.foreign-law-deviation"

inductive OwnerKind where
  | individualMerchant | otherTradingCompany | otherLegalPerson
  | stockCorporation | partnershipLimitedByShares | limitedLiabilityCompany
  | other | unresolved
  deriving Repr

structure ForeignHeadOffice where
  assessment : Assessment
  ownerId : String
  branchId : String
  kind : OwnerKind
  homeCountry : String
  districtForum : Option Forum
  mainOfficeAbroad : Evidence := .unknown
  companySeatAbroad : Evidence := .unknown
  domesticBranchEstablished : Evidence := .unknown
  branchBelongsToOwner : Evidence := .unknown
  deriving Repr

def ForeignHeadOffice.foreignLocation (b : ForeignHeadOffice) : Guard :=
  match b.kind with
  | .individualMerchant | .otherLegalPerson =>
    .fact "Die Hauptniederlassung befindet sich im Ausland" b.mainOfficeAbroad [venueSource]
  | .otherTradingCompany | .stockCorporation | .partnershipLimitedByShares | .limitedLiabilityCompany =>
    .fact "Der Gesellschaftssitz befindet sich im Ausland" b.companySeatAbroad [venueSource]
  | .other => .bottom
  | .unresolved => .fact "Die Rechtsform und der maßgebliche ausländische Standort sind geklärt" .unknown [venueSource]

def ForeignHeadOffice.scope (b : ForeignHeadOffice) (source : String) : Guard := .all [
  b.assessment.scope source,
  .check "Es gilt die Fassung mit Angabe der inländischen Geschäftsanschrift"
    (DomesticBranchRegistration.addressRequirementStart.noLaterThan b.assessment.asOf),
  .check "Ausländisches Unternehmen und inländische Zweigniederlassung sind bestimmt"
    (!b.ownerId.isEmpty && !b.branchId.isEmpty && !b.homeCountry.isEmpty && b.homeCountry != "DE"),
  b.foreignLocation,
  .fact "Die bezeichnete Zweigniederlassung besteht im Inland" b.domesticBranchEstablished [source],
  .fact "Sie ist Teil des bezeichneten ausländischen Unternehmens" b.branchBelongsToOwner [source]]

inductive Operation where
  | application | filing | entry | publication | changedFact | other | unresolved
  deriving Repr

structure BranchProcess where
  branch : ForeignHeadOffice
  operation : Operation
  actorCourt : String
  sameSubject : Evidence := .unknown
  deriving Repr

def BranchProcess.venue (p : BranchProcess) : Guard := .all [
  p.branch.scope venueSource,
  .fact "Der Vorgang betrifft genau diese Zweigniederlassung" p.sameSubject [venueSource],
  match p.operation with
  | .application | .filing | .entry =>
    match p.branch.districtForum with
    | some forum => .check "Zuständig ist das Gericht im Bezirk der inländischen Zweigniederlassung"
        (!forum.court.isEmpty && forum.court == p.actorCourt)
    | none => .fact "Registergericht im Bezirk der Zweigniederlassung" .unknown [venueSource]
  | .unresolved => .fact "Einordnung als Anmeldung, Einreichung oder Eintragung" .unknown [venueSource]
  | _ => .bottom]

structure EstablishmentRecord where
  process : BranchProcess
  details : BranchDetails
  recordsNewBranch : Evidence := .unknown
  deriving Repr

def EstablishmentRecord.locationAndAddress (r : EstablishmentRecord) : Guard := .all [
  r.process.venue,
  match r.process.operation with
  | .entry => .fact "Die Eintragung betrifft die Errichtung dieser Zweigniederlassung" r.recordsNewBranch [addressSource]
  | .unresolved => .fact "Eintragung der Errichtung der Zweigniederlassung" .unknown [addressSource]
  | _ => .bottom,
  .check "Die Eintragung enthält den Ort und die Geschäftsanschrift" (!r.details.location.isEmpty && !r.details.serviceAddress.isEmpty),
  .fact "Die Geschäftsanschrift liegt im Inland und gehört zur eingetragenen Zweigniederlassung"
    r.details.domesticServiceAddress [addressSource]]

def EstablishmentRecord.recordsSuffix (r : EstablishmentRecord) : Guard := .all [
  r.locationAndAddress,
  match r.details.nameSuffix with
  | none => .top
  | some suffix => .all [
    .check "Der der Firma tatsächlich beigefügte Zusatz ist bestimmt" (!suffix.isEmpty),
    .fact "Die Eintragung enthält den tatsächlich beigefügten Firmenzusatz" r.details.suffixReported [suffixSource]]]

def ForeignHeadOffice.specialCapitalCompany (b : ForeignHeadOffice) : Guard := .all [
  b.scope specialisedSource,
  match b.kind with
  | .stockCorporation | .partnershipLimitedByShares | .limitedLiabilityCompany => .top
  | .unresolved => .fact "Einordnung der ausländischen Gesellschaftsform" .unknown [specialisedSource]
  | _ => .bottom]

structure CorrespondingRules where
  process : BranchProcess
  ruleForHeadOffice : String
  correspondsToBranchOperation : Evidence := .unknown
  foreignLawRequiresDeviation : Evidence := .unknown
  deriving Repr

def CorrespondingRules.inScope (r : CorrespondingRules) (source : String) : Guard := .all [
  r.process.branch.scope source,
  .deny r.process.branch.specialCapitalCompany,
  .fact "Die Angelegenheit betrifft genau diese Zweigniederlassung" r.process.sameSubject [source],
  .check "Die grundsätzlich entsprechende Vorschrift für die Hauptniederlassung oder den Gesellschaftssitz ist bezeichnet"
    (!r.ruleForHeadOffice.isEmpty),
  .fact "Die Vorschrift für Hauptniederlassung oder Sitz entspricht dem geprüften Zweigniederlassungsvorgang"
    r.correspondsToBranchOperation [source],
  match r.process.operation with
  | .application | .filing | .entry | .publication | .changedFact => .top
  | .other => .bottom
  | .unresolved => .fact "Verfahrensgegenstand für die entsprechende Anwendung" .unknown [source]]

def CorrespondingRules.applies (r : CorrespondingRules) : Guard := .all [
  r.inScope correspondingSource,
  .deny (.fact "Das maßgebliche ausländische Recht macht für diese Materie eine Abweichung erforderlich"
    r.foreignLawRequiresDeviation [deviationSource])]

def CorrespondingRules.requiresDeviation (r : CorrespondingRules) : Guard := .all [
  r.inScope deviationSource,
  .fact "Das maßgebliche ausländische Recht macht für diese Materie eine Abweichung erforderlich"
    r.foreignLawRequiresDeviation [deviationSource]]

end GermanLegalLean.HGB.ForeignCompanyBranchRegistration
