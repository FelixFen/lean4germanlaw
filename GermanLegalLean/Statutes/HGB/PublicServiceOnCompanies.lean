import GermanLegalLean.Statutes.HGB.DomesticBranchRegistration
import GermanLegalLean.Statutes.BGB.AdditionalFormation

namespace GermanLegalLean.HGB.PublicServiceOnCompanies

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev publicRouteSource := "hgb.15a.1.public-service-after-domestic-addresses-fail"
abbrev procedureSource := "hgb.15a.1.public-service-under-zpo"
abbrev courtSource := "hgb.15a.2.amtsgericht-at-registered-business-address"
abbrev preservedRouteSource := "hgb.15a.3.bgb-132-remains-applicable"

structure Address where
  address : String
  district : String
  belongsToCompany : Evidence := .unknown
  inGermany : Evidence := .unknown
  deliveryPossible : Evidence := .unknown
  deriving Repr

def Address.identified (a : Address) : Bool :=
  !a.address.isEmpty

def Address.delivery (a : Address) (source : String) : Guard := .all [
  .check "Anschrift ist bezeichnet" a.identified,
  .fact "Anschrift ist der Empfängerin oder der Empfangsperson zuzuordnen" a.belongsToCompany [source],
  .fact "Anschrift befindet sich im Inland" a.inGermany [source],
  .fact "Die konkrete Erklärung kann dort zugehen" a.deliveryPossible [source]]

inductive AlternativeKind where
  | registeredAgent | knownWithoutInquiry | other | unresolved
  deriving Repr

structure AlternativeAddress where
  place : Address
  kind : AlternativeKind
  legallyRelevant : Evidence := .unknown
  deriving Repr

def AlternativeAddress.delivery (a : AlternativeAddress) : Guard := .all [
  a.place.delivery publicRouteSource,
  match a.kind with
  | .registeredAgent =>
    .fact "Anschrift steht für die für Zustellungen empfangsberechtigte Person im Handelsregister"
      a.legallyRelevant [publicRouteSource]
  | .knownWithoutInquiry =>
    .fact "Eine andere inländische Anschrift ist ohne Ermittlungen bekannt" a.legallyRelevant [publicRouteSource]
  | .other => .bottom
  | .unresolved => .fact "Einordnung der zusätzlichen Anschrift" .unknown [publicRouteSource]]

structure ServiceApplication where
  assessment : Assessment
  sender : String
  recipient : String
  statementId : String
  concernsDeclaration : Evidence := .unknown
  recipientLegalPerson : Evidence := .unknown
  mustRegisterDomesticAddress : Evidence := .unknown
  registeredAddress : Option Address := none
  alternativeAddresses : List AlternativeAddress := []
  requirementsKnown : Evidence := .unknown
  deriving Repr

def ServiceApplication.scope (a : ServiceApplication) (source : String) : Guard := .all [
  a.assessment.scope source,
  .check "Die MoMiG-Fassung des § 15a gilt im Prüfzeitraum"
    (DomesticBranchRegistration.addressRequirementStart.noLaterThan a.assessment.asOf),
  .check "Erklärender, Erklärung und Empfängerin sind bestimmt"
    (!a.sender.isEmpty && !a.recipient.isEmpty && !a.statementId.isEmpty && a.sender != a.recipient),
  .fact "Der Vorgang betrifft eine empfangsbedürftige Willenserklärung"
    a.concernsDeclaration [source]]

def ServiceApplication.addressesUnavailable (a : ServiceApplication) : Guard := .all [
  .fact "Die eingetragene Geschäftsanschrift, Empfangsanschriften und ohne Ermittlungen bekannten inländischen Alternativen sind erfasst"
    a.requirementsKnown [publicRouteSource],
  (match a.registeredAddress with
   | some address => .deny (address.delivery publicRouteSource)
   | none => .top),
  .all (a.alternativeAddresses.map fun address => .deny address.delivery)]

def ServiceApplication.eligible (a : ServiceApplication) : Guard := .all [
  a.scope publicRouteSource,
  .fact "Die Empfängerin ist eine juristische Person" a.recipientLegalPerson [publicRouteSource],
  .fact "Die juristische Person ist zur Anmeldung ihrer inländischen Geschäftsanschrift zum Handelsregister verpflichtet"
    a.mustRegisterDomesticAddress [publicRouteSource],
  a.addressesUnavailable]

def ServiceApplication.venue (a : ServiceApplication) (court : BGB.AdditionalFormation.Service.Court) : Guard := .all [
  a.scope courtSource,
  .fact "Das zur Bewilligung angerufene Gericht ist ein Amtsgericht" court.isAmtsgericht [courtSource],
  match a.registeredAddress, court.district with
  | some address, some district => .all [
    .check "Die eingetragene inländische Geschäftsanschrift liegt im Bezirk des Amtsgerichts"
      (address.identified && !court.id.isEmpty && !district.isEmpty && address.district == district),
    .fact "Die eingetragene Anschrift gehört zur Empfängerin und liegt im Inland"
      address.belongsToCompany [courtSource],
    .fact "Die einschlägige Geschäftsanschrift liegt im Inland" address.inGermany [courtSource]]
  | none, _ => .fact "Eingetragene inländische Geschäftsanschrift als besonderer Anknüpfungspunkt" .no [courtSource]
  | _, none => .fact "Bezirk des Amtsgerichts" .unknown [courtSource]]

inductive NoticeMethod where
  | courtBoard | electronicSystem (publicInCourt : Evidence) | newspaperOnly | other | unresolved
  deriving Repr

def NoticeMethod.valid (m : NoticeMethod) : Guard :=
  match m with
  | .courtBoard => .top
  | .electronicSystem access =>
    .fact "Die elektronische Benachrichtigung ist im Gericht öffentlich zugänglich" access [procedureSource]
  | .unresolved => .fact "Form der Bekanntmachung" .unknown [procedureSource]
  | _ => .bottom

inductive ServicePeriod where
  | ordinary | courtExtended (courtOrdered : Evidence) (endsAfter : Moment) | unresolved
  deriving Repr

structure ServiceNotice where
  application : ServiceApplication
  court : BGB.AdditionalFormation.Service.Court
  documentId : String
  approvedAt : Observation
  judicialApproval : Evidence := .unknown
  method : NoticeMethod
  postedAt : Observation
  recordedInFile : Evidence := .unknown
  removedAt : Observation := .unknown
  statesSender : Evidence := .unknown
  statesRecipientAndLastKnownAddress : Evidence := .unknown
  statesDocumentDateReferenceMatter : Evidence := .unknown
  statesViewingLocation : Evidence := .unknown
  warnsOfPublicServiceAndLoss : Evidence := .unknown
  additionalPublicationComplied : Evidence := .unknown
  period : ServicePeriod := .ordinary
  holidays : BGB.Deadlines.Holidays := []
  deriving Repr

def ServiceNotice.correctlyPublished (n : ServiceNotice) : Guard := .all [
  n.application.eligible, n.application.venue n.court,
  .check "Die öffentliche Zustellung wurde für diese Erklärung bewilligt und bekanntgemacht"
    (!n.documentId.isEmpty && n.documentId == n.application.statementId),
  .fact "Das zuständige Amtsgericht hat die öffentliche Zustellung bewilligt"
    n.judicialApproval [procedureSource],
  n.method.valid,
  n.approvedAt.seen n.application.assessment.asOf "Bewilligung ist ergangen" [procedureSource],
  n.postedAt.seen n.application.assessment.asOf "Benachrichtigung ist ausgehängt oder eingestellt" [procedureSource],
  (match n.approvedAt.when?, n.postedAt.when? with
   | some approved, some posted => .check "Bewilligung liegt vor oder bei Einstellung der Benachrichtigung"
       (approved.noLaterThan posted &&
         DomesticBranchRegistration.addressRequirementStart.noLaterThan approved)
   | _, _ => .fact "Zeitverhältnis zwischen Bewilligung und Veröffentlichung" .unknown [procedureSource]),
  .fact "Aushang und eine erfolgte Abnahme sind aktenkundig"
    n.recordedInFile [procedureSource],
  .fact "Die Benachrichtigung nennt den Erklärenden" n.statesSender [procedureSource],
  .fact "Die Benachrichtigung nennt Empfängerin und letzte bekannte Anschrift"
    n.statesRecipientAndLastKnownAddress [procedureSource],
  .fact "Die Benachrichtigung nennt Datum, Aktenzeichen und den Gegenstand"
    n.statesDocumentDateReferenceMatter [procedureSource],
  .fact "Die Benachrichtigung nennt die Stelle, an der Einsicht genommen werden kann"
    n.statesViewingLocation [procedureSource],
  .fact "Die Benachrichtigung weist auf öffentliche Zustellung und möglichen Rechtsverlust hin"
    n.warnsOfPublicServiceAndLoss [procedureSource],
  .fact "Eine gegebenenfalls angeordnete zusätzliche Veröffentlichung nach § 187 ZPO ist erfolgt"
    n.additionalPublicationComplied [procedureSource]]

def ServiceNotice.ordinaryBoundary (n : ServiceNotice) : Option Moment := do
  let posted ← n.postedAt.when?
  let district ← n.court.district
  let deadline ← (BGB.Deadlines.periodEnd posted.day .event (.months 1)).toOption
  let lastDay ← (BGB.Deadlines.firstWorkday n.holidays district deadline.lastDay 7).final.toOption
  return ⟨lastDay.addDays 1, 0⟩

def ServiceNotice.effectiveBoundary (n : ServiceNotice) : Option Moment := do
  let ordinary ← n.ordinaryBoundary
  match n.period with
  | .ordinary => some ordinary
  | .courtExtended .yes extended => if ordinary.noLaterThan extended then some extended else none
  | _ => none

def ServiceNotice.periodValid (n : ServiceNotice) : Guard :=
  match n.period with
  | .ordinary => .top
  | .courtExtended authorised extended => .all [
    .fact "Das Gericht hat die längere Zustellfrist bestimmt" authorised [procedureSource],
    match n.ordinaryBoundary with
    | some ordinary => .check "Die bestimmte Frist überschreitet die gesetzliche Monatsfrist"
        (!extended.noLaterThan ordinary)
    | none => .fact "Ablauf der gesetzlichen Monatsfrist" .unknown [procedureSource]]
  | .unresolved => .fact "Die gesetzliche oder verlängerte Zustellfrist steht fest" .unknown [procedureSource]

def ServiceNotice.deemedReceipt (n : ServiceNotice) : Guard := .all [
  n.correctlyPublished, n.periodValid,
  match n.effectiveBoundary with
  | some boundary => .all [
    .check "Der Monat oder die längere gerichtlich bestimmte Frist ist abgelaufen"
      (boundary.noLaterThan n.application.assessment.asOf),
    (match n.removedAt with
     | .occurred removed => .check "Abnahme erfolgte erst nach dem maßgeblichen Fristablauf"
         (boundary.noLaterThan removed)
     | .absent => .top
     | state => .fact "Öffentliche Zugänglichkeit bis zum Fristablauf" (match state with | .disputed => .disputed | _ => .unknown)
         [procedureSource])]
  | none => .fact "Nach § 188 ZPO wirksam bestimmter Ablauf der Zustellfrist" .unknown [procedureSource]]

structure GeneralServiceAlternative where
  application : ServiceApplication
  civilFacts : BGB.AdditionalFormation.Service.Facts
  concernsSameStatement : Evidence := .unknown
  deriving Repr

-- The HGB source account links this finding to both paragraphs of § 132 BGB.
private def preservedServiceEvidence : Guard → Guard
  | .atom premise =>
    .atom { premise with sources := (premise.sources.map fun source =>
      if source.startsWith "bgb.132." then preservedRouteSource else source).eraseDups }
  | .constant value => .constant value
  | .neg condition => .neg (preservedServiceEvidence condition)
  | .conj left right => .conj (preservedServiceEvidence left) (preservedServiceEvidence right)
  | .disj left right => .disj (preservedServiceEvidence left) (preservedServiceEvidence right)

def GeneralServiceAlternative.independentPublicRoute (a : GeneralServiceAlternative)
    (ground : BGB.AdditionalFormation.Service.PublicGround)
    (basis : BGB.AdditionalFormation.Service.LocationBasis) : Guard := .all [
  a.application.scope preservedRouteSource,
  .fact "Der BGB-Zustellungssachverhalt betrifft dieselbe Erklärung" a.concernsSameStatement [preservedRouteSource],
  a.civilFacts.context.guard,
  preservedServiceEvidence (a.civilFacts.venueCondition ground basis)]

def GeneralServiceAlternative.independentBailiffReceipt (a : GeneralServiceAlternative) : Guard := .all [
  a.application.scope preservedRouteSource,
  .fact "Der Gerichtsvollzieher stellt dieselbe Erklärung zu" a.concernsSameStatement [preservedRouteSource],
  a.civilFacts.context.guard, preservedServiceEvidence a.civilFacts.declaration,
  .fact "Die Zustellung wurde durch Vermittlung eines Gerichtsvollziehers bewirkt"
    a.civilFacts.bailiff.mediatedByBailiff [preservedRouteSource],
  .fact "Die Zustellung ist nach der ZPO wirksam"
    a.civilFacts.bailiff.doneUnderZPO [preservedRouteSource],
  match a.civilFacts.bailiff.serviceTime, a.application.assessment.asOf.tick? with
  | some served, some asOf => .check "Wirksame Zustellung liegt am Prüfzeitpunkt bereits vor" (served <= asOf)
  | _, _ => .fact "Zeitpunkt der wirksamen Zustellung durch den Gerichtsvollzieher" .unknown [preservedRouteSource]]

end GermanLegalLean.HGB.PublicServiceOnCompanies
