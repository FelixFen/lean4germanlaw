import GermanLegalLean.Statutes.BGB.LandRegisterPresumptions

namespace GermanLegalLean.BGB.LandRegisterCorrection

open PerformanceBreach (Occurrence Record)
open LandRegisterPresumptions (BookSnapshot BookState CorrectionCase ObjectionEntry
  correctionClaimRule correctionSource)

def previousEntrySource := "bgb.895.1.prior-entry-duty"
def certificateSource := "bgb.896.1.present-certificate"
def defaultCostSource := "bgb.897.1.requester-costs"
def alternateCostSource := "bgb.897.1.different-cost-relationship"
def correctionTimeSource := "bgb.898.1.correction-claims-limitations"
def objectionOptionSource := "bgb.899.1.1.correction-objection"
def orderSource := "bgb.899.2.1.interim-order"
def authorizationSource := "bgb.899.2.1.affected-party-authorization"
def dangerSource := "bgb.899.2.2.danger-exemption"
def ownerAcquisitionSource := "bgb.900.1.1.register-prescription-ownership"
def calculationSource := "bgb.900.1.2.thirty-year-calculation"
def suspensionSource := "bgb.900.1.3.registered-objection-suspension"
def otherAcquisitionSource := "bgb.900.2.1.register-prescription-other-right"
def rankSource := "bgb.900.2.2.rank-by-entry"
def wrongDeletionSource := "bgb.901.1.extinction-after-wrongful-deletion"
def neverEnteredSource := "bgb.901.2.extinction-statutory-unregistered-right"
def timeProtectionSource := "bgb.902.1.1.registered-right-claims"
def arrearsSource := "bgb.902.1.2.recurring-arrears-exception"
def damagesSource := "bgb.902.1.2.damages-exception"
def equivalentObjectionSource := "bgb.902.2.1.objection-equivalence"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def present (value : Option α) (label : String) (sources : List String)
    (guard : α → Guard) : Guard :=
  match value with | some known => guard known | none => .fact label .unknown sources

structure PriorEntryRequest where
  correction : CorrectionCase
  demandedBy : String
  obligedParty : String
  rightToBeEntered : LandRegisterPresumptions.Subject
  request : Occurrence
  rightActuallyHeldByObligor : Evidence := .unknown
  initialEntryLegallyNecessary : Evidence := .unknown
  deriving Repr

def preEntryDutyRule (f : PriorEntryRequest) : Branch String :=
  let c := f.correction
  finding "land-prior-entry-duty" [previousEntrySource, correctionSource] f.rightToBeEntered.id
    s!"{f.obligedParty} hat das eigene Recht auf Verlangen eintragen zu lassen."
    (.all [(correctionClaimRule c).guard,
      f.request.observed c.asOf "Verlangen der erforderlichen Voreintragung" [previousEntrySource],
      .check "Verlangen richtet sich an den nach § 894 Verpflichteten und betrifft eindeutig sein Recht"
        (f.demandedBy == c.claimant && f.obligedParty == c.respondent && f.rightToBeEntered.identified &&
          f.rightToBeEntered.isRight && f.rightToBeEntered.parcelId == c.book.subject.parcelId),
      .fact "Das voreinzutragende Recht besteht materiell für den Verpflichteten"
        f.rightActuallyHeldByObligor [previousEntrySource],
      .fact "Gerade diese Voreintragung ist nach der maßgeblichen GBO-Prüfung notwendige Voraussetzung der Berichtigung"
        f.initialEntryLegallyNecessary [previousEntrySource]]) (some f.request.atTime)

structure CorrectionPlan where
  id : String
  subject : LandRegisterPresumptions.Subject
  beneficiary : String
  registry : String
  legallyIdentifiedCorrection : Evidence := .unknown
  deriving Repr

def CorrectionPlan.scope (plan : CorrectionPlan) (source : String) : Guard := .all [
  .check "Berichtigungsvorgang, betroffener Gegenstand, begünstigte Person und Grundbuchamt sind bestimmt"
    (!plan.id.isEmpty && plan.subject.identified && !plan.beneficiary.isEmpty && !plan.registry.isEmpty),
  .fact "Berichtigung zugunsten der bezeichneten Person ist eigenständig rechtlich festgestellt"
    plan.legallyIdentifiedCorrection [source]]

inductive CertificateKind where
  | mortgage | landCharge | rentCharge | other | unknown | disputed
  deriving Repr

def CertificateKind.qualifies : CertificateKind → Evidence
  | .mortgage | .landCharge | .rentCharge => .yes
  | .other => .no | .unknown => .unknown | .disputed => .disputed

structure CertificateRequest where
  plan : CorrectionPlan
  kind : CertificateKind
  certificate : String
  possessor : String
  possessorActuallyHoldsCertificate : Evidence := .unknown
  necessaryForCorrection : Evidence := .unknown
  asOf : Tick
  deriving Repr

def presentationClaimRule (f : CertificateRequest) : Branch String :=
  finding "land-certificate-presentation" [certificateSource] f.certificate
    s!"{f.plan.beneficiary} kann von {f.possessor} die Vorlegung des Briefs beim {f.plan.registry} verlangen."
    (.all [f.plan.scope certificateSource,
      .check "Brief und Besitzer sind konkret bezeichnet" (!f.certificate.isEmpty && !f.possessor.isEmpty),
      .fact "Der bezeichnete Brief ist Hypotheken-, Grundschuld- oder Rentenschuldbrief" f.kind.qualifies [certificateSource],
      .fact "Die bezeichnete Person besitzt gerade diesen Brief" f.possessorActuallyHoldsCertificate [certificateSource],
      .fact "Für genau diese Berichtigung ist die Vorlegung dieses Briefs beim zuständigen Grundbuchamt erforderlich"
        f.necessaryForCorrection [certificateSource]])

inductive CostItem where
  | correction | requiredDeclaration | other | unknown | disputed
  deriving Repr

def CostItem.inScope : CostItem → Evidence
  | .correction | .requiredDeclaration => .yes | .other => .no
  | .unknown => .unknown | .disputed => .disputed

inductive CostRelationship where
  | noDifferentAllocation
  | different (basis payer : String) (established : Evidence)
  | unknown | disputed
  deriving Repr

structure CorrectionCosts where
  plan : CorrectionPlan
  requester : String
  obligor : String
  item : CostItem
  requesterSeekingCorrection : Evidence := .unknown
  costAllocatedToPlan : Evidence := .unknown
  relationship : CostRelationship := .unknown
  deriving Repr

def CorrectionCosts.scope (f : CorrectionCosts) (source : String) : Guard := .all [f.plan.scope source,
  .check "Verlangende und verpflichtete Person für diese Berichtigung sind bezeichnet"
    (!f.requester.isEmpty && !f.obligor.isEmpty),
  .fact "Die bezeichnete Person verlangt gerade diese Berichtigung" f.requesterSeekingCorrection [source],
  .fact "Gegenstand ist ein Kostenposten dieser Berichtigung oder einer dazu erforderlichen Erklärung"
    f.item.inScope [source],
  .fact "Der Kostenposten ist dem Grundbuchvorgang rechtlich zugeordnet" f.costAllocatedToPlan [source]]

def defaultCostRule (f : CorrectionCosts) : Branch String :=
  let different := match f.relationship with
    | .noDifferentAllocation => Evidence.no
    | .different _ _ evidence => evidence
    | .unknown => .unknown | .disputed => .disputed
  finding "land-correction-cost-requester" [defaultCostSource] f.plan.id
    s!"{f.requester} trägt die bezeichneten Kosten der Berichtigung oder erforderlichen Erklärung."
    (.all [f.scope defaultCostSource,
      .deny (.fact "Rechtsverhältnis zwischen Verlangendem und Verpflichtetem ergibt eine abweichende Kostentragung"
        different [alternateCostSource])])

def alternateCostRule (f : CorrectionCosts) : Branch String :=
  let alternative := match f.relationship with
    | .noDifferentAllocation => Guard.bottom
    | .different basis payer evidence => .all [
        .check "Abweichend kostentragende Person und Rechtsverhältnis sind bezeichnet"
          (!basis.isEmpty && !payer.isEmpty && payer != f.requester),
        .fact "Bestehendes Rechtsverhältnis zwischen Verlangendem und Verpflichtetem weist die Kosten dieser Person zu"
          evidence [alternateCostSource]]
    | .unknown => .fact "Abweichende Kostentragung aus dem Rechtsverhältnis" .unknown [alternateCostSource]
    | .disputed => .fact "Abweichende Kostentragung aus dem Rechtsverhältnis" .disputed [alternateCostSource]
  finding "land-correction-cost-alternative" [alternateCostSource] f.plan.id
    (match f.relationship with
      | .different _ payer _ => s!"Die bezeichneten Kosten trägt {payer} aus dem festgestellten Rechtsverhältnis."
      | _ => "Ein Rechtsverhältnis zwischen Verlangendem und Verpflichtetem weist die Kosten abweichend zu.")
    (.all [f.scope alternateCostSource, alternative])

inductive CorrectionDemand where
  | consent (correction : CorrectionCase)
  | priorEntry (request : PriorEntryRequest)
  | presentation (request : CertificateRequest)
  deriving Repr

def CorrectionDemand.branch : CorrectionDemand → Branch String
  | .consent c => correctionClaimRule c
  | .priorEntry p => preEntryDutyRule p
  | .presentation b => presentationClaimRule b

def correctionUnprescribableRule (demand : CorrectionDemand) : Branch String :=
  let branch := demand.branch
  finding "land-correction-claim-unprescribable" (correctionTimeSource :: branch.sources) branch.subject
    "Der bezeichnete Anspruch nach §§ 894 bis 896 unterliegt nicht der Verjährung."
    branch.guard

structure ObjectionOrder where
  observation : Occurrence
  matter : String
  subject : LandRegisterPresumptions.Subject
  docket : String
  otherwiseOperative : Evidence := .unknown
  dangerMadeCredible : Evidence := .unknown
  deriving Repr

structure ObjectionAuthorization where
  observation : Occurrence
  matter : String
  subject : LandRegisterPresumptions.Subject
  signatory : String
  otherwiseValid : Evidence := .unknown
  deriving Repr

structure ObjectionRecord where
  observation : Occurrence
  matter : String
  subject : LandRegisterPresumptions.Subject
  registry : String
  correspondsToCorrection : Evidence := .unknown
  deriving Repr

structure ObjectionCase where
  id : String
  correction : CorrectionCase
  entry : Record ObjectionRecord := {}
  order : Record ObjectionOrder := {}
  authorization : Record ObjectionAuthorization := {}
  correctionBasisContinuesAtEntry : Evidence := .unknown
  asOf : Tick
  deriving Repr

def ObjectionCase.scope (f : ObjectionCase) : Guard := .all [(correctionClaimRule f.correction).guard,
  .check "Widerspruchsverfahren ist bezeichnet und der Fall des § 894 liegt zum Bezugspunkt vor"
    (!f.id.isEmpty && f.correction.asOf ≤ f.asOf)]

def objectionOptionRule (f : ObjectionCase) : Branch String :=
  finding "land-correction-objection-option" [objectionOptionSource, correctionSource] f.correction.book.subject.id
    "Für die konkret geprüfte Grundbuchabweichung kann ein Widerspruch eingetragen werden."
    f.scope

def ObjectionCase.orderAt (f : ObjectionCase) (time : Tick) : Guard :=
  f.order.guard "Einstweilige Verfügung für diesen Widerspruch" [orderSource] fun order => .all [
    order.observation.observed time "Wirksame einstweilige Verfügung" [orderSource],
    .check "Einstweilige Verfügung betrifft gerade den Widerspruch und den bezeichneten Buchinhalt"
      (order.matter == f.id && order.subject == f.correction.book.subject && !order.docket.isEmpty),
    .fact "Einstweilige Verfügung ist nach den sonstigen Verfahrensregeln wirksam"
      order.otherwiseOperative [orderSource]]

def ObjectionCase.authorizationAt (f : ObjectionCase) (time : Tick) : Guard :=
  f.authorization.guard "Bewilligung für diesen Widerspruch" [authorizationSource] fun auth => .all [
    auth.observation.observed time "Eintragungsbewilligung" [authorizationSource],
    .check "Bewilligung betrifft gerade diesen Widerspruch und stammt von der durch die Berichtigung betroffenen Person"
      (auth.matter == f.id && auth.subject == f.correction.book.subject && auth.signatory == f.correction.respondent),
    .fact "Bewilligung ist für diesen Widerspruch grundbuchverfahrensrechtlich wirksam"
      auth.otherwiseValid [authorizationSource]]

def objectionOrderRule (f : ObjectionCase) : Branch String :=
  finding "land-correction-objection-order" [orderSource] f.correction.book.subject.id
    "Die bezeichnete einstweilige Verfügung trägt die Eintragung dieses Widerspruchs."
    (.all [f.scope, f.orderAt f.asOf])

def objectionAuthorizationRule (f : ObjectionCase) : Branch String :=
  finding "land-correction-objection-authorization" [authorizationSource] f.correction.book.subject.id
    "Die Bewilligung der betroffenen Person ist als Eintragungsgrundlage dieses Widerspruchs belegt."
    (.all [f.scope, f.authorizationAt f.asOf])

def objectionDangerExemptionRule (f : ObjectionCase) : Branch String :=
  finding "land-correction-objection-danger-exemption" [dangerSource] f.correction.book.subject.id
    "Die einstweilige Verfügung setzt keine glaubhaft gemachte Gefährdung des Rechts des Widersprechenden voraus."
    (.all [f.scope, f.orderAt f.asOf])

def ObjectionCase.registered (f : ObjectionCase) : Guard := .all [f.scope,
  f.entry.guard "Eintragung des passenden Widerspruchs" [objectionOptionSource] fun e => .all [
    e.observation.observed f.asOf "Widerspruch eingetragen" [objectionOptionSource],
    .check "Eintrag betrifft dieselbe Berichtigung, denselben Buchinhalt und das zuständige Grundbuchamt"
      (e.matter == f.id && e.subject == f.correction.book.subject && e.registry == f.correction.book.registry),
    .check "Der geprüfte Fall des § 894 besteht spätestens bei Eintragung des Widerspruchs"
      (f.correction.asOf ≤ e.observation.atTime),
    .fact "Die Voraussetzungen der konkret geprüften Berichtigung gelten bei Eintragung fort"
      f.correctionBasisContinuesAtEntry [objectionOptionSource],
    .fact "Der verfahrensrechtlich einschlägige Widerspruch ist eingetragen"
      e.correspondsToCorrection [objectionOptionSource],
    .any [f.orderAt e.observation.atTime, f.authorizationAt e.observation.atTime]]]

def registeredObjectionRule (f : ObjectionCase) : Branch String :=
  finding "land-correction-objection-entered" [objectionOptionSource, orderSource, authorizationSource]
    f.correction.book.subject.id "Der einschlägige Widerspruch ist auf geeigneter Grundlage im Grundbuch eingetragen."
    f.registered (f.entry.selected.map (·.observation.atTime))

def ObjectionCase.asObjection (f : ObjectionCase) (stillEffective : Evidence) : Record ObjectionEntry :=
  if f.registered.established then
    { selected := f.entry.selected.map fun entry => ⟨entry.subject, entry.registry, entry.observation, stillEffective⟩ }
  else {}

structure Interval where
  lower : Tick
  upper : Tick
  deriving Repr

private def insertInterval (interval : Interval) : List Interval → List Interval
  | [] => [interval]
  | first :: rest =>
    if interval.lower ≤ first.lower then interval :: first :: rest
    else first :: insertInterval interval rest

def clippedUnionLength (lower upper : Tick) (intervals : List Interval) : Nat :=
  let ordered := intervals.foldl (fun sorted interval => insertInterval interval sorted) []
  (ordered.foldl (fun (rightmost, total) interval =>
    let start := max rightmost (max lower interval.lower)
    let stop := min upper interval.upper
    (max rightmost stop, total + (stop - start))) (lower, 0)).2

inductive EndOfSuspension where
  | finished (time : Tick) (verified : Evidence)
  | continuing (knownThrough : Tick) (verified : Evidence)
  | unknown | disputed
  deriving Repr

def EndOfSuspension.upper (ending : EndOfSuspension) (time : Tick) : Option Tick :=
  match ending with
  | .finished stop _ => some stop
  | .continuing _ _ => some time
  | .unknown | .disputed => none

inductive SuspensionCause where
  | registeredObjection | otherLegallyEstablished
  deriving BEq, Repr

def SuspensionCause.source : SuspensionCause → String
  | .registeredObjection => suspensionSource
  | .otherLegallyEstablished => calculationSource

structure Suspension where
  id : String
  cause : SuspensionCause
  subject : LandRegisterPresumptions.Subject
  registry : String
  beginning : Occurrence
  ending : EndOfSuspension := .unknown
  legallySuspendsThisPeriod : Evidence := .unknown
  deriving Repr

def Suspension.relevant (s : Suspension) (book : BookSnapshot) (lower upper : Tick) : Bool :=
  s.subject == book.subject && s.registry == book.registry && s.beginning.atTime < upper &&
    (match s.ending with | .finished stop .yes => lower < stop | _ => true)

def Suspension.interval (s : Suspension) (time : Tick) : Option Interval :=
  s.ending.upper time |>.map (fun stop => ⟨s.beginning.atTime, stop⟩)

def Suspension.guard (s : Suspension) (time : Tick) : Guard :=
  let source := s.cause.source
  let ending : Guard := match s.ending with
    | .finished stop verified => .all [
        .fact "Zeitpunkt, in dem die Hemmung endete, ist rechtlich belegt" verified [source],
        .fact "Die Zeitpunkte von Beginn und Ende der Hemmung passen zusammen"
          (if s.beginning.atTime ≤ stop then .yes else .disputed) [source]]
    | .continuing horizon verified => .all [
        .fact "Hemmung dauert bis zum angegebenen Zeitpunkt rechtlich belegt fort" verified [source],
        .fact "Beleg umfasst den gesamten geprüften Zeitraum bis zum Bewertungszeitpunkt"
          (if time ≤ horizon then .yes else .unknown) [source]]
    | .unknown => .fact "Ende oder belegtes Fortdauern der Hemmung" .unknown [source]
    | .disputed => .fact "Ende oder belegtes Fortdauern der Hemmung" .disputed [source]
  .all [.check "Hemmungsereignis ist konkret bezeichnet" !s.id.isEmpty,
    s.beginning.observed time "Beginn der maßgeblichen Hemmung" [source], ending,
    .fact "Der bezeichnete Zeitraum hemmt gerade diese Ersitzung" s.legallySuspendsThisPeriod [source]]

inductive PrescriptionObject where
  | ownership
  | otherRight (entitlesPossession protectedExercise : Evidence)
  deriving Repr

structure RegisterPrescription where
  book : BookSnapshot
  candidate : String
  kind : PrescriptionObject
  originalEntry : Occurrence
  qualifiedStart : Occurrence
  firstExpiryWithoutPauses : Option Tick := none
  calendarAndMovablePrescriptionInputsEstablished : Evidence := .unknown
  startedWithoutTitle : Evidence := .unknown
  continuouslyRegistered : Evidence := .unknown
  continuouslyQualifyingPossession : Evidence := .unknown
  suspensions : List Suspension := []
  suspensionsCompletelyIdentified : Evidence := .unknown
  asOf : Tick
  deriving Repr

def RegisterPrescription.baseTimeGuard (f : RegisterPrescription) : Guard := .all [
  f.originalEntry.observed f.asOf "Für die Buchersitzung maßgebliche Eintragung" [calculationSource],
  f.qualifiedStart.observed f.asOf "Rechtlich bestimmter Beginn des zu prüfenden Ersitzungszeitraums" [calculationSource],
  .check "Qualifizierter Zeitraum beginnt frühestens mit der maßgeblichen Eintragung"
    (f.originalEntry.atTime ≤ f.qualifiedStart.atTime),
  .fact "Kalender, Beginn und weitere Berechnungsregeln der Ersitzung beweglicher Sachen sind für die Prüfdaten bestimmt"
    f.calendarAndMovablePrescriptionInputsEstablished [calculationSource],
  present f.firstExpiryWithoutPauses "Rechtlich bestimmte erste Zeitmarke nach 30 Jahren ohne die gelisteten Hemmungen"
    [calculationSource] fun stop =>
      .check "Die Dauer ohne Hemmung endet erst nach dem festgestellten Beginn" (f.qualifiedStart.atTime < stop)]

def RegisterPrescription.suspensionCandidates (f : RegisterPrescription) : List Suspension :=
  f.suspensions.filter fun s => s.relevant f.book f.qualifiedStart.atTime f.asOf && s.legallySuspendsThisPeriod != .no

def RegisterPrescription.suspensionGuard (f : RegisterPrescription) : Guard :=
  .all (.deny (.fact "Weitere einschlägige Hemmungszeiträume stehen ohne Zeitbeleg im Raum"
      (absentEvidence f.suspensionsCompletelyIdentified) [calculationSource, suspensionSource]) ::
    f.suspensionCandidates.map (·.guard f.asOf))

def RegisterPrescription.withheld (f : RegisterPrescription) : Nat :=
  clippedUnionLength f.qualifiedStart.atTime f.asOf
    (f.suspensionCandidates.filterMap fun span =>
      if (span.guard f.asOf).established then span.interval f.asOf else none)

def RegisterPrescription.elapsed (f : RegisterPrescription) : Nat :=
  f.asOf - f.qualifiedStart.atTime - f.withheld

def RegisterPrescription.durationGuard (f : RegisterPrescription) : Guard :=
  if f.baseTimeGuard.established then
    present f.firstExpiryWithoutPauses "Erforderliche Länge des rechtlich bestimmten Zeitraums" [calculationSource] fun deadline =>
      let required := deadline - f.qualifiedStart.atTime
      .check s!"Nach Abzug der {f.withheld} belegten gehemmten Zeiteinheiten sind mindestens {required} Zeiteinheiten erreicht"
        (required ≤ f.elapsed)
  else .fact "Länge des rechtlich bestimmten Zeitraums und Vergleich mit der abgelaufenen Zeit" .unknown [calculationSource]

def RegisterPrescription.enoughTime (f : RegisterPrescription) : Guard :=
  .all [f.baseTimeGuard, f.suspensionGuard, f.durationGuard]

def prescriptionTimeRule (f : RegisterPrescription) : Branch String :=
  finding "land-register-prescription-time" [calculationSource] f.book.subject.id
    "Die rechtlich bestimmten Zeitmarken und Hemmungsintervalle ergeben einen erreichten Dreißigjahreszeitraum."
    f.enoughTime

def objectionSuspensionRule (f : RegisterPrescription) (s : Suspension) : Branch String :=
  let atFirstOverlap := { f with asOf := max f.qualifiedStart.atTime s.beginning.atTime }
  finding "land-register-prescription-suspension" [suspensionSource] f.book.subject.id
    "Der eingetragene Widerspruch hemmt den Lauf der Ersitzungsfrist im belegten Überschneidungszeitraum."
    (.all [f.baseTimeGuard,
      .check "Hemmung ist auf den gegen genau diesen Eintrag gerichteten Widerspruch zurückgeführt"
        (s.cause == .registeredObjection && s.relevant f.book f.qualifiedStart.atTime f.asOf),
      s.guard f.asOf,
      .deny atFirstOverlap.enoughTime,
      present (s.interval f.asOf) "Begrenzter Zeitraum des eingetragenen Widerspruchs" [suspensionSource] fun span =>
        .check "Widerspruchszeitraum überschneidet den berechneten Zeitraum"
          (max span.lower f.qualifiedStart.atTime < min span.upper f.asOf)])

def RegisterPrescription.acquisitionBasis (f : RegisterPrescription) (source : String) : Guard := .all [
  f.book.guard f.asOf source,
  .check "Bezeichneter Gegenstand ist ein Recht und die erwerbende Person ist bestimmt"
    (f.book.subject.isRight && !f.candidate.isEmpty),
  .fact "Die erwerbende Person ist für das bezeichnete Recht eingetragen"
    (f.book.state.holderIs f.candidate) [source],
  .fact "Das eingetragene Recht stand dieser Person vor der geprüften Ersitzung materiell nicht zu"
    f.startedWithoutTitle [source],
  .fact "Die Eintragung hat im rechtlich bestimmten Ersitzungszeitraum durchgehend bestanden"
    f.continuouslyRegistered [source],
  .fact "Eigenbesitz oder entsprechend qualifizierte Rechtsausübung bestand im rechtlich bestimmten Ersitzungszeitraum"
    f.continuouslyQualifyingPossession [source],
  f.enoughTime]

def ownershipPrescriptionRule (f : RegisterPrescription) : Branch String :=
  finding "land-register-prescription-ownership" [ownerAcquisitionSource, calculationSource, suspensionSource] f.book.subject.id
    s!"{f.candidate} erwirbt nach § 900 Abs. 1 das Eigentum durch Buchersitzung."
    (.all [f.acquisitionBasis ownerAcquisitionSource,
      .check "Die bezeichnete Eintragung betrifft Grundstückseigentum"
        (match f.kind, f.book.subject with | .ownership, .landRight .. => true | _, _ => false)])

def RegisterPrescription.otherRightGuard (f : RegisterPrescription) : Guard :=
  let eligible := match f.kind with
    | .ownership => Guard.bottom
    | .otherRight possession exercise => .any [
        .fact "Das bezeichnete Recht berechtigt zum Besitz des Grundstücks" possession [otherAcquisitionSource],
        .fact "Die Rechtsausübung ist nach Besitzschutzvorschriften geschützt" exercise [otherAcquisitionSource]]
  .all [f.acquisitionBasis otherAcquisitionSource, eligible]

def otherRightPrescriptionRule (f : RegisterPrescription) : Branch String :=
  finding "land-register-prescription-other-right" [otherAcquisitionSource, calculationSource, suspensionSource]
    f.book.subject.id s!"{f.candidate} erwirbt das bezeichnete andere Recht durch Buchersitzung."
    f.otherRightGuard

def prescriptionRankRule (f : RegisterPrescription) : Branch String :=
  finding "land-register-prescription-rank" [rankSource, otherAcquisitionSource] f.book.subject.id
    "Der Rang des durch Buchersitzung erworbenen anderen Rechts bestimmt sich nach der maßgeblichen Eintragung."
    f.otherRightGuard (some f.originalEntry.atTime)

structure TimedObjection where
  entry : ObjectionEntry
  referenceTime : Tick
  deriving Repr

inductive RightClaimKind where
  | enforcement | otherRightClaim | recurringArrears | damages | outsideScope | unknown | disputed
  deriving Repr

def RightClaimKind.qualifies : RightClaimKind → Evidence
  | .enforcement | .otherRightClaim | .recurringArrears | .damages => .yes
  | .outsideScope => .no | .unknown => .unknown | .disputed => .disputed

def RightClaimKind.enforcementEvidence : RightClaimKind → Evidence
  | .enforcement => .yes | .otherRightClaim | .recurringArrears | .damages | .outsideScope => .no
  | .unknown => .unknown | .disputed => .disputed

def RightClaimKind.unprescribableUnder902 : RightClaimKind → Evidence
  | .enforcement | .otherRightClaim => .yes
  | .recurringArrears | .damages | .outsideScope => .no
  | .unknown => .unknown | .disputed => .disputed

structure RightClaim where
  id : String
  book : BookSnapshot
  creditor : String
  debtor : String
  kind : RightClaimKind := .unknown
  claimArisesDirectlyFromRight : Evidence := .unknown
  rightActuallyExistsAtAssessment : Evidence := .unknown
  objection : Record TimedObjection := {}
  asOf : Tick
  deriving Repr

def RightClaim.subjectScope (f : RightClaim) (source : String) : Guard := .all [
  .check "Dingliches Recht und Grundbuchamt sind identifiziert"
    (f.book.subject.identified && f.book.subject.isRight && !f.book.registry.isEmpty),
  .fact "Das bezeichnete Recht besteht zum Bewertungszeitpunkt materiell"
    f.rightActuallyExistsAtAssessment [source]]

def RightClaim.claimScope (f : RightClaim) (source : String) : Guard := .all [
  .check "Anspruch, Gläubiger und Schuldner sind bestimmt"
    (!f.id.isEmpty && !f.creditor.isEmpty && !f.debtor.isEmpty),
  .fact "Der konkrete Anspruch folgt unmittelbar aus dem bezeichneten dinglichen Recht"
    f.claimArisesDirectlyFromRight [source],
  .fact "Die Art des aus dem dinglichen Recht geltend gemachten Anspruchs ist festgestellt"
    f.kind.qualifies [source]]

def RightClaim.objectionAt (f : RightClaim) (time : Tick) : Guard :=
  f.objection.guard "Wirksamer Widerspruch gerade wegen dieses Rechts" [equivalentObjectionSource] fun w => .all [
    w.entry.observation.observed time "Eintragung des Widerspruchs" [equivalentObjectionSource],
    .check "Widerspruch ist demselben Recht und Grundbuchamt zugeordnet"
      (w.entry.subject == f.book.subject && w.entry.registry == f.book.registry),
    .fact "Einschlägiger Widerspruch war zum maßgeblichen Zeitpunkt wirksam"
      (if w.referenceTime == time then w.entry.stillEffectiveAtCompletion else .unknown) [equivalentObjectionSource]]

def RightClaim.protectedRegistration (f : RightClaim) : Guard := .any [
  .all [f.book.guard f.asOf timeProtectionSource,
    .fact "Das konkret bezeichnete Recht ist eingetragen" f.book.state.enteredEvidence [timeProtectionSource]],
  f.objectionAt f.asOf]

def objectionEquivalenceRule (f : RightClaim) : Branch String :=
  finding "land-objection-equivalent" [equivalentObjectionSource] f.book.subject.id
    "Das Recht mit einschlägigem wirksamen Widerspruch steht für § 902 einem eingetragenen Recht gleich."
    (.all [f.subjectScope equivalentObjectionSource, f.objectionAt f.asOf])

def registeredClaimUnprescribableRule (f : RightClaim) : Branch String :=
  finding "land-registered-right-claim-unprescribable" [timeProtectionSource] f.id
    "Der bezeichnete Anspruch aus dem eingetragenen oder nach § 902 Abs. 2 gleichgestellten Recht unterliegt nicht der Verjährung."
    (.all [f.subjectScope timeProtectionSource, f.claimScope timeProtectionSource, f.protectedRegistration,
      .fact "Der dingliche Anspruch gehört zu keiner der beiden gesetzlichen Ausnahmen"
        f.kind.unprescribableUnder902 [timeProtectionSource]])

def claimExceptionRule (f : RightClaim) (damages : Bool) : Branch String :=
  let source := if damages then damagesSource else arrearsSource
  let result := match f.kind with
    | .damages => if damages then Evidence.yes else .no
    | .recurringArrears => if damages then .no else .yes
    | .unknown => .unknown | .disputed => .disputed | _ => .no
  finding (if damages then "land-registered-claim-damages" else "land-registered-claim-arrears") [source] f.id
    (if damages then "Der Schadensersatzanspruch fällt unter die Ausnahme von § 902 Abs. 1 Satz 2."
     else "Der Anspruch auf Rückstände wiederkehrender Leistungen fällt unter die Ausnahme von § 902 Abs. 1 Satz 2.")
    (.all [f.subjectScope source, f.claimScope source, f.protectedRegistration,
      .fact "Die konkret bezeichnete gesetzliche Ausnahme liegt vor" result [source]])

structure LimitationFinding where
  observation : Occurrence
  claim : String
  creditor : String
  debtor : String
  legallyPrescribed : Evidence := .unknown
  deriving Repr

structure ExtinctionCase where
  claim : RightClaim
  owner : String
  origin : Occurrence
  directRightOnForeignLand : Evidence := .unknown
  ownerAtLimitation : Evidence := .unknown
  rightExistsApartFromThisExtinction : Evidence := .unknown
  rightUnregisteredAtLimitation : Evidence := .unknown
  previouslyWrongfullyDeleted : Evidence := .unknown
  statutorilyArisen : Evidence := .unknown
  unregisteredSinceStatutoryOrigin : Evidence := .unknown
  limitation : Record LimitationFinding := {}
  deriving Repr

def ExtinctionCase.limitationGuard (f : ExtinctionCase) (source : String) : Guard :=
  let c := f.claim
  f.limitation.guard "Verjährung des einschlägigen Anspruchs gegen den Eigentümer" [source] fun result => .all [
    result.observation.observed c.asOf "Eintritt der Verjährung" [source],
    f.origin.observed result.observation.atTime "Für § 901 maßgeblicher Ausgangsvorgang" [source],
    .check "Die Verjährungsfeststellung betrifft gerade diesen Anspruch des Berechtigten gegen den Eigentümer"
      (result.claim == c.id && result.creditor == c.creditor && result.debtor == f.owner && c.debtor == f.owner),
    .fact "Das Recht war bei Eintritt der Verjährung ohne Eintragung"
      f.rightUnregisteredAtLimitation [source],
    .fact "Der Schuldner war beim bezeichneten Verjährungseintritt Eigentümer" f.ownerAtLimitation [source],
    .fact "Der konkrete Durchsetzungsanspruch ist nach den einschlägigen Verjährungsregeln verjährt"
      result.legallyPrescribed [source],
    .deny (c.objectionAt result.observation.atTime)]

def extinctionOfUnregisteredRightRule (f : ExtinctionCase) (statutory : Bool) : Branch String :=
  let c := f.claim
  let source := if statutory then neverEnteredSource else wrongDeletionSource
  let noEntryEverRecorded : Evidence := match c.book.state with
    | .notRecorded => .yes
    | .deleted | .entered .. => .no
    | .unknown => .unknown | .disputed => .disputed
  let unregistered : Guard := if statutory then
    .all [.fact "Das konkrete Recht ist kraft Gesetzes entstanden" f.statutorilyArisen [source],
      .fact "Das Recht war seit seiner gesetzlichen Entstehung ohne Eintragung"
        f.unregisteredSinceStatutoryOrigin [source],
      .fact "Das kraft Gesetzes entstandene Recht ist im geprüften Buchstand ohne Eintragung"
        noEntryEverRecorded [source]]
  else .all [.fact "Das im Grundbuch gelöschte Recht wurde mit Unrecht gelöscht"
      f.previouslyWrongfullyDeleted [source],
    .fact "Das Recht ist gelöscht" c.book.state.deletedEvidence [source]]
  finding (if statutory then "land-statutory-right-extinguished" else "land-wrongly-deleted-right-extinguished")
    [source, equivalentObjectionSource] c.book.subject.id
    "Das konkret bezeichnete Recht am fremden Grundstück erlischt mit Verjährung des einschlägigen Anspruchs gegen den Eigentümer."
    (.all [c.book.guard c.asOf source, c.claimScope source,
      .check "Berechtigter und Eigentümer des fremden Grundstücks sind bezeichnet und verschieden"
        (!f.owner.isEmpty && f.owner != c.creditor),
      .check "Bezeichneter Gegenstand ist ein Recht unmittelbar am Grundstück"
        (match c.book.subject with | .landRight .. => true | _ => false),
      .fact "Das konkrete Recht besteht an einem fremden Grundstück und besteht ohne den geprüften Erlöschenstatbestand fort"
        f.rightExistsApartFromThisExtinction [source],
      .fact "Betroffen ist ein unmittelbares Recht an einem fremden Grundstück" f.directRightOnForeignLand [source],
      .fact "Es geht um den Anspruch zur unmittelbaren Durchsetzung des bezeichneten Rechts"
        c.kind.enforcementEvidence [source],
      unregistered, f.limitationGuard source]) (f.limitation.selected.map (·.observation.atTime))

private def asOf : Tick := 60

private def occurred (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩

private def closed (event : α) : Record α := ⟨some event, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

private def unresolved (b : Branch String) : Bool := !b.supported && !b.guard.established false

private def ownership : LandRegisterPresumptions.Subject := .landRight "Grundstück P" "Eigentum"

private def mortgage : LandRegisterPresumptions.Subject := .landRight "Grundstück P" "Grundschuld R"

private def bookAt (subject : LandRegisterPresumptions.Subject) (state : BookState) (time : Tick) : BookSnapshot :=
  ⟨subject, "Grundbuchamt G", occurred "Buchstand" time, time, state, .yes⟩

private def correction : CorrectionCase := {
  book := bookAt mortgage (.entered "V" "Grundschuld R") 20
  material := ⟨mortgage, 20, .belongs "O" "Grundschuld R", .yes⟩
  claimant := "O"
  respondent := "V"
  ground := .incorrectlyEnteredRight
  respondentRightAffectedByCorrection := .yes
  asOf := 20
}

private def priorEntry : PriorEntryRequest := ⟨correction, "O", "V", ownership, occurred "Verlangen" 19, .yes, .yes⟩

private def plan : CorrectionPlan := ⟨"Berichtigung R", mortgage, "O", correction.book.registry, .yes⟩

private def presentation : CertificateRequest := ⟨plan, .landCharge, "Grundschuldbrief B1", "Verwahrer H", .yes, .yes, asOf⟩

private def mortgagePresentation : CertificateRequest := {
  presentation with
  plan := { plan with subject := .landRight "Grundstück P" "Hypothek M" }
  kind := .mortgage
  certificate := "Hypothekenbrief B2"
}

private def rentPresentation : CertificateRequest := {
  presentation with
  plan := { plan with subject := .landRight "Grundstück P" "Rentenschuld S" }
  kind := .rentCharge
  certificate := "Rentenschuldbrief B3"
}

private def costs : CorrectionCosts := ⟨plan, "O", "V", .correction, .yes, .yes, .noDifferentAllocation⟩

private def order : ObjectionOrder := ⟨occurred "Einstweilige Verfügung" 21, "Widerspruch W", mortgage, "G 23/1", .yes, .no⟩

private def authorization : ObjectionAuthorization := ⟨occurred "Bewilligung" 21, "Widerspruch W", mortgage, "V", .yes⟩

private def objection : ObjectionCase := {
  id := "Widerspruch W"
  correction
  entry := closed ⟨occurred "Widerspruch W eingetragen" 22, "Widerspruch W", mortgage, correction.book.registry, .yes⟩
  order := closed order
  authorization := absent
  correctionBasisContinuesAtEntry := .yes
  asOf
}

private def objectionWithAuthorization : ObjectionCase :=
  { objection with order := absent, authorization := closed authorization }

private def reliance : LandRegisterPresumptions.Reliance := {
  id := "Erwerb K"
  person := "K"
  book := bookAt mortgage (.entered "V" "Grundschuld R") 30
  completion := occurred "Vollzug" 30
  coveredBookContent := .yes
  objections := objection.asObjection .yes
  knowledge := [⟨mortgage, "K", .inaccuracy, 15, .no⟩]
  asOf
}

private def linkedAcquisition : LandRegisterPresumptions.Acquisition := {
  reliance
  acquired := mortgage
  mode := .legalTransaction
  timing := .registration (closed ⟨occurred "Eintragungsantrag" 15, reliance.id, reliance.book.registry, .yes⟩)
    (.required (closed ⟨occurred "Einigung" 14, reliance.id, .yes⟩))
  relevantBookPosition := .yes
  independentPartiesInTransaction := .yes
  otherwiseComplete := .yes
}

private def prescriptionAt (time : Tick) : RegisterPrescription := {
  book := bookAt ownership (.entered "E" "Eigentum zu 1/1") time
  candidate := "E"
  kind := .ownership
  originalEntry := occurred "Ursprüngliche Eintragung" 3
  qualifiedStart := occurred "Rechtlich bestimmter Beginn" 5
  firstExpiryWithoutPauses := some 45
  calendarAndMovablePrescriptionInputsEstablished := .yes
  startedWithoutTitle := .yes
  continuouslyRegistered := .yes
  continuouslyQualifyingPossession := .yes
  suspensionsCompletelyIdentified := .yes
  asOf := time
}

private def pause : Suspension := {
  id := "Widerspruch S1"
  cause := .registeredObjection
  subject := ownership
  registry := plan.registry
  beginning := occurred "Eintragung des Widerspruchs" 20
  ending := .finished 30 .yes
  legallySuspendsThisPeriod := .yes
}

private def overlapping : Suspension := {
  pause with
  id := "Widerspruch S2"
  beginning := occurred "Weiterer Widerspruch" 25
  ending := .finished 35 .yes
}

private def pausedAt (time : Tick) : RegisterPrescription := { prescriptionAt time with suspensions := [pause] }

private def unknownPause : RegisterPrescription :=
  { prescriptionAt 50 with suspensions := [{ pause with ending := .finished 30 .unknown }] }

private def latePause : Suspension := {
  pause with
  beginning := occurred "Später Widerspruch" 50
  ending := .continuing 65 .yes
}

private def otherPrescription : RegisterPrescription := {
  prescriptionAt 50 with
  book := bookAt (.landRight "Grundstück P" "Nießbrauch N") (.entered "E" "Nießbrauch N") 50
  kind := .otherRight .yes .no
}

private def exercisePrescription : RegisterPrescription := {
  otherPrescription with
  book := bookAt (.landRight "Grundstück P" "Wegerecht W") (.entered "E" "Wegerecht W") 50
  kind := .otherRight .no .yes
}

private def rightClaim : RightClaim := {
  id := "Durchsetzungsanspruch C"
  book := bookAt mortgage (.entered "O" "Grundschuld R") asOf
  creditor := "O"
  debtor := "V"
  kind := .enforcement
  claimArisesDirectlyFromRight := .yes
  rightActuallyExistsAtAssessment := .yes
  objection := absent
  asOf
}

private def timedObjection (time : Tick) : Record TimedObjection :=
  match (objection.asObjection .yes).selected with | some e => closed ⟨e, time⟩ | none => {}

private def deletedClaim : RightClaim :=
  { rightClaim with book := bookAt mortgage .deleted asOf }

private def limitation : LimitationFinding := ⟨occurred "Verjährungseintritt" 50, rightClaim.id, "O", "V", .yes⟩

private def extinction : ExtinctionCase := {
  claim := { deletedClaim with rightActuallyExistsAtAssessment := .unknown }
  owner := "V"
  origin := occurred "Unrichtige Löschung" 9
  directRightOnForeignLand := .yes
  ownerAtLimitation := .yes
  rightExistsApartFromThisExtinction := .yes
  rightUnregisteredAtLimitation := .yes
  previouslyWrongfullyDeleted := .yes
  limitation := closed limitation
}

private def statutoryExtinction : ExtinctionCase := {
  extinction with
  claim := { extinction.claim with book := bookAt (.landRight "Grundstück P" "Gesetzliches Leitungsrecht L") .notRecorded asOf }
  origin := occurred "Gesetzliche Entstehung" 9
  previouslyWrongfullyDeleted := .no
  statutorilyArisen := .yes
  unregisteredSinceStatutoryOrigin := .yes
}

theorem priorEntryAndCertificateCases :
    (preEntryDutyRule priorEntry).supported = true ∧
    (preEntryDutyRule { priorEntry with obligedParty := "D" }).guard.established false = true ∧
    (preEntryDutyRule { priorEntry with initialEntryLegallyNecessary := .no }).guard.established false = true ∧
    unresolved (preEntryDutyRule { priorEntry with initialEntryLegallyNecessary := .unknown }) = true ∧
    (presentationClaimRule presentation).supported = true ∧
    (presentationClaimRule mortgagePresentation).supported = true ∧
    (presentationClaimRule rentPresentation).supported = true ∧
    (presentationClaimRule { presentation with possessorActuallyHoldsCertificate := .no }).guard.established false = true ∧
    unresolved (presentationClaimRule { presentation with necessaryForCorrection := .unknown }) = true := by decide

theorem costAndCorrectionTimeCases :
    (defaultCostRule costs).supported = true ∧
    (defaultCostRule { costs with item := .requiredDeclaration }).supported = true ∧
    (alternateCostRule { costs with relationship := .different "Ausdrückliche Kostenzusage" "V" .yes }).supported = true ∧
    (defaultCostRule { costs with relationship := .different "Ausdrückliche Kostenzusage" "V" .yes }).guard.established false = true ∧
    unresolved (defaultCostRule { costs with relationship := .unknown }) = true ∧
    (correctionUnprescribableRule (.consent correction)).supported = true ∧
    (correctionUnprescribableRule (.priorEntry priorEntry)).supported = true ∧
    (correctionUnprescribableRule (.presentation presentation)).supported = true := by decide

theorem dangerCredibilityDoesNotAffectOrder (f : ObjectionCase) (e : ObjectionOrder) (time : Tick) (first second : Evidence) :
    ({ f with order := closed { e with dangerMadeCredible := first } }).orderAt time =
      ({ f with order := closed { e with dangerMadeCredible := second } }).orderAt time := rfl

theorem objectionCases :
    (objectionOptionRule objection).supported = true ∧
    (objectionOrderRule objection).supported = true ∧
    (objectionDangerExemptionRule objection).supported = true ∧
    (registeredObjectionRule objection).supported = true ∧
    (registeredObjectionRule { objection with entry := absent }).guard.established false = true ∧
    (objectionAuthorizationRule objectionWithAuthorization).supported = true ∧
    (registeredObjectionRule objectionWithAuthorization).supported = true ∧
    (objectionAuthorizationRule { objectionWithAuthorization with
      authorization := closed { authorization with signatory := "D" } }).guard.established false = true ∧
    (LandRegisterPresumptions.objectionExceptionRule linkedAcquisition).supported = true ∧
    (LandRegisterPresumptions.acquisitionGoodFaithRule linkedAcquisition).guard.established false = true := by decide

theorem clippedOverlappingIntervals :
    clippedUnionLength 5 60 [⟨25, 35⟩, ⟨20, 30⟩, ⟨20, 30⟩] = 15 ∧
    clippedUnionLength 5 28 [⟨0, 10⟩, ⟨20, 30⟩] = 13 := by decide

theorem prescriptionCases :
    (ownershipPrescriptionRule (prescriptionAt 44)).guard.established false = true ∧
    (ownershipPrescriptionRule (prescriptionAt 45)).supported = true ∧
    (ownershipPrescriptionRule (pausedAt 50)).guard.established false = true ∧
    (ownershipPrescriptionRule (pausedAt 55)).supported = true ∧
    (objectionSuspensionRule (pausedAt 50) pause).supported = true ∧
    (prescriptionTimeRule (pausedAt 55)).supported = true ∧
    (ownershipPrescriptionRule { prescriptionAt 60 with suspensions := [overlapping, pause] }).supported = true ∧
    unresolved (ownershipPrescriptionRule unknownPause) = true ∧
    (ownershipPrescriptionRule { prescriptionAt 60 with suspensions := [latePause] }).supported = true ∧
    (objectionSuspensionRule { prescriptionAt 60 with suspensions := [latePause] } latePause).guard.established false = true ∧
    unresolved (ownershipPrescriptionRule { prescriptionAt 50 with calendarAndMovablePrescriptionInputsEstablished := .unknown }) = true ∧
    (ownershipPrescriptionRule { prescriptionAt 50 with continuouslyQualifyingPossession := .no }).guard.established false = true := by decide

theorem otherRightPrescriptionCases :
    (otherRightPrescriptionRule otherPrescription).supported = true ∧
    (otherRightPrescriptionRule exercisePrescription).supported = true ∧
    (otherRightPrescriptionRule { otherPrescription with kind := .otherRight .no .no }).guard.established false = true ∧
    unresolved (otherRightPrescriptionRule { otherPrescription with kind := .otherRight .no .unknown }) = true ∧
    (prescriptionRankRule otherPrescription).eventAt = some 3 := by decide

theorem extinctionAndTimeProtectionCases :
    (extinctionOfUnregisteredRightRule extinction false).supported = true ∧
    (extinctionOfUnregisteredRightRule statutoryExtinction true).supported = true ∧
    (extinctionOfUnregisteredRightRule extinction true).guard.established false = true ∧
    (extinctionOfUnregisteredRightRule { extinction with limitation := closed { limitation with debtor := "D" } } false).guard.established false = true ∧
    (extinctionOfUnregisteredRightRule { extinction with claim := { extinction.claim with objection := timedObjection 50 } } false).guard.established false = true ∧
    (extinctionOfUnregisteredRightRule { extinction with claim := { extinction.claim with kind := .damages } } false).guard.established false = true ∧
    unresolved (extinctionOfUnregisteredRightRule { extinction with limitation := {} } false) = true ∧
    (registeredClaimUnprescribableRule rightClaim).supported = true ∧
    (registeredClaimUnprescribableRule { deletedClaim with objection := timedObjection asOf }).supported = true ∧
    (objectionEquivalenceRule { deletedClaim with objection := timedObjection asOf }).supported = true ∧
    (claimExceptionRule { rightClaim with kind := .recurringArrears } false).supported = true ∧
    (claimExceptionRule { rightClaim with kind := .damages } true).supported = true ∧
    (registeredClaimUnprescribableRule { rightClaim with kind := .damages }).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (time : Tick := asOf) : PackageCase :=
  { id, description, findings, asOf := some time }

private def costsDemo (id description : String) (f : CorrectionCosts) : PackageCase :=
  demo id description [defaultCostRule f, alternateCostRule f]

private def objectionDemo (id description : String) (f : ObjectionCase) : PackageCase :=
  demo id description [objectionOptionRule f, objectionOrderRule f, objectionAuthorizationRule f, registeredObjectionRule f]

private def prescriptionDemo (id description : String) (f : RegisterPrescription) : PackageCase :=
  demo id description [prescriptionTimeRule f, ownershipPrescriptionRule f, otherRightPrescriptionRule f,
    prescriptionRankRule f] f.asOf

private def extinctionDemo (id description : String) (f : ExtinctionCase) : PackageCase :=
  demo id description [extinctionOfUnregisteredRightRule f false, extinctionOfUnregisteredRightRule f true]

private def protectionDemo (id description : String) (f : RightClaim) : PackageCase :=
  demo id description [registeredClaimUnprescribableRule f, claimExceptionRule f false, claimExceptionRule f true,
    objectionEquivalenceRule f]

private def preliminaryCases : List PackageCase := [
  demo "GBB-VOREINTRAGUNG" "O kann die Berichtigung für R verlangen. Ihr Vollzug hängt nach festgestellter GBO-Lage davon ab, dass V sein materiell bestehendes Eigentum vorher eintragen lässt. O verlangt dies."
    [preEntryDutyRule priorEntry, correctionUnprescribableRule (.priorEntry priorEntry)] priorEntry.correction.asOf,
  demo "GBB-VOREINTRAGUNG-NICHT-NOETIG" "Die Berichtigung von R setzt nach der Fallprämisse die Voreintragung des V nicht voraus."
    [preEntryDutyRule { priorEntry with initialEntryLegallyNecessary := .no }] priorEntry.correction.asOf,
  demo "GBB-VOREINTRAGUNG-OFFEN" "Ob die Voreintragung zur Durchführung der Berichtigung rechtlich erforderlich ist, bleibt offen."
    [preEntryDutyRule { priorEntry with initialEntryLegallyNecessary := .unknown }] priorEntry.correction.asOf,
  demo "GBB-VOREINTRAGUNG-FALSCHER-GEGNER" "O verlangt von D dessen Eintragung. Der nach § 894 verpflichtete Rechtsinhaber in der Akte ist V."
    [preEntryDutyRule { priorEntry with obligedParty := "D" }] priorEntry.correction.asOf,
  demo "GBB-BRIEF-GRUNDSCHULD" "Der zur Berichtigung erforderliche Grundschuldbrief befindet sich bei H. O verlangt seine Vorlegung beim Grundbuchamt."
    [presentationClaimRule presentation, correctionUnprescribableRule (.presentation presentation)],
  demo "GBB-BRIEF-HYPOTHEK" "H besitzt den für die Berichtigung der Hypothek erforderlichen Hypothekenbrief."
    [presentationClaimRule mortgagePresentation],
  demo "GBB-BRIEF-RENTENSCHULD" "H besitzt den für die Berichtigung der Rentenschuld erforderlichen Rentenschuldbrief."
    [presentationClaimRule rentPresentation],
  demo "GBB-BRIEF-ERFORDERLICHKEIT-OFFEN" "H besitzt den bezeichneten Grundschuldbrief. Seine Erforderlichkeit im Berichtigungsvorgang bleibt offen."
    [presentationClaimRule { presentation with necessaryForCorrection := .unknown }],
  demo "GBB-BRIEF-BESITZ-FEHLT" "Der Grundschuldbrief ist erforderlich. H besitzt gerade diesen Brief nachweislich nicht."
    [presentationClaimRule { presentation with possessorActuallyHoldsCertificate := .no }],
  costsDemo "GBB-KOSTEN-BERICHTIGUNG" "O verlangt die Berichtigung. Ein zwischen O und V bestehendes Rechtsverhältnis weist diese Kosten nachweislich keiner anderen Person zu."
    costs,
  costsDemo "GBB-KOSTEN-ERKLAERUNG" "O verlangt die Berichtigung. Der Kostenposten betrifft eine dafür erforderliche Erklärung."
    { costs with item := .requiredDeclaration },
  costsDemo "GBB-KOSTEN-ABWEICHEND" "Eine wirksame Kostenzusage zwischen O und dem Verpflichteten V verpflichtet V zur Tragung gerade dieses Berichtigungspostens."
    { costs with relationship := .different "Kostenzusage O–V" "V" .yes },
  costsDemo "GBB-KOSTEN-RECHTSVERHAELTNIS-OFFEN" "Ob ein Rechtsverhältnis zwischen O und V die Kostentragung abweichend regelt, bleibt offen."
    { costs with relationship := .unknown },
  demo "GBB-BERICHTIGUNGSANSPRUCH-UNVERJAEHRBAR" "Die tatsächliche Grundbuchabweichung und Os Anspruch gegen V aus § 894 stehen fest."
    [correctionClaimRule correction, correctionUnprescribableRule (.consent correction)] correction.asOf]

private def objectionAndPrescriptionCases : List PackageCase := [
  { demo "GBB-WIDERSPRUCH-VERFUEGUNG" "Die Grundbuchabweichung steht fest. Eine im Übrigen wirksame einstweilige Verfügung trägt die Eintragung. Eine Gefährdung des Rechts wurde ausdrücklich nicht glaubhaft gemacht."
      [objectionOptionRule objection, objectionOrderRule objection, objectionDangerExemptionRule objection,
        registeredObjectionRule objection] with
      premises := [⟨"Gefährdung des Rechts des Widersprechenden glaubhaft gemacht", order.dangerMadeCredible, .casePremise, [dangerSource]⟩] },
  objectionDemo "GBB-WIDERSPRUCH-BEWILLIGUNG" "V ist durch die Berichtigung in seiner Buchposition betroffen und bewilligt den einschlägigen Widerspruch. Der Eintrag ist erfolgt."
    objectionWithAuthorization,
  objectionDemo "GBB-WIDERSPRUCH-BEWILLIGUNG-FALSCH" "Nur D bewilligt den Widerspruch. Die von der Berichtigung betroffene Person ist V."
    { objectionWithAuthorization with authorization := closed { authorization with signatory := "D" } },
  objectionDemo "GBB-WIDERSPRUCH-KEIN-EINTRAG" "Die einstweilige Verfügung liegt vor. Der Widerspruch ist nachweislich noch nicht eingetragen."
    { objection with entry := absent },
  objectionDemo "GBB-WIDERSPRUCH-ABWEICHUNG-OFFEN" "Die materielle Rechtslage für das bezeichnete Recht bleibt offen."
    { objection with correction := { correction with material := { correction.material with
      state := .unknown, establishedUnderSubstantiveLaw := .unknown } } },
  demo "GBB-WIDERSPRUCH-QUERVERWEIS" "Der nach § 899 geprüfte Widerspruch zu t=22 besteht beim Vollzug eines späteren Erwerbs zu t=30. K war beim Antrag zuvor ohne positive Kenntnis."
    [registeredObjectionRule objection, LandRegisterPresumptions.objectionExceptionRule linkedAcquisition,
      LandRegisterPresumptions.acquisitionGoodFaithRule linkedAcquisition],
  prescriptionDemo "GBB-BUCHERSITZUNG-VOR-ABLAUF" "Eintragung und Eigenbesitz bestehen fort. Die rechtlich bestimmte erste Zeitmarke nach 30 Jahren ist zu t=44 noch nicht erreicht."
    (prescriptionAt 44),
  prescriptionDemo "GBB-BUCHERSITZUNG-EIGENTUM" "E ist durchgehend als Eigentümer eingetragen und durchgehend Eigenbesitzer. Die rechtlich bestimmte Dreißigjahresfrist ist ohne Hemmung bei t=45 erreicht."
    (prescriptionAt 45),
  prescriptionDemo "GBB-BUCHERSITZUNG-BESITZ-FEHLT" "E ist eingetragen. Durchgehender qualifizierter Eigenbesitz im geprüften Zeitraum fehlt nachweislich."
    { prescriptionAt 50 with continuouslyQualifyingPossession := .no },
  prescriptionDemo "GBB-BUCHERSITZUNG-KALENDER-OFFEN" "Die Kalender- und Ersitzungsdaten sind nicht hinreichend als rechtlich bestimmt festgestellt."
    { prescriptionAt 50 with calendarAndMovablePrescriptionInputsEstablished := .unknown },
  demo "GBB-BUCHERSITZUNG-HEMMUNG" "Der einschlägige Widerspruch hemmt den laufenden Zeitraum von t=20 bis t=30. Nach Abzug der belegten Hemmung reicht die abgelaufene Zeit bei t=50 noch nicht aus."
    [objectionSuspensionRule (pausedAt 50) pause, prescriptionTimeRule (pausedAt 50), ownershipPrescriptionRule (pausedAt 50)] 50,
  prescriptionDemo "GBB-BUCHERSITZUNG-HEMMUNG-ABGELAUFEN" "E behält Buchstellung und Eigenbesitz. Der rechtlich bestimmte Dreißigjahreszeitraum ist unter Abzug der belegten Hemmung bei t=55 erreicht."
    (pausedAt 55),
  prescriptionDemo "GBB-BUCHERSITZUNG-HEMMUNG-UEBERLAPPUNG" "Zwei belegte Widerspruchsintervalle überlappen sich. Das Zeitkonto zieht ihre Überschneidung einmal ab."
    { prescriptionAt 60 with suspensions := [overlapping, pause] },
  prescriptionDemo "GBB-BUCHERSITZUNG-ENDE-OFFEN" "Die Hemmung begann zu t=20, der behauptete Endzeitpunkt ist rechtlich ungeklärt."
    unknownPause,
  demo "GBB-BUCHERSITZUNG-WIDERSPRUCH-SPAETER" "Der Widerspruch begann bei t=50. Alle Ersitzungsvoraussetzungen waren bereits zur rechtlichen Zeitmarke t=45 erfüllt."
    [ownershipPrescriptionRule { prescriptionAt 60 with suspensions := [latePause] },
      objectionSuspensionRule { prescriptionAt 60 with suspensions := [latePause] } latePause],
  prescriptionDemo "GBB-BUCHERSITZUNG-NIESSBRAUCH" "E hat den eingetragenen Nießbrauch zunächst materiell nicht. Seine rechtlich entsprechend qualifizierte Besitzlage und die 30 Jahre sind belegt."
    otherPrescription,
  prescriptionDemo "GBB-BUCHERSITZUNG-WEGERECHT" "E ist für das Wegerecht eingetragen. Ausübungsschutz nach den Besitzvorschriften und entsprechende Ausübung über den Prüfzeitraum sind festgestellt."
    exercisePrescription,
  prescriptionDemo "GBB-BUCHERSITZUNG-ANDERES-RECHT-OFFEN" "Ob das andere eingetragene Recht nach den für den Besitz geltenden Vorschriften geschützt ist, bleibt offen."
    { otherPrescription with kind := .otherRight .no .unknown }]

private def extinctionAndProtectionCases : List PackageCase := [
  extinctionDemo "GBB-RECHTSERLOESCHEN-LOESCHUNG" "Die Grundschuld wurde zu t=9 zu Unrecht gelöscht. Der einschlägige Durchsetzungsanspruch gegen Eigentümer V verjährt zu t=50."
    extinction,
  extinctionDemo "GBB-RECHTSERLOESCHEN-GESETZ" "Leitungsrecht L an einem fremden Grundstück ist nach festgestellter gesetzlicher Grundlage entstanden und von Beginn an ungebucht. Der konkrete Anspruch gegen den Eigentümer ist verjährt."
    statutoryExtinction,
  extinctionDemo "GBB-RECHTSERLOESCHEN-FALSCHER-SCHULDNER" "Die Verjährungsfeststellung betrifft einen Anspruch gegen D. V ist Eigentümer und richtiger Schuldner für den geprüften Durchsetzungsanspruch."
    { extinction with limitation := closed { limitation with debtor := "D" } },
  extinctionDemo "GBB-RECHTSERLOESCHEN-VERJAEHRUNG-OFFEN" "Die unrichtige Löschung ist belegt. Ein belastbarer Nachweis des Verjährungseintritts für den maßgeblichen Anspruch fehlt."
    { extinction with limitation := {} },
  extinctionDemo "GBB-RECHTSERLOESCHEN-WIDERSPRUCH" "Trotz unrichtiger Löschung ist wegen des Rechts ein wirksamer Widerspruch belegt, der beim behaupteten Verjährungseintritt gilt."
    { extinction with claim := { extinction.claim with objection := timedObjection 50 } },
  extinctionDemo "GBB-RECHTSERLOESCHEN-SCHADENSERSATZ" "Die Verjährungsfeststellung betrifft einen Schadensersatzanspruch. Der für das Erlöschen einschlägige Durchsetzungsanspruch bleibt davon getrennt."
    { extinction with claim := { extinction.claim with kind := .damages } },
  protectionDemo "GBB-UNVERJAEHRBAR-EINTRAG" "O hat einen unmittelbaren dinglichen Durchsetzungsanspruch aus einem tatsächlich bestehenden und eingetragenen Recht."
    rightClaim,
  protectionDemo "GBB-UNVERJAEHRBAR-WIDERSPRUCH" "Das bestehende Recht ist im Grundbuch gelöscht. Ein genau demselben Recht zugeordneter wirksamer Widerspruch ist belegt."
    { deletedClaim with objection := timedObjection asOf },
  protectionDemo "GBB-UNVERJAEHRBAR-RUECKSTAENDE" "Der Anspruch aus dem eingetragenen Recht betrifft fällige Rückstände wiederkehrender Leistungen."
    { rightClaim with kind := .recurringArrears },
  protectionDemo "GBB-UNVERJAEHRBAR-SCHADENSERSATZ" "Der geltend gemachte Anspruch aus dem eingetragenen Recht ist auf Schadensersatz gerichtet."
    { rightClaim with kind := .damages },
  protectionDemo "GBB-UNVERJAEHRBAR-EINTRAG-OFFEN" "Ob das Recht beim Bewertungszeitpunkt eingetragen ist, bleibt offen. Ein einschlägiger Widerspruch fehlt nachweislich."
    { rightClaim with book := bookAt mortgage .unknown asOf }]

def package : Package := {
  id := "land-register-correction"
  title := "Berichtigung, Widerspruch, Buchersitzung und Verjährung (§§ 895–902 BGB)"
  cases := preliminaryCases ++ objectionAndPrescriptionCases ++ extinctionAndProtectionCases
}

end GermanLegalLean.BGB.LandRegisterCorrection
