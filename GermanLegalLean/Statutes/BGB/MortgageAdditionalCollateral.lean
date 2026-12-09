import GermanLegalLean.Statutes.BGB.MortgageEstablishmentAndScope
import GermanLegalLean.Statutes.BGB.RealCharges
import GermanLegalLean.Statutes.BGB.FindCompletion

namespace GermanLegalLean.BGB.MortgageAdditionalCollateral

open AvoidanceGrounds (Moment Observation)
open FindCompletion (Deadline)
open PerformanceBreach (Record)
open MortgageEstablishmentAndScope
  (ActiveSecurity MortgageRef SeizureEvent SeizureHistory RentTranche RentDisposition oneYearAfterDue)

abbrev setoffBarSource := "bgb.1125.1.setoff-ineffective-collection"
abbrev recurringSource := "bgb.1126.1.owner-attached-recurring-claims"
abbrev recurringReferenceSource := "bgb.1126.2.analogous-rent-claim-rules"
abbrev distantSource := "bgb.1126.3.distant-falling-due"
abbrev insuranceSource := "bgb.1127.1.1.extends-to-insurance-claim"
abbrev restorationReleaseSource := "bgb.1127.2.1.ends-on-restoration-or-replacement"
abbrev buildingNoticeSource := "bgb.1128.1.1.notice-and-one-month"
abbrev buildingObjectionSource := "bgb.1128.1.2.lender-objection"
abbrev impracticableSource := "bgb.1128.1.3.notice-impracticable"
abbrev dueInsteadSource := "bgb.1128.1.3.month-starts-with-maturity"
abbrev registeredConsentSource := "bgb.1128.2.1.written-consent-after-notification"
abbrev pledgeReferenceSource := "bgb.1128.3.1.pledged-claim-rules"
abbrev pledgeEffectsOpenSource := "bgb.1128.3.1.pledged-claim-effects-open"
abbrev noIgnoranceSource := "bgb.1128.3.1.no-ignorance-of-visible-mortgage"
abbrev otherInsuranceSource := "bgb.1129.1.nonbuilding-insurance-analogy"
abbrev restorationPaymentSource := "bgb.1130.1.conforming-restoration-payment"

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (occasion : Observation := .unknown) : Branch String :=
  ⟨"mortgage-additional-" ++ id, sources, subject, outcome, guard,
    if guard.established then occasion.when?.bind Moment.tick? else none⟩

private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def ordered (earlier later : Observation) (strict : Bool) (label source : String) : Guard :=
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && sameMoment a b then .fact label .unknown [source]
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => .fact label .disputed [source]
  | .absent, _ | _, .absent => .fact label .no [source]
  | _, _ => .fact label .unknown [source]

structure Event where
  id : String
  occurred : Observation
  legallyEffective : Evidence := .unknown
  deriving Repr

def Event.seen (e : Event) (asOf : Moment) (label source : String) : Guard := .all [
  .check "Geprüftes Ereignis trägt eine konkrete Kennung" !e.id.isEmpty,
  e.occurred.seen asOf label [source],
  .fact "Vorgang ist rechtlich für die bezeichnete Frage wirksam" e.legallyEffective [source]]

private def actionBy (e : Event) (other : Event) (label source : String) : Guard :=
  if e.id == other.id && !e.id.isEmpty then ordered e.occurred other.occurred false label source
  else ordered e.occurred other.occurred true label source

structure CollectionEffect where
  mortgage : String
  tranche : String
  collection : String
  collectionIneffectiveAgainstLender : Evidence := .unknown
  deriving Repr

structure RentCounterclaim where
  id : String
  tenantOrLessee : String
  landlordOrLessor : String
  forTranche : String
  belongsToTenantAgainstLessor : Evidence := .unknown
  deriving Repr

structure RentSetoff where
  security : ActiveSecurity
  tranche : RentTranche
  collection : RentDisposition
  seizureHistory : SeizureHistory
  counterclaim : RentCounterclaim
  independentlyAssessedEffect : Option CollectionEffect := none
  deriving Repr

def RentSetoff.ineffectiveCollection (f : RentSetoff) : Guard :=
  let c := f.collection
  let r := f.tranche
  let m := f.security.mortgage
  let source := setoffBarSource
  let examined := match f.independentlyAssessedEffect with
    | none => .bottom
    | some e => .all [
      .check "Gesonderte Prüfung betrifft genau diese Einziehung, Miet- oder Pachtforderung und Hypothek"
        (e.mortgage == m.id && e.tranche == r.id && e.collection == c.id),
      .fact "Einziehung ist im entsprechend bezeichneten Umfang dem konkreten Hypothekengläubiger gegenüber unwirksam"
        e.collectionIneffectiveAgainstLender [source]]
  .all [r.covered f.security, c.collection,
    c.event.seen m.asOf "Tatsächlich vorgenommene Einziehung der betreffenden Einzelleistung" [source],
    .check "Einziehung ist demselben Anspruch, Vertrag und Grundstück zugeordnet"
      (!c.id.isEmpty && c.claim == r.id && c.contract == r.contract && c.land == r.land && !c.actor.isEmpty),
    .fact "Einziehung betrifft genau den geprüften Teil der Einzelleistung" c.includesThisTranche [source],
    .any [c.blockedByLaterPeriod f.security r f.seizureHistory, examined]]

def rentSetoffBarRule (f : RentSetoff) : Branch String :=
  let p := f.counterclaim
  let source := setoffBarSource
  branch "setoff-in-rent-or-lease-barred" [source] f.tranche.id
    "Der Mieter oder Pächter kann mit der zugeordneten Forderung gegen den Vermieter oder Verpächter dem Hypothekengläubiger gegenüber in diesem Umfang nicht aufrechnen."
    (.all [f.ineffectiveCollection,
      .check "Gegenforderung besteht zwischen dem benannten Mieter oder Pächter und dem richtigen Vermieter oder Verpächter"
        (!p.id.isEmpty && p.forTranche == f.tranche.id && p.tenantOrLessee == f.tranche.tenant &&
          p.landlordOrLessor == f.tranche.lessor),
      .fact "Diese Gegenforderung steht gerade dem Mieter oder Pächter gegen den Vermieter oder Verpächter zu"
        p.belongsToTenantAgainstLessor [source]])

structure ClaimPosition where
  security : ActiveSecurity
  id : String
  debtor : String
  creditor : String
  due : Event
  existsInThisLegalScope : Evidence := .unknown
  deriving Repr

def ClaimPosition.identity (c : ClaimPosition) (source : String) : Guard := .all [
  c.security.guard,
  .check "Einzelforderung, Schuldner und Forderungsgläubiger sind konkret und unterscheidbar bestimmt"
    (!c.id.isEmpty && !c.debtor.isEmpty && !c.creditor.isEmpty && c.debtor != c.creditor),
  .fact "Die konkret bezeichnete einzelne Forderung besteht im geprüften Umfang"
    c.existsInThisLegalScope [source]]

inductive RecurringBasis where
  | evaluated (benefitedLand : String) (attachedToThisOwnership : Evidence)
  | realCharge (installment : RealCharges.Installment) (sameOwnerAtRelevantTime : Evidence)
  | unknown | disputed
  deriving Repr

structure RecurringClaim where
  position : ClaimPosition
  basis : RecurringBasis
  deriving Repr

def RecurringClaim.scope (f : RecurringClaim) : Guard :=
  let p := f.position
  let m := p.security.mortgage
  let source := recurringSource
  .all [p.identity source, .check "Forderungsgläubiger ist der maßgebliche Eigentümer des belasteten Grundstücks"
    (p.creditor == m.owner),
    (match f.basis with
    | .evaluated land title => .all [
      .check "Anspruch ist mit dem Eigentum am genau bezeichneten Grundstück verbunden" (land == m.land.id),
      .fact "Das fortbestehende Recht auf wiederkehrende Leistungen gehört zum Grundstückseigentum" title [source]]
    | .realCharge existing title => .all [
      (RealCharges.appurtenantChargeRule existing.charge).guard, existing.scope source,
      .check "Einzelleistung, deren Gläubiger und das durch die Reallast begünstigte Grundstück entsprechen der Hypothekenakte"
        (existing.id == p.id && existing.beneficiary == m.owner &&
          (match existing.charge.beneficiaries with | .currentOwnerOf dominant _ _ => dominant.id == m.land.id | _ => false)),
      .fact "Eigentum und Inhaberschaft des Einzelanspruchs sind im selben Zeitbezug rechtlich zugeordnet" title [source]]
    | .unknown => .fact "Verbindung eines wiederkehrenden Leistungsrechts mit genau diesem Grundstückseigentum" .unknown [source]
    | .disputed => .fact "Verbindung eines wiederkehrenden Leistungsrechts mit genau diesem Grundstückseigentum" .disputed [source])]

def recurringClaimIncludedRule (f : RecurringClaim) : Branch String :=
  branch "recurring-claim-included-in-mortgage" [recurringSource] f.position.id
    "Die Hypothek erstreckt sich auf den konkret bezeichneten Anspruch auf die wiederkehrende Leistung."
    f.scope

inductive DispositionKind where
  | collection
  | transferOfClaim (acquirer : String)
  | grantThirdPartyRight (right holder : String)
  | transferOfLandWithoutClaim (land acquirer : String)
  | other | unknown | disputed
  deriving Repr

structure ClaimDisposition where
  kind : DispositionKind
  effected : Event
  affectedClaim : String
  byPerson : String
  legalAuthorityForThisExtent : Evidence := .unknown
  deriving Repr

def ClaimDisposition.guard (f : ClaimDisposition) (p : ClaimPosition) (source : String) : Guard :=
  let m := p.security.mortgage
  .all [p.identity source, f.effected.seen m.asOf "Rechtlich erhebliche Verfügung über die Einzelforderung" source,
    .check "Verfügung ist genau der Einzelposition und einer bestimmten Person zugeordnet"
      (f.affectedClaim == p.id && !f.byPerson.isEmpty),
    .fact "Die bezeichnete Person ist für diesen Vorgang im geprüften Wirkungsumfang verfügungsberechtigt"
      f.legalAuthorityForThisExtent [source],
    match f.kind with
    | .collection | .other => .top
    | .transferOfClaim person => .check "Erwerber ist eine andere bestimmte Person" (!person.isEmpty && person != p.creditor)
    | .grantThirdPartyRight right person => .check "Recht und dritter Berechtigter sind bestimmt"
        (!right.isEmpty && !person.isEmpty && person != p.creditor)
    | .transferOfLandWithoutClaim land person => .check "Veräußerung ohne Forderung betrifft das hypothekarisch belastete Grundstück"
        (land == m.land.id && !person.isEmpty && person != p.creditor)
    | .unknown => .fact "Art der rechtlich wirksamen Forderungsverfügung ist bestimmt" .unknown [source]
    | .disputed => .fact "Art der rechtlich wirksamen Forderungsverfügung ist bestimmt" .disputed [source]]

structure DistantMaturity where
  seizureId : String
  claim : String
  firstRelevant : Moment
  legallyDetermined : Evidence := .unknown
  deriving Repr

def DistantMaturity.matches (b : DistantMaturity) (event : SeizureEvent)
    (p : ClaimPosition) : Guard := .all [
  .check "Rechtlich ermittelte Dreimonatsgrenze gehört zu dieser Beschlagnahme und Einzelleistung"
    (b.seizureId == event.id && b.claim == p.id),
  .fact "Erste für § 1126 Satz 3 einschlägige Fälligkeitsmarke ist rechtlich bestimmt"
    b.legallyDetermined [distantSource],
  ordered (.occurred event.atTime) (.occurred b.firstRelevant) true
    "Ende des maßgeblichen Dreimonatsbezugs liegt nach der Beschlagnahme" distantSource]

def annualReleaseGuard (p : ClaimPosition) (history : SeizureHistory) (source : String) : Guard :=
  let m := p.security.mortgage
  let deadline := oneYearAfterDue p.due.occurred
  .all [p.identity source, p.due.seen m.asOf "Maßgeblicher Eintritt der Fälligkeit dieser Einzelleistung" source,
    ordered p.security.began deadline.observation false "Maßgebliche Hypothek bestand spätestens bei der Prüfung der Jahresgrenze" source,
    deadline.elapsed m.asOf [source],
    history.beforeSeizure m p.id deadline.observation [source] false]

structure RecurringDispositionCase where
  claim : RecurringClaim
  action : ClaimDisposition
  history : SeizureHistory
  boundary : Option DistantMaturity := none
  deriving Repr

def RecurringDispositionCase.lateBranch (f : RecurringDispositionCase) : Guard :=
  let p := f.claim.position
  let m := p.security.mortgage
  .all [f.claim.scope, f.action.guard p distantSource,
    f.history.beforeSeizure m p.id f.action.effected.occurred [distantSource],
    (match f.history with
    | .first e => e.withDate m p.id [distantSource] (fun _ => match f.boundary with
      | none => .fact "Rechtlich zugeordnete erste Fälligkeit im Dreimonatsbereich" .unknown [distantSource]
      | some boundary => .all [boundary.matches e p,
        .fact "Fälligkeit ist für die konkrete Einzelleistung rechtlich belegt" p.due.legallyEffective [distantSource],
        ordered (.occurred boundary.firstRelevant) p.due.occurred false
          "Fälligkeit fällt in den durch § 1126 Satz 3 festgelegten späten Zeitraum" distantSource])
    | .noneThrough through complete =>
      if sameMoment through m.asOf && complete == .yes then
        .check "Es gibt bis zur Bewertung eine einschlägige Beschlagnahme" false
      else .fact "Weitere Beschlagnahme bis zum Bewertungszeitpunkt" (if complete == .disputed then .disputed else .unknown)
        [distantSource]
    | .unknown => .fact "Einschlägige Beschlagnahme für die Dreimonatsbetrachtung fehlt in der Akte" .unknown [distantSource]
    | .disputed => .fact "Einschlägige Beschlagnahme für die Dreimonatsbetrachtung ist streitig" .disputed [distantSource])]

private def proceduralClaimDispositionRules (p : ClaimPosition) (d : ClaimDisposition) (gate : Guard)
    (source : String) : List (Branch String) :=
  let operation := d.effected.occurred
  let transferred := match d.kind with
    | .transferOfClaim _ | .transferOfLandWithoutClaim .. => Guard.top | _ => .bottom
  let third (right : DispositionKind) : Guard := match right with | .grantThirdPartyRight .. => .top | _ => .bottom
  [branch "before-seizure-claim-disposition-opposable" [source] p.id
      "Die konkret vor der Beschlagnahme vorgenommene Forderungsverfügung wirkt im geprüften Umfang dem Hypothekengläubiger gegenüber."
      gate operation,
   branch "transfer-releases-individual-claim" [source] p.id
      "Die dingliche Haftung dieser Einzelforderung erlischt entsprechend § 1124 Abs. 1 Satz 2 und Abs. 3."
      (.all [gate, transferred]) operation,
   branch "acquired-third-party-interest-prior" [source] p.id
      "Das konkret erworbene Recht des Dritten an dieser Einzelforderung geht der Hypothek im Range vor."
      (.all [gate, third d.kind]) operation]

def recurringDispositionRules (f : RecurringDispositionCase) : List (Branch String) :=
  let p := f.claim.position
  let source := recurringReferenceSource
  let gate := Guard.all [f.claim.scope, f.action.guard p source,
    f.history.beforeSeizure p.security.mortgage p.id f.action.effected.occurred [source],
    .deny f.lateBranch]
  proceduralClaimDispositionRules p f.action gate source ++
    [branch "distant-prior-disposition-ineffective" [distantSource] p.id
      "Die frühere Verfügung über diese erst im zugeordneten Dreimonatszeitraum fällige Einzelleistung wirkt dem Hypothekengläubiger gegenüber nicht."
      f.lateBranch f.action.effected.occurred]

def recurringAnnualReleaseRule (f : RecurringClaim) (history : SeizureHistory) : Branch String :=
  let source := recurringReferenceSource
  branch "recurring-claim-annual-release" [source] f.position.id
    "Die fällige Einzelleistung ist nach dem entsprechend angewandten § 1123 Abs. 2 Satz 1 von der dinglichen Haftung frei."
    (.all [f.scope, annualReleaseGuard f.position history source])
    (oneYearAfterDue f.position.due.occurred).observation

structure RecurringSetoff where
  transaction : RecurringDispositionCase
  counterclaim : String
  counterclaimCreditor : String
  counterclaimDebtor : String
  belongsToThisPersonAgainstOriginalCreditor : Evidence := .unknown
  independentlyAssessedEffect : Option CollectionEffect := none
  deriving Repr

def recurringSetoffBarRule (f : RecurringSetoff) : Branch String :=
  let t := f.transaction
  let p := t.claim.position
  let source := recurringReferenceSource
  let assessed := match f.independentlyAssessedEffect with
    | none => .bottom
    | some e => .all [
      .check "Externe Beurteilung betrifft genau die Einziehung dieser Forderung und Hypothek"
        (e.mortgage == p.security.mortgage.id && e.tranche == p.id && e.collection == t.action.effected.id),
      .fact "Wirkung der Einziehung gegenüber dem Hypothekengläubiger ist im geprüften Umfang ausgeschlossen"
        e.collectionIneffectiveAgainstLender [source]]
  branch "setoff-in-recurring-claim-barred" [source] p.id
    "Entsprechend § 1125 ist die Aufrechnung mit der Forderung gegen den ursprünglichen Gläubiger im konkret geprüften Umfang ausgeschlossen."
    (.all [t.claim.scope, t.action.guard p source,
      (match t.action.kind with
      | .collection => .top
      | .unknown => .fact "Vorgang ist eine Einziehung" .unknown [source]
      | .disputed => .fact "Vorgang ist eine Einziehung" .disputed [source]
      | _ => .bottom),
      .any [t.lateBranch, assessed],
      .check "Gegenforderung besteht gerade zwischen dem Schuldner der Einzelleistung und dem ursprünglichen Gläubiger"
        (!f.counterclaim.isEmpty && f.counterclaimCreditor == p.debtor && f.counterclaimDebtor == p.creditor),
      .fact "Zu dieser Einzelforderung besteht eine Gegenforderung des konkret bezeichneten Schuldners gegen den ursprünglichen Gläubiger"
        f.belongsToThisPersonAgainstOriginalCreditor [source]])

inductive InsuranceKind where
  | building | otherProperty
  | unknown | disputed
  deriving BEq, Repr

def InsuranceKind.assessed (supplied expected : InsuranceKind) : Evidence :=
  match supplied with
  | .unknown => .unknown | .disputed => .disputed
  | known => if known == expected then .yes else .no

inductive InsuredRole where
  | owner | proprietaryPossessor | thirdPerson | unknown | disputed
  deriving Repr

def InsuredRole.qualifies : InsuredRole → Evidence
  | .owner | .proprietaryPossessor => .yes
  | .thirdPerson => .no | .unknown => .unknown | .disputed => .disputed

inductive WorkPerformed where
  | restoration | replacement | proposalOnly | unknown | disputed
  deriving Repr

def WorkPerformed.completion : WorkPerformed → Evidence
  | .restoration | .replacement => .yes | .proposalOnly => .no | .unknown => .unknown | .disputed => .disputed

structure Restoration where
  accomplished : Event
  originalThing : String
  insuranceClaim : String
  change : WorkPerformed
  sufficientlyRemediedThisLoss : Evidence := .unknown
  deriving Repr

structure InsuranceClaim where
  position : ClaimPosition
  insuredThing : Possession.Thing
  kind : InsuranceKind
  underMortgage : Evidence := .unknown
  policy : String
  insuranceValidForThisThing : Evidence := .unknown
  protectedPerson : String
  protectedRole : InsuredRole
  protectedRoleEstablished : Evidence := .unknown
  loss : Event
  restoration : Record Restoration := {}
  deriving Repr

def InsuranceClaim.scope (f : InsuranceClaim) : Guard :=
  let p := f.position
  let m := p.security.mortgage
  let source := insuranceSource
  let identifyRole := match f.protectedRole with
    | .owner => .check "Versicherte Person ist der rechtlich bezeichnete Eigentümer" (f.protectedPerson == m.owner)
    | _ => .top
  .all [p.identity source, f.insuredThing.identified,
    .check "Versicherungspolice und versicherte Person sind dieser Einzelforderung zugeordnet"
      (!f.policy.isEmpty && f.protectedPerson == p.creditor),
    .fact "Versicherte Sache unterliegt im geprüften Schadens- und Wirkungsumfang gerade dieser Hypothek"
      f.underMortgage [source],
    .fact "Der zugeordnete Versicherungsvertrag ist für genau diese Sache wirksam" f.insuranceValidForThisThing [source],
    .fact "Versicherung wurde für Eigentümer oder Eigenbesitzer des belasteten Grundstücks genommen"
      f.protectedRole.qualifies [source],
    identifyRole,
    .fact "Versicherte Person ist im maßgeblichen Zeitpunkt in genau dieser rechtlichen Rolle festgestellt"
      f.protectedRoleEstablished [source],
    f.loss.seen m.asOf "Rechtlich erheblicher Versicherungsfall an der versicherten Sache" source]

def Restoration.matches (r : Restoration) (f : InsuranceClaim) (time : Moment) : Guard :=
  let source := restorationReleaseSource
  .all [r.accomplished.seen time "Wiederherstellung oder Ersatzbeschaffung beim versicherten Gegenstand" source,
    .check "Vorgang betrifft dieselbe versicherte Sache und die eigene Ersatzforderung"
      (r.originalThing == f.insuredThing.id && r.insuranceClaim == f.position.id),
    actionBy f.loss r.accomplished "Schadensereignis liegt rechtlich vor oder bei der zugeordneten Wiederherstellung" source,
    ordered f.position.security.began r.accomplished.occurred false
      "Die maßgebliche Hypothek bestand bei der Wiederherstellung oder Ersatzbeschaffung" source,
    .fact "Wiederherstellung beziehungsweise Ersatzbeschaffung ist tatsächlich vollzogen" r.change.completion [source],
    .fact "Genau der betroffene versicherte Ausfall ist im geprüften Umfang dadurch ersetzt"
      r.sufficientlyRemediedThisLoss [source]]

def InsuranceClaim.positionBefore (f : InsuranceClaim) (event : Event) (source : String) : Guard :=
  let m := f.position.security.mortgage
  .all [f.scope, event.seen m.asOf "Rechtlich zugeordneter Vorgang für diese Versicherungsforderung" source,
    actionBy f.loss event "Versicherungsfall ist dem konkret betrachteten Vorgang rechtlich vorausgegangen" source,
    ordered f.position.security.began event.occurred false
      "Die maßgebliche Hypothek bestand zum geprüften Vorgang bereits" source,
    .deny (f.restoration.guard "Haftungsende vor dem genau bezeichneten Vorgang" [restorationReleaseSource] fun r =>
      .all [r.matches f m.asOf,
        ordered r.accomplished.occurred event.occurred true
          "Wiederherstellung oder Ersatzbeschaffung ist zuvor wirksam geworden" restorationReleaseSource])]

def InsuranceClaim.beganToBeCovered (f : InsuranceClaim) : Observation :=
  match f.position.security.began, f.loss.occurred with
  | .occurred security, .occurred loss =>
    .occurred (if security.noLaterThan loss then loss else security)
  | .disputed, _ | _, .disputed => .disputed
  | _, _ => .unknown

def insuranceClaimIncludedRule (f : InsuranceClaim) : Branch String :=
  branch "insurance-claim-included-in-mortgage" [insuranceSource] f.position.id
    "Die Hypothek erfasst infolge des bezeichneten Versicherungsfalls die zugeordnete Forderung gegen den Versicherer."
    f.scope f.beganToBeCovered

def InsuranceClaim.annualReleaseBefore (f : InsuranceClaim) (event : Event)
    (history : Option SeizureHistory) : Guard :=
  let source := otherInsuranceSource
  let p := f.position
  .all [.fact "Versicherungsfall betrifft einen anderen Gegenstand als ein Gebäude"
      (f.kind.assessed .otherProperty) [source],
    ordered (oneYearAfterDue p.due.occurred).observation event.occurred true
      "Maßgeblicher Jahresablauf ist rechtlich vor dem konkret geprüften Vorgang eingetreten" source,
    match history with
    | some h => annualReleaseGuard p h source
    | none => .fact "Vor einem möglichen früheren Jahresablauf einschlägige Beschlagnahme ist geprüft" .unknown [source]]

def InsuranceClaim.releasedAt (f : InsuranceClaim) (time : Moment) (priorSeizure : Option SeizureHistory) : Guard :=
  let source := restorationReleaseSource
  f.restoration.guard "Wirksame Wiederherstellung oder Ersatzbeschaffung für genau diese Forderung"
    [source] (fun r => .all [r.matches f time, .deny (f.annualReleaseBefore r.accomplished priorSeizure)])

def insuranceClaimReleasedRule (f : InsuranceClaim) (priorSeizure : Option SeizureHistory := none) : Branch String :=
  let source := restorationReleaseSource
  branch "insurance-claim-released-on-restoration-or-replacement" [source] f.position.id
    "Die dingliche Haftung dieser Versicherungsforderung erlischt mit der konkret zugeordneten Wiederherstellung oder Ersatzbeschaffung."
    (.all [f.scope, f.releasedAt f.position.security.mortgage.asOf priorSeizure])
    (match f.restoration.selected with | some r => r.accomplished.occurred | none => .unknown)

structure Payment where
  occasion : Event
  claim : String
  insurer : String
  recipient : String
  paymentForThisExtent : Evidence := .unknown
  deriving Repr

def Payment.scope (p : Payment) (f : InsuranceClaim) (source : String) : Guard :=
  let c := f.position
  let m := c.security.mortgage
  .all [f.scope, p.occasion.seen m.asOf "Zahlungsvorgang des Versicherers" source,
    .check "Zahlung betrifft dieselbe Versicherungsforderung und geht vom Versicherer an die versicherte Person"
      (p.claim == c.id && p.insurer == c.debtor && p.recipient == f.protectedPerson),
    .fact "Zahlung ist der konkret geprüften Forderung und ihrem Umfang rechtlich zugeordnet" p.paymentForThisExtent [source]]

structure DamageNotice where
  receipt : Event
  loss : String
  claim : String
  sender : String
  recipient : String
  announcesLoss : Evidence := .unknown
  deriving Repr

def DamageNotice.scope (n : DamageNotice) (f : InsuranceClaim) : Guard :=
  let p := f.position
  let m := p.security.mortgage
  let source := buildingNoticeSource
  .all [n.receipt.seen m.asOf "Empfang der Schadensanzeige durch den Hypothekengläubiger" source,
    actionBy f.loss n.receipt "Die Schadensanzeige betrifft einen bereits eingetretenen Versicherungsfall" source,
    .check "Anzeige betrifft genau diese Forderung und diesen Schaden und wurde dem richtigen Gläubiger übermittelt"
      (n.claim == p.id && n.loss == f.loss.id && n.recipient == m.creditor &&
        (n.sender == p.debtor || n.sender == f.protectedPerson)),
    .fact "Mitteilung zeigt gerade den Eintritt des bezeichneten Schadens an" n.announcesLoss [source]]

inductive NoticeRoute where
  | reported (notice : DamageNotice)
  | impracticable (difficultToMake : Evidence)
  | expresslyMissing | unknown | disputed
  deriving Repr

structure RelevantMonth where
  beginsWith : String
  claim : String
  expires : Deadline
  legallyEstablished : Evidence := .unknown
  deriving Repr

def RelevantMonth.startsAt (w : RelevantMonth) (f : InsuranceClaim) (e : Event) (source : String) : Guard :=
  let p := f.position
  .all [.check "Monatsfrist ist genau dem angegebenen Auslöser und der Versicherungsforderung zugeordnet"
      (w.beginsWith == e.id && w.claim == p.id),
    .fact "Der einschlägige Ablauf der Monatsfrist ist rechtlich bestimmt" w.legallyEstablished [source],
    ordered e.occurred w.expires.observation true "Rechtlich bestimmte Monatschwelle liegt nach dem Auslöser" source]

structure Objection where
  receipt : Event
  mortgage : String
  claim : String
  loss : String
  creditor : String
  insurer : String
  opposingThisPayment : Evidence := .unknown
  deriving Repr

structure NotificationOfMortgage where
  receipt : Event
  claim : String
  mortgage : String
  creditor : String
  insurer : String
  legallyEffectiveNotification : Evidence := .unknown
  deriving Repr

structure PaymentPermission where
  received : Event
  payment : String
  claim : String
  mortgage : String
  fromCreditor : String
  submittedInWriting : Evidence := .unknown
  consentEffective : Evidence := .unknown
  deriving Repr

structure BuildingPayment where
  insurance : InsuranceClaim
  payment : Payment
  notice : NoticeRoute
  month : RelevantMonth
  objections : Record Objection := {}
  notification : Record NotificationOfMortgage := {}
  permission : Record PaymentPermission := {}
  deriving Repr

def BuildingPayment.base (f : BuildingPayment) (source : String) : Guard :=
  .all [f.payment.scope f.insurance source, f.insurance.positionBefore f.payment.occasion source,
    .fact "Der Versicherungsfall betrifft ein Gebäude" (f.insurance.kind.assessed .building) [source]]

def BuildingPayment.reported (f : BuildingPayment) : Guard :=
  let source := buildingNoticeSource
  match f.notice with
  | .reported n => .all [n.scope f.insurance, f.month.startsAt f.insurance n.receipt source]
  | .unknown => .fact "Rechtlich zugeordnete Schadensanzeige vor Auszahlung" .unknown [source]
  | .disputed => .fact "Rechtlich zugeordnete Schadensanzeige vor Auszahlung" .disputed [source]
  | _ => .bottom

def BuildingPayment.noticeExcused (f : BuildingPayment) : Guard :=
  let source := impracticableSource
  match f.notice with
  | .impracticable e => .fact "Schadensanzeige war für diese Gebäudeschadenssache untunlich" e [source]
  | .unknown => .fact "Untunlichkeit der Anzeige im konkreten Fall" .unknown [source]
  | .disputed => .fact "Untunlichkeit der Anzeige im konkreten Fall" .disputed [source]
  | _ => .bottom

def BuildingPayment.fromMaturity (f : BuildingPayment) : Guard :=
  let source := dueInsteadSource
  let p := f.insurance.position
  .all [f.noticeExcused, p.due.seen p.security.mortgage.asOf "Fälligkeit der Versicherungssumme" source,
    actionBy f.insurance.loss p.due "Versicherungsfall liegt vor oder bei Fälligkeit der Versicherungssumme" source,
    f.month.startsAt f.insurance p.due source]

def BuildingPayment.timeBasis (f : BuildingPayment) : Guard := .any [f.reported, f.fromMaturity]

def noticeExcusedRule (f : BuildingPayment) : Branch String :=
  let source := impracticableSource
  branch "building-notice-may-be-omitted" [source] f.insurance.position.id
    "Wegen der festgestellten Untunlichkeit darf die Schadensanzeige bei diesem Gebäudeschaden unterbleiben."
    (.all [f.base source, f.noticeExcused])

def maturityStartsMonthRule (f : BuildingPayment) : Branch String :=
  let source := dueInsteadSource
  branch "maturity-starts-month-in-building-insurance" [source] f.insurance.position.id
    "Bei unterbliebener untunlicher Anzeige berechnet sich die Monatsfrist ab der Fälligkeit der Versicherungssumme."
    (.all [f.base source, f.fromMaturity]) f.insurance.position.due.occurred

def BuildingPayment.objectionInTime (f : BuildingPayment) : Guard :=
  let c := f.insurance.position
  let m := c.security.mortgage
  let source := buildingObjectionSource
  f.objections.guard "Rechtzeitiger Widerspruch des Hypothekengläubigers beim Versicherer" [source] fun a => .all [
    a.receipt.seen m.asOf "Zugang des Widerspruchs beim Versicherer" source,
    actionBy f.insurance.loss a.receipt "Widerspruch betrifft einen bereits eingetretenen Versicherungsfall" source,
    f.month.expires.before a.receipt.occurred m.asOf "Widerspruchsereignis" [source],
    .check "Widerspruch ist demselben Schaden, derselben Hypothek, Forderung und den benannten Beteiligten zugeordnet"
      (a.mortgage == m.id && a.claim == c.id && a.loss == f.insurance.loss.id && a.creditor == m.creditor &&
        a.insurer == c.debtor),
    .fact "Hypothekengläubiger hat dieser Zahlung rechtswirksam gegenüber dem Versicherer widersprochen"
      a.opposingThisPayment [source]]

def effectiveObjectionRule (f : BuildingPayment) : Branch String :=
  let source := buildingObjectionSource
  branch "timely-objection-to-building-payment" [source] f.insurance.position.id
    "Der Hypothekengläubiger hat dem Versicherer gegenüber rechtzeitig widersprochen. Die Zahlung genießt den Schutz des regulären Zahlungswegs aus § 1128 Abs. 1 daher nicht."
    (.all [f.base source, f.timeBasis, f.objectionInTime])
    (match f.objections.selected with | some a => a.receipt.occurred | none => .unknown)

def BuildingPayment.registeredWithInsurer (f : BuildingPayment) : Guard :=
  let p := f.insurance.position
  let m := p.security.mortgage
  let source := registeredConsentSource
  f.notification.guard "Vor dieser Zahlung angemeldete Hypothek" [source] fun a => .all [
    a.receipt.seen m.asOf "Anmeldung der konkret bezeichneten Hypothek beim Versicherer" source,
    actionBy a.receipt f.payment.occasion "Anmeldung liegt rechtlich vor oder bei der zugeordneten Zahlung" source,
    .check "Anmeldung betrifft genau den Versicherer, die Hypothek, den Hypothekengläubiger und die Forderung"
      (a.claim == p.id && a.mortgage == m.id && a.creditor == m.creditor && a.insurer == p.debtor),
    .fact "Der Hypothekengläubiger hat seine Hypothek gegenüber dem Versicherer rechtlich wirksam angemeldet"
      a.legallyEffectiveNotification [source]]

def BuildingPayment.hasWrittenPermission (f : BuildingPayment) : Guard :=
  let p := f.insurance.position
  let m := p.security.mortgage
  let source := registeredConsentSource
  f.permission.guard "Schriftliche Zustimmung zur konkreten Zahlung" [source] fun a => .all [
    a.received.seen m.asOf "Zugang der Zustimmung des Hypothekengläubigers zur Zahlung" source,
    actionBy a.received f.payment.occasion "Schriftliche Zustimmung liegt rechtlich vor oder bei der Zahlung" source,
    .check "Zustimmung betrifft dieselbe Zahlung, Forderung und Hypothek und stammt vom Hypothekengläubiger"
      (a.payment == f.payment.occasion.id && a.claim == p.id && a.mortgage == m.id && a.fromCreditor == m.creditor),
    .fact "Die rechtlich erforderliche Schriftform ist für die konkrete Zustimmung eingehalten"
      a.submittedInWriting [source],
    .fact "Zustimmung ist für diese konkrete Zahlung rechtlich wirksam erklärt" a.consentEffective [source]]

def writtenConsentRequiredRule (f : BuildingPayment) : Branch String :=
  let source := registeredConsentSource
  branch "notified-mortgage-requires-written-consent" [source] f.insurance.position.id
    "Nach Anmeldung der konkreten Hypothek beim Versicherer setzt der reguläre Zahlungsweg eine schriftliche Zustimmung des Hypothekengläubigers voraus."
    (.all [f.base source, f.registeredWithInsurer])

def buildingPaymentRule (f : BuildingPayment) : Branch String :=
  let source := buildingNoticeSource
  branch "building-payment-opposable" [source] f.insurance.position.id
    "Die Zahlung der Gebäudeversicherungssumme an den Versicherten wirkt im geprüften regulären Zahlungsweg gegenüber dem Hypothekengläubiger."
    (.all [f.base source, f.timeBasis,
      match f.payment.occasion.occurred with
      | .occurred occasion => f.month.expires.elapsed occasion [source]
      | .disputed => .fact "Zeitpunkt der Auszahlung zum Ablauf der Monatsfrist" .disputed [source]
      | _ => .fact "Zeitpunkt der Auszahlung zum Ablauf der Monatsfrist" .unknown [source],
      .deny f.objectionInTime, .any [.deny f.registeredWithInsurer, f.hasWrittenPermission]])
    f.payment.occasion.occurred

def pledgedClaimReferenceRule (f : InsuranceClaim) (individualEffectOpen : Bool) : Branch String :=
  let source := if individualEffectOpen then pledgeEffectsOpenSource else pledgeReferenceSource
  branch (if individualEffectOpen then "specific-pledged-claim-effects-open" else "pledged-claim-rules-in-other-respects")
    [source] f.position.id
    (if individualEffectOpen then "Konkrete weitere Zahlungs-, Einziehungs- und Sicherungswirkungen einer verpfändeten Forderung sind gesondert zu prüfen."
     else "Bei der Gebäudeversicherung sind im Übrigen die Vorschriften für eine verpfändete Forderung anzuwenden.")
    (.all [f.scope, .fact "Der Versicherungsfall betrifft ein Gebäude" (f.kind.assessed .building) [source],
      if individualEffectOpen then .fact "Übriger konkreter Tatbestand und genaue Rechtsfolge aus dem Pfandrecht an der Forderung"
        .unknown [source] else .top])

structure RegisterKnowledgeIssue where
  insurance : InsuranceClaim
  visibleMortgage : String
  visibleForInsurer : Evidence := .unknown
  insurerInvokesIgnorance : Evidence := .unknown
  deriving Repr

def noIgnoranceRule (f : RegisterKnowledgeIssue) : Branch String :=
  let source := noIgnoranceSource
  branch "insurer-cannot-invoke-ignorance-of-visible-mortgage" [source] f.insurance.position.id
    "Der Versicherer kann sich gegenüber dieser aus dem Grundbuch ersichtlichen Hypothek nicht auf Unkenntnis berufen."
    (.all [f.insurance.scope,
      .fact "Versicherungsfall gehört zur Gebäudeversicherung" (f.insurance.kind.assessed .building) [source],
      .check "Grundbuchbeleg betrifft die konkret geprüfte Hypothek" (f.visibleMortgage == f.insurance.position.security.mortgage.id),
      .fact "Genau diese Hypothek ist zu diesem Zeitpunkt aus dem Grundbuch ersichtlich" f.visibleForInsurer [source],
      .fact "Der Versicherer beruft sich im konkret zugeordneten Vorgang auf Unkenntnis" f.insurerInvokesIgnorance [source]])

def otherInsuranceDispositionRules (f : InsuranceClaim) (d : ClaimDisposition)
    (history : SeizureHistory) : List (Branch String) :=
  let source := otherInsuranceSource
  let p := f.position
  proceduralClaimDispositionRules p d (.all [
    f.positionBefore d.effected source,
    .deny (f.annualReleaseBefore d.effected (some history)),
    .fact "Versicherter Gegenstand ist gerade kein Gebäude" (f.kind.assessed .otherProperty) [source],
    d.guard p source, history.beforeSeizure p.security.mortgage p.id d.effected.occurred [source]]) source

def otherInsuranceAnnualReleaseRule (f : InsuranceClaim) (history : SeizureHistory) : Branch String :=
  let source := otherInsuranceSource
  let annualEnd := (oneYearAfterDue f.position.due.occurred).observation
  let atEnd : Event := ⟨"Rechtliche Jahresgrenze der Forderung " ++ f.position.id, annualEnd, .yes⟩
  branch "nonbuilding-insurance-annual-release" [source] f.position.id
    "Die Forderung aus der Nichtgebäudeversicherung wird entsprechend § 1123 Abs. 2 Satz 1 von der dinglichen Haftung frei."
    (.all [f.positionBefore atEnd source,
      .fact "Versicherter Gegenstand ist gerade kein Gebäude" (f.kind.assessed .otherProperty) [source],
      annualReleaseGuard f.position history source]) annualEnd

structure RestorationPayment where
  insurance : InsuranceClaim
  payment : Payment
  policyClause : String
  insurerOnlyMustPayForRestoration : Evidence := .unknown
  conformsToRestorationClause : Evidence := .unknown
  deriving Repr

def restorationPaymentRule (f : RestorationPayment) : Branch String :=
  let source := restorationPaymentSource
  branch "payment-conforming-to-restoration-clause" [source] f.insurance.position.id
    "Die den Versicherungsbedingungen entsprechende Zahlung zur Wiederherstellung wirkt gegenüber dem Hypothekengläubiger."
    (.all [f.payment.scope f.insurance source,
      actionBy f.insurance.loss f.payment.occasion "Versicherungsfall ist rechtlich bereits eingetreten" source,
      ordered f.insurance.position.security.began f.payment.occasion.occurred false
        "Die maßgebliche Hypothek bestand zum geprüften Zahlungsvorgang bereits" source,
      .check "Einschlägige Versicherungsbestimmung ist konkret bezeichnet" !f.policyClause.isEmpty,
      .fact "Versicherer schuldet nach den Bedingungen die Zahlung ausschließlich zur Wiederherstellung"
        f.insurerOnlyMustPayForRestoration [source],
      .fact "Die konkret an den Versicherten gerichtete Zahlung entspricht genau diesen Bedingungen"
        f.conformsToRestorationClause [source]]) f.payment.occasion.occurred

private def date (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip y m d

private def instant (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨date y m d, 0⟩
private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Observation :=
  .occurred (instant y m d)
private def event (name : String) (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Event :=
  ⟨name, day y m d, .yes⟩
private def closed (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }
private def openResult (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def has (rules : List (Branch String)) (key : String) : Bool :=
  rules.any (fun b => b.id == "mortgage-additional-" ++ key && b.supported)
private def refuted (rules : List (Branch String)) (key : String) : Bool :=
  rules.any (fun b => b.id == "mortgage-additional-" ++ key && b.guard.established false)
private def openBranch (rules : List (Branch String)) (key : String) : Bool :=
  rules.any (fun b => b.id == "mortgage-additional-" ++ key && openResult b)

private def parcel : Possession.Thing := ⟨"Grundstück A", .land⟩
private def mortgage : MortgageRef := ⟨"Hypothek H", parcel, "O", "H", "Darlehensforderung F",
  .yes, instant 2028 12 31⟩
private def security : ActiveSecurity := ⟨mortgage, day 2027 1 4, .yes, .yes⟩
private def noSeizure : SeizureHistory := .noneThrough mortgage.asOf .yes
private def seizure (id subject : String) (dateOfSeizure : Moment) : SeizureEvent :=
  ⟨id, mortgage.id, mortgage.creditor, subject, dateOfSeizure, .yes, .yes⟩

private def rent : RentTranche := ⟨"Juni-Pacht", mortgage.id, parcel.id, "Pacht P", "O", "M", .lease,
  ⟨2028, 6⟩, .yes, .yes, day 2028 6 1, .yes⟩
private def collected : RentDisposition := ⟨"O zieht Juni-Pacht ein", rent.id, rent.contract, parcel.id,
  "O", day 2028 5 10, .collected, .yes, .yes⟩
private def rentSeizure : SeizureEvent := seizure "Beschlagnahme P" rent.id (instant 2028 5 15)
private def setoff : RentSetoff := ⟨security, rent, collected, .first rentSeizure,
  ⟨"Gegenforderung M-O", "M", "O", rent.id, .yes⟩, none⟩
private def independentPostSeizure : RentSetoff := {
  setoff with
  collection := { collected with event := day 2028 5 20 }
  independentlyAssessedEffect := some ⟨mortgage.id, rent.id, collected.id, .yes⟩ }

private def recurringPosition : ClaimPosition := ⟨security, "Dauerleistung D September", "S", "O",
  event "Dauerleistung fällig" 2028 9 10, .yes⟩
private def recurring : RecurringClaim := ⟨recurringPosition, .evaluated parcel.id .yes⟩
private def preTransfer : ClaimDisposition := ⟨.transferOfClaim "Dritter N", event "Abtretung D" 2028 4 12,
  recurringPosition.id, "O", .yes⟩
private def incomeSeizure : SeizureEvent := seizure "Beschlagnahme D" recurringPosition.id (instant 2028 5 15)
private def triplet : DistantMaturity := ⟨incomeSeizure.id, recurringPosition.id, instant 2028 8 16, .yes⟩
private def distant : RecurringDispositionCase := ⟨recurring, preTransfer, .first incomeSeizure, some triplet⟩
private def near : RecurringDispositionCase := { distant with claim := { recurring with position := {
  recurringPosition with due := event "Frühere Fälligkeit" 2028 7 15 } } }
private def recurringOtherRight : RecurringDispositionCase := { near with action := { preTransfer with
  kind := .grantThirdPartyRight "Sicherungsrecht Q" "Q" } }
private def recurringWithoutClaim : RecurringDispositionCase := { near with action := { preTransfer with
  kind := .transferOfLandWithoutClaim parcel.id "Käufer K" } }
private def annualRecurring : RecurringClaim := { recurring with position := { recurringPosition with
  due := event "Alte Forderung fällig" 2027 2 18 } }

private def appurtenantIncome : RealCharges.Charge :=
  ⟨"Reallast zugunsten A", ⟨"Belastetes Grundstück B", .land⟩, "S", .entireParcel, .currentOwnerOf parcel "O" .yes,
    ⟨"monatliche Leistung", .yes, .yes⟩,
    ⟨"Einzelreallast R", (instant 2027 1 15).tick?.getD 0, .yes⟩, mortgage.asOf.tick?.getD 0, .assessed .yes, absent⟩
private def incomeInstallment : RealCharges.Installment :=
  ⟨appurtenantIncome, recurringPosition.id, .yes, ⟨"D fällig", (instant 2028 9 10).tick?.getD 0, .yes⟩,
    .yes, "O", .yes, .no⟩
private def identifiedRecurringCharge : RecurringClaim := { recurring with basis := .realCharge incomeInstallment .yes }
private def recurSetoff : RecurringSetoff := ⟨{ distant with action := { preTransfer with kind := .collection } },
  "Gegenforderung S/O", "S", "O", .yes, none⟩

private def casualty : Event := event "Wohngebäude beschädigt" 2028 2 1
private def insurancePosition : ClaimPosition := ⟨security, "Feuerversicherungsanspruch V", "Versicherer I", "O",
  event "Versicherungssumme wird fällig" 2028 2 12, .yes⟩
private def insured : InsuranceClaim := ⟨insurancePosition, ⟨"Wohngebäude auf A", .land⟩, .building, .yes,
  "Sachversicherungspolice X", .yes, "O", .owner, .yes, casualty, absent⟩
private def substitute : Restoration := ⟨event "Vollzogene Wiederherstellung" 2028 3 5, insured.insuredThing.id,
  insurancePosition.id, .restoration, .yes⟩
private def restored : InsuranceClaim := { insured with restoration := closed substitute }
private def proprietaryPossessorInsurance : InsuranceClaim := {
  insured with
  protectedPerson := "Eigenbesitzer E"
  protectedRole := .proprietaryPossessor
  position := { insurancePosition with creditor := "Eigenbesitzer E" } }
private def obsoletePolicy : InsuranceClaim := { insured with policy := "Police für andere Sache", insuranceValidForThisThing := .no }
private def mortgageAfterDamage : InsuranceClaim := { insured with
  position := { insurancePosition with security := { security with began := day 2028 4 2 } } }
private def payout : Payment := ⟨event "I zahlt Gebäudeschaden an O" 2028 3 10,
  insurancePosition.id, insurancePosition.debtor, "O", .yes⟩
private def notice : DamageNotice := ⟨event "Schadensanzeige geht H zu" 2028 2 5, casualty.id,
  insurancePosition.id, insurancePosition.debtor, mortgage.creditor, .yes⟩
private def month : RelevantMonth := ⟨notice.receipt.id, insurancePosition.id, .known (date 2028 3 6), .yes⟩
private def regular : BuildingPayment := ⟨insured, payout, .reported notice, month, absent, absent, absent⟩
private def objection : Objection := ⟨event "Widerspruch geht I zu" 2028 2 28, mortgage.id,
  insurancePosition.id, casualty.id, mortgage.creditor, insurancePosition.debtor, .yes⟩
private def reportedMortgage : NotificationOfMortgage := ⟨event "Anmeldung H geht I zu" 2028 2 9,
  insurancePosition.id, mortgage.id, mortgage.creditor, insurancePosition.debtor, .yes⟩
private def written : PaymentPermission := ⟨event "Schriftliche Zustimmung H geht zu" 2028 2 25, payout.occasion.id,
  insurancePosition.id, mortgage.id, mortgage.creditor, .yes, .yes⟩
private def registered : BuildingPayment := { regular with notification := closed reportedMortgage, permission := closed written }
private def noNotice : BuildingPayment := { regular with
  notice := .impracticable .yes
  month := ⟨insurancePosition.due.id, insurancePosition.id, .known (date 2028 3 13), .yes⟩
  payment := { payout with occasion := event "Auszahlung nach Fälligkeitsfrist" 2028 3 15 } }
private def visible : RegisterKnowledgeIssue := ⟨insured, mortgage.id, .yes, .yes⟩
private def restorationPayment : RestorationPayment := ⟨insured, payout, "Wiederherstellungsklausel K", .yes, .yes⟩
private def toolInsurance : InsuranceClaim := {
  insured with
  position := { insurancePosition with id := "Versicherungsforderung Maschine" }
  insuredThing := ⟨"Versicherte Maschine", .movable⟩
  kind := .otherProperty
  loss := event "Maschine beschädigt" 2028 2 1 }
private def toolAssigned : ClaimDisposition := { preTransfer with affectedClaim := toolInsurance.position.id }
private def toolHistory : SeizureHistory := .first (seizure "Beschlag Maschine" toolInsurance.position.id (instant 2028 5 15))
private def olderToolInsurance : InsuranceClaim := { toolInsurance with
  loss := event "Früherer Maschinenschaden" 2027 2 1
  position := { toolInsurance.position with due := event "Versicherungsleistung fällig seit" 2027 2 18 } }
private def toolRestored (whenDone : Event) : InsuranceClaim := {
  olderToolInsurance with
  restoration := closed ⟨whenDone, olderToolInsurance.insuredThing.id, olderToolInsurance.position.id, .restoration, .yes⟩ }
private def earlyToolRestoration := toolRestored (event "Maschine im selben Umfang wiederhergestellt" 2027 6 18)
private def lateToolRestoration := toolRestored (event "Spätere Wiederherstellung der Maschine" 2028 3 5)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem offsetAndRecurringInclusionCases :
    (rentSetoffBarRule setoff).supported = true ∧
    (rentSetoffBarRule { setoff with seizureHistory := .first { rentSeizure with atTime := instant 2028 5 16 } }).guard.established false = true ∧
    (rentSetoffBarRule { setoff with counterclaim := { setoff.counterclaim with landlordOrLessor := "anderer Vermieter" } }).guard.established false = true ∧
    (rentSetoffBarRule { setoff with collection := { collected with kind := .assigned "N" } }).guard.established false = true ∧
    (rentSetoffBarRule independentPostSeizure).supported = true ∧
    (recurringClaimIncludedRule recurring).supported = true ∧
    (recurringClaimIncludedRule identifiedRecurringCharge).supported = true ∧
    (recurringClaimIncludedRule { recurring with basis := .evaluated "anderes Grundstück" .yes }).guard.established false = true ∧
    (recurringSetoffBarRule recurSetoff).supported = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem recurringTimingAndAnnualReleaseCases :
    has (recurringDispositionRules distant) "distant-prior-disposition-ineffective" = true ∧
    refuted (recurringDispositionRules distant) "transfer-releases-individual-claim" = true ∧
    has (recurringDispositionRules near) "transfer-releases-individual-claim" = true ∧
    has (recurringDispositionRules recurringOtherRight) "acquired-third-party-interest-prior" = true ∧
    has (recurringDispositionRules recurringWithoutClaim) "transfer-releases-individual-claim" = true ∧
    openBranch (recurringDispositionRules { near with boundary := none }) "before-seizure-claim-disposition-opposable" = true ∧
    openBranch (recurringDispositionRules { near with history := .noneThrough (instant 2028 4 30) .yes })
      "before-seizure-claim-disposition-opposable" = true ∧
    openBranch (recurringDispositionRules { near with history := .first { incomeSeizure with
      subject := "Anderer Anspruch", atTime := instant 2028 4 10 } }) "distant-prior-disposition-ineffective" = true ∧
    has (recurringDispositionRules { near with history := noSeizure }) "before-seizure-claim-disposition-opposable" = true ∧
    (recurringAnnualReleaseRule annualRecurring noSeizure).eventAt = (instant 2028 2 19).tick? ∧
    (recurringAnnualReleaseRule annualRecurring (.first incomeSeizure)).supported = true ∧
    (recurringAnnualReleaseRule annualRecurring (.first { incomeSeizure with atTime := instant 2028 2 19 })).supported = true ∧
    (recurringAnnualReleaseRule annualRecurring (.first { incomeSeizure with atTime := instant 2028 2 16 })).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem insuranceScopeAndOtherPropertyCases :
    (insuranceClaimIncludedRule insured).supported = true ∧
    (insuranceClaimIncludedRule proprietaryPossessorInsurance).supported = true ∧
    (insuranceClaimIncludedRule { proprietaryPossessorInsurance with protectedRole := .thirdPerson }).guard.established false = true ∧
    (insuranceClaimIncludedRule obsoletePolicy).guard.established false = true ∧
    (insuranceClaimIncludedRule mortgageAfterDamage).eventAt = (instant 2028 4 2).tick? ∧
    (insuranceClaimReleasedRule restored).eventAt = (instant 2028 3 5).tick? ∧
    (insuranceClaimReleasedRule { restored with restoration := closed { substitute with change := .replacement } }).supported = true ∧
    (insuranceClaimReleasedRule { restored with restoration := closed { substitute with change := .proposalOnly } }).guard.established false = true ∧
    (insuranceClaimReleasedRule { restored with restoration := closed { substitute with originalThing := "anderes Gebäude" } }).guard.established false = true ∧
    has (otherInsuranceDispositionRules toolInsurance toolAssigned toolHistory) "transfer-releases-individual-claim" = true ∧
    refuted (otherInsuranceDispositionRules { toolInsurance with kind := .building } toolAssigned toolHistory)
      "transfer-releases-individual-claim" = true ∧
    (otherInsuranceAnnualReleaseRule olderToolInsurance noSeizure).eventAt = (instant 2028 2 19).tick? ∧
    (insuranceClaimReleasedRule earlyToolRestoration (some noSeizure)).eventAt = (instant 2027 6 18).tick? ∧
    (otherInsuranceAnnualReleaseRule earlyToolRestoration noSeizure).guard.established false = true ∧
    openResult (otherInsuranceAnnualReleaseRule { olderToolInsurance with restoration := {} } noSeizure) = true ∧
    (otherInsuranceAnnualReleaseRule lateToolRestoration noSeizure).eventAt = (instant 2028 2 19).tick? ∧
    (insuranceClaimReleasedRule lateToolRestoration (some noSeizure)).guard.established false = true ∧
    openResult (insuranceClaimReleasedRule lateToolRestoration) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem buildingNoticeAndPaymentCases :
    (buildingPaymentRule regular).eventAt = (instant 2028 3 10).tick? ∧
    (buildingPaymentRule { regular with payment := { payout with occasion := event "Zu frühe Zahlung" 2028 3 5 } }).guard.established false = true ∧
    (buildingPaymentRule { regular with notice := .reported { notice with recipient := "anderer Gläubiger" } }).guard.established false = true ∧
    openResult (buildingPaymentRule { regular with month := { month with expires := .unknown } }) = true ∧
    (effectiveObjectionRule { regular with objections := closed objection }).supported = true ∧
    (buildingPaymentRule { regular with objections := closed objection }).guard.established false = true ∧
    (buildingPaymentRule { regular with objections := closed { objection with receipt := event "Verspäteter Widerspruch" 2028 3 6 } }).supported = true ∧
    (writtenConsentRequiredRule registered).supported = true ∧
    (buildingPaymentRule registered).supported = true ∧
    (buildingPaymentRule { registered with permission := closed { written with submittedInWriting := .no } }).guard.established false = true ∧
    openResult (buildingPaymentRule { registered with permission := {} }) = true ∧
    (noticeExcusedRule noNotice).supported = true ∧
    (maturityStartsMonthRule noNotice).eventAt = (instant 2028 2 12).tick? ∧
    (buildingPaymentRule noNotice).supported = true ∧
    (buildingPaymentRule { noNotice with month := month }).guard.established false = true ∧
    (buildingPaymentRule { regular with insurance := mortgageAfterDamage }).guard.established false = true ∧
    (buildingPaymentRule { regular with insurance := restored }).guard.established false = true := by decide

set_option maxRecDepth 8192 in
theorem pledgedClaimsAndRestorationPaymentCases :
    (pledgedClaimReferenceRule insured false).supported = true ∧
    openResult (pledgedClaimReferenceRule insured true) = true ∧
    (noIgnoranceRule visible).supported = true ∧
    (noIgnoranceRule { visible with visibleMortgage := "andere Hypothek" }).guard.established false = true ∧
    (restorationPaymentRule restorationPayment).supported = true ∧
    (restorationPaymentRule { restorationPayment with insurerOnlyMustPayForRestoration := .no }).guard.established false = true ∧
    (restorationPaymentRule { restorationPayment with payment := { payout with recipient := "Bauunternehmen statt O" } }).guard.established false = true ∧
    (insuranceClaimReleasedRule insured).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"HZ-" ++ id, description, findings, mortgage.asOf.tick?, [], issues⟩

private def rentAndRecurringExamples : List PackageCase := [
  demo "AUFRECHNUNG-JUNI-BESCHLAG-AM-15" "O zieht die Juni-Pacht am 10. Mai ein. Die einschlägige Beschlagnahme erfolgt am 15. Mai. Die Gegenforderung steht Pächter M gegen Verpächter O zu."
    [rentSetoffBarRule setoff],
  demo "AUFRECHNUNG-JUNI-BESCHLAG-AM-16" "Bei gleicher Juni-Pacht und Gegenforderung erfolgt der Beschlag erst am 16. Mai. Geprüft ist die besondere Aufrechnungssperre."
    [rentSetoffBarRule { setoff with seizureHistory := .first { rentSeizure with atTime := instant 2028 5 16 } }],
  demo "AUFRECHNUNG-FALSCHE-GEGENPARTEI" "Die Einschätzung der Pachteinziehung bleibt gleich. Die Gegenforderung betrifft einen anderen Verpächter."
    [rentSetoffBarRule { setoff with counterclaim := { setoff.counterclaim with landlordOrLessor := "anderer Vermieter" } }],
  demo "AUFRECHNUNG-ANDERE-VERFUEGUNGSART" "Der festgestellte Vorgang ist eine Abtretung der Pacht und keine Einziehung."
    [rentSetoffBarRule { setoff with collection := { collected with kind := .assigned "N" } }],
  demo "AUFRECHNUNG-EINZIEHUNG-NACH-BESCHLAG" "Die Einziehung nach Beschlagnahme ist für genau diese Hypothek und Leistung als gegenüber H unwirksam beurteilt."
    [rentSetoffBarRule independentPostSeizure]
    ["Die konkrete rechtliche Beurteilung einer nach der Beschlagnahme erfolgten Einziehung ist eine eigenständige Fallprämisse."],
  demo "DAUERLEISTUNG-AUS-REALLAST" "O ist bei maßgeblicher Bewertung Eigentümer des hypothekarisch belasteten Grundstücks A. Mit dessen Eigentum ist eine Reallast am anderen Grundstück B verbunden. Die konkret benannte Einzelleistung ist zugeordnet."
    [recurringClaimIncludedRule identifiedRecurringCharge],
  demo "DAUERLEISTUNG-ANDERER-BEZUG" "Das ausdrücklich grundstücksgebundene Dauerrecht gehört einem anderen Grundstück."
    [recurringClaimIncludedRule { recurring with basis := .evaluated "anderes Grundstück" .yes }],
  demo "DAUERLEISTUNG-GRENZE-ERREICHT" "O hat am 12. April über diese Leistung verfügt, einschlägiger Beschlag am 15. Mai. Die spätere Fälligkeit am 10. September gehört zum rechtlich ermittelten späten Zeitraum."
    (recurringDispositionRules distant),
  demo "DAUERLEISTUNG-FRUEHERE-FAELLIGKEIT" "Abtretung und Beschlagnahme werden gleich datiert wie im Gegenfall. Fällig wird die Leistung bereits am 15. Juli vor der rechtlichen Dreimonatsgrenze."
    (recurringDispositionRules near),
  demo "DAUERLEISTUNG-DRITTES-RECHT" "Vor dem Beschlag und bei früherer Fälligkeit erwirbt Q ein rechtlich bestimmtes Sicherungsrecht an der Einzelleistung."
    (recurringDispositionRules recurringOtherRight),
  demo "DAUERLEISTUNG-GRUNDSTUECK-OHNE-FORDERUNG" "Das Grundstück A wird vor dem Beschlag an K veräußert. Der genau bezeichnete Leistungsanspruch ist ausgenommen."
    (recurringDispositionRules recurringWithoutClaim),
  demo "DAUERLEISTUNG-GRENZE-OFFEN" "Die Zeitpunkte der Verfügung, Fälligkeit und Beschlagnahme stehen fest. Die Rechtszuordnung der konkreten Dreimonatsgrenze ist offen."
    (recurringDispositionRules { near with boundary := none }),
  demo "DAUERLEISTUNG-BESCHLAGSAKTE-OFFEN" "Bis zum 30. April steht das Fehlen einer einschlägigen Beschlagnahme fest, für spätere Zeiten fehlt die Akte."
    (recurringDispositionRules { near with history := .noneThrough (instant 2028 4 30) .yes }),
  demo "DAUERLEISTUNG-FREMDER-BESCHLAG" "Die frühe, aktenkundige Beschlagnahme betrifft ausdrücklich einen anderen Anspruch. Eine einschlägige Beschlagnahme ist ungeklärt."
    (recurringDispositionRules { near with history := .first { incomeSeizure with
      subject := "Anderer Anspruch", atTime := instant 2028 4 10 } }),
  demo "DAUERLEISTUNG-AUFRECHNUNG" "Die Einziehung vor Beschlagnahme betrifft die erst deutlich nach der rechtlichen Dreimonatsgrenze fällige Einzelleistung. S hält die zugeordnete Gegenforderung gegen O."
    [recurringSetoffBarRule recurSetoff],
  demo "DAUERLEISTUNG-JAHRESABLAUF" "Die Einzelleistung wurde am 18. Februar 2027 fällig. Bis zum rechtlich errechneten Jahresablauf ist keine für sie einschlägige Beschlagnahme erfolgt."
    [recurringAnnualReleaseRule annualRecurring noSeizure],
  demo "DAUERLEISTUNG-FRUEHER-BESCHLAG" "Für die alte Einzelleistung erfolgt der konkrete Beschlag am 16. Februar 2028 vor Ablauf des Jahres."
    [recurringAnnualReleaseRule annualRecurring (.first { incomeSeizure with atTime := instant 2028 2 16 })],
  demo "DAUERLEISTUNG-BESCHLAG-GENAU-BEI-JAHRESABLAUF" "Der Beschlag ist exakt auf die erste rechtliche Zeitmarke nach Ablauf des Jahres datiert."
    [recurringAnnualReleaseRule annualRecurring (.first { incomeSeizure with atTime := instant 2028 2 19 })]]

private def coverageInsuranceExamples : List PackageCase := [
  demo "VERSICHERUNGSANSPRUCH-EIGENTUEMER" "Gebäude auf A und Versicherungsforderung V sind der Hypothek H für diesen Versicherungsfall zugeordnet. Versicherter ist der Eigentümer O."
    [insuranceClaimIncludedRule insured],
  demo "VERSICHERUNGSANSPRUCH-EIGENBESITZER" "Versichert ist statt Eigentümer O der für den einschlägigen Zeitraum festgestellte Eigenbesitzer E."
    [insuranceClaimIncludedRule proprietaryPossessorInsurance],
  demo "VERSICHERUNGSANSPRUCH-DRITTER" "Die versicherte Person E ist rechtlich weder Eigentümer noch Eigenbesitzer."
    [insuranceClaimIncludedRule { proprietaryPossessorInsurance with protectedRole := .thirdPerson }],
  demo "VERSICHERUNGSANSPRUCH-FREMDE-POLICE" "Die vorgelegte Versicherungspolice schützt nicht die konkret der Hypothek unterstehende Sache."
    [insuranceClaimIncludedRule obsoletePolicy],
  demo "VERSICHERUNG-HYPOTHEK-SPAETER" "Der Versicherungsfall liegt vor der Hypothekenbestellung. Der beim Beginn der Hypothek nachweislich noch bestehende Anspruch ist ihr rechtlich zugeordnet."
    [insuranceClaimIncludedRule mortgageAfterDamage],
  demo "VERSICHERUNG-WIEDERHERSTELLUNG" "Das bezeichnete Gebäude ist am 5. März im gesamten Prüfungsumfang wiederhergestellt."
    [insuranceClaimIncludedRule restored, insuranceClaimReleasedRule restored],
  demo "VERSICHERUNG-ERSATZBESCHAFFUNG" "Am 5. März ist für den bezeichneten versicherten Gegenstand im selben Schadensumfang tatsächlich Ersatz beschafft."
    [insuranceClaimReleasedRule { restored with restoration := closed { substitute with change := .replacement } }],
  demo "VERSICHERUNG-WIEDERHERSTELLUNG-NUR-PLAN" "Die Wiederherstellung ist nur geplant und noch nicht vollzogen."
    [insuranceClaimReleasedRule { restored with restoration := closed { substitute with change := .proposalOnly } }],
  demo "VERSICHERUNG-ANDERE-SACHE" "Die Wiederherstellung betrifft nachweislich eine andere Sache."
    [insuranceClaimReleasedRule { restored with restoration := closed { substitute with originalThing := "anderes Gebäude" } }],
  demo "SONSTIGE-VERSICHERUNG-VOR-BESCHLAG" "Versicherungsgegenstand ist die konkret der Hypothek unterliegende Maschine. Ihr Versicherungsanspruch wird nach dem Schadensereignis, aber vor Beschlagnahme wirksam abgetreten."
    (otherInsuranceDispositionRules toolInsurance toolAssigned toolHistory),
  demo "SONSTIGE-VERSICHERUNG-GEBAEUDE-GEGENFALL" "Der Gegenstand ist als Gebäude qualifiziert. Geprüft wird die besondere Verweisung für andere Gegenstände."
    (otherInsuranceDispositionRules { toolInsurance with kind := .building } toolAssigned toolHistory),
  demo "SONSTIGE-VERSICHERUNG-JAHRESABLAUF" "Versicherungssumme für die der Hypothek zugeordnete Maschine wurde am 18. Februar 2027 fällig. Ein vorheriger Beschlag ist ausgeschlossen."
    [otherInsuranceAnnualReleaseRule olderToolInsurance noSeizure],
  demo "SONSTIGE-VERSICHERUNG-VORHER-WIEDERHERGESTELLT" "Die Maschine ist bereits am 18. Juni 2027 vollständig wiederhergestellt und haftet daher nicht erst nach dem berechneten Jahresablauf aus."
    [insuranceClaimReleasedRule earlyToolRestoration (some noSeizure),
      otherInsuranceAnnualReleaseRule earlyToolRestoration noSeizure],
  demo "SONSTIGE-VERSICHERUNG-WIEDERHERSTELLUNG-OFFEN" "Ob eine abgeschlossene Wiederherstellung vor dem gesetzlich errechneten Jahresablauf stattgefunden hat, bleibt offen."
    [otherInsuranceAnnualReleaseRule { olderToolInsurance with restoration := {} } noSeizure],
  demo "SONSTIGE-VERSICHERUNG-WIEDERHERSTELLUNG-NACH-JAHRESABLAUF" "Die konkret belegte Jahresbefreiung am 19. Februar 2028 liegt vor der abgeschlossenen Wiederherstellung am 5. März 2028."
    [otherInsuranceAnnualReleaseRule lateToolRestoration noSeizure,
      insuranceClaimReleasedRule lateToolRestoration (some noSeizure)],
  demo "SONSTIGE-VERSICHERUNG-SPAETE-WIEDERHERSTELLUNG-BESCHLAG-OFFEN" "Die Maschine ist nach dem rechnerischen Jahresablauf wiederhergestellt. Eine möglicherweise bis dahin wirksame Beschlagnahme ist ungeklärt."
    [insuranceClaimReleasedRule lateToolRestoration]]

private def buildingInsuranceExamples : List PackageCase := [
  demo "GEBAEUDE-ANZEIGE-UND-AUSZAHLUNG" "H erhält die Schadensanzeige am 5. Februar. Der Monatsablauf ist mit dem 6. März als erster abgelaufener Tagesgrenze festgestellt. I zahlt am 10. März an O."
    [buildingPaymentRule regular],
  demo "GEBAEUDE-ZAHLUNG-VOR-FRIST" "Die Zahlung am 5. März liegt vor der rechtlich bestimmten ersten Tagesgrenze nach Ablauf am 6. März."
    [buildingPaymentRule { regular with payment := { payout with occasion := event "Zu frühe Zahlung" 2028 3 5 } }],
  demo "GEBAEUDE-ZAHLUNG-VOR-HYPOTHEK" "I zahlt am 10. März. Die Hypothek, deren Schutz in der Akte geprüft wird, wurde erst am 2. April bestellt. Der heutige Bestand des Einzelanspruchs ist offen."
    [buildingPaymentRule { regular with insurance := { mortgageAfterDamage with
      position := { mortgageAfterDamage.position with existsInThisLegalScope := .unknown } } }],
  demo "GEBAEUDE-ANZEIGE-FALSCHER-EMPFAENGER" "Die Schadensanzeige erreicht eine andere Person als den konkret bezeichneten Hypothekengläubiger H."
    [buildingPaymentRule { regular with notice := .reported { notice with recipient := "anderer Gläubiger" } }],
  demo "GEBAEUDE-FRIST-OFFEN" "Der tatsächliche Empfang der Anzeige steht fest. Eine rechtlich hinreichend bestimmte Fristgrenze fehlt."
    [buildingPaymentRule { regular with month := { month with expires := .unknown } }],
  demo "GEBAEUDE-WIDERSPRUCH-RECHTZEITIG" "H widerspricht gegenüber I am 28. Februar wirksam, vor dem feststehenden Ablauf."
    [effectiveObjectionRule { regular with objections := closed objection },
      buildingPaymentRule { regular with objections := closed objection }],
  demo "GEBAEUDE-WIDERSPRUCH-VERSPAETET" "I erhält den Widerspruch erst am 6. März, der ersten rechtlichen Tagesgrenze nach Fristablauf."
    [effectiveObjectionRule { regular with objections := closed { objection with receipt := event "Verspäteter Widerspruch" 2028 3 6 } },
      buildingPaymentRule { regular with objections := closed { objection with receipt := event "Verspäteter Widerspruch" 2028 3 6 } }],
  demo "GEBAEUDE-ANZEIGE-UNTUNLICH" "Anzeige der Beschädigung ist erwiesenermaßen untunlich. Die fällige Summe vom 12. Februar ist rechtlich der Startpunkt der Monatsfrist; Zahlung an O erfolgt am 15. März nach Ablauf."
    [noticeExcusedRule noNotice, maturityStartsMonthRule noNotice, buildingPaymentRule noNotice],
  demo "GEBAEUDE-FALSCHE-FRISTBASIS" "Bei untunlicher Nachricht wird fälschlich ein auf Anzeigeempfang gestützter Fristbeleg für die Auszahlung vorgelegt."
    [buildingPaymentRule { noNotice with month := month }],
  demo "GEBAEUDE-ANGEMELDET-SCHRIFTLICH" "H hat die konkrete Hypothek am 9. Februar bei I angemeldet. Seine schriftliche Zustimmung zur konkreten Zahlung liegt am 25. Februar vor."
    [writtenConsentRequiredRule registered, buildingPaymentRule registered],
  demo "GEBAEUDE-ANGEMELDET-MUENDLICH" "Die Hypothek ist angemeldet, die ausschließlich mündliche Zustimmung ist in dieser Form festgestellt."
    [writtenConsentRequiredRule registered, buildingPaymentRule { registered with permission := closed { written with submittedInWriting := .no } }],
  demo "GEBAEUDE-SCHRIFTFORM-OFFEN" "Die Hypothek ist beim Versicherer angemeldet. Ob eine einschlägige schriftliche Zustimmung vorliegt, bleibt offen."
    [writtenConsentRequiredRule registered, buildingPaymentRule { registered with permission := {} }],
  demo "GEBAEUDE-ANMELDUNG-ERST-NACH-ZAHLUNG" "Die Anmeldung der Hypothek geht dem Versicherer erst am 11. März nach der konkret geprüften Zahlung am 10. März zu."
    [writtenConsentRequiredRule { regular with notification := closed {
      reportedMortgage with receipt := event "Spätere Anmeldung" 2028 3 11 } },
      buildingPaymentRule { regular with notification := closed {
      reportedMortgage with receipt := event "Spätere Anmeldung" 2028 3 11 } }],
  demo "GEBAEUDE-VERSICHERUNGSFORDERUNG-SCHON-FREI" "Vor dem Zahlungsvorgang am 10. März wurde am 5. März bereits die rechtlich hinreichende Wiederherstellung abgeschlossen."
    [insuranceClaimReleasedRule restored, buildingPaymentRule { regular with insurance := restored }],
  demo "GEBAEUDE-PFANDANALOGIE" "Die konkret hypothekarisch erfasste Forderung stammt aus der Gebäudeversicherung. Die Frage betrifft eine sonstige Rechtsfolge einer verpfändeten Forderung."
    [pledgedClaimReferenceRule insured false, pledgedClaimReferenceRule insured true]
    ["Die konkreten weiteren Wirkungen aus den §§ 1279 ff. sind Anschlussfragen."],
  demo "GEBAEUDE-ERSICHTLICHE-HYPOTHEK" "I beruft sich auf Unkenntnis gerade der im Grundbuch ersichtlichen Hypothek H."
    [noIgnoranceRule visible],
  demo "GEBAEUDE-FREMDER-GRUNDBUCHEINTRAG" "Der zum Zeitpunkt ersichtliche Eintrag betrifft laut Prüfung eine andere Hypothek."
    [noIgnoranceRule { visible with visibleMortgage := "andere Hypothek" }]]

private def restorationPaymentExamples : List PackageCase := [
  demo "WIEDERHERSTELLUNGSKLAUSEL-GEMAESSE-ZAHLUNG" "Der Vertrag verpflichtet I ausschließlich zur Wiederherstellungszahlung. Die konkret geleistete Zahlung an O entspricht der Klausel. Vollzug der Wiederherstellung selbst steht noch aus."
    [restorationPaymentRule restorationPayment, insuranceClaimReleasedRule insured],
  demo "WIEDERHERSTELLUNGSKLAUSEL-ANDERE-PFLICHT" "Die konkrete Police schuldet die Versicherungssumme ohne Bindung an eine Wiederherstellung."
    [restorationPaymentRule { restorationPayment with insurerOnlyMustPayForRestoration := .no }],
  demo "WIEDERHERSTELLUNGSKLAUSEL-FALSCHER-EMPFANG" "I leistet im konkreten Vorgang an einen Dritten statt an die versicherte Person."
    [restorationPaymentRule { restorationPayment with payment := { payout with recipient := "Dritter" } }]]

def package : Package := {
  id := "mortgage-additional-collateral"
  title := "Weitere Haftungsgegenstände der Hypothek und Versicherungsforderungen (§§ 1125–1130 BGB)"
  cases := rentAndRecurringExamples ++ coverageInsuranceExamples ++ buildingInsuranceExamples ++ restorationPaymentExamples
}

end GermanLegalLean.BGB.MortgageAdditionalCollateral
