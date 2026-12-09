import GermanLegalLean.Statutes.BGB.GiftDefectLiability
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.GiftImpoverishmentRecovery

open AvoidanceGrounds (Moment Observation)
open GiftAgreementAndForm (GiftRef Review)
open GiftDefectLiability (GiftEvidence atSameTime fact sameGift sameTime)

abbrev needSource := "bgb.528.1.1.recovery-of-gift-for-subsequent-maintenance-shortfall"
abbrev paymentSource := "bgb.528.1.2.donee-may-avert-return-by-payment-of-maintenance"
abbrev referenceSource := "bgb.528.1.3.corresponding-maintenance-payment-provisions"
abbrev orderSource := "bgb.528.2.1.earlier-donee-only-remaining-liability"
abbrev selfCauseSource := "bgb.529.1.deliberate-or-grossly-negligent-impoverishment"
abbrev timeSource := "bgb.529.1.ten-years-elapsed-at-onset-of-need"
abbrev reserveSource := "bgb.529.2.donee-maintenance-and-statutory-obligations-limit-return"

structure CompletedGift where
  gift : GiftRef
  performance : Observation
  legallyCompletedThisGift : Evidence := .unknown
  scopeValueCents : Nat
  reliablyValuedGiftPortion : Evidence := .unknown
  deriving Repr

def CompletedGift.applies (g : CompletedGift) (r : Review) (source : String) : Guard :=
  sameGift r g.gift source (.all [
    g.performance.seen r.asOf "Rechtlich maßgebliche Leistung auf die konkrete Schenkung bis zum Prüfzeitpunkt" [source],
    fact source "Genau diese Zuwendung ist im geprüften Umfang vollzogen" g.legallyCompletedThisGift])

def CompletedGift.boundToGift (g : CompletedGift) (gift : GiftEvidence) (r : Review) (source : String) : Guard :=
  .all [g.applies r source, match gift with
    | .byAgreement transfer _ | .byAcceptanceFiction transfer _ _ =>
      atSameTime g.performance transfer.effected source "Leistung und konkret als Schenkung beurteilte Zuwendung bezeichnen denselben Vorgang" .top
    | .byPromise file =>
      match file.completion with
      | some performed => atSameTime g.performance performed.effected source
          "Leistung bezieht sich auf die tatsächliche Erfüllung des maßgeblichen Versprechens"
          (performed.completes file.promise r)
      | none => fact source "An das Schenkungsversprechen gebundener Beleg der tatsächlichen Leistung" .unknown]

structure NeedRef where
  donor : String
  episode : String
  deriving BEq, Repr

inductive MaintenanceRelationship where
  | relative | spouse | partnership | formerSpouse | formerPartnership | other
  deriving Repr

def MaintenanceRelationship.covered : MaintenanceRelationship → Bool
  | .other => false
  | _ => true

structure LegalMaintenance where
  giver : String
  beneficiary : String
  relationship : MaintenanceRelationship
  legallyOwedThisAmount : Evidence := .unknown
  cents : Nat
  deriving Repr

def LegalMaintenance.included (m : LegalMaintenance) (donor : String) : Bool :=
  m.giver == donor && m.relationship.covered && m.legallyOwedThisAmount == .yes

def LegalMaintenance.check (m : LegalMaintenance) (donor : String) : Guard :=
  if m.giver != donor || m.beneficiary.isEmpty || m.beneficiary == donor then
    fact needSource "Unterhaltspflicht dem Schenker und einem anderen konkret benannten Menschen zuordnen" .unknown
  else if !m.relationship.covered then .top
  else match m.legallyOwedThisAmount with
  | .yes => fact needSource s!"Belegte gesetzliche Unterhaltslast für {m.beneficiary} beträgt {m.cents} Cent" .yes
  | .no => fact needSource s!"Gesetzliche Unterhaltspflicht gegenüber {m.beneficiary} ist geprüft und ausgeschlossen" .yes
  | e => fact needSource s!"Zuordnung und Höhe gesetzlichen Unterhalts für {m.beneficiary} sind zu prüfen" e

structure MaintenanceNeed where
  key : NeedRef
  reviewedAt : Moment
  onset : Observation
  legallyRelevantOnset : Evidence := .unknown
  availableMeansCents : Nat
  adequatePersonalMaintenanceCents : Nat
  personalNeedAndAvailableMeansVerified : Evidence := .unknown
  otherDutyRecords : List LegalMaintenance := []
  noOtherRelevantDutiesUnaccountedFor : Evidence := .unknown
  deriving Repr

private def proofOfCompleteReview (source label : String) (value : Evidence) : Guard :=
  fact source label (match value with | .yes => .yes | .disputed => .disputed | _ => .unknown)

def MaintenanceNeed.required (n : MaintenanceNeed) : Nat :=
  n.adequatePersonalMaintenanceCents +
    ((n.otherDutyRecords.filter (·.included n.key.donor)).map (·.cents)).sum

def MaintenanceNeed.shortfall (n : MaintenanceNeed) : Nat := n.required - n.availableMeansCents

def MaintenanceNeed.measured (n : MaintenanceNeed) (r : Review) : Guard :=
  if n.key.donor != r.ref.donor || n.key.episode.isEmpty || !sameTime n.reviewedAt r.asOf then
    fact needSource "Unterhaltsrechnung für genau den Schenker, denselben Bedarf und den geprüften Zeitpunkt" .unknown
  else
    let beneficiaries := n.otherDutyRecords.map (·.beneficiary)
    .all ([
    proofOfCompleteReview needSource "Angemessener Eigenbedarf und verfügbare Mittel dieses Schenkers sind rechtlich beziffert"
      n.personalNeedAndAvailableMeansVerified,
    proofOfCompleteReview needSource "Gesetzliche Lasten gegenüber den erfassten Angehörigen und Partnern sind vollständig geprüft"
      n.noOtherRelevantDutiesUnaccountedFor,
    if beneficiaries.eraseDups.length == beneficiaries.length then .top
    else fact needSource "Mehrfacherfassungen derselben Person sind vor Aufsummierung zu klären" .disputed]
      ++ n.otherDutyRecords.map (·.check n.key.donor))

def MaintenanceNeed.demonstrates (n : MaintenanceNeed) (r : Review) : Guard :=
  let measured := n.measured r
  if measured.established then .all [measured,
    .check s!"Für Eigenbedarf und gesetzliche Unterhaltspflichten verbleiben ungedeckt {n.shortfall} Cent" (0 < n.shortfall)]
  else measured

structure NeedCause where
  key : NeedRef
  testedAt : Moment
  intentionallyCausedOwnNeed : Evidence := .unknown
  throughGrossNegligenceCausedOwnNeed : Evidence := .unknown
  deriving Repr

def NeedCause.excludes (a : NeedCause) (n : MaintenanceNeed) (r : Review) : Guard :=
  if a.key != n.key || !sameTime a.testedAt r.asOf then
    fact selfCauseSource "Selbstverursachung genau dieses Bedarfs in der maßgeblichen Akte" .unknown
  else .any [
    fact selfCauseSource "Schenker hat diesen Bedarf vorsätzlich herbeigeführt" a.intentionallyCausedOwnNeed,
    fact selfCauseSource "Schenker hat diesen Bedarf grob fahrlässig herbeigeführt" a.throughGrossNegligenceCausedOwnNeed]

def tenYearBoundary (performanceDay : Deadlines.Date) : Option Deadlines.Date :=
  (Deadlines.evaluate .statute (.period performanceDay .event (.years 10) .other)).firstAfter?

def CompletedGift.tenYearsAtNeed (g : CompletedGift) (n : MaintenanceNeed) (r : Review) : Guard :=
  let certified := Guard.all [g.applies r timeSource,
    n.onset.seen r.asOf "Rechtlich maßgeblicher Eintritt dieser Bedürftigkeit" [timeSource],
    proofOfCompleteReview timeSource "Eintrittszeitpunkt gehört rechtlich genau zu diesem Bedarf" n.legallyRelevantOnset]
  match g.performance.when?, n.onset.when? with
  | some performed,some since =>
    if certified.established then
      match tenYearBoundary performed.day with
      | some boundary => .all [certified, .check s!"Zehn Jahre seit Leistung beim Eintritt des Bedarfs verstrichen · {Deadlines.dateText boundary}"
          !(compare since.day boundary).isLT]
      | none => fact timeSource "Gesetzliches Fristende ist kalendarisch zu bestimmen" .unknown
    else certified
  | _, _ => certified

structure DoneeMeans where
  gift : GiftRef
  key : NeedRef
  testedAt : Moment
  fundsForThisRecoveryCents : Nat
  appropriateMaintenanceCents : Nat
  requiredLegalSupportCents : Nat
  otherBindingObligationsCents : Nat
  figuresAndRiskAssessmentEstablished : Evidence := .unknown
  deriving Repr

def DoneeMeans.safeCapacity (m : DoneeMeans) : Nat :=
  m.fundsForThisRecoveryCents -
    (m.appropriateMaintenanceCents + m.requiredLegalSupportCents + m.otherBindingObligationsCents)

def DoneeMeans.applies (m : DoneeMeans) (r : Review) (n : MaintenanceNeed) : Guard :=
  if m.gift != r.ref || m.key != n.key || !sameTime m.testedAt r.asOf then
    fact reserveSource "Beurteilung der Rückgabefähigkeit für genau diesen Beschenkten und Herausgabeumfang" .unknown
  else proofOfCompleteReview reserveSource
    "Standesmäßiger Eigenunterhalt, gesetzliche Unterhaltslasten, sonstige Verpflichtungen und belastbare Mittel dieses Beschenkten sind rechtlich bestimmt"
    m.figuresAndRiskAssessmentEstablished

structure Case where
  review : Review
  gift : GiftEvidence
  completed : CompletedGift
  need : MaintenanceNeed
  cause : NeedCause
  donee : DoneeMeans
  deriving Repr

def Case.baseline (c : Case) : Guard := .all [
  c.gift.qualifies c.review,c.completed.boundToGift c.gift c.review needSource,c.need.demonstrates c.review]

def Case.valueCoverage (c : Case) : Guard := proofOfCompleteReview needSource
  "Der Geldwert des vom Modell betrachteten Geschenkanteils ist geregelt und rechtlich bewertet"
  c.completed.reliablyValuedGiftPortion

def Case.directCap (c : Case) : Nat := min c.need.shortfall c.completed.scopeValueCents

def Case.recoverableBeforeOrder (c : Case) : Nat := min c.directCap c.donee.safeCapacity

theorem recoverableAmountRespectsAllThreeLimits (c : Case) :
    c.recoverableBeforeOrder ≤ c.need.shortfall ∧
    c.recoverableBeforeOrder ≤ c.completed.scopeValueCents ∧
    c.recoverableBeforeOrder ≤ c.donee.safeCapacity := by
  unfold Case.recoverableBeforeOrder Case.directCap
  exact ⟨Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_left ..),
    Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_right ..), Nat.min_le_right ..⟩

def Case.ownCauseExcludes (c : Case) : Guard := c.cause.excludes c.need c.review

def Case.yearsExclude (c : Case) : Guard := .all [c.completed.boundToGift c.gift c.review timeSource,
  c.completed.tenYearsAtNeed c.need c.review]

def Case.reserveLimits (c : Case) : Guard :=
  let assessed := Guard.all [c.baseline,c.valueCoverage,c.donee.applies c.review c.need]
  if assessed.established then .all [assessed,
    .check s!"Herausgabe oberhalb von {c.donee.safeCapacity} Cent gefährdet geschützten Unterhalt oder Verpflichtungen"
      (c.donee.safeCapacity < c.directCap)]
  else assessed

def Case.baseClaim (c : Case) : Guard :=
  let amounts := Guard.all [c.baseline,c.valueCoverage,c.donee.applies c.review c.need]
  .all [.deny (Guard.any [c.ownCauseExcludes,c.yearsExclude]),
    if amounts.established then .all [amounts,
      .check s!"Geprüfter Herausgabeumfang vor Zuordnung zu weiteren Beschenkten beträgt {c.recoverableBeforeOrder} Cent"
        (0 < c.recoverableBeforeOrder)]
    else amounts]

structure LaterLiability where
  earlier : GiftRef
  later : GiftRef
  key : NeedRef
  laterPerformance : Observation
  reviewedAt : Moment
  assignedCents : Nat
  subjectToPaymentForThisNeedAndExtent : Evidence := .unknown
  deriving Repr

def LaterLiability.applies (l : LaterLiability) (c : Case) : Guard :=
  if l.earlier != c.review.ref || l.later.donor != c.review.ref.donor || !sameTime l.reviewedAt c.review.asOf ||
    l.key != c.need.key || l.later.donee == l.earlier.donee || l.later.transaction == l.earlier.transaction then
    fact orderSource "Getrennt zugeordnete nachrangige Schenkungsakte für diesen Unterhaltsbedarf" .unknown
  else
    let chronological := match c.completed.performance.when?, l.laterPerformance.when? with
      | some first,some second =>
        if first.noLaterThan second && !second.noLaterThan first then .top
        else fact orderSource "Die rechtlich maßgebliche spätere Leistung ist sicher zeitlich nach der früheren Leistung eingeordnet" .unknown
      | _, _ => fact orderSource "Zeitliche Reihenfolge der beiden vollzogenen Schenkungen ist belegt" .unknown
    .all [l.later.identified,l.laterPerformance.seen c.review.asOf "Rechtlich maßgebliche Leistung an diesen weiteren Beschenkten" [orderSource],
      chronological,proofOfCompleteReview orderSource
        s!"Verpflichtung des später Beschenkten ist beziffert und diesem Bedarf zugeordnet · {l.assignedCents} Cent"
        l.subjectToPaymentForThisNeedAndExtent]

structure LiabilityOrder where
  forGift : GiftRef
  key : NeedRef
  testedAt : Moment
  later : List LaterLiability := []
  allLaterLiabilitiesReviewedAndIndependent : Evidence := .unknown
  deriving Repr

def LiabilityOrder.applies (o : LiabilityOrder) (c : Case) : Guard :=
  if o.forGift != c.review.ref || o.key != c.need.key || !sameTime o.testedAt c.review.asOf then
    fact orderSource "Haftungsstaffelung zu genau dieser Schenkung und zum zugehörigen Bedarf" .unknown
  else
    let giftIds := o.later.map (·.later.transaction)
    .all ([
      proofOfCompleteReview orderSource "Spätere Beschenkte und die für diesen Bedarf jeweils zugeordneten Haftungsbeträge sind vollständig und überschneidungsfrei geprüft"
        o.allLaterLiabilitiesReviewedAndIndependent,
      if giftIds.eraseDups.length == giftIds.length then .top
      else fact orderSource "Mehrfach erfasste spätere Schenkungen sind vor der Zuordnung zu klären" .disputed]
      ++ o.later.map (·.applies c))

def LiabilityOrder.laterCovered (o : LiabilityOrder) : Nat := (o.later.map (·.assignedCents)).sum

def LiabilityOrder.remaining (o : LiabilityOrder) (c : Case) : Nat :=
  min c.recoverableBeforeOrder (c.need.shortfall - o.laterCovered)

def LiabilityOrder.remainingClaim (o : LiabilityOrder) (c : Case) : Guard :=
  let evidence := Guard.all [c.baseClaim,o.applies c]
  if evidence.established then .all [evidence,
    .check s!"Nach Berücksichtigung wirklicher späterer Verpflichtungen bleiben für diesen Beschenkten {o.remaining c} Cent"
      (0 < o.remaining c)]
  else evidence

structure MaintenancePayment where
  gift : GiftRef
  key : NeedRef
  paid : Observation
  cents : Nat
  legallyCreditedForThisMaintenanceShortfall : Evidence := .unknown
  deriving Repr

def MaintenancePayment.averts (p : MaintenancePayment) (o : LiabilityOrder) (c : Case) : Guard :=
  if p.gift != c.review.ref || p.key != c.need.key then
    fact paymentSource "Zahlung ist diesem Beschenkten und demselben Unterhaltsbedarf zuzuordnen" .unknown
  else
    let evidence := Guard.all [o.remainingClaim c,p.paid.seen c.review.asOf "Tatsächlich bewirkte Unterhaltszahlung" [paymentSource],
      proofOfCompleteReview paymentSource "Betrag dieser Zahlung ist für den herausgabegegenständlichen Unterhaltsbedarf anrechenbar"
        p.legallyCreditedForThisMaintenanceShortfall]
    if evidence.established then .all [evidence,
      .check s!"Zahlung deckt den für diesen Beschenkten geprüften Unterhaltsbetrag von {o.remaining c} Cent" (o.remaining c ≤ p.cents)]
    else evidence

inductive MaintenanceLink where
  | cashAnnuity760
  | nonCashAnnuity760 (interval : String)
  | pastMaintenance1613 (assessedDemandPeriod : String)
  | death1615 (donorDeath : Observation)
  deriving Repr

def MaintenanceLink.label : MaintenanceLink → String
  | .cashAnnuity760 => "§ 760 Absatz 1 und Absatz 2 bei einer Geldrente"
  | .nonCashAnnuity760 _ => "§ 760 bei der bewerteten anderen Rente"
  | .pastMaintenance1613 _ => "§ 1613 bei der Pflicht in der Vergangenheit"
  | .death1615 _ => "§ 1615 beim Tod des Schenkers"

structure LinkedMaintenanceReview where
  gift : GiftRef
  key : NeedRef
  testedAt : Moment
  target : MaintenanceLink
  correspondingScopeEstablished : Evidence := .unknown
  deriving Repr

def LinkedMaintenanceReview.applies (m : LinkedMaintenanceReview) (c : Case) : Guard :=
  if m.gift != c.review.ref || m.key != c.need.key || !sameTime m.testedAt c.review.asOf then
    fact referenceSource "Entsprechende Unterhaltsregel ist der beurteilten Verpflichtung und Zeit zugeordnet" .unknown
  else .all [
    c.gift.qualifies c.review, c.completed.boundToGift c.gift c.review referenceSource,
    proofOfCompleteReview referenceSource
      ("Die bezeichnete Unterhaltsregel ist in der konkreten Reichweite auf die Verpflichtung des Beschenkten bezogen · " ++ m.target.label)
      m.correspondingScopeEstablished,
    match m.target with
    | .cashAnnuity760 => .top
    | .nonCashAnnuity760 interval => .check "Sachgerechter Vorauszahlungsabschnitt dieser Rente ist bewertet" !interval.isEmpty
    | .pastMaintenance1613 period => .check "Zeitraum eines historischen Unterhaltsbedarfs ist bestimmt" !period.isEmpty
    | .death1615 death => death.seen c.review.asOf "Tod des Schenkers für diese Vorschrift belegt" [referenceSource]]

private def finding (id text : String) (c : Case) (sources : List String) (g : Guard) : Branch String :=
  ⟨"impoverished-donor-" ++ id,sources,c.review.ref.transaction ++ " · " ++ c.need.key.episode,
    text,g,if g.established then c.review.asOf.tick? else none⟩

def needRule (c : Case) : Branch String :=
  finding "established-maintenance-shortfall"
    s!"Nach Vollziehung verbleibt ein für diese Schenkung relevanter Unterhaltsfehlbetrag von {c.need.shortfall} Cent."
    c [needSource] c.baseline

def routeRule (c : Case) (o : LiabilityOrder) : Branch String :=
  finding "recovery-route-before-payment"
    s!"Für einen nach dem Unterhaltsbedarf, den Ausschlüssen und anderen Beschenkten verbleibenden Wert von {o.remaining c} Cent ist der bereicherungsrechtliche Herausgabeweg eröffnet."
    c [needSource] (o.remainingClaim c)

def paymentPowerRule (c : Case) (o : LiabilityOrder) : Branch String :=
  finding "payment-can-avert-return" "Der Beschenkte kann die geprüfte Herausgabe durch Zahlung des erforderlichen Unterhaltsbetrags abwenden."
    c [paymentSource] (o.remainingClaim c)

def paymentRule (c : Case) (o : LiabilityOrder) (p : MaintenancePayment) : Branch String :=
  finding "payment-actually-averts-return" "Die diesem Unterhaltsbedarf zugeordnete und vollständig deckende Zahlung wendet die geprüfte Herausgabe ab."
    c [paymentSource] (p.averts o c)

def referenceRule (c : Case) (m : LinkedMaintenanceReview) : Branch String :=
  finding "corresponding-maintenance-provision"
    (match m.target with
      | .cashAnnuity760 => "Die als Geldrente beurteilte Verpflichtung ist entsprechend § 760 für drei Monate im Voraus zu entrichten."
      | _ => "Die entsprechend anwendbare Unterhaltsregel ist für diesen Umfang zugeordnet · " ++ m.target.label)
    c [referenceSource] (m.applies c)

def laterRule (c : Case) (o : LiabilityOrder) : Branch String :=
  finding "later-liability-coverage"
    s!"Spätere Beschenkte decken {o.laterCovered} Cent desselben Fehlbetrags. Für den geprüften früher Beschenkten verbleiben höchstens {o.remaining c} Cent."
    c [orderSource] (.all [c.baseClaim,o.applies c,.check "Es gibt mindestens eine geprüfte weitere Schenkung" !o.later.isEmpty])

def selfCauseRule (c : Case) : Branch String :=
  finding "own-causation-excludes" "Die Rückforderung ist wegen vorsätzlicher oder grob fahrlässiger Herbeiführung der Bedürftigkeit ausgeschlossen."
    c [selfCauseSource] (.all [c.baseline,c.ownCauseExcludes])

def lapseRule (c : Case) : Branch String :=
  finding "ten-years-exclude" "Die Rückforderung ist ausgeschlossen, weil beim Eintritt der Bedürftigkeit zehn Jahre seit Leistung abgelaufen waren."
    c [timeSource,Deadlines.eventSource,Deadlines.monthsSource] (.all [c.baseline,c.yearsExclude])

def reserveRule (c : Case) : Branch String :=
  finding "safe-capacity-limits-return"
    s!"Der besondere Unterhaltsschutz des Beschenkten begrenzt den geprüften Herausgabeumfang auf höchstens {c.donee.safeCapacity} Cent."
    c [reserveSource] c.reserveLimits

namespace Examples

open GiftDefectLiability.Examples (day review freelyGiven)

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month date,0⟩
private def needKey : NeedRef := ⟨review.ref.donor,"Pflegebedarf A17"⟩
private def need : MaintenanceNeed := ⟨needKey,day 19,.occurred (day 13),.yes,95000,105000,.yes,
  [⟨review.ref.donor,"Alex",.formerSpouse,.yes,20000⟩],.yes⟩
private def transfer : CompletedGift := ⟨review.ref,.occurred (day 8),.yes,90000,.yes⟩
private def capacity : DoneeMeans := ⟨review.ref,needKey,day 19,90000,27000,10000,5000,.yes⟩
private def differentAmounts : DoneeMeans := {capacity with appropriateMaintenanceCents := 55000}
private def base : Case := ⟨review,freelyGiven,transfer,need,⟨needKey,day 19,.no,.no⟩,capacity⟩
private def solitary : LiabilityOrder := ⟨review.ref,needKey,day 19,[],.yes⟩
private def otherGift : GiftRef := {review.ref with transaction := "Schenkung J95",donee := "Mara"}
private def laterDonation : LaterLiability := ⟨review.ref,otherGift,needKey,.occurred (day 10),day 19,12500,.yes⟩
private def priority : LiabilityOrder := {solitary with later := [laterDonation]}
private def fullyPaid : MaintenancePayment := ⟨review.ref,needKey,.occurred (day 17),30000,.yes⟩
private def earlyGift : GiftAgreementAndForm.Transfer :=
  ⟨review.ref,.occurred (dated 2016 12 11),.yes,.yes,.yes,.no⟩
private def tenYears : Case :=
  { base with
    gift := .byAgreement earlyGift ⟨review.ref,.occurred (dated 2016 12 10),.yes⟩
    completed := {transfer with performance := earlyGift.effected}
    need := {need with onset := .occurred (day 12)} }
private def moneyLink : LinkedMaintenanceReview := ⟨review.ref,needKey,day 19,.cashAnnuity760,.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem needIncludesLegallyOwedMaintenanceAndPaymentHasItsOwnAct :
    need.shortfall = 30000 ∧ (needRule base).supported = true ∧
    (routeRule base solitary).supported = true ∧ (paymentPowerRule base solitary).supported = true ∧
    (paymentRule base solitary fullyPaid).supported = true ∧
    (paymentRule base solitary {fullyPaid with cents := 29999}).guard.established false = true ∧
    openBy (paymentRule base solitary {fullyPaid with paid := .unknown}).guard = true ∧
    openBy (needRule {base with need := {need with noOtherRelevantDutiesUnaccountedFor := .no}}).guard = true := by decide

theorem ownFaultAndCalendarHaveIndependentExclusionPaths :
    (lapseRule tenYears).supported = true ∧ (routeRule tenYears solitary).guard.established false = true ∧
    (lapseRule {tenYears with need := {need with onset := .occurred (day 11)}}).guard.established false = true ∧
    (routeRule {tenYears with need := {need with onset := .occurred (day 11)}} solitary).supported = true ∧
    (selfCauseRule {base with cause := {base.cause with intentionallyCausedOwnNeed := .yes}}).supported = true ∧
    (selfCauseRule {base with cause := {base.cause with throughGrossNegligenceCausedOwnNeed := .yes}}).supported = true ∧
    openBy (routeRule {base with need := {need with onset := .unknown}} solitary).guard = true := by decide

theorem missingLeapDayEndsThePeriodAtTheLastDayOfFebruary :
    tenYearBoundary (dated 2016 2 29).day = some (dated 2026 3 1).day := by decide

theorem orderedRecoveryDependsOnActualLaterLiabilityAndProtectedMeans :
    priority.remaining base = 17500 ∧ (laterRule base priority).supported = true ∧
    ({priority with later := [{laterDonation with assignedCents := 30000}]} : LiabilityOrder).remaining base = 0 ∧
    (routeRule base {priority with later := [{laterDonation with assignedCents := 30000}]}).guard.established false = true ∧
    openBy (routeRule base {priority with later := [{laterDonation with laterPerformance := transfer.performance}]}).guard = true ∧
    (reserveRule {base with donee := differentAmounts}).supported = true ∧
    (Case.recoverableBeforeOrder {base with donee := differentAmounts}) = 20000 ∧
    (routeRule {base with donee := {differentAmounts with appropriateMaintenanceCents := 75000}}
      solitary).guard.established false = true := by decide

theorem correspondingReferenceRequiresActualClassificationAndDeath :
    (referenceRule base moneyLink).supported = true ∧
    (referenceRule base {moneyLink with target := .pastMaintenance1613 "November 2026"}).supported = true ∧
    (referenceRule base {moneyLink with target := .death1615 (.occurred (day 18))}).supported = true ∧
    openBy (referenceRule base {moneyLink with target := .death1615 .unknown}).guard = true ∧
    openBy (referenceRule base {moneyLink with correspondingScopeEstablished := .unknown}).guard = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"VB-" ++ id,description,findings,review.asOf.tick?,[],
    ["Geldbeträge gelten für den konkret verglichenen Umfang. Bereicherungsrechtliche Herausgabeform, weitere Sonderausschlüsse und entsprechend anzuwendende Regeln werden gesondert beurteilt."]⟩

def cases : List PackageCase := [
  demo "UNTERHALTSLUECKE-UND-RUECKFORDERUNG" "Die Eigenmittel reichen für angemessenen Unterhalt und festgestellten Unterhalt für den früheren Ehegatten nicht. Der Schenker hat das Geschenk vollzogen."
    [needRule base,routeRule base solitary,paymentPowerRule base solitary],
  demo "BEDARFSBERECHNUNG-OFFEN" "Die Anhaltspunkte für weitere gesetzliche Unterhaltspflichten sind bisher nicht vollständig erhoben."
    [needRule {base with need := {need with noOtherRelevantDutiesUnaccountedFor := .no}}],
  demo "BEDARF-VOLLSTAENDIG-GEDECKT" "Alle geschuldeten Kosten sind festgestellt und durch Eigenmittel gedeckt."
    [needRule {base with need := {need with availableMeansCents := 125000}}],
  demo "ZAHLUNG-WENDET-HERAUSGABE-AB" "Der Beschenkte zahlt den rechtlich zugeordneten Unterhaltsbetrag vollständig."
    [paymentRule base solitary fullyPaid],
  demo "ZAHLUNG-EIN-CENT-WENIGER" "Die geprüfte Unterhaltszahlung bleibt einen Cent unter der vollen Deckung."
    [paymentRule base solitary {fullyPaid with cents := 29999}],
  demo "ANRECHNUNG-OFFEN" "Der Geldfluss ist bekannt. Ob derselbe Unterhaltsbedarf dadurch rechtlich gedeckt ist, bleibt offen."
    [paymentRule base solitary {fullyPaid with legallyCreditedForThisMaintenanceShortfall := .unknown}],
  demo "SPAETER-BESCHENKTER-TEILDECKUNG" "Von 300 Euro Fehlbetrag muss ein später Beschenkter 125 Euro tragen. Die Teilbeträge sind zeitlich und sachlich zugeordnet."
    [laterRule base priority,routeRule base priority],
  demo "SPAETER-BESCHENKTER-VOLLDECKUNG" "Der später Beschenkte deckt den gesamten Betrag. Die frühere Person bleibt ohne verbleibenden Herausgabeumfang."
    [laterRule base {priority with later := [{laterDonation with assignedCents := 30000}]},
      routeRule base {priority with later := [{laterDonation with assignedCents := 30000}]}],
  demo "REIHENFOLGE-OFFEN" "Für beide Leistungsbelege ist dieselbe Zeitmarke angegeben. Ein sicher späterer Vollzug ist nicht festgestellt."
    [routeRule base {priority with later := [{laterDonation with laterPerformance := transfer.performance}]}],
  demo "SELBST-VERURSACHT-VORSAETZLICH" "Der Schenker hat die konkrete Bedürftigkeit vorsätzlich herbeigeführt."
    [selfCauseRule {base with cause := {base.cause with intentionallyCausedOwnNeed := .yes}}],
  demo "SELBST-VERURSACHT-GROB-FAHRLAESSIG" "Die Akte stellt grob fahrlässige Herbeiführung genau derselben Bedürftigkeit fest."
    [selfCauseRule {base with cause := {base.cause with throughGrossNegligenceCausedOwnNeed := .yes}}],
  demo "ZEHN-JAHRE-GENAU-ABGELAUFEN" "Die rechtlich maßgebliche frühere Leistung und der Eintritt der Bedürftigkeit werden mit der gesetzlichen Zehnjahresgrenze verglichen."
    [lapseRule tenYears,routeRule tenYears solitary],
  demo "LETZTER-TAG-VOR-FRISTABLAUF" "Die Bedürftigkeit trat am letzten Tag der Zehnjahresfrist ein."
    [lapseRule {tenYears with need := {need with onset := .occurred (day 11)}},
     routeRule {tenYears with need := {need with onset := .occurred (day 11)}} solitary],
  demo "BEDARFSBEGINN-OFFEN" "Für den Bewertungszeitpunkt besteht Bedürftigkeit. Ihr rechtlich maßgeblicher Eintritt ist noch nicht ermittelt."
    [needRule {base with need := {need with onset := .unknown}},routeRule {base with need := {need with onset := .unknown}} solitary],
  demo "EIGENUNTERHALT-BESCHRAENKT-ANTEIL" "Geprüfte Eigenmittel und eigene Verpflichtungen des Beschenkten begrenzen die gefahrlose Herausgabe auf 200 Euro."
    [reserveRule {base with donee := differentAmounts},routeRule {base with donee := differentAmounts} solitary],
  demo "GELDRENTE-VORAUSZAHLUNG" "Die geprüfte Verpflichtung ist in diesem Umfang als Geldrente eingeordnet."
    [referenceRule base moneyLink],
  demo "UNTERHALT-FUER-DIE-VERGANGENHEIT" "Für den bezeichneten früheren Zeitraum ist die Unterhaltsschnittstelle des § 1613 geprüft."
    [referenceRule base {moneyLink with target := .pastMaintenance1613 "November 2026"}],
  demo "BEZUG-NACH-TOD" "Der Tod des Schenkers ist eingetreten. Die entsprechende Anwendung des § 1615 ist für diese Verpflichtung zugeordnet."
    [referenceRule base {moneyLink with target := .death1615 (.occurred (day 18))}],
  demo "BEZUG-NACH-TOD-OFFEN" "Ob der Schenker am maßgeblichen Prüfzeitpunkt gestorben ist, bleibt offen."
    [referenceRule base {moneyLink with target := .death1615 .unknown}]
]

end Examples

def package : Package := ⟨"gift-impoverishment-recovery","Bedürftigkeit und Ausschlüsse der Schenkungsrückforderung nach §§ 528 und 529 BGB",Examples.cases⟩

end GermanLegalLean.BGB.GiftImpoverishmentRecovery
