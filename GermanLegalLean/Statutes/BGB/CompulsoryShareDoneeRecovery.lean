import GermanLegalLean.Statutes.BGB.CompulsoryShareSupplementDefense

namespace GermanLegalLean.BGB.CompulsoryShareDoneeRecovery

open Std.Internal (Rat)
open CompulsoryShareBasics (fact gap emit positiveDifference)
open CompulsoryShareGiftSupplement (Position)
open CompulsoryShareSupplementDefense (Supplement)
open CompulsoryShareTestamentaryBurden (Account Appraisal)
open GiftAgreementAndForm (GiftRef)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)

abbrev recoverySource := "bgb.2329.1.1.donee-returns-the-gift-to-satisfy-the-shortfall-not-borne-by-the-heir"
abbrev soleSource := "bgb.2329.1.2.compulsory-claimant-who-is-sole-heir-can-recover-from-donee"
abbrev paymentSource := "bgb.2329.2.1.donee-may-avert-restitution-by-paying-the-missing-amount"
abbrev prioritySource := "bgb.2329.3.1.earlier-donee-only-liable-to-the-extent-the-later-donee-is-not-obliged"

private def least (a b : Rat) : Rat := if a ≤ b then a else b
private def earlier (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a

inductive ClaimAccess where
  | protectedHeir (verified : CompulsoryShareSupplementDefense.Review)
      (defenceLegallyOperativeForThisShortfall othersDoNotOweThisShortfall : Evidence)
  | otherReasons (stillOwedByAllHeirs : Appraisal) (legalAssessmentOfThisShortfall : Evidence)
  | soleHeir (heirIdentity : String) (actuallySoleHeirOfThisEstate : Evidence)
  | unknown | disputed

structure Claim where
  supplement : Supplement
  caseId : String
  account : Account
  access : ClaimAccess
  allPossiblyApplicableOtherCreditsAndCircumstancesReviewed : Evidence := .unknown

def Claim.holder (c : Claim) : String := c.supplement.assessment.claimant.beneficiary.id

def Claim.common (c : Claim) : Guard := .all [c.supplement.hasCompulsoryBasis,
  .check "Die konkret bezeichnete Pflichtteilsergänzung und die Rechtsnachfolge betreffen denselben Erbfall, Zeitpunkt und dieselbe Währung"
    (c.account.estate == c.supplement.assessment.claimant.key.estate && c.account.currency == c.supplement.assessment.inventory.currency &&
      c.supplement.assessment.claimant.estate.fallAt ≤ c.account.measuredAt &&
      c.account.measuredAt ≤ c.supplement.assessment.claimant.estate.asOf && !c.caseId.isEmpty),
  fact recoverySource "Andere eigene Schenkungen, ein hinterlassener Erbteil und etwaige Deckung wurden für genau diese Ergänzung geklärt"
    c.allPossiblyApplicableOtherCreditsAndCircumstancesReviewed]

private abbrev DateMark := Int × Nat
private abbrev Posting := GiftRef × String × Option DateMark × Option DateMark × Option Rat

private def momentMark (m : Moment) : DateMark := (m.day.toDaysSinceUNIXEpoch.val,m.second.val)

private def posting (p : Position) (s : Supplement) : Posting :=
  (p.gift.ref,p.gift.completed.event,p.gift.transfer.effected.when?.map momentMark,
    p.gift.completed.performance.when?.map momentMark,p.amount s.assessment)

private def samePostings (xs ys : List Posting) : Bool :=
  xs.length == ys.length && xs.all ys.contains && ys.all xs.contains

private def conflictsOnPerformance (p q : Position) : Bool :=
  p.gift.ref == q.gift.ref && p.gift.completed.event == q.gift.completed.event &&
    !p.gift.completed.event.isEmpty &&
    p.gift.completed.performance.when?.any (fun first =>
      q.gift.completed.performance.when?.any (fun second => momentMark first != momentMark second))

private def allPositions (s : Supplement) : List Position :=
  let third := s.giftLedgerBasis.giftsToOthers
  match s with
  | .apportioned r .. => third ++ r.own.map (·.position)
  | _ => third

private def inconsistentTransferHistory (a b : Supplement) : Bool :=
  (allPositions a).any fun p => (allPositions b).any (conflictsOnPerformance p ·)

private def sameComputation (a b : Supplement) : Bool :=
  a.assessment.claimant.key == b.assessment.claimant.key &&
    a.assessment.inventory.netAtDeath == b.assessment.inventory.netAtDeath &&
    a.assessment.quota.statutoryQuota a.assessment.claimant == b.assessment.quota.statutoryQuota b.assessment.claimant &&
    samePostings (a.giftLedgerBasis.giftsToOthers.map (posting · a)) (b.giftLedgerBasis.giftsToOthers.map (posting · b)) &&
    (match a,b with
     | .giftLedger _,.giftLedger _ => true
     | .retained first,.retained second =>
       first.retained.claim == second.retained.claim && first.retained.instrument == second.retained.instrument &&
         first.retained.clause == second.retained.clause && first.retained.actualShare == second.retained.actualShare
     | .apportioned first n _,.apportioned second m _ =>
       n == m && first.amounts.map (·.combinedRemaining) == second.amounts.map (·.combinedRemaining) &&
         samePostings (first.own.map (fun entry => posting entry.position a)) (second.own.map (fun entry => posting entry.position b))
     | _,_ => false)

def Claim.accessGuard (c : Claim) : Guard := match c.access with
  | .protectedHeir r operative otherwise => .all [r.bound,
      .check "Erbeneinrede und Ergänzung gehören derselben Person, Währung und demselben Bewertungszeitpunkt"
        (r.debt.debt.right.claimant.key == c.supplement.assessment.claimant.key && r.debt.debt.account == c.account),
      if inconsistentTransferHistory r.debt.calculation c.supplement then
        fact recoverySource "Die gezielt zusammengeführten Akten belegen denselben konkreten Schenkungsvollzug zu verschiedenen Zeitpunkten" .disputed
      else .check "Die konkret geprüfte Erbeneinrede betrifft dieselbe Pflichtteilsergänzung und denselben Umfang"
        (r.debt.calculation.amount == c.supplement.amount && sameComputation r.debt.calculation c.supplement),
      fact recoverySource "Bezogen auf den konkret verweigerbaren Ergänzungsteil ist die Einrede für den Erbenschuldner tatsächlich rechtlich wirksam"
        operative,
      fact recoverySource "Ob und in welchem Umfang andere Erben diesen genauen Fehlbetrag schulden, ist geprüft und für diesen Betrag ausgeschlossen"
        otherwise]
  | .otherReasons balance assessed => .all [balance.bound c.account c.caseId c.holder recoverySource,
      fact recoverySource "Alle für genau diese Ergänzung verpflichteten Erben und ihre tatsächlich verbleibende Verpflichtung sind rechtlich festgestellt"
        assessed,
      match c.supplement.amount with
      | some a => .check "Der verbleibende Teil der tatsächlich bestehenden Erbenverpflichtung überschreitet die konkrete Ergänzung nicht" (balance.value ≤ a)
      | none => gap recoverySource "Die für diese Betrachtung maßgebliche Gesamtergänzung ist ermittelt"]
  | .soleHeir who proof => .all [
      .check "Der als Alleinerbe ermittelte Beteiligte ist der konkret Pflichtteilsberechtigte" (who == c.holder),
      fact soleSource "Die Person ist nach der rechtlich beurteilten Erbfolge alleiniger Erbe in genau diesem Erbfall" proof]
  | .unknown => gap recoverySource "Fehlende Verpflichtung der Erben oder konkrete Alleinerbenstellung ist für diese Ergänzung geprüft"
  | .disputed => fact recoverySource "Verbleibende Verpflichtung der Erben oder konkretes Alleinerbrecht ist streitig" .disputed

def Claim.shortfall (c : Claim) : Option Rat := do
  if !c.common.established || !c.accessGuard.established then none else
    let supplement ← c.supplement.amount
    match c.access with
    | .protectedHeir r .. => r.refusable
    | .otherReasons owed _ => some (positiveDifference supplement owed.value)
    | .soleHeir .. => some supplement
    | _ => none

def Claim.positiveShortfall (c : Claim) : Guard := .all [c.common,c.accessGuard,
  c.shortfall.elim (gap recoverySource "Der konkret wegen fehlender Erbenverpflichtung nicht getragene Teil ist beziffert")
    (fun v => .check "Der nach tatsächlich ermittelter Erbenverpflichtung verbleibende Betrag ist positiv" (0 < v))]

inductive ReturnForm where
  | giftInKind (stillAvailableAsThisLegallyRecoverableGift : Evidence)
  | substituteAsset (item : String) (legallySurrogatedAndRecoverable : Evidence)
  | substituteValue (returnUnavailableAndValueLiabilityApplies : Evidence)
  | eliminated (noApplicableRemainingOrEnlargedEnrichment : Evidence)
  | unknown | disputed
  deriving Repr

structure Remedy where
  gift : GiftRef
  completeReturnCase : String
  form : ReturnForm
  currentCover : Appraisal
  valuedExtentOfEnrichmentAfterApplicableDefences : Evidence := .unknown
  deriving Repr

def Remedy.bound (r : Remedy) (p : Position) (c : Claim) : Guard := .all [
  .check "Bereicherungsrechtlich geprüfter Herausgabegegenstand ist genau dieser Schenkung und diesem Empfänger zugeordnet"
    (r.gift == p.gift.ref && !r.completeReturnCase.isEmpty),
  r.currentCover.bound c.account r.completeReturnCase p.gift.ref.donee recoverySource,
  fact recoverySource "Deckungswert und im Einzelfall anwendbare Regeln über Bereicherung, Surrogate oder Wegfall sind geprüft"
    r.valuedExtentOfEnrichmentAfterApplicableDefences,
  match r.form with
  | .giftInKind available => fact recoverySource "Der zugewendete Gegenstand ist im konkret geprüften Umfang herausgebbar" available
  | .substituteAsset item verified => .all [
      .check "Ersatzgegenstand oder Ertrag aus dieser Schenkung ist bezeichnet" !item.isEmpty,
      fact recoverySource "Dieser Ersatzgegenstand unterliegt bezogen auf die konkrete Schenkung der Herausgabe" verified]
  | .substituteValue verified => fact recoverySource "Rückgabe in Natur scheidet aus; im rechtlich geprüften Umfang ist Wertersatz geschuldet" verified
  | .eliminated .yes => .bottom
  | .eliminated .disputed | .disputed => fact recoverySource "Herausgabepflicht und anwendbare Bereicherungsfolgen sind im konkreten Ausschnitt streitig" .disputed
  | _ => gap recoverySource "Herausgabe in Natur, rechtlicher Wertersatz oder Wegfall der Bereicherung sind für diese Schenkung geprüft"]

def Remedy.task (r : Remedy) (subject : String) : String := match r.form with
  | .giftInKind _ => "Herausgabe der zugewendeten Sache " ++ subject
  | .substituteAsset replacement _ => "Herausgabe des Ersatzgegenstands " ++ replacement
  | .substituteValue _ => "Wertersatz für " ++ subject
  | .eliminated _ | .unknown | .disputed => "Bereicherungsrechtliche Prüfung zu " ++ subject

structure LaterDonee where
  earlierGift : GiftRef
  later : Position
  cashShortfall : String
  valueOfNetObligation : Appraisal
  legallyDueForThisSameDeficiency : Evidence := .unknown
  deriving Repr

def LaterDonee.sameGiftInLedger (p : Position) (c : Claim) : Bool :=
  (c.supplement.giftLedgerBasis.giftsToOthers).any (fun registered => posting registered c.supplement == posting p c.supplement)

def LaterDonee.giftMatches (p : Position) (c : Claim) (src : String) : Guard :=
  if c.supplement.giftLedgerBasis.giftsToOthers.any (conflictsOnPerformance p ·) then
    fact src "Dieselbe zugeordnete Schenkung trägt zwei bestätigte Vollzugszeiten für dasselbe Ereignis" .disputed
  else .check "Geschenk, Leistungsakt und maßgebliche Zeitpunkte stimmen mit der konkret erfassten Position überein" (sameGiftInLedger p c)

def LaterDonee.qualifies (f : LaterDonee) (p : Position) (c : Claim) : Guard := .all [
  .check "Die Rangprüfung betrifft dieselbe frühere Schenkung und denselben gegenwärtigen Pflichtteilsfehlbetrag"
    (f.earlierGift == p.gift.ref && f.cashShortfall == c.caseId && f.later.gift.ref.donee != p.gift.ref.donee),
  giftMatches f.later c prioritySource,
  (match f.later.amount c.supplement.assessment with
   | some value => .check "Die für die Rangregel relevante spätere Schenkung ist in derselben Ergänzung positiv berücksichtigt" (0 < value)
   | none => gap prioritySource "Berücksichtigungsfähiger Wert der späteren Schenkung ist rechtlich geprüft"),
  (match p.gift.transfer.effected.when?,f.later.gift.transfer.effected.when? with
   | some a,some b => if a.noLaterThan b && b.noLaterThan a then gap prioritySource "Rechtlich erhebliche Reihenfolge der beiden Schenkungen ist bei gleicher Zeitmarke festgestellt"
      else .check "Der Vergleichsempfänger ist mit seiner konkret zugeordneten Schenkung später beschenkt worden" (earlier a b)
   | _,_ => gap prioritySource "Die rechtlich einschlägigen Schenkungszeitpunkte sind genau diesen beiden Zuwendungen zugeordnet"),
  f.valueOfNetObligation.bound c.account c.caseId f.later.gift.ref.donee prioritySource,
  fact prioritySource "Dieser Betrag ist vom später Beschenkten zur Deckung genau desselben Fehlbetrags rechtlich geschuldet"
    f.legallyDueForThisSameDeficiency]

structure Review where
  claim : Claim
  gift : Position
  remedy : Remedy
  laterObligations : List LaterDonee := []
  allLaterPartiesAndOverlappingAmountsAccountedFor : Evidence := .unknown

def Review.priority (r : Review) : Guard :=
  let keys := r.laterObligations.map (·.later.gift.ref.transaction)
  .all [
    if keys.length == keys.eraseDups.length then .top
    else fact prioritySource "Dieselbe spätere Schenkung ist in der Rangakte mehrfach berücksichtigt" .disputed,
    fact prioritySource "Die Verpflichtungen aller rechtlich später Beschenkten sind für denselben Fehlbetrag vollständig und überschneidungsfrei geprüft"
      r.allLaterPartiesAndOverlappingAmountsAccountedFor,
    .all (r.laterObligations.map (·.qualifies r.gift r.claim)),
    match r.claim.shortfall with
    | some missing =>
      if r.laterObligations.foldl (fun n l => n + l.valueOfNetObligation.value) 0 ≤ missing then .top
      else fact prioritySource "Die als überschneidungsfrei zugeordneten späteren Verpflichtungen übersteigen denselben gesamten Fehlbetrag" .disputed
    | none => gap prioritySource "Maßgeblicher Fehlbetrag für die Abgrenzung späterer Verpflichtungen ist beziffert"]

def Review.giftEligibleForThisCalculation (r : Review) : Guard := .all [
  .check "Herausgabeverlangen betrifft genau einen rechtlich berücksichtigten Dritten und dessen konkret qualifizierte Schenkung"
    (r.gift.gift.ref.donee != r.claim.holder),
  LaterDonee.giftMatches r.gift r.claim recoverySource,
  r.gift.status r.claim.supplement.assessment,
  match r.gift.amount r.claim.supplement.assessment with
  | some v => .check "Die konkrete Schenkung ist für diese Ergänzung mit einem positiven Betrag berücksichtigt" (0 < v)
  | none => gap recoverySource "Der rechtlich zugeordnete Schenkungswert für die konkrete Ergänzung ist ermittelt"]

def Review.bound (r : Review) : Guard := .all [r.claim.positiveShortfall,
  r.giftEligibleForThisCalculation,r.remedy.bound r.gift r.claim,r.priority]

def Review.afterLaterParties (r : Review) : Option Rat := do
  if !r.priority.established then none else
    let missing ← r.claim.shortfall
    let later := r.laterObligations.foldl (fun n l => n + l.valueOfNetObligation.value) 0
    pure (positiveDifference missing later)

def Review.maximumRecovery (r : Review) : Option Rat := do
  if !r.bound.established then none else
    let residual ← r.afterLaterParties
    pure (least residual r.remedy.currentCover.value)

def Review.entitled (r : Review) : Guard := .all [r.bound,
  r.maximumRecovery.elim (gap recoverySource "Vom konkret Beschenkten zur Bedarfsdeckung herauszugebender Umfang ist ermittelt")
    (fun v => .check "Im entfallenen oder bei Erben nicht geschuldeten Umfang verbleibt eine positive Herausgabeposition" (0 < v))]

structure Payment where
  claim : String
  gift : GiftRef
  payer : String
  receiver : String
  paid : Occurrence
  assigned : Appraisal
  legallyReceivedToSatisfyThisExactDeficiency : Evidence := .unknown

def Payment.averts (p : Payment) (r : Review) : Guard := .all [r.entitled,
  .check "Die tatsächliche Zahlung erfolgt für genau dieselbe Herausgabeposition vom konkret Beschenkten an den Pflichtteilsberechtigten"
    (p.claim == r.claim.caseId && p.gift == r.gift.gift.ref && p.payer == r.gift.gift.ref.donee && p.receiver == r.claim.holder &&
      !p.paid.name.isEmpty && r.claim.supplement.assessment.claimant.estate.fallAt ≤ p.paid.atTime),
  p.paid.observed r.claim.account.measuredAt "Die zur Abwendung behauptete Geldzahlung ist tatsächlich erfolgt" [paymentSource],
  if p.paid.established == .yes && p.paid.name == r.gift.gift.completed.event &&
      (r.gift.gift.completed.performance.when?.bind (·.tick?)).any (· != p.paid.atTime) then
    fact paymentSource "Zahlung zur Abwendung und ursprüngliche Schenkungsleistung tragen dieselbe Ereigniskennung mit unterschiedlichen Zeitpunkten" .disputed
  else .top,
  p.assigned.bound r.claim.account p.claim p.receiver paymentSource,
  (match r.afterLaterParties with
   | some residual => .check "Die zugegangene Zahlung deckt den nach der Rangprüfung fehlenden konkreten Betrag" (residual ≤ p.assigned.value)
   | none => gap paymentSource "Der zur Abwendung zu begleichende konkret noch fehlende Betrag ist geprüft"),
  fact paymentSource "Gerade diese Zahlung ist zweckgerichtet und für den konkret fehlenden Betrag rechtlich wirksam" p.legallyReceivedToSatisfyThisExactDeficiency]

def Review.recoveryAfterPayment (r : Review) (p : Payment) : Guard :=
  .all [r.entitled,.deny (p.averts r)]

def Review.findings (r : Review) (paid : Option Payment := none) : List (Branch String) :=
  let task := r.remedy.task r.gift.gift.ref.subject
  let subject := r.claim.holder ++ " · " ++ r.gift.gift.ref.donee ++ " · " ++ task ++ " · " ++ r.claim.caseId
  let t := some r.claim.account.measuredAt
  let source := match r.claim.access with | .soleHeir .. => soleSource | _ => recoverySource
  [emit "2329-gift-recovery-for-missing-compulsory-supplement" subject
     (r.maximumRecovery.elim "Der bezeichnete Beschenkte kann aufgrund der konkret ermittelten Fehlbetragslage auf Herausgabe in Anspruch genommen werden."
       (fun amount => s!"{task} dient der Befriedigung des Fehlbetrags bis {amount} kleinere Währungseinheiten ({r.claim.account.currency}) vor einer gesondert geprüften Zahlung zur Abwendung."))
     source r.entitled t,
   emit "2329-payment-option-is-available-for-the-missing-amount" subject
     "Der Beschenkte darf die konkret geschuldete Herausgabe durch Zahlung des fehlenden Betrags abwenden."
     paymentSource r.entitled t,
   emit "2329-the-actual-payment-has-averted-the-specific-gift-recovery" subject
     "Die für die genaue Herausgabeposition nachgewiesene Zahlung wendet die Herausgabe in diesem Umfang ab."
     paymentSource (paid.elim (gap paymentSource "Wirksam erfolgte Zahlung zur Abwendung dieser Herausgabe ist festgestellt") (·.averts r))
     (paid.map (·.paid.atTime)),
   emit "2329-earlier-donee-is-exposed-only-to-the-remainder-after-later-donees" subject
     (r.afterLaterParties.elim "Die Verpflichtung späterer Beschenkter begrenzt die Inanspruchnahme des früher Beschenkten."
       (fun amount => s!"Nach Berücksichtigung der gesetzlich vorrangigen späteren Beschenkten bleiben {amount} kleinere Währungseinheiten ({r.claim.account.currency}) ungedeckt."))
     prioritySource (.all [r.claim.positiveShortfall,r.giftEligibleForThisCalculation,r.priority,
       .check "Die konkrete Rangakte weist wenigstens einen tatsächlich später Beschenkten aus" (!r.laterObligations.isEmpty)]) t] ++
  (paid.toList.map fun payment =>
    emit "2329-recovery-remains-available-after-the-concrete-payment-check" subject
      "Der Herausgabegrund bleibt nach Bewertung der konkret eingegebenen Zahlung im geprüften Umfang geltend zu machen."
      paymentSource (r.recoveryAfterPayment payment) t)

namespace Examples

open CompulsoryShareGiftSupplement.Examples (ordinaryLedger claimant fresh day position probate)
open CompulsoryShareSupplementDefense.Examples (account appraise reviewed)

private def deficiencyId := "Ergänzungsfehlbetrag B19"
private def assetId := "Herausgabe der konkreten Schenkung J19"
private def payable : Claim := ⟨.giftLedger ordinaryLedger,deficiencyId,account,.protectedHeir reviewed .yes .yes,.yes⟩
private def restoreGift : Remedy := ⟨fresh.gift.ref,assetId,.giftInKind .yes,
  appraise assetId fresh.gift.ref.donee 140000,.yes⟩
private def recovery : Review := ⟨payable,fresh,restoreGift,[],.yes⟩
private def sole : Review := {recovery with claim.access := .soleHeir claimant.beneficiary.id .yes}
private def fullyOwed : Review := {
  recovery with claim.access := .otherReasons (appraise deficiencyId claimant.beneficiary.id 100000) .yes }
private def payment : Payment :=
  ⟨deficiencyId,fresh.gift.ref,fresh.gift.ref.donee,claimant.beneficiary.id,
    ⟨"Zahlung zur Abwendung P55",probate.asOf,.yes⟩,appraise deficiencyId claimant.beneficiary.id 75000,.yes⟩
private def later := position "Spätere Schenkung L33" "Emil" (day 2025 10 1) 200000 200000
private def ranking : LaterDonee :=
  ⟨fresh.gift.ref,later,deficiencyId,appraise deficiencyId later.gift.ref.donee 40000,.yes⟩
private def priorityReview : Review := {
  recovery with
  claim.supplement := .giftLedger {ordinaryLedger with giftsToOthers := [fresh,later]}
  claim.access := .otherReasons (appraise deficiencyId claimant.beneficiary.id 50000) .yes
  laterObligations := [ranking] }
private def sameTimeGift := position "Spätere Schenkung L33" "Emil" (day 2025 7 1) 200000 200000
private def orderOpen : Review := {
  priorityReview with
  claim.supplement := .giftLedger {ordinaryLedger with giftsToOthers := [fresh,sameTimeGift]}
  laterObligations := [{ranking with later := sameTimeGift}] }
private def shifted : Position := {fresh with gift.completed.performance := .occurred (day 2025 7 2)}
private def unrelatedCompletion : Review := {recovery with gift := shifted}
private def unrelatedDefenceCalculation : Review := {
  recovery with claim.supplement := .giftLedger {ordinaryLedger with giftsToOthers := [shifted]}
}
private def exemptPrior : Position := {fresh with gift.exception := .moralDuty .yes}
private def rankingInapplicable : Review := {
  priorityReview with
  gift := exemptPrior
  claim.supplement := .giftLedger {ordinaryLedger with giftsToOthers := [exemptPrior,later]}
  claim.access := .otherReasons (appraise deficiencyId claimant.beneficiary.id 5000) .yes
}
private def surrogate : Review :=
  {recovery with remedy.form := .substituteAsset "Konkret zugeordnete Versicherungsleistung P33" .yes}
private def valueReplacement : Review := {recovery with remedy.form := .substituteValue .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 70000000
set_option maxRecDepth 20000

theorem verified_heir_shortfall_or_actual_sole_heirship_grounds_only_the_bound_donees_recovery :
    recovery.maximumRecovery == some 75000 && recovery.entitled.established &&
    sole.maximumRecovery == some 100000 && sole.entitled.established &&
    fullyOwed.entitled.established false &&
    ({recovery with remedy.form := .eliminated .yes}.entitled).established false &&
    ({recovery with remedy.gift.donee := "Anderer Beschenkter"}.entitled).established false &&
    disputed unrelatedCompletion.entitled && disputed unrelatedDefenceCalculation.entitled &&
    surrogate.entitled.established && valueReplacement.entitled.established &&
    (surrogate.findings.head?.map (·.outcome)) != (recovery.findings.head?.map (·.outcome)) &&
    (surrogate.findings.head?.map (·.outcome)) != (valueReplacement.findings.head?.map (·.outcome)) &&
    openGuard ({recovery with claim.access := .protectedHeir reviewed .unknown .yes}.entitled) := by decide

theorem complete_payment_of_the_same_deficiency_disposes_of_that_recovery_but_not_an_unrelated_payment :
    (payment.averts recovery).established &&
    (recovery.recoveryAfterPayment payment).established false &&
    ({payment with assigned.value := 70000}.averts recovery).established false &&
    (recovery.recoveryAfterPayment {payment with receiver := "Fremde Zahlungsempfängerin"}).established &&
    openGuard ({payment with legallyReceivedToSatisfyThisExactDeficiency := .unknown}.averts recovery) := by decide

theorem the_recorded_later_obligation_limits_the_earlier_donee_only_by_that_amount :
    priorityReview.claim.shortfall == some 100000 &&
    priorityReview.afterLaterParties == some 60000 && priorityReview.maximumRecovery == some 60000 &&
    ({priorityReview with laterObligations := [{ranking with valueOfNetObligation.value := 100000}]}.maximumRecovery) == some 0 &&
    openGuard orderOpen.entitled &&
    (rankingInapplicable.findings.find? (·.id == "2329-earlier-donee-is-exposed-only-to-the-remainder-after-later-donees")).any
      (fun row => row.guard.established false) &&
    openGuard ({priorityReview with allLaterPartiesAndOverlappingAmountsAccountedFor := .unknown}.entitled) &&
    ({priorityReview with laterObligations := [{ranking with cashShortfall := "Früherer anderer Befriedigungsanspruch"}]}.entitled).established false := by decide

private def row (id description : String) (outcomes : List (Branch String)) : PackageCase :=
  ⟨"CPDR-" ++ id,description,outcomes,some probate.asOf,[],
    ["Der rechtlich bewertete Fehlbetrag, das konkrete Geschenk, die Reihenfolge der Beschenkten und eine nachweisliche Zahlung sind einzelne Zustände."]
  ⟩

def cases : List PackageCase := [
  row "HEIRS-LAWFULLY-DO-NOT-COVER-PORTION" "Der Anspruchstellerin fehlen nach der konkret ausgeübten und wirksamen Einrede der Erbin 75000 Cent. Der bezeichnete Beschenkte kann das konkret festgestellte Geschenk zur Deckung herausgeben."
    recovery.findings,
  row "CLAIMANT-IS-SOLE-HEIR" "Anna ist in diesem Prüfzweig tatsächlich alleinige Erbin. Der Ergänzungsbetrag ist als eigener aus den Geschenken berechneter Betrag ermittelt."
    sole.findings,
  row "NO-SHORTFALL-FROM-HEIRS" "Die verbleibende Verpflichtung der Erben deckt die gesamte Ergänzung. Eine wirtschaftliche Nichtzahlung wird daraus nicht als fehlende Verpflichtung abgeleitet."
    fullyOwed.findings,
  row "NO-RELEVANT-REMAINING-ENRICHMENT" "Es ist gesondert rechtlich festgestellt, dass weder verbleibende Bereicherung noch eine für diese Sache weitergehende Haftung besteht."
    ({recovery with remedy.form := .eliminated .yes}.findings),
  row "SPECIFIC-SURROGATE-FOR-THE-GIFT" "Der ursprünglich zugewendete Gegenstand ist durch eine genau ermittelte Versicherungsleistung ersetzt. Die Herausgabe dieses Surrogats ist im konkreten bereicherungsrechtlichen Ausschnitt geprüft."
    surrogate.findings,
  row "VALUE-INSTEAD-OF-RETURN-IN-KIND" "Der ursprüngliche Gegenstand kann nicht mehr in Natur herausgegeben werden. Die konkret zugeordnete Wertersatzpflicht ist festgestellt."
    valueReplacement.findings,
  row "GIFT-COMPLETION-COLLISION" "Für dieselbe Schenkungsleistung stehen sich zwei positiv belegte Vollzugszeiten der identischen Ereigniskennung gegenüber."
    unrelatedCompletion.findings,
  row "DIFFERENT-COMPLETION-IN-THE-HEIR-CLAIM-FILE" "Der unter gleicher Kennung beobachtete Vollzug der Schenkung enthält in der zugeordneten Erbeneinrede und in der Herausgabeakte zwei bestätigte verschiedene Zeitpunkte."
    unrelatedDefenceCalculation.findings,
  row "ACTUAL-PAYMENT-AVERTS-RECOVERY" "Die Beschenkte zahlt nachweislich den nach Höhe, Zweck und Adressat genau zugeordneten Fehlbetrag von 75000 Cent."
    (recovery.findings (some payment)),
  row "PAYMENT-TO-A-DIFFERENT-PERSON-DOES-NOT-AVERT" "Die ausgewiesene Zahlung erreicht eine nicht für diesen Anspruch berechtigte Person. Der Herausgabegrund bleibt im geprüften Umfang geltend zu machen."
    (recovery.findings (some {payment with receiver := "Fremde Zahlungsempfängerin"})),
  row "EARLIER-DONEE-ONLY-PAYS-REMAINDER" "Nach Feststellung der Erbenverpflichtung fehlen 100000 Cent. Hiervon schuldet der später Beschenkte 40000 Cent. Für die frühere Schenkung bleiben bis zu 60000 Cent."
    priorityReview.findings,
  row "LATER-DONEE-COVERS-ENTIRE-DEFICIENCY" "Der konkret später Beschenkte ist zur Deckung des gesamten Fehlbetrags verpflichtet."
    ({priorityReview with laterObligations := [{ranking with valueOfNetObligation.value := 100000}]}.findings),
  row "GIFT-ORDER-OPEN-AT-THE-SAME-TIME-MARK" "Für die beiden nachweislichen Schenkungen ist dieselbe Zeitmarke festgehalten. Welche Schenkung vorausging, bleibt offen."
    orderOpen.findings,
  row "EXCLUDED-EARLIER-GIFT-HAS-NO-PRIORITY-EFFECT" "Die frühere Schenkung entspricht nachweislich einer sittlichen Pflicht. Die Verpflichtung des später Beschenkten wird für die Ergänzung separat bewertet."
    rankingInapplicable.findings,
  row "OTHER-LATER-OBLIGATIONS-STILL-OPEN" "Die Reihenfolge der konkret bekannten Schenkungen ist festgestellt. Ob alle späteren Verpflichtungen denselben Fehlbetrag vollständig berücksichtigen, bleibt offen."
    ({priorityReview with allLaterPartiesAndOverlappingAmountsAccountedFor := .unknown}.findings)]

end Examples

def package : Package := ⟨"compulsory-share-donee-recovery",
  "Herausgabe durch den Beschenkten und Abwendung durch Zahlung nach § 2329 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareDoneeRecovery
