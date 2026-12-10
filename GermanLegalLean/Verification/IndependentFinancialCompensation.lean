import GermanLegalLean.Statutes.BGB.FinancialWithdrawalCompensation

namespace GermanLegalLean.Verification.IndependentFinancialCompensation

open GermanLegalLean GermanLegalLean.BGB
open FinancialWithdrawalCompensation
open WithdrawalCompensationBasis (PreciseCents)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open ConsumerWithdrawalBasics (PerformanceReceipt)
open LoanObligations (LoanRef)
open Std.Time

private def d (month : Month.Ordinal) (day : Day.Ordinal) (year : Int := 2026) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
private def tick (datePoint : Moment) : Tick := datePoint.tick?.getD 0
private def event (name : String) (datePoint : Moment) : Occurrence := ⟨name,tick datePoint,.yes⟩

private def loanKey : LoanRef := ⟨"F-109","Linde Weiterbildung KG","Ilse Merz"⟩
private def commonRef : WithdrawalCompensationBasis.Identifiers :=
  ⟨loanKey.loan,loanKey.borrower,loanKey.lender⟩
private def asOf := d 12 30
private def notice := event "Widerruf F-109 Kennung D7" (d 12 1)
private def access := event "Rechtlicher Zugang D9" (d 12 7)
private def original (datePoint : Moment) := event "Verbrauchererklärung Nr. 65" datePoint
private def scopeAt (datePoint : Moment) (lending : Evidence) : ConsumerLoanScope.Context :=
  ⟨loanKey,datePoint,asOf,.concluded,.given .yes,.given .yes,lending,.yes,.yes⟩

private def contextAt (datePoint : Moment) : WithdrawalCompensationBasis.Context := {
  withdrawal := ⟨⟨loanKey.loan,loanKey.borrower,loanKey.lender,tick datePoint,.yes,.yes,
    .given .yes,.given .yes,.yes⟩,tick asOf,original datePoint,.yes⟩
  sales := {
    faceAtConclusion := ⟨none,.yes⟩
    distanceAtConclusion := ⟨some ⟨original datePoint,.business,.email,.yes⟩,.yes⟩
    consumerOffer := ⟨none,.yes⟩, precedingApproach := ⟨none,.yes⟩, trip := ⟨none,.yes⟩
    negotiationsExhaustive := .yes, organisedDistanceSalesOrService := .yes }
  exercise := .externallyAssessed
    ⟨commonRef,(original datePoint).name,notice,"Gesetzlicher Widerruf des geprüften Vertrags",.yes,.found access.atTime⟩ }

private def classifiedAid (datePoint : Moment) : ConsumerFinancingAidScope.Facts := {
  context := scopeAt datePoint .no
  kind := .deferral .yes
  chargedForAid := .yes
  security := .absent .yes, landPurpose := .absent .yes, priorClaim := .absent .yes
  debitCard := .absent .yes, merchant := .absent .yes
  pledge := .absent .yes, employer := .absent .yes, publicInterest := .absent .yes, court := .absent .yes }
private def funding (datePoint : Moment) : FinancialWithdrawalCompensation.Case :=
  ⟨contextAt datePoint,.outside,.absent .yes,.recorded (classifiedAid datePoint),.yes⟩
private def excepted : FinancialWithdrawalCompensation.Case :=
  {funding (d 11 20) with
    aid := .recorded {classifiedAid (d 11 20) with
      pledge := .recorded ⟨loanKey,"Hinterlegtes handliches Pfandstück PS",.yes,.yes,.yes⟩}}
private def independentService : FinancialWithdrawalCompensation.Case :=
  ⟨contextAt (d 11 20),.banking,.absent .yes,.absent .yes,.yes⟩

private def course := "Finanzierte Sprachstunden F-109"
private def warned := event "Vorgelegte Wertersatzbelehrung W-32" (d 11 18)
private def declaredConsent := event "Ausdrücklich gebilligter Leistungsbeginn Z-25" (d 11 21)
private def actual (name : String) (kind : Product) : Supplied :=
  ⟨⟨commonRef,name,event "Tatsächlicher Beginn S1" (d 11 22),event "Teil erbracht S9" (d 11 28),.yes,.unknown⟩,
    kind,
    ⟨commonRef,name,"Vorvertragliche Aufklärung F109-A",warned,.yes,.yes,.unknown⟩,
    ⟨commonRef,name,declaredConsent,.yes,.unknown,{}⟩⟩
private def teaching := actual course (.renderedFinancialService .yes)
private def download := actual "Zugeordnete nichtkörperliche Übungsdatei D11" (.digitalContentWithoutPhysicalMedium .yes)
private def lendingDisclosures : FinancialDisclosures :=
  ⟨commonRef,course,"Vertragsunterlagen F109-B",event "Vertragsangaben erhalten F109-B2" (d 11 20),.yes,.yes,.yes,.no,.yes,.unknown⟩
private def cost : Appraisal := ⟨
  ⟨commonRef,course,.found 2,.found 10,.yes⟩,.fixed (.found 60000),.no,.found 9700,.yes⟩

private def exerciseProfiles (profile : CrossReferenceReading) (contents : FinancialDisclosures := lendingDisclosures)
    : CompensationRoute := .corresponding profile contents

private def goods : NonFinancialWithdrawalCompensation.GoodsLoss := ⟨
  commonRef,"Finanziertes Vorführgerät B8",event "Gerät angekommen" (d 11 23),event "Werkzeugschaden außerhalb der Prüfung" (d 11 24),
  .yes,.yes,.yes,⟨commonRef,"Vorvertragliches Merkblatt F109-W",warned,.yes,.yes,.unknown,.unknown⟩,
  .found 10000,.found 8800,.yes⟩
private def returnToBusiness : ReturnClock := ⟨.business,d 12 7,.calendarEnd .yes,
  some ⟨commonRef,notice.name,access,.yes⟩,.unknown⟩
private def returnToConsumer : ReturnClock := ⟨.consumer,d 12 1,.calendarEnd .yes,none,.unknown⟩
private def moneyReceived : PerformanceReceipt :=
  ⟨loanKey.loan,"Teilzahlung R-18",loanKey.lender,loanKey.borrower,event "Bestätigte Zahlung" (d 11 28),.yes,.no⟩
private def wordReceived : PerformanceReceipt :=
  ⟨loanKey.loan,"Anders empfangene Leistung",loanKey.borrower,loanKey.lender,event "Bestätigte Leistung" (d 11 28),.yes,.no⟩

private def loan : ConsumerLoanScope.Facts :=
  ⟨scopeAt (d 11 20) .yes,.yes,.absent .yes,.absent .yes,.absent .yes,.absent .yes,.absent .yes,
    .absent .yes,⟨none,.yes⟩,.absent .yes⟩
private def secured : ConsumerLoanScope.Facts := {loan with
  security := .recorded ⟨loanKey,"Grundschuld R109",.groundLien,.yes⟩}
private def generalCredit : FinancialWithdrawalCompensation.Case :=
  ⟨contextAt (d 11 20),.credit,.recorded loan,.absent .yes,.yes⟩
private def homeCredit : FinancialWithdrawalCompensation.Case := {generalCredit with loan := .recorded secured}
private def disbursed := event "Auszahlung tatsächlich erfolgt" (d 11 21)
private def repaid := event "Gutschrift der Rückzahlung" (d 12 21)
private def interest : Interest :=
  ⟨commonRef,disbursed,repaid,.yes,.found 300000,.found 500,.found 360,.found 30,.yes⟩
private def lesser : MortgageUse :=
  .measured ⟨commonRef,disbursed.name,repaid.name,.found 800,.yes⟩
private def expense : PublicExpense :=
  ⟨commonRef,"Öffentliches Register Beleg R90",event "Zahlung der Gebühr R91" (d 11 19),.found 1200,.yes,.yes,.no⟩

private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 24000
set_option maxHeartbeats 63000000

theorem the_documented_printed_number_does_not_by_itself_award_the_hypothetical_price :
    (lendingDisclosures.recordedNr7 (funding (d 11 20))).established &&
    opened (teaching.owed (funding (d 11 20)) (exerciseProfiles .unresolvedNumber)) &&
    (cost.agreed teaching (funding (d 11 20)) (exerciseProfiles .onlyWithdrawalRelatedLiteral)).2 ==
      some (PreciseCents.ofNat 12000) &&
    (teaching.owed (funding (d 11 20)) (exerciseProfiles .readingNumber17)).established false &&
    (teaching.owed (funding (d 11 20)) (exerciseProfiles .readingNumber17
      {lendingDisclosures with includesExistenceOfRightOfSection6OneNumber17 := .yes})).established &&
    (teaching.owed (funding (d 11 20)) (exerciseProfiles .onlyWithdrawalRelatedLiteral
      {lendingDisclosures with includesWithdrawalProcedureOfSection6Two := .no})).established false :=
  by decide +kernel

theorem the_old_financing_remains_outside_even_with_complete_substantive_positive_records :
    (funding (d 11 20)).otherAid.established &&
    (funding (d 11 19)).otherAid.established false &&
    (teaching.warningGiven (funding (d 11 19))).established &&
    (teaching.earlyConsent (funding (d 11 19))).established &&
    (teaching.owed (funding (d 11 19)) (exerciseProfiles .onlyWithdrawalRelatedLiteral)).established false :=
  by decide +kernel

theorem the_reference_only_includes_the_specified_rules_and_coexists_with_the_own_digital_claim :
    (excepted.correspondingGoodsCompensation goods).2 == some (PreciseCents.ofNat 1200) &&
    (excepted.correspondence .noCompensationForDigitalContent).established false &&
    (download.owed excepted .directly).established &&
    ({download with warning.actuallyInformedConsumer := .no}.owed excepted .directly).established false &&
    disputed ({download with
      consent.declared := download.performance.started
      consent.earlierAtSharedTick := .yes}.owed excepted .directly) &&
    opened ({download with performance.lastRendered.atTime := access.atTime}.owed excepted .directly) &&
    ({download with
      performance.lastRendered.atTime := access.atTime
      performance.renderedByEffectiveWithdrawalAtSharedTick := .yes}.owed excepted .directly).established :=
  by decide +kernel

theorem return_clock_and_deposit_proof_change_the_legal_limit_and_expenses_stay_separate :
    (returnToBusiness.limit independentService moneyReceived).2 == some (d 1 6 2027).day &&
    (returnToConsumer.limit independentService wordReceived).2 == some (d 12 31).day &&
    disputed ({returnToBusiness with starting := d 12 1}.limit independentService moneyReceived).1 &&
    (interest.baseline generalCredit).2 == some (PreciseCents.ofNat 1250) &&
    (lesser.displacesInterest interest homeCredit).2 == some (PreciseCents.ofNat 800) &&
    (lesser.displacesInterest interest generalCredit).2 == none &&
    (expense.reimbursable generalCredit).2 == some (PreciseCents.ofNat 1200) &&
    ({expense with recoverable := .yes}.reimbursable generalCredit).2 == none := by decide +kernel

theorem postwithdrawal_financing_disclosure_cannot_support_the_charge :
    let late := {lendingDisclosures with transmitted := event "Erste Vertragsunterlagen nach Widerruf" (d 12 12)}
    let shared := {lendingDisclosures with transmitted.atTime := access.atTime}
    let typed := {shared with availableByWithdrawalAtSharedTick := .yes}
    let negative := {shared with availableByWithdrawalAtSharedTick := .no}
    let review := funding (d 11 20)
    let profile := CrossReferenceReading.onlyWithdrawalRelatedLiteral
    access.atTime < late.transmitted.atTime ∧
    (teaching.owed review (exerciseProfiles profile late)).established = false ∧
    (cost.agreed teaching review (exerciseProfiles profile late)).2 = none ∧
    opened (teaching.owed review (exerciseProfiles profile shared)) = true ∧
    (cost.agreed teaching review (exerciseProfiles profile typed)).2 = some (PreciseCents.ofNat 12000) ∧
    (teaching.owed review (exerciseProfiles profile negative)).established false = true := by decide +kernel

theorem a_payment_at_the_shared_withdrawal_marker_needs_its_own_sequence_proof :
    let contested := {moneyReceived with arrival.atTime := access.atTime}
    opened (returnToBusiness.limit independentService contested).1 = true ∧
    (returnToBusiness.limit independentService contested).2 = none ∧
    ({returnToBusiness with receivedByWithdrawalAtSharedTick := .yes}.limit independentService contested).2 =
      some (d 1 6 2027).day ∧
    ({returnToBusiness with receivedByWithdrawalAtSharedTick := .no}.limit independentService contested).1.established false =
      true := by decide +kernel

#print axioms the_documented_printed_number_does_not_by_itself_award_the_hypothetical_price
#print axioms the_old_financing_remains_outside_even_with_complete_substantive_positive_records
#print axioms the_reference_only_includes_the_specified_rules_and_coexists_with_the_own_digital_claim
#print axioms return_clock_and_deposit_proof_change_the_legal_limit_and_expenses_stay_separate
#print axioms postwithdrawal_financing_disclosure_cannot_support_the_charge
#print axioms a_payment_at_the_shared_withdrawal_marker_needs_its_own_sequence_proof

end GermanLegalLean.Verification.IndependentFinancialCompensation
