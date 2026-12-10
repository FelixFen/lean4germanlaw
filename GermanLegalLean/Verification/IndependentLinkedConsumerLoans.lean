import GermanLegalLean.Statutes.BGB.LinkedConsumerLoanWithdrawal
import GermanLegalLean.Statutes.BGB.LinkedConsumerLoanDefences

namespace GermanLegalLean.BGB.IndependentLinkedConsumerLoans

open Std.Time
open AvoidanceGrounds (Moment)
open ConsumerWithdrawalBasics (Notice)
open LinkedConsumerLoanContracts LinkedConsumerLoanWithdrawal LinkedConsumerLoanDefences
open PerformanceBreach (Occurrence)

set_option maxRecDepth 16000
set_option maxHeartbeats 42000000

private def date (y : Int) (m : Month.Ordinal) (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip y m d,0⟩
private def day (d : Day.Ordinal) : Moment := date 2032 1 d
private def tick (d : Moment) : Tick := d.tick?.getD 0
private def instant (d : Day.Ordinal) : Tick := tick (day d)
private def occurrence (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def consumer := "Greta Weimer"
private def retail := "Fahrradbau Weber"
private def lender := "Finanzhaus Lück"
private def purchase := "Warenvertrag F68"
private def loan := "Bezeichnetes Darlehen N24"
private def bicycle := "Stadtrad H17"
private def reference : LoanObligations.LoanRef := ⟨loan,lender,consumer⟩

private def contract (id provider : String) (d : Moment) : ConsumerWithdrawalBasics.Context :=
  ⟨⟨id,consumer,provider,tick d,.yes,.yes,.given .yes,.given .yes,.yes⟩,instant 31,
    occurrence (id ++ " eigene Erklärung") (tick d),.yes⟩
private def purchaseContext := contract purchase retail (day 5)
private def loanContext := contract loan lender (day 6)
private def scope (formed : Moment) : ConsumerLoanScope.Facts := {
  context := ⟨reference,formed,day 31,.concluded,.given .yes,.given .yes,.yes,.yes,.yes⟩
  paid := .yes
  pledge := .absent .yes
  employer := .absent .yes
  publicInterest := .absent .yes
  security := .absent .yes
  landPurpose := .absent .yes
  equity := .absent .yes
  court := ⟨none,.yes⟩
  repaymentAdjustments := .absent .yes}
private def assessed (d : Moment) : ConsumerLoanWithdrawal.Facts := ⟨scope d,.absent .yes,.absent .yes,.absent .yes⟩
private def cooperation : Cooperation := ⟨lender,retail,loan,purchase,.yes,.yes,.no,.no⟩
private def link : LinkReview :=
  ⟨⟨purchaseContext,loanContext,.goods,.yes,.yes,.no,some bicycle⟩,⟨.no,some cooperation,.no⟩,none,some (assessed (day 6))⟩

private def exercise (c : ConsumerWithdrawalBasics.Context) (legalSource : String)
    (made received deadline : Tick) : Exercise :=
  let party := c.contract.business
  let id := c.contract.id ++ " Erklärung zum Widerruf"
  let n : Notice := {
    contract := c.contract.id
    sourceDeclaration := c.originalDeclaration.name
    made := occurrence id made
    consumer
    business := party
    clearlyWithdrawsThisDeclaration := .yes
    delivery := some (.assessed ⟨id,party,⟨made,received,.yes,.yes⟩,.yes⟩)
    dispatch := some ⟨id,consumer,party,occurrence (id ++ " Eingang in Versand") made⟩}
  ⟨n,.separatelyAssessed ⟨c.contract.id,consumer,party,legalSource,c.asOf,.yes⟩,
    ⟨c.contract.id,.separatelyAssessed "Konkret bestimmter Fristzeitpunkt" deadline .yes⟩,none⟩
private def purchaseExercise := exercise purchaseContext "§ 312g Abs. 1 BGB" (instant 9) (instant 10) (instant 18)
private def ordinaryLoanExercise (made received due : Tick) : LoanExercise :=
  let toDeliver := exercise loanContext "§ 495 Abs. 1 BGB" made received due
  ⟨toDeliver.notice,toDeliver.deadline,.yes,.absent .yes,.unknown,none⟩
private def loanExercise := ordinaryLoanExercise (instant 9) (instant 10) (instant 20)
private def longReturn : ReturnGuarantee := ⟨purchase,loan,bicycle,.found 22,.yes,.found (instant 26)⟩
private def courtFile : ConsumerLoanScope.CourtFile :=
  ⟨reference,"Gerichtsprotokoll K6",.occurred (day 6),.recordedProtocol .yes .yes,.yes,.yes,.yes⟩
private def judicial : LinkReview := {link with loanScope := some {assessed (day 6) with loan.court := ⟨some courtFile,.yes⟩}}
private def defence : Objection := ⟨loan,purchase,bicycle,retail,.yes,.found 10000,.found 9800,.originalTerms .yes,.noClaim .yes,.unknown⟩
private def amendment (when : Tick) : Amendment :=
  ⟨purchase,(consumer,retail),occurrence "Angebliche Änderung des Kaufvertrags" when,.yes,.unknown,.unknown⟩
private def failure (when : Tick) : FailureOfCure := ⟨purchase,bicycle,occurrence "Nachbesserung am Fahrrad gescheitert" when,.yes,.unknown⟩
private def mixed : LinkReview := {link with pair.supply := contract purchase retail (date 2026 11 19)}
private def laterTargetLoan : LinkReview := {link with
  pair.loan := contract loan lender (day 14)
  loanScope := some (assessed (day 14))}
private def laterTargetPurchase : LinkReview := {link with pair.supply := contract purchase retail (day 14)}
private def earlierLoan : LinkReview := {link with
  pair.loan := contract loan lender (day 4)
  loanScope := some (assessed (day 4))}
private def earlyPayment : LenderTransfer := ⟨lender,retail,loan,purchase,
  occurrence "Finanzhaus zahlt dem Händler dieses Darlehen aus" (instant 8),.yes,.unknown⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def rescheduling : ConsumerLoanScope.Rescheduling := ⟨reference,{reference with loan := "Ursprungsvertrag R49"},
  .occurred (date 2031 1 11),.occurred (date 2031 11 12),["Neuer Rückzahlungsplan N49"],.supplement,.yes,.yes,.yes,.yes⟩
private def remedial (details : ConsumerLoanScope.Rescheduling) : LinkReview :=
  {link with loanScope := some {assessed (day 6) with loan.repaymentAdjustments := .recorded details}}
private def property : LandUnit :=
  ⟨lender,retail,loan,purchase,"Grundstück in Altenburg Blatt 302",.no,.yes,.no,.no,.yes⟩
private def estate : LinkReview := {link with pair.supplyKind := .landAcquisition,land := some property}
private def secured : LinkReview := {link with loanScope := some {assessed (day 6) with
  loan.security := .recorded ⟨reference,"Grundschuld nur als Sicherung",.groundLien,.yes⟩}}
private def instruments : LinkReview := {link with pair.purchasesFinancialInstruments := .yes,pair.supplyKind := .service}
private def fromPurchase : Route := .supply purchaseExercise
private def fromLoan : Route := .loan loanExercise
private def physicalCase : RegimeReview := ⟨purchase,.instalmentOnPremises,.yes⟩
private def remoteCase : RegimeReview := ⟨purchase,.instalmentRemote,.yes⟩
private def digitalCase : LinkedDigitalCompensation := ⟨purchase,"Rechtlich eingeordnetes digitales Handbuch",
  occurrence "Bereitstellung des Handbuchs" (instant 7),.yes,.yes,.yes,.yes,.yes,.yes,.unknown⟩

theorem the_land_acquisition_test_depends_on_the_object_bought_not_on_the_security :
    link.linked.established ∧ secured.linked.established ∧
    openGuard {link with pair.supplyKind := .landAcquisition}.linked ∧ estate.linked.established ∧
    {estate with land := some {property with cooperatedBeyondProvidingMoney := .no}}.linked.established false ∧
    {estate with land := some {property with cooperatedBeyondProvidingMoney := .no,suppliedLandByLender := .yes}}.linked.established ∧
    {link with ordinary.thirdParty := some {cooperation with marketing := .no,conclusion := .yes}}.linked.established := by decide

theorem the_qualifying_court_record_does_not_operate_like_a_qualifying_rescheduling_agreement :
    (supplyWithdrawalReleasesLoan judicial purchaseExercise).established ∧
    (fromPurchase.restitution judicial).established false ∧
    (loanExercise.releasesSupply judicial).established false ∧ (defence.canWithhold judicial).established ∧
    (supplyWithdrawalReleasesLoan (remedial rescheduling) purchaseExercise).established false ∧
    (loanExercise.releasesSupply (remedial rescheduling)).established false ∧
    (defence.canWithhold (remedial rescheduling)).established false ∧
    (defence.canWithhold (remedial {rescheduling with borrowerNoWorseThanOriginal := .no})).established ∧
    openGuard (defence.canWithhold (remedial {rescheduling with lenderEntitledToTerminateBecauseOfThisDefault := .unknown})) := by decide

theorem a_financial_instrument_purchase_preserves_only_the_nonexcluded_direction_in_this_case :
    (supplyWithdrawalReleasesLoan instruments purchaseExercise).established ∧
    (loanExercise.releasesSupply instruments).established false ∧
    (fromPurchase.restitution instruments).established false ∧
    (fromPurchase.excludesLoanInterestAndCosts link).established ∧
    (fromLoan.excludesLoanInterestAndCosts link).established false ∧
    (defence.canWithhold instruments).established false := by decide

theorem refund_of_full_price_with_a_longer_return_right_does_not_depend_on_actually_returning_the_goods :
    (longReturn.extends link loanExercise.deadline).2 = some (instant 26) ∧
    ({longReturn with actualGuaranteedPeriodInLegalDays := .found 14}.extends link loanExercise.deadline).1.established false ∧
    ({longReturn with fullReimbursementIfThisItemIsReturned := .no}.extends link loanExercise.deadline).1.established false ∧
    ({longReturn with loan := "Anderer Kredit"}.extends link loanExercise.deadline).1.established false ∧
    ({longReturn with returnDeadlineInclusive := .found (instant 19)}.extends link loanExercise.deadline).1.established false ∧
    openGuard ({longReturn with actualGuaranteedPeriodInLegalDays := .unknown}.extends link loanExercise.deadline).1 := by decide

theorem linked_installment_routes_use_distinct_listed_provisions_and_specific_digital_performance :
    (remoteCase.targetApplies link fromLoan .consumer357Remainder).established ∧
    (physicalCase.targetApplies link fromLoan .consumer357Remainder).established false ∧
    (physicalCase.targetApplies link fromLoan .instalment357d).established ∧
    (remoteCase.targetApplies link fromLoan .instalment357d).established false ∧
    (digitalCase.owed {link with pair.supplyKind := .service} fromLoan).established ∧
    ({digitalCase with confirmedLossAtStart := .no}.owed {link with pair.supplyKind := .service} fromLoan).established false ∧
    openGuard ({digitalCase with agreedToEarlyStart := .unknown}.owed {link with pair.supplyKind := .service} fromLoan) := by decide

theorem lender_substitution_checks_actual_destination_loan_and_temporal_order :
    (earlyPayment.substitutesForSupplier link fromPurchase).established ∧
    ({earlyPayment with credit.atTime := instant 9 + 600}.substitutesForSupplier link fromPurchase).established ∧
    ({earlyPayment with recipient := consumer}.substitutesForSupplier link fromPurchase).established false ∧
    ({earlyPayment with loan := "Anderes Darlehen gleicher Bank"}.substitutesForSupplier link fromPurchase).established false ∧
    ({earlyPayment with credit.atTime := instant 11}.substitutesForSupplier link fromPurchase).established false ∧
    openGuard ({earlyPayment with credit.atTime := instant 10}.substitutesForSupplier link fromPurchase) ∧
    ({earlyPayment with
      credit.atTime := instant 10
      atOrBeforeEffectiveWithdrawalIfSharedTime := .yes
    }.substitutesForSupplier link fromPurchase).established := by decide

theorem consumer_defence_depends_on_causal_amendment_date_and_the_actual_matching_failure :
    (defence.withheldAmount link).2 = some 9800 ∧
    ({defence with origin := .amendment (amendment (instant 5 + 50))}.canWithhold link).established ∧
    ({defence with origin := .amendment (amendment (instant 8))}.canWithhold link).established false ∧
    openGuard ({defence with origin := .amendment (amendment (instant 6))}.canWithhold link) ∧
    openGuard ({defence with cure := .claimExists none .yes}.canWithhold link) ∧
    ({defence with cure := .claimExists (some (failure (instant 18))) .yes}.canWithhold link).established ∧
    ({defence with
      cure := .claimExists (some {failure (instant 18) with item := "Anderer Gegenstand"}) .yes
     }.canWithhold link).established false := by decide

theorem no_withdrawal_period_is_extended_if_no_section_495_right_exists :
    (longReturn.extends judicial loanExercise.deadline).1.established false ∧
    (longReturn.extends judicial loanExercise.deadline).2 = none := by decide

theorem the_actual_withdrawal_uses_the_extended_period_when_no_independent_expiry_prevents_it :
    let late := ordinaryLoanExercise (instant 24) (instant 25) (instant 20)
    let withReturn : LoanExercise := {late with returnRight := .recorded longReturn}
    let noExpiry : LoanExercise := {withReturn with extendedExerciseSurvivesAnyIndependentExpiry := .yes}
    let earlyReturn : ReturnGuarantee := {longReturn with returnDeadlineInclusive := .found (instant 19)}
    (late.releasesSupply link).established false ∧
    openGuard (withReturn.releasesSupply link) ∧
    (noExpiry.releasesSupply link).established ∧
    ({noExpiry with extendedExerciseSurvivesAnyIndependentExpiry := .no}.releasesSupply link).established false ∧
    (earlyReturn.extends link late.deadline).1.established false ∧
    ({loanExercise with returnRight := .recorded earlyReturn}.releasesSupply link).established ∧
    ({noExpiry with notice.business := "Fremder Adressat"}.releasesSupply link).established false ∧
    (noExpiry.releasesSupply judicial).established false := by decide

theorem the_bound_consumer_declaration_in_either_direction_must_precede_the_effective_withdrawal :
    let sharedLoan : LinkReview := {link with
      pair.loan := contract loan lender (day 10)
      loanScope := some (assessed (day 10))}
    let sharedSupply : LinkReview := {link with pair.supply := contract purchase retail (day 10)}
    let loanOrder : DeclarationOrder := ⟨purchaseExercise.notice.made.name,sharedLoan.pair.loan.originalDeclaration.name,.yes⟩
    let supplyOrder : DeclarationOrder := ⟨loanExercise.notice.made.name,sharedSupply.pair.supply.originalDeclaration.name,.yes⟩
    (supplyWithdrawalReleasesLoan laterTargetLoan purchaseExercise).established false ∧
    (loanExercise.releasesSupply laterTargetPurchase).established false ∧
    openGuard (supplyWithdrawalReleasesLoan sharedLoan purchaseExercise) ∧
    openGuard (loanExercise.releasesSupply sharedSupply) ∧
    (supplyWithdrawalReleasesLoan sharedLoan {purchaseExercise with counterpartOrder := some loanOrder}).established ∧
    ({loanExercise with counterpartOrder := some supplyOrder}.releasesSupply sharedSupply).established ∧
    openGuard ({loanExercise with counterpartOrder := some loanOrder}.releasesSupply sharedSupply) := by decide

theorem the_current_small_price_branch_is_kept_distinct_from_mixed_transitional_facts :
    (defence.canWithhold link).established ∧
    (defence.withheldAmount link).2 = some 9800 ∧
    openGuard (longReturn.extends mixed loanExercise.deadline).1 ∧
    (longReturn.extends mixed loanExercise.deadline).2 = none ∧
    openGuard (defence.canWithhold mixed) ∧
    openGuard (supplyWithdrawalReleasesLoan mixed purchaseExercise) := by decide

theorem dates_on_the_amendment_and_failure_of_cure_are_bound_to_the_original_supply_contract :
    let prePurchase : Objection := {defence with origin := .amendment (amendment (instant 4 + 300))}
    let preFailure : Objection := {defence with cure := .claimExists (some (failure (instant 3))) .yes}
    let shared : FailureOfCure := failure (instant 5)
    openGuard (prePurchase.amendmentExcludes earlierLoan) ∧
    openGuard (prePurchase.canWithhold earlierLoan) ∧
    (preFailure.canWithhold link).established false ∧
    openGuard ({defence with cure := .claimExists (some shared) .yes}.canWithhold link) ∧
    ({defence with
      cure := .claimExists (some {shared with afterSupplyConclusionAtSharedMark := .yes}) .yes}.canWithhold link).established := by decide

theorem the_other_withdrawal_basis_alone_cannot_release_the_supply_contract :
    let otherGround : LoanExercise := {loanExercise with invokesRightUnder495One := .no}
    let unsureGround : LoanExercise := {loanExercise with invokesRightUnder495One := .unknown}
    (loanExercise.releasesSupply link).established ∧
    (otherGround.releasesSupply link).established false ∧
    openGuard (unsureGround.releasesSupply link) := by decide

theorem a_zero_outstanding_balance_has_no_refusal_right_while_a_positive_balance_can_have_unknown_size :
    let zero : Objection := {defence with unpaidLoanCents := .found 0}
    (zero.canWithhold link).established false ∧ (zero.withheldAmount link).2 = none := by decide

theorem positive_but_unquantified_debt_and_unproved_debt_are_different_outputs :
    let missing : Objection := {defence with unpaidLoanCents := .unknown}
    let qualitative : Objection := {missing with outstandingRepaymentOtherwiseEstablished := .yes}
    let unquantifiedScope : Objection := {defence with extentCents := .unknown}
    let unrelated : Objection := {defence with item := "Andere Ware im selben Kauf"}
    openGuard (missing.canWithhold link) ∧
    (qualitative.canWithhold link).established ∧
    openGuard (qualitative.withheldAmount link).1 ∧
    (qualitative.withheldAmount link).2 = none ∧
    (unquantifiedScope.canWithhold link).established ∧
    openGuard (unquantifiedScope.withheldAmount link).1 ∧
    (unrelated.canWithhold link).established false := by decide

#print axioms no_withdrawal_period_is_extended_if_no_section_495_right_exists
#print axioms the_actual_withdrawal_uses_the_extended_period_when_no_independent_expiry_prevents_it
#print axioms the_bound_consumer_declaration_in_either_direction_must_precede_the_effective_withdrawal
#print axioms the_current_small_price_branch_is_kept_distinct_from_mixed_transitional_facts
#print axioms dates_on_the_amendment_and_failure_of_cure_are_bound_to_the_original_supply_contract
#print axioms the_other_withdrawal_basis_alone_cannot_release_the_supply_contract
#print axioms a_zero_outstanding_balance_has_no_refusal_right_while_a_positive_balance_can_have_unknown_size
#print axioms positive_but_unquantified_debt_and_unproved_debt_are_different_outputs

#print axioms the_land_acquisition_test_depends_on_the_object_bought_not_on_the_security
#print axioms the_qualifying_court_record_does_not_operate_like_a_qualifying_rescheduling_agreement
#print axioms a_financial_instrument_purchase_preserves_only_the_nonexcluded_direction_in_this_case
#print axioms refund_of_full_price_with_a_longer_return_right_does_not_depend_on_actually_returning_the_goods
#print axioms linked_installment_routes_use_distinct_listed_provisions_and_specific_digital_performance
#print axioms lender_substitution_checks_actual_destination_loan_and_temporal_order
#print axioms consumer_defence_depends_on_causal_amendment_date_and_the_actual_matching_failure

private def financeReview : RegimeReview := ⟨loan,.finance,.yes⟩
private def groceryReview : RegimeReview := ⟨purchase,.ordinary,.yes⟩
private def foreignReview : RegimeReview := ⟨"Anderer verbunden geprüfter Kredit F912",.finance,.yes⟩

theorem the_corresponding_finance_and_cost_rules_apply_to_the_loan_in_the_purchase_withdrawal_direction :
    (fromPurchase.restitution link).established ∧
    (financeReview.targetApplies link fromPurchase .finance357b).established ∧
    (fromPurchase.excludesLoanInterestAndCosts link).established ∧
    (groceryReview.targetApplies link fromPurchase .consumer357Remainder).established false ∧
    (groceryReview.targetApplies link fromLoan .consumer357Remainder).established ∧
    (financeReview.targetApplies link fromLoan .finance357b).established false ∧
    (foreignReview.targetApplies link fromPurchase .finance357b).established false ∧
    (financeReview.targetApplies judicial fromPurchase .finance357b).established false ∧
    (financeReview.targetApplies instruments fromPurchase .finance357b).established false := by decide

theorem the_general_restitution_reference_checks_contract_identity_without_requiring_further_classification :
    ({financeReview with regime := .unknown, legalClassificationConfirmed := .unknown}.targetApplies link fromPurchase .general355).established ∧
    (financeReview.targetApplies link fromLoan .general355).established false ∧
    (groceryReview.targetApplies link fromLoan .general355).established ∧
    (foreignReview.targetApplies link fromPurchase .general355).established false ∧
    (remoteCase.instalmentReference link fromPurchase).established false ∧
    (remoteCase.instalmentReference link fromLoan).established ∧
    (digitalCase.owed {link with pair.supplyKind := .service} fromPurchase).established false := by decide

#print axioms the_corresponding_finance_and_cost_rules_apply_to_the_loan_in_the_purchase_withdrawal_direction
#print axioms the_general_restitution_reference_checks_contract_identity_without_requiring_further_classification

end GermanLegalLean.BGB.IndependentLinkedConsumerLoans
