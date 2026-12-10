import GermanLegalLean.Statutes.BGB.IrregularCustody

namespace GermanLegalLean.Verification.IndependentCustodyReturn

open GermanLegalLean GermanLegalLean.BGB
open CustodyAgreements CustodyReturn
open PerformanceBreach (Occurrence)

set_option maxRecDepth 14000
set_option maxHeartbeats 85000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Verwahrung bis zur Rückreise","Louise","Sandra","Versiegelter Koffer K5"⟩
private def e (what : String) (t : Tick) : Occurrence := ⟨what,t,.yes⟩
private def p (what : String) (t : Tick) : Point := ⟨r,e what t⟩
private def c : Contract := ⟨r,e "Konkreter Vertrag" 101,224,.ordinaryMovable .yes,.yes,.yes⟩
private def d : Deposit := ⟨r,e "Tatsächliche Übergabe" 114,r.depositor,r.keeper,.yes,.unknown,.unknown,.unknown,.unknown⟩
private def request (byKeeper : Bool) (label : String) (given received : Tick) : Demand :=
  ⟨r,if byKeeper then .keeperRequestsRetaking else .depositorReturns,
    if byKeeper then r.keeper else r.depositor,if byKeeper then r.depositor else r.keeper,
    e ("Abgabe " ++ label) given,e ("Zugang " ++ label) received,.yes,.yes,.unknown,.unknown,.unknown,.yes,.yes⟩
private def depositor := request false "konkrete Rückforderung" 140 146
private def keeper := request true "frühes wirksames Rücknahmeverlangen" 145 151
private def afterPeriod := request true "Bewiesenes Verlangen nach Fristende" 207 211
private def clockAt (t : Tick) : Tick → Guard := fun atTime => .check "Rechtlich zutreffender Beginn dieser konkreten Frist" (atTime == t)
private def period : FixedPeriod := ⟨r,e "Abrede der vereinbarten Verwahrungszeit" 126,.found 199,.yes,.unknown⟩
private def important : ImportantReason := ⟨r,keeper.reached.name,.yes,.yes⟩
private def notImportant := {important with legallyImportantAtActualDemand := .no}

theorem the_depositor_has_a_return_claim_and_its_starting_event_is_effective_receipt :
    (depositor.returnOwed c d).established ∧
    (depositor.withReturnLimitationStart c d (clockAt 146)).established ∧
    (depositor.withReturnLimitationStart c d (clockAt 140)).established false ∧
    ({depositor with toParticipant := "Zuständig nur für eine fremde Sache"}.returnOwed c d).established false ∧
    unresolved ({depositor with effectiveReceiptForTheSpecifiedParticipant := .unknown}.withReturnLimitationStart c d (clockAt 146)) :=
  by decide +kernel

theorem the_keeper_only_needs_a_ground_for_a_proved_early_demand_in_a_fixed_period :
    (keeper.retakingOwed c d (.indefinite .yes) notImportant).established ∧
    (keeper.earlyRetaking c d period important).established ∧
    (keeper.earlyRetaking c d period notImportant).established false ∧
    (keeper.withRetakeLimitationStart c d (.fixed period) notImportant (clockAt 151)).established false ∧
    (keeper.withRetakeLimitationStart c d (.fixed period) important (clockAt 151)).established ∧
    (afterPeriod.retakingOwed c d (.fixed period) notImportant).established ∧
    (afterPeriod.earlyRetaking c d period important).established false ∧
    unresolved (keeper.retakingOwed c d .unknown important) :=
  by decide +kernel

private def place : ReturnPlace := ⟨r,e "Zeitpunkt der konkreten Rückgabe" 161,"Köln-Depot",.yes⟩
private def fulfillment : ReturnPerformance := ⟨p "Tatsächliche Rückgabe an die berechtigte Person" 171,.yes,"Köln-Depot",.yes,.unknown⟩
private def correctLocation (location : String) : Guard := .check "Köln-Depot war geschuldet" (location == "Köln-Depot")

theorem the_legally_agreed_storage_place_governs_return_and_physical_release_is_separate :
    (place.owedThere c d correctLocation).established ∧
    (place.noStatutoryDeliveryDuty c d).established ∧
    (fulfillment.atOwedPlace place c d).established ∧
    ({fulfillment with location := "Eigenmächtig nach Bonn verbrachtes Depot"}.atOwedPlace place c d).established false ∧
    ({fulfillment with legallyReceivesForDepositor := .no}.atOwedPlace place c d).established false :=
  by decide +kernel

private def moneyContract := {c with objectKind := .cash "EUR" .yes}
private def duration : CustodyAt := ⟨p "Verwendung von 68 Euro des hinterlegten Bargelds für eigene Zwecke" 171,.yes,.unknown,.unknown⟩
private def spent : MoneyUse := ⟨duration,r.object,r.keeper,.found 6800,.yes⟩

theorem interest_uses_the_actual_portion_and_the_actual_time_of_the_exact_deposited_cash :
    (spent.interestOwed moneyContract d).established ∧
    (spent.withInterestStart moneyContract d (clockAt 171)).established ∧
    (spent.withInterestBase moneyContract d (fun n => .check "Genau 68 Euro wurden verwendet" (n == 6800))).established ∧
    (spent.interestOwed c d).established false ∧
    ({spent with cashObject := "Eigenes Bargeld der Verwahrerin"}.interestOwed moneyContract d).established false ∧
    ({spent with usedExactlyThisDepositedMoneyForOneself := .no}.interestOwed moneyContract d).established false ∧
    (spent.withInterestStart moneyContract d (clockAt 114)).established false :=
  by decide +kernel

private def repeatedDepositor := {request false "wiederholte Rückforderung, weiter unerfüllt" 164 168 with firstEffectiveDemandForThisSameDuty := .no}
private def repeatedKeeper := {request true "wiederholtes Rücknahmeverlangen, weiter unerfüllt" 163 169 with firstEffectiveDemandForThisSameDuty := .no}

theorem an_effective_repeated_demand_does_not_restart_the_statutory_clock :
    (depositor.withReturnLimitationStart c d (clockAt 146)).established ∧
    (repeatedDepositor.returnOwed c d).established ∧
    (repeatedDepositor.withReturnLimitationStart c d (clockAt 168)).established false ∧
    unresolved ({depositor with firstEffectiveDemandForThisSameDuty := .unknown}.withReturnLimitationStart c d (clockAt 146)) ∧
    (keeper.withRetakeLimitationStart c d (.indefinite .yes) notImportant (clockAt 151)).established ∧
    (repeatedKeeper.retakingOwed c d (.indefinite .yes) notImportant).established ∧
    (repeatedKeeper.withRetakeLimitationStart c d (.indefinite .yes) notImportant (clockAt 169)).established false :=
  by decide +kernel

private def conflictingPeriod := {period with agreed := e keeper.made.name 126}
private def matchingPeriod := {period with agreed := keeper.made}

theorem a_fixed_term_and_demand_must_agree_on_the_timestamp_of_a_shared_proved_event :
    (keeper.earlyRetaking c d matchingPeriod important).established ∧
    disputed (keeper.earlyRetaking c d conflictingPeriod important) ∧
    disputed (keeper.retakingOwed c d (.fixed conflictingPeriod) important) :=
  by decide +kernel

#print axioms the_depositor_has_a_return_claim_and_its_starting_event_is_effective_receipt
#print axioms the_keeper_only_needs_a_ground_for_a_proved_early_demand_in_a_fixed_period
#print axioms the_legally_agreed_storage_place_governs_return_and_physical_release_is_separate
#print axioms interest_uses_the_actual_portion_and_the_actual_time_of_the_exact_deposited_cash
#print axioms an_effective_repeated_demand_does_not_restart_the_statutory_clock
#print axioms a_fixed_term_and_demand_must_agree_on_the_timestamp_of_a_shared_proved_event

end GermanLegalLean.Verification.IndependentCustodyReturn


namespace GermanLegalLean.Verification.IndependentCustodyRemuneration

open GermanLegalLean GermanLegalLean.BGB
open CustodyAgreements CustodyReturn CustodyRemuneration
open PerformanceBreach (Occurrence)

set_option maxRecDepth 15000
set_option maxHeartbeats 85000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Vereinbarung über geschützte Gepäckaufbewahrung","Jörg","Malte","Regalplatz mit Gerät R75"⟩
private def e (s : String) (t : Tick) : Occurrence := ⟨s,t,.yes⟩
private def p (s : String) (t : Tick) : Point := ⟨r,e s t⟩
private def c : Contract := ⟨r,e "Konkreter Abschluss" 100,250,.ordinaryMovable .yes,.yes,.yes⟩
private def d : Deposit := ⟨r,e "Tatsächliche Übergabe des Geräts" 115,r.depositor,r.keeper,.yes,.unknown,.unknown,.unknown,.unknown⟩
private def agreedPrice := e "Tatsächliche Preisabrede R75" 119
private def agreedTerm : FixedPeriod := ⟨r,e "Tatsächliche Verwahrungsdauervereinbarung R75" 123,.found 199,.yes,.unknown⟩
private def fee : Fee := ⟨r,"Individuell vereinbartes Entgelt R75",.express agreedPrice .yes .unknown,.fixedTotal (.found 3700)⟩
private def regularEnding : Ending := ⟨p "Verwahrung nach voller Vertragsdauer beendet" 211,fee.feeId,.yes,.unknown,.unknown⟩
private def shortened : Ending := ⟨p "Anerkannt vorzeitige Vertragsbeendigung" 174,fee.feeId,.yes,.unknown,.unknown⟩
private def amount (value : Nat) : Nat → Guard := fun n => .check "Geschuldet ist genau der bezeichnete Betrag" (n == value)
private def share : PerformedShare := ⟨r,fee.feeId,shortened.atEnd.event,.found 3700,.found 1400,.yes,.yes⟩
private def regularMonth : ChargePeriod := ⟨r,fee.feeId,"Erster vertraglicher Abschnitt",125,.found 151,.yes,.found 700⟩
private def monthFee := {fee with structureOfAmount := .perPeriod .yes}
private def throughFirstMonth := p "Aufbewahrung im tatsächlich abgelaufenen Abschnitt" 151

theorem ordinary_and_periodic_fees_follow_separate_due_events_for_the_same_custody :
    (regularEnding.ordinaryFixedFeeDue c d fee (.fixed agreedTerm) (amount 3700)).established ∧
    (shortened.ordinaryFixedFeeDue c d fee (.fixed agreedTerm) (amount 3700)).established false ∧
    (regularEnding.ordinaryFixedFeeDue c d {fee with basis := .noFee .yes} (.fixed agreedTerm) (amount 3700)).established false ∧
    (regularMonth.due c d monthFee throughFirstMonth (amount 700)).established ∧
    (regularMonth.due c d monthFee (p "Alter Abschnitt läuft noch" 150) (amount 700)).established false ∧
    ({regularMonth with feeId := "Andere Entgeltabrede"}.due c d monthFee throughFirstMonth (amount 700)).established false :=
  by decide +kernel

private def amended : DifferentEarlyTerms := ⟨r,fee.feeId,e "Besonders für diesen Abbruch vereinbarte Gebühr" 141,.found 500,.yes,.unknown⟩
private def repeatedAsPrice := {agreedTerm with agreed := e agreedPrice.name 123}
private def matchingAsPrice := {agreedTerm with agreed := agreedPrice}
private def deniedEnd := {share with termination.established := .no}

theorem early_fee_values_actual_services_excludes_overstatement_and_respects_a_valid_override :
    (shortened.earlyFee c d fee agreedTerm (.statutory .yes) share (amount 1400)).established ∧
    (shortened.earlyFee c d fee agreedTerm (.statutory .yes) {share with correspondingPartCents := .found 3900} (amount 3900)).established false ∧
    (shortened.earlyFee c d fee agreedTerm (.contract amended) share (amount 500)).established ∧
    (shortened.earlyFee c d fee agreedTerm (.contract amended) share (amount 1400)).established false ∧
    unresolved (shortened.earlyFee c d fee agreedTerm .unknown share (amount 1400)) :=
  by decide +kernel

private def laterContract := {c with concluded := e "Aufbewahrung erst später wirksam vereinbart" 140}
private def earlierHandover := {d with originallyPrecedingPossessionWasSettledIntoThisCustody := .yes}
private def beforeConclusion := {regularEnding with atEnd := p "Zerstreute Aufbewahrungsakte datiert Ende vor Vertrag" 132}
private def implicitFee := {fee with basis := .implied ⟨r,laterContract.concluded,.yes,.yes⟩}

theorem the_source_of_the_due_fee_must_be_in_force_by_the_actual_end :
    (regularEnding.ordinaryFixedFeeDue laterContract earlierHandover implicitFee (.indefinite .yes) (amount 3700)).established ∧
    (beforeConclusion.ordinaryFixedFeeDue laterContract earlierHandover implicitFee (.indefinite .yes) (amount 3700)).established false :=
  by decide +kernel

theorem the_fee_paths_detect_inconsistent_price_duration_and_actual_end_evidence :
    (regularEnding.ordinaryFixedFeeDue c d fee (.fixed matchingAsPrice) (amount 3700)).established ∧
    disputed (regularEnding.ordinaryFixedFeeDue c d fee (.fixed repeatedAsPrice) (amount 3700)) ∧
    disputed (shortened.earlyFee c d fee repeatedAsPrice (.statutory .yes) share (amount 1400)) ∧
    disputed (shortened.earlyFee c d fee agreedTerm (.statutory .yes) deniedEnd (amount 1400)) :=
  by decide +kernel

private def finalMonthEnding : Ending := ⟨throughFirstMonth,monthFee.feeId,.yes,.unknown,.unknown⟩

theorem a_proved_last_period_can_be_due_at_the_same_point_as_the_end_of_custody :
    (finalMonthEnding.bound c d monthFee endSource).established ∧
    (regularMonth.due c d monthFee finalMonthEnding.atEnd (amount 700)).established ∧
    ({regularMonth with usableForThisPeriodAfterActualPreservation := .no}.due
      c d monthFee finalMonthEnding.atEnd (amount 700)).established false :=
  by decide +kernel

#print axioms ordinary_and_periodic_fees_follow_separate_due_events_for_the_same_custody
#print axioms early_fee_values_actual_services_excludes_overstatement_and_respects_a_valid_override
#print axioms the_source_of_the_due_fee_must_be_in_force_by_the_actual_end
#print axioms the_fee_paths_detect_inconsistent_price_duration_and_actual_end_evidence
#print axioms a_proved_last_period_can_be_due_at_the_same_point_as_the_end_of_custody

end GermanLegalLean.Verification.IndependentCustodyRemuneration


namespace GermanLegalLean.Verification.IndependentIrregularCustody

open GermanLegalLean GermanLegalLean.BGB
open CustodyAgreements CustodyReturn IrregularCustody
open PerformanceBreach (Occurrence)

set_option maxRecDepth 15000
set_option maxHeartbeats 85000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Rechtlich zugeordnete Verwahrung eines Bestands","Hugo","Ida","Fungibler Bestand Z36"⟩
private def e (label : String) (t : Tick) : Occurrence := ⟨label,t,.yes⟩
private def p (label : String) (t : Tick) : Point := ⟨r,e label t⟩
private def c : Contract := ⟨r,e "Vereinbarte Verwahrung" 100,280,.cash "EUR" .yes,.yes,.yes⟩
private def itemDeposit : Deposit := ⟨r,e "Tatsächliche Hinterlegung" 114,r.depositor,r.keeper,.yes,.unknown,.unknown,.unknown,.unknown⟩
private def terms : Terms := ⟨r,e "Ausdrücklich vereinbarte, wirksame Abrede zum Bestand Z36" 124,.yes,.yes,.yes,.unknown⟩
private def transfer : TitleTransfer := ⟨terms,e "Eigentumsübergang an genau diesem Bestand" 131,.yes,.yes,.unknown⟩
private def consum : ConsumptionPermission := ⟨terms,.yes,.found (some (p "Tatsächliche gestattete Aneignung" 170)),.yes,.unknown⟩
private def merePermission := {consum with took := .found none}
private def permissionAfterTaking := {consum with terms.agreed := e terms.agreed.name 177}
private def possessionWay : Transition := .appropriationAfterPermission consum
private def changeOwner : Transition := .transferOwnership transfer
private def things := {c with objectKind := .fungibleGoods .yes}
private def instruments := {c with objectKind := .securities .yes}
private def assumedTime (t : Tick) : Tick → Guard := fun atTime => .check "Gewirkter Zeitbeginn" (atTime == t)

theorem actual_title_transfer_and_later_appropriation_trigger_distinct_moments_and_loan_regimes :
    (changeOwner.withRegimeAt c itemDeposit .moneyLoan 131 (assumedTime 131)).established ∧
    (changeOwner.moneyLoanAt c itemDeposit 130).established false ∧
    ((Transition.transferOwnership {transfer with obligationToReturnSameKindQualityAndQuantity := .no}).moneyLoanAt
      c itemDeposit 131).established false ∧
    (possessionWay.withRegimeAt c itemDeposit .moneyLoan 170 (assumedTime 170)).established ∧
    (possessionWay.moneyLoanAt c itemDeposit 169).established false ∧
    ((Transition.appropriationAfterPermission merePermission).moneyLoanAt c itemDeposit 170).established false ∧
    ((Transition.appropriationAfterPermission permissionAfterTaking).moneyLoanAt c itemDeposit 180).established false ∧
    (changeOwner.commodityLoanAt things itemDeposit 131).established ∧
    (changeOwner.moneyLoanAt things itemDeposit 131).established false :=
  by decide +kernel

theorem the_securities_form_requirement_applies_to_both_available_transition_paths :
    (changeOwner.commodityLoanAt instruments itemDeposit 160).established ∧
    (possessionWay.commodityLoanAt instruments itemDeposit 170).established ∧
    ((Transition.transferOwnership {transfer with terms.expresslyAgreed := .no}).commodityLoanAt instruments itemDeposit 160).established false ∧
    ((Transition.appropriationAfterPermission {consum with terms.expresslyAgreed := .no}).commodityLoanAt
      instruments itemDeposit 170).established false ∧
    unresolved ((Transition.appropriationAfterPermission {consum with terms.expresslyAgreed := .unknown}).commodityLoanAt
      instruments itemDeposit 170) :=
  by decide +kernel

private def residual : ReturnArrangement := .custodyRulesInResidualDoubt .yes
private def differentPlace : ReturnArrangement :=
  .differentRule r .place (e "Ausdrücklicher anderer Rückgabeort" 161) .yes .unknown
private def question := p "Rechtlich gestellte Rückgabefrage" 192
private def sharedIDButDifferentTime := p "Tatsächliche gestattete Aneignung" 192
private def actualTransitionEvent := p "Tatsächliche gestattete Aneignung" 170

theorem the_custody_return_exceptions_are_applied_to_time_and_place_separately :
    (residual.usesCustodyLaw possessionWay c itemDeposit .moneyLoan .time question).established ∧
    (residual.usesCustodyLaw possessionWay c itemDeposit .moneyLoan .place question).established ∧
    (differentPlace.usesCustodyLaw possessionWay c itemDeposit .moneyLoan .place question).established false ∧
    unresolved (differentPlace.usesCustodyLaw possessionWay c itemDeposit .moneyLoan .time question) ∧
    (residual.usesCustodyLaw possessionWay c itemDeposit .moneyLoan .time actualTransitionEvent).established :=
  by decide +kernel

private def usePage : CustodyAt := ⟨p "Privater Gebrauch eines Teils des genauen Bargeldes" 162,.yes,.unknown,.unknown⟩
private def ownMoney : MoneyUse := ⟨usePage,r.object,r.keeper,.found 4200,.yes⟩
private def unrelatedTransition : Transition :=
  .transferOwnership {transfer with terms.ref.contract := "Tatsächlich andere Verwahrung"}
private def duplicateUse := {ownMoney with point.action := p "Tatsächliche gestattete Aneignung" 162}
private def useAtSameEvent := {ownMoney with point.action := actualTransitionEvent}
private def cleanNoTransition : Transition := .noSuchTransition .yes

theorem own_money_interest_separately_respects_the_proved_scope_of_an_existing_loan :
    (ordinaryUseInterest ownMoney cleanNoTransition c itemDeposit).established ∧
    (ordinaryUseInterest ownMoney possessionWay c itemDeposit).established ∧
    (ordinaryUseInterest useAtSameEvent possessionWay c itemDeposit).established false ∧
    unresolved (ordinaryUseInterest ownMoney .unknown c itemDeposit) :=
  by decide +kernel

theorem a_foreign_transfer_does_not_resolve_whether_interest_on_the_deposited_money_is_owed :
    (ordinaryUseInterest ownMoney cleanNoTransition c itemDeposit).established ∧
    unresolved (ordinaryUseInterest ownMoney unrelatedTransition c itemDeposit) :=
  by decide +kernel

theorem the_derived_interest_and_return_paths_reject_two_positive_dates_of_one_event :
    disputed (ordinaryUseInterest duplicateUse possessionWay c itemDeposit) ∧
    disputed (residual.usesCustodyLaw possessionWay c itemDeposit .moneyLoan .time sharedIDButDifferentTime) :=
  by decide +kernel

#print axioms actual_title_transfer_and_later_appropriation_trigger_distinct_moments_and_loan_regimes
#print axioms the_securities_form_requirement_applies_to_both_available_transition_paths
#print axioms the_custody_return_exceptions_are_applied_to_time_and_place_separately
#print axioms own_money_interest_separately_respects_the_proved_scope_of_an_existing_loan
#print axioms a_foreign_transfer_does_not_resolve_whether_interest_on_the_deposited_money_is_owed
#print axioms the_derived_interest_and_return_paths_reject_two_positive_dates_of_one_event

end GermanLegalLean.Verification.IndependentIrregularCustody
