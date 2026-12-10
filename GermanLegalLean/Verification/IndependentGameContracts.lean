import GermanLegalLean.Statutes.BGB.GameAndLotteryContracts

namespace GermanLegalLean.Verification.IndependentGameContracts

open GermanLegalLean GermanLegalLean.BGB
open GameAndLotteryContracts
open PerformanceBreach (Occurrence)

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def ine := "Ine Adam"
private def stefan := "Stefan Michel"
private def matchActivity : Activity := ⟨"Einzeln bezeichnete private Wette","Dokumentierte Wettregeln R80",
  "Das für beide maßgebliche bestimmte Ereignis",ine,"Im konkret geprüften räumlichen Bereich",.wager⟩
private def wagerKey : AgreementKey := ⟨"Konkrete Wettvereinbarung V12",matchActivity,stefan⟩
private def wager : Agreement := ⟨wagerKey,event "Festgestellter Schluss der Wettvereinbarung" 43,120,.yes,.yes,.yes⟩
private def wagerReview : Review := ⟨wager,{}⟩
private def decided : GameOutcome := ⟨wagerKey,event "Tatsächlich rechtlich festgestellter Ausgang der vereinbarten Wette" 57,ine,stefan,
  .yes,.unknown⟩
private def agreed : Settlement := ⟨wagerKey,"Tatsächlich vereinbartes persönliches Schuldanerkenntnis zur Wette V12",
  event "Abschluss des Anerkenntnisses" 68,stefan,ine,.acknowledgment,.yes,.yes,.unknown⟩
private def payment (basis : PerformanceBasis) : ProvidedPerformance := ⟨wagerKey,"Zahlung P17 zur konkret erfassten Wette",
  event "Dem Gewinnenden tatsächlich zugegangener Betrag" 77,stefan,ine,.money ⟨7200,"EUR"⟩,basis,.yes,.unknown⟩
private def recover (p : ProvidedPerformance) (reason : RecoveryReason := .onlyAbsenceOfGameDebt) : RecoveryRequest :=
  ⟨p.activityAgreement,p.transferId,p.transfer.name,p.transfer.atTime,p.payer,p.recipient,reason⟩

theorem the_rule_applies_to_a_game_or_wager_and_the_linked_promise_from_its_actual_loser :
    (wagerReview.noDebt).established ∧
    ({wagerReview with agreement.key.activity.kind := .game}.noDebt).established ∧
    (agreed.carriesNoDebt decided wagerReview).established ∧
    ({agreed with kind := .undertaking}.carriesNoDebt decided wagerReview).established ∧
    ({agreed with debtor := "Rechtlich anderer privater Dritter"}.carriesNoDebt decided wagerReview).established false ∧
    ({agreed with debtor := ine, creditor := stefan}.carriesNoDebt decided wagerReview).established false ∧
    ({agreed with purposeWasToSettleThisVeryGameOrWager := .no}.carriesNoDebt decided wagerReview).established false ∧
    unresolved ({agreed with purposeWasToSettleThisVeryGameOrWager := .unknown}.carriesNoDebt decided wagerReview) := by decide +kernel

theorem the_very_payment_and_its_claimed_recovery_reason_have_separate_statutory_conditions :
    let direct := payment .directGamePerformance
    let consequent := payment (.performanceOfSettlement agreed decided)
    ((recover direct).barredForThisReason direct wagerReview).established ∧
    ((recover consequent).barredForThisReason consequent wagerReview).established ∧
    ((recover direct (.separatelyInvokedGround "Eine eigenständig beurteilte Verbotsfrage")).barredForThisReason direct wagerReview).established false ∧
    ({recover direct with transferId := "Unabhängige Überweisung P88"}.barredForThisReason direct wagerReview).established false ∧
    unresolved ((recover direct).barredForThisReason {direct with transfer.established := .unknown} wagerReview) ∧
    ((recover consequent).barredForThisReason {consequent with legalBasis := .unrelated} wagerReview).established false := by decide +kernel

private def stateActivity (kind : Kind) : Activity := ⟨"Genau das beurteilte öffentliche Losangebot","Spielplan O15",
  "Ausgespielte gewerbliche Sachpreise O15", "Klar benannter tatsächlicher Veranstalter", "Bezirk A im geprüften Land",kind⟩
private def actualLottery (kind : Kind := .lottery) : Agreement :=
  ⟨⟨"Tatsächlich abgeschlossener Losvertrag O15-Z",stateActivity kind,"Nora als Teilnehmerin"⟩,
    event "Abschluss des konkreten Teilnahmevertrags" 53,120,.yes,.yes,.yes⟩
private def authorization (activity : Activity) : Permit := ⟨activity,"Konkrete staatliche Erlaubnis E16","Zuständige Stelle im Land",
  event "Tatsächlich erteilte Erlaubnis" 47,48,.found (some 116),.yes,.yes,.unknown,.unknown⟩
private def unknownLottery : Review := ⟨actualLottery,{}⟩
private def permitted (a : Agreement) (p : Permit) : Review := ⟨a,⟨.found (some p),.unknown⟩⟩
private def ruledOut : NoApplicableApproval := ⟨actualLottery.key,actualLottery.concluded.name,53,.yes,.yes⟩
private def negativeLottery : Review := {unknownLottery with approval := ⟨.found none,.found ruledOut⟩}
private def positiveLottery := permitted actualLottery (authorization (stateActivity .lottery))

theorem approval_lack_of_approval_and_incomplete_records_have_different_legal_results :
    (positiveLottery.stateApprovedContract).established ∧
    (positiveLottery.appliesGameRuleToLottery).established false ∧
    (positiveLottery.noDebt).established false ∧
    ((permitted (actualLottery .raffle) (authorization (stateActivity .raffle))).stateApprovedContract).established ∧
    (negativeLottery.stateApprovedContract).established false ∧
    (negativeLottery.appliesGameRuleToLottery).established ∧
    (negativeLottery.noDebt).established ∧
    unresolved (unknownLottery.stateApprovedContract) ∧
    unresolved (unknownLottery.noDebt) ∧
    disputed ({positiveLottery with approval.negativeReview := .found ruledOut}.stateApprovedContract) := by decide +kernel

private def lateGrant : Permit := {authorization (stateActivity .lottery) with grant.atTime := 60}
private def differentRegion : Permit := authorization {stateActivity .lottery with territory := "Bezirk B in einem anderen Land"}

theorem authorization_is_scoped_to_the_same_event_territory_and_legally_effective_contract_time :
    unresolved ((permitted actualLottery differentRegion).stateApprovedContract) ∧
    unresolved ((permitted actualLottery lateGrant).stateApprovedContract) ∧
    ((permitted actualLottery {lateGrant with legallyExtendsToThisEarlierContract := .yes}).stateApprovedContract).established ∧
    unresolved ((permitted actualLottery {lateGrant with legallyExtendsToThisEarlierContract := .yes,legallyEffectiveFrom := 56}).stateApprovedContract) ∧
    unresolved ((permitted actualLottery {lateGrant with grant.atTime := 53}).stateApprovedContract) ∧
    ((permitted actualLottery {lateGrant with grant.atTime := 53,operativeAtContractWhenSameMarker := .yes}).stateApprovedContract).established ∧
    unresolved ((permitted actualLottery {authorization (stateActivity .lottery) with expiresAt := .found (some 52)}).stateApprovedContract) :=
  by decide +kernel

#print axioms the_rule_applies_to_a_game_or_wager_and_the_linked_promise_from_its_actual_loser
#print axioms the_very_payment_and_its_claimed_recovery_reason_have_separate_statutory_conditions
#print axioms approval_lack_of_approval_and_incomplete_records_have_different_legal_results
#print axioms authorization_is_scoped_to_the_same_event_territory_and_legally_effective_contract_time

end GermanLegalLean.Verification.IndependentGameContracts
