import GermanLegalLean.Statutes.BGB.CommunityLiquidationBalances

namespace GermanLegalLean.BGB.CommunityLiquidationBalancesCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunityJointManagement
open CommunityLiquidation CommunityLiquidationAssets CommunityLiquidationBalances
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe P44","Julia Arnold","Omar Frank"⟩
private def couple : Couple := ⟨spouses,150,730,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag M71",.known 150,730,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft H41",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin X7","Notarin D2","Urkunde H49",
  ⟨spouses.first,spouses.first,"Termin X7",.known 150,.yes⟩,⟨spouses.second,spouses.second,"Termin X7",.known 150,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 44,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 190,.yes,.yes,.yes⟩
private def former : Community := ⟨agreement,350,.yes⟩
private def formerlyJoint : JointManagement := ⟨former,.joint "Gemeinsame Verwaltung J7" .yes⟩
private def remaining : UndividedPool := ⟨former,.known 410,.yes,.yes,none⟩
private def activeSettlement : SettlementContext := ⟨⟨agreement,640,.no⟩,remaining,.formerSpouses .yes⟩
private def payments : SettlementPlan := ⟨activeSettlement,.paymentOfPoolLiabilities,.noDeparture .yes⟩
private def distributing : SettlementPlan := ⟨activeSettlement,.divisionOfSurplus,.noDeparture .yes⟩

private def heldClaim (key : DebtKey) (established : Evidence) : CommunityJointLiability.PoolReview :=
  ⟨⟨formerlyJoint,key.id,key.debtor,key.creditor,established⟩,
    .single (.other "Gesetzliche Verbindlichkeit außerhalb der besonderen Ausnahmen" .yes)⟩
private def ordinaryKey : DebtKey := ⟨"Fällige Schuld J8",spouses.second,"Gläubigerin A53"⟩
private def dueDebt : PoolDebt := {
  key := ordinaryKey,agreement := contract.id,balanceAt := 640,outstandingCents := 15000,
  basis := .provedDuringJointManagement (heldClaim ordinaryKey .yes),
  balanceEstablished := .yes,isDue := .yes,disputedDebt := .no,necessaryPoolPayment := .yes }
private def paidDebt : PoolDebt := {dueDebt with outstandingCents := 0}
private def laterKey : DebtKey := ⟨"Noch nicht fällige Schuld A3",spouses.first,"Gläubiger B3"⟩
private def deferredDebt : PoolDebt := {
  dueDebt with
  key := laterKey
  outstandingCents := 3000
  basis := .provedDuringJointManagement (heldClaim laterKey .yes)
  isDue := .no
  reserve := some ⟨laterKey,640,3000,3500,.yes,.yes⟩
}
private def disputedKey : DebtKey := ⟨"Streitige Schuld L35",spouses.second,"Gläubigerin H5"⟩
private def disputedDebt : PoolDebt := {
  dueDebt with
  key := disputedKey
  outstandingCents := 2000
  basis := .provedDuringJointManagement (heldClaim disputedKey .disputed)
  balanceEstablished := .unknown
  isDue := .unknown
  disputedDebt := .yes
  reserve := some ⟨disputedKey,640,2000,2000,.yes,.yes⟩
}
private def dueReview : DebtReview := ⟨payments,dueDebt⟩
private def deferredReview : DebtReview := ⟨payments,deferredDebt⟩
private def disputeReview : DebtReview := ⟨payments,disputedDebt⟩
private def aloneOwes : DebtReview :=
  {dueReview with debt.burden := .current ordinaryKey 640 spouses.second .yes}
private def otherDebtBurden : DebtReview :=
  {dueReview with debt.burden := .current {ordinaryKey with creditor := "Fremde Gläubigerin"} 640 spouses.second .yes}
private def insufficientReserve : PoolDebt :=
  {deferredDebt with reserve := some ⟨laterKey,640,3000,2500,.yes,.yes⟩}

private def ledger : LiabilityAccount := ⟨payments,[dueDebt,deferredDebt,disputedDebt],.yes,.yes⟩
private def afterPayment : LiabilityAccount := {ledger with debts := [paidDebt,deferredDebt,disputedDebt]}
private def available : CashReview := ⟨ledger,8000,.yes⟩
private def adequate : CashReview := {available with availableCents := 18000}
private def partiallyKnown : CashReview := {available with account.exhaustiveForThisPool := .unknown}
private def alternativeDebtPayments : SettlementAgreement :=
  ⟨"Wirksame Abrede zu Schuldentilgung B7",contract.id,.known 520,[.paymentOfPoolLiabilities],.yes,.yes⟩
private def alternativePaidLedger : LiabilityAccount := {afterPayment with
  plan.alternatives := .identified alternativeDebtPayments .yes
  debts := [paidDebt,
    {deferredDebt with alternativeHandling := some ⟨alternativeDebtPayments.id,deferredDebt.key,640,3000,.yes⟩},
    {disputedDebt with alternativeHandling := some ⟨alternativeDebtPayments.id,disputedDebt.key,640,2000,.yes⟩}]}

private def surplus : SurplusReview :=
  ⟨distributing,afterPayment,32000,.replacement "Ersatz W81" spouses.first 8000 640 .yes,.noneOwed .yes,.yes⟩
private def odd : SurplusReview :=
  {surplus with remainingGrossCents := 32001,firstSpouseReplacement := .noneOwed .yes}
private def withLargeDebt : SurplusReview :=
  {surplus with firstSpouseReplacement := .replacement "Ersatz F8" spouses.first 50000 640 .yes}
private def credit : CreditReview := ⟨withLargeDebt,spouses.first,spouses.second,700,some (670,77000,.yes),.yes⟩
private def onlySmallDebt : CreditReview :=
  ⟨surplus,spouses.first,spouses.second,700,some (670,16000,.yes),.yes⟩

private def otherKey : DebtKey := ⟨"Fällige Schuld M13",spouses.first,"Gläubiger Z6"⟩
private def otherDue : PoolDebt := {dueDebt with
  key := otherKey
  basis := .provedDuringJointManagement (heldClaim otherKey .yes)
  outstandingCents := 4000}
private def mixedPlan : SettlementPlan := {payments with
  alternatives := .limitedTo alternativeDebtPayments [dueDebt.settlementSubject] .yes}
private def covered : PoolDebt := {dueDebt with
  alternativeHandling := some ⟨alternativeDebtPayments.id,dueDebt.key,640,1800,.yes⟩}
private def coveredReview : DebtReview := ⟨mixedPlan,covered⟩
private def uncoveredReview : DebtReview := ⟨mixedPlan,otherDue⟩
private def mixedLedger : LiabilityAccount := ⟨mixedPlan,[covered,otherDue],.yes,.yes⟩
private def mixedCash : CashReview := ⟨mixedLedger,2500,.yes⟩
private def afterMixedTreatment : LiabilityAccount :=
  {mixedLedger with debts := [covered,{otherDue with outstandingCents := 0}]}
private def mixedSurplus : SurplusReview := {surplus with liabilityAccount := afterMixedTreatment}
private def mismatchedEnd : SurplusReview := {surplus with plan.context.undivided.ended := .known 425}
private def uncertainCash : CashReview :=
  ⟨{ledger with debts := [{dueDebt with necessaryPoolPayment := .unknown}]},14999,.yes⟩
private def knownZero : SurplusReview :=
  ⟨distributing,{ledger with debts := []},0,.noneOwed .yes,.noneOwed .yes,.yes⟩
private def noKnownReplacement : SurplusReview := {knownZero with firstSpouseReplacement := .unknown}
private def unpricedCredit : CreditReview :=
  ⟨noKnownReplacement,spouses.first,spouses.second,700,some (680,25,.yes),.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 43000
set_option maxHeartbeats 90000000

theorem lawful_payment_precedes_distribution_but_unmatured_or_disputed_debt_requires_reserve :
    dueReview.priority.established ∧ (dueDebt.toPay activeSettlement).established ∧
    deferredReview.mustReserve.established ∧
    (deferredDebt.toPay activeSettlement).established false ∧
    disputeReview.mustReserve.established ∧ (disputedDebt.toPay activeSettlement).established false ∧
    openGuard disputeReview.priority ∧
    ({deferredReview with debt.outstandingCents := 0}.mustReserve).established false ∧
    openGuard ({disputeReview with debt.reserve := none}.mustReserve) :=
  by decide

theorem a_proven_sole_internal_burden_prevents_that_partys_pool_demand_but_preserves_external_classification :
    aloneOwes.priority.established ∧ (aloneOwes.internalDemandExcluded spouses.second).established ∧
    (aloneOwes.internalDemandExcluded spouses.first).established false ∧
    openGuard (otherDebtBurden.internalDemandExcluded spouses.second) ∧
    (aloneOwes.debt.toPay activeSettlement).established :=
  by decide

theorem only_the_positive_confirmed_cash_shortfall_for_payment_needs_realization :
    available.account.amountForPayment = 15000 ∧ available.gapToCover = 7000 ∧ available.mustRealize.established ∧
    adequate.gapToCover = 0 ∧ adequate.mustRealize.established false ∧
    openGuard partiallyKnown.mustRealize ∧
    ({available with account.debts := [dueDebt,dueDebt]}.mustRealize).established false :=
  by decide

theorem equal_shares_follow_confirmed_payments_and_required_reserves_without_rounding :
    afterPayment.readyForSurplus.established ∧ afterPayment.securedRequiredCents = 5000 ∧
    surplus.distributableBeforeCredit = 27000 ∧ surplus.allocatedHalfCents = 35000 ∧ surplus.shareDetermined.established ∧
    odd.allocatedHalfCents = 27001 ∧ odd.shareDetermined.established ∧
    ({surplus with liabilityAccount := ledger}.shareDetermined).established false ∧
    ({surplus with liabilityAccount.debts := [paidDebt,insufficientReserve,disputedDebt]}.shareDetermined).established false ∧
    ({surplus with liabilityAccount := alternativePaidLedger}.shareDetermined).established :=
  by decide

theorem deduction_is_capped_by_the_share_and_only_a_confirmed_remaining_debt_persists :
    credit.applies.established ∧ credit.creditHalfCents = 77000 ∧ credit.remainingHalfCents = 23000 ∧
    credit.residualOwed.established ∧ onlySmallDebt.creditHalfCents = 16000 ∧
    onlySmallDebt.residualOwed.established false ∧
    openGuard ({credit with offsetAppliedOnCompletedDivision := none}.residualOwed) ∧
    ({credit with residualOutstandingAtAssessment := .no}.residualOwed).established false ∧
    openGuard ({surplus with secondSpouseReplacement := .replacement "Ersatz W81" spouses.second 8000 640 .yes}.shareDetermined) :=
  by decide

theorem partial_agreement_leaves_other_debt_statutory_and_participates_in_aggregate_accounts :
    coveredReview.priority.established false ∧ uncoveredReview.priority.established ∧
    mixedCash.mustRealize.established ∧ mixedCash.gapToCover = 1500 ∧
    mixedSurplus.shareDetermined.established ∧ mixedSurplus.allocatedHalfCents = 38200 ∧
    openGuard ({mixedSurplus with liabilityAccount.debts :=
      [{covered with alternativeHandling := none},{otherDue with outstandingCents := 0}]}.shareDetermined) := by
  decide

theorem monetary_comparisons_only_refute_from_valid_comparable_complete_figures :
    openGuard uncertainCash.mustRealize ∧
    openGuard ({uncertainCash with account.exhaustiveForThisPool := .no}.mustRealize) ∧
    ({uncertainCash with account.debts := [{dueDebt with necessaryPoolPayment := .no}]}.mustRealize).established false ∧
    knownZero.shareDetermined.established false ∧ openGuard noKnownReplacement.shareDetermined ∧
    openGuard unpricedCredit.applies ∧ openGuard unpricedCredit.residualOwed ∧
    openGuard mismatchedEnd.shareDetermined ∧ (mismatchedEnd.shareDetermined.gaps.any (·.evidence == .disputed)) := by
  decide

private def demo (id story : String) (findings : List (Branch String)) (atTime : Tick := 640) : PackageCase :=
  ⟨"TGM-" ++ id,story,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "FAELLIGE-UNSTREITIGE-GESAMTGUTSVERBINDLICHKEIT" "Für die fällige, unstreitige Gesamtgutsverbindlichkeit steht eine offene Forderung von 150 Euro fest."
    (dueReview.rules spouses.second),
  demo "NOCH-NICHT-FAELLIGE-GESAMTGUTSVERBINDLICHKEIT" "Die offene Gesamtgutsverbindlichkeit ist noch nicht fällig. Ihr rechtlich erforderlicher Sicherungsbedarf beträgt 30 Euro."
    (deferredReview.rules spouses.first),
  demo "STREITIGE-GESAMTGUTSVERBINDLICHKEIT" "Die Forderung ist streitig und wäre bei nachgewiesenem Bestand eine Gesamtgutsverbindlichkeit. Der Sicherungsbedarf beträgt nach konkreter Prüfung 20 Euro."
    (disputeReview.rules spouses.second),
  demo "SICHERUNGSBETRAG-OFFEN" "Die Forderung ist streitig. Ihr möglicher Bezug zur Masse steht fest. Die erforderliche Höhe der Zurückbehaltung ist noch ungeklärt."
    (({disputeReview with debt.reserve := none}).rules spouses.second),
  demo "INTERN-ALLEIN-VERPFLICHTETER-EHEGATTE" "Der gegenüber der Gläubigerin persönlich verpflichtete Ehegatte trägt diese Schuld auch intern allein und verlangt ihre Berichtigung aus der Masse."
    (aloneOwes.rules spouses.second),
  demo "INNENZUORDNUNG-FUER-ANDEREN-GLAEUBIGER" "Die interne Zuordnung erfasst zwar einen ähnlich beschriebenen Schuldgrund, aber eine Forderung eines anderen Gläubigers."
    (otherDebtBurden.rules spouses.second),
  demo "FEHLBETRAG-FUER-SCHULDENTILGUNG" "Für die 150 Euro notwendigen Zahlungen aus der Masse sind 80 Euro Geldmittel verfügbar. Der konkret geprüfte Rest erfordert eine Umsetzung von Vermögen."
    [available.rule],
  demo "GELDMITTEL-REICHEN-AUS" "Die konkret belegten Geldmittel übersteigen die aus der Masse erforderlichen Zahlungen."
    [adequate.rule],
  demo "VERBINDLICHKEITSVERZEICHNIS-UNVOLLSTAENDIG" "Die Zahlungsdaten der erfassten Forderungen sind gegeben. Der Bestand aller relevanten Gesamtgutsverbindlichkeiten ist noch nicht vollständig geklärt."
    [partiallyKnown.rule],
  demo "UEBERSCHUSS-NACH-BERICHTIGUNG-UND-RESERVE" "Die fälligen Forderungen sind berichtigt. Vom verbliebenen Vermögen von 320 Euro sind 55 Euro tatsächlich zurückbehalten. Der rechtlich erforderliche Sicherungsbedarf beträgt 50 Euro. 80 Euro Ersatz sind dem Gesamtgut noch geschuldet."
    [surplus.rule],
  demo "HALBER-CENT-OHNE-RUNDUNG" "Nach Berichtigung und Zurückbehaltung verbleiben 270 Euro und ein Cent. Beträge werden für die hälftige Teilung genau dargestellt."
    [odd.rule],
  demo "UEBERSCHUSS-BEI-OFFENER-FAELLIGER-FORDERUNG-VORZEITIG" "Eine noch nicht berichtigte fällige Verbindlichkeit ist in der Bewertung enthalten."
    [({surplus with liabilityAccount := ledger}).rule],
  demo "UEBERSCHUSS-NACH-WIRKSAM-VEREINBARTER-BERICHTIGUNG" "Die Verbindlichkeiten sind wirksam nach einer abweichenden Vereinbarung berichtigt. Für die Verteilung des verbleibenden Überschusses gilt die gesetzliche Regelung."
    [({surplus with liabilityAccount := alternativePaidLedger}).rule],
  demo "ANRECHNUNG-DECKT-KLEINEREN-ERSATZ-VOLLSTAENDIG" "Die ausstehende Ersatzschuld von 80 Euro kann vollständig auf den hälftigen Anteil in der Auseinandersetzung angerechnet werden."
    onlySmallDebt.rules 700,
  demo "ANRECHNUNG-BIS-ANTEIL-UND-RESTSCHULD" "Die Ersatzschuld beträgt 500 Euro. Bei vollzogener Teilung wurden 385 Euro angerechnet. Weitere Leistungen liegen nach der Fallprüfung noch nicht vor."
    credit.rules 700,
  demo "ANRECHNUNG-NOCH-NICHT-VOLLZOGEN" "Der ordnungsgemäß bestimmte Anteil steht fest. Ob die Teilung und konkrete Anrechnung wirksam erfolgt sind, ist noch offen."
    ({credit with offsetAppliedOnCompletedDivision := none}.rules) 700,
  demo "TEILABREDE-ANDERE-SCHULD-BLEIBT-GESETZLICH" "Die Abrede erfasst eine Forderung. Eine andere fällige Masseschuld von 40 Euro unterliegt § 1475. Dafür sind noch 25 Euro liquide einsetzbar."
    (coveredReview.rules spouses.second ++ uncoveredReview.rules spouses.first ++ [mixedCash.rule]),
  demo "UEBERSCHUSS-NACH-TEILABREDE" "Die andere Schuld ist vollständig berichtigt. Die auf eine Forderung begrenzte wirksame Abrede ist vollzogen und nimmt konkret 18 Euro vom verfügbaren Rest aus."
    [mixedSurplus.rule],
  demo "UEBERSCHUSS-WIDERSPRUCH-BEENDIGUNGSZEITPUNKT" "Zwei Akten nennen für dieselbe Gütergemeinschaft die Beendigung an Tag 410 und an Tag 425, jeweils mit bestätigtem Beleg."
    [mismatchedEnd.rule],
  demo "LIQUIDITAET-NUR-SCHEINBAR-AUSREICHEND" "Für die offene Schuld von 150 Euro stehen 149,99 Euro zur Verfügung. Ungeklärt ist die Zuordnung zur Zahlung aus der Masse."
    [uncertainCash.rule],
  demo "UNBEKANNTER-ERSATZ-KEIN-BELEG-FUER-NULL" "Der körperliche Vermögensrest ist null. Ob und in welcher Höhe ein Ehegatte dem Gesamtgut noch Ersatz schuldet, steht offen."
    ([noKnownReplacement.rule] ++ unpricedCredit.rules) 700]

def package : Package :=
  ⟨"community-liquidation-balances","Berichtigung der Gesamtgutsverbindlichkeiten und Teilung des Überschusses (§§ 1475–1476 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityLiquidationBalancesCases
