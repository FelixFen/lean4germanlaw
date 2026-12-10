import GermanLegalLean.Statutes.BGB.CommunityPostDivision

namespace GermanLegalLean.BGB.CommunityPostDivisionCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunityJointManagement
open CommunityLiquidation CommunityLiquidationAssets CommunityLiquidationBalances CommunityPostDivision
open CommunitySoleManagement (SoleManagement)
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
  key := ordinaryKey,agreement := contract.id,balanceAt := 640,outstandingCents := 10000,
  basis := .provedDuringJointManagement (heldClaim ordinaryKey .yes),
  balanceEstablished := .yes,isDue := .yes,disputedDebt := .no,necessaryPoolPayment := .yes }
private def divided : PartitionDebt := ⟨activeSettlement,dueDebt,"Teilung N3",.known 670,710,.yes,.yes,.unknown,.unknown⟩
private def alreadyPaid : PartitionDebt := {divided with debt.outstandingCents := 0}
private def outstandingNotPriced : PartitionDebt := {divided with
  debt.balanceEstablished := .unknown
  unpaidPositiveAtDivision := .yes}
private def conflictOnUnpaid : PartitionDebt := {alreadyPaid with unpaidPositiveAtDivision := .yes}
private def noPriorLiability : PersonalLiabilityAtDivision := ⟨ordinaryKey,spouses.first,670,.no⟩
private def external : ExternalReview := ⟨divided,spouses.first,some noPriorLiability⟩
private def alreadyPersonallyLiable : ExternalReview :=
  {external with priorPersonal := some {noPriorLiability with wasPersonallyLiable := .yes}}
private def asset : AllocatedObject := ⟨divided.partitionId,"Zugewiesenes Gerät M3",spouses.first,670,.yes,.yes⟩
private def unrelatedAsset : AllocatedObject := {asset with item := "Privatvermögen B7",legallyAllocatedInThisPartition := .no}
private def differentAsset : AllocatedObject := {asset with spouse := spouses.second}
private def noEnforcementNow : AllocatedObject := {asset with currentEnforcementAgainstThisObjectLawful := .no}

private def shortage : ShortageFile := ⟨divided.partitionId,spouses.first,ordinaryKey,710,.insolvencyNotAppropriate,.yes,10000,6500,.yes⟩
private def notice : SubsequentSecurity := ⟨ordinaryKey,asset.item,.known 685,.priorityNoticeByInjunction,.yes,.unknown⟩
private def raised : DefenseUse := ⟨ordinaryKey,spouses.first,.known 697,.yes,.yes⟩
private def priorJudgment : SubsequentJudgment := ⟨divided.partitionId,"Früherer Gläubiger H8",spouses.first,"Schuld E7",
  "Erfüllungsurteil J9",.known 705,.yes⟩
private def analogy : AnalogyReview := ⟨external,shortage,some notice,some raised,.yes,some priorJudgment,
  some (.legacy,.yes)⟩
private def sufficient : AnalogyReview := {analogy with shortage.legallyAvailableAllocatedAssetsCents := 12000}
private def unknownValue : AnalogyReview := {analogy with shortage.outstandingClaimAndAllocatedAssetsCompletelyMeasured := .unknown}
private def onlyPotentialDefense : AnalogyReview := {analogy with invocation := none}

private def interiorPlan : SettlementPlan := ⟨activeSettlement,.liabilityBetweenSpouses,.noDeparture .yes⟩
private def soloManager : SoleManagement := ⟨former,.sole spouses.second "Alleiniger Verwalter V7" .yes,
  spouses.second,spouses.first⟩
private def allocated : ReceiptsAtDivision := ⟨divided.partitionId,spouses.first,670,3000,.yes⟩
private def withSoleAdministration : InteriorReview := ⟨divided,interiorPlan,spouses.second,spouses.first,.sole soloManager .yes,
  .pool .yes,some allocated⟩
private def missingAllocation : InteriorReview := {withSoleAdministration with receipts := none}
private def wrongReceipts : InteriorReview := {withSoleAdministration with receipts := some {allocated with recipient := spouses.second}}
private def joint : InteriorReview := {withSoleAdministration with historical := .joint formerlyJoint .yes}
private def otherJoint : InteriorReview := {joint with respondent := spouses.first,beneficiary := spouses.second}
private def exclusivelyBorne : InteriorReview := {joint with allocation := .spouseAlone spouses.second .yes}
private def demand : CreditorDemand := ⟨ordinaryKey,spouses.first,.known 700,10000,.yes⟩
private def smallerDemand : CreditorDemand := {demand with amountCents := 2500}
private def belowHalfButAboveKnownReceipt : CreditorDemand := {demand with amountCents := 4000}
private def withoutPricedDebt : InteriorReview := {withSoleAdministration with debt := outstandingNotPriced}
private def privateDisposition : SettlementAgreement := ⟨"Abrede zwischen Ehegatten",contract.id,.known 650,
  [.liabilityBetweenSpouses],.yes,.yes⟩
private def alternative : InteriorReview := {joint with
  plan.context.review.reviewedAt := 650
  debt.settlement.review.reviewedAt := 650
  debt.debt.balanceAt := 650
  plan.alternatives := .limitedTo privateDisposition [dueDebt.settlementSubject] .yes}

private def status (rows : List (Branch String)) (id : String) : Guard :=
  (rows.find? (fun b => b.id == id)).map (·.guard) |>.getD .bottom
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 46000
set_option maxHeartbeats 100000000

theorem personal_joint_liability_is_added_only_for_the_unpaid_debt_and_correct_spouse_at_division :
    external.additionalDebtor.established ∧
    alreadyPersonallyLiable.additionalDebtor.established false ∧
    ({external with survivingDebt := alreadyPaid}.additionalDebtor).established false ∧
    ({external with survivingDebt := outstandingNotPriced}.additionalDebtor).established ∧
    openGuard ({external with survivingDebt := conflictOnUnpaid}.additionalDebtor) ∧
    ({external with survivingDebt.partition := .known 720}.additionalDebtor).established false ∧
    openGuard ({external with priorPersonal := none}.additionalDebtor) ∧
    openGuard ({external with priorPersonal := some {noPriorLiability with occurredAt := 660}}.additionalDebtor) ∧
    openGuard ({external with survivingDebt.balanceStillAppliesAtDivision := .unknown}.additionalDebtor) := by
  decide

theorem acquired_liability_covers_exactly_objects_allocated_to_this_spouse_and_not_current_enforcement_alone :
    (asset.within external).established ∧ (unrelatedAsset.within external).established false ∧
    (differentAsset.within external).established false ∧ (noEnforcementNow.within external).established ∧
    (status (external.rules noEnforcementNow)
      "konkreter-gegenstand-unterliegt-zum-pruefzeitpunkt-der-vollstreckung").established false := by
  decide

theorem shortage_and_its_actual_invocation_are_separate_and_survive_an_applicable_later_security :
    analogy.mayRefuse.established ∧ analogy.shortfall = 3500 ∧ (analogy.laterSecurity asset).established ∧
    analogy.invoked.established ∧ sufficient.mayRefuse.established false ∧
    openGuard unknownValue.mayRefuse ∧ onlyPotentialDefense.mayRefuse.established ∧ openGuard onlyPotentialDefense.invoked ∧
    (analogy.laterSecurity unrelatedAsset).established false ∧
    ({analogy with security := some {notice with acquired := .known 665}}.laterSecurity asset).established false := by
  decide

theorem exercise_of_the_defense_enables_distinct_judgment_and_specific_enforcement_consequences :
    analogy.finalJudgmentEffect.established ∧
    ({analogy with otherJudgment := some {priorJudgment with priorCreditor := ordinaryKey.creditor}}.finalJudgmentEffect).established false ∧
    openGuard ({analogy with otherJudgment := some {priorJudgment with partition := "Andere Teilung"}}.finalJudgmentEffect) ∧
    (status (analogy.rules asset) "herausgabe-zugeteilter-gegenstaende-zur-zwangsvollstreckung").established ∧
    (status (analogy.rules asset) "entsprechende-verantwortlichkeit-und-aufwendungsersatz-bei-einrede").established ∧
    (status (analogy.rules asset) "durch-vereinigung-erloschenes-verhaeltnis-gilt-gegenueber-glaeubiger-als-fortbestehend").established ∧
    (status (analogy.rules asset) "bestimmte-sonderverbindlichkeit-nach-insolvenzrechtlicher-reihenfolge").established := by
  decide

theorem sole_administrator_two_independent_caps_apply_and_unknown_receipts_do_not_block_the_half_cap :
    withSoleAdministration.soleHalf.established ∧ withSoleAdministration.soleByWhatReceived.established ∧
    withSoleAdministration.confirmedMaximumHalfCents = some 6000 ∧
    withSoleAdministration.protectedExcess demand = some 14000 ∧ (withSoleAdministration.excessEstablished demand).established ∧
    (withSoleAdministration.excessEstablished smallerDemand).established false ∧
    missingAllocation.soleHalf.established ∧ openGuard missingAllocation.soleByWhatReceived ∧
    missingAllocation.protectedExcess demand = some 10000 ∧ (missingAllocation.excessEstablished demand).established ∧
    openGuard (missingAllocation.excessEstablished belowHalfButAboveKnownReceipt) ∧
    (withSoleAdministration.excessEstablished belowHalfButAboveKnownReceipt).established ∧
    withoutPricedDebt.soleHalf.established ∧ withoutPricedDebt.confirmedMaximumHalfCents = some 6000 ∧
    openGuard wrongReceipts.soleByWhatReceived := by
  decide

theorem jointly_managing_spouses_are_reciprocally_protected_and_individual_debt_has_full_internal_protection :
    joint.jointHalf.established ∧ otherJoint.jointHalf.established ∧ joint.confirmedMaximumHalfCents = some 10000 ∧
    joint.soleHalf.established false ∧ exclusivelyBorne.jointHalf.established false ∧
    exclusivelyBorne.fullIndemnity.established ∧ exclusivelyBorne.confirmedMaximumHalfCents = some 0 ∧
    exclusivelyBorne.protectedExcess demand = some 20000 ∧
    alternative.jointHalf.established false ∧ external.additionalDebtor.established ∧
    ({joint with debt.debt.outstandingCents := 10001}.confirmedMaximumHalfCents = some 10001) := by
  decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"TGH-" ++ id,story,branches,some divided.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "PERSOENLICHE-HAFTUNG-NACH-TEILUNG" "Bei Teilung blieb eine konkrete Gesamtgutsverbindlichkeit von 100 Euro offen. Julia war dafür bis zur Teilung nachweislich nicht persönlich verpflichtet."
    (external.rules asset),
  demo "BEREITS-HAFTENDER-EHEGATTE" "Julia haftete diesem Gläubiger für dieselbe offene Verbindlichkeit bereits persönlich."
    (alreadyPersonallyLiable.rules asset),
  demo "SCHULD-BEI-TEILUNG-BEREITS-BERICHTIGT" "Die Forderung war bei der Teilung bereits vollständig berichtigt."
    (({external with survivingDebt := alreadyPaid}).rules asset),
  demo "POSITIVER-REST-HOEHE-OFFEN" "Der konkrete Schuldrest bei der Teilung ist nachgewiesen. Seine genaue Höhe ist noch ungeklärt. Julias bisherige Haftung für diese Forderung ist geprüft."
    (({external with survivingDebt := outstandingNotPriced}).rules asset ++ withoutPricedDebt.rules),
  demo "WIDERSPRUCH-REST-UND-BESTAETIGTE-NULL" "Beim Teilungsstichtag ist für dieselbe Schuld sowohl vollständige Berichtigung als auch ein positiver Rest belegt."
    (({external with survivingDebt := conflictOnUnpaid}).rules asset),
  demo "FRUEHERE-PERSOENLICHE-HAFTUNG-OFFEN" "Eine Prüfung der persönlichen Haftung zu einem anderen Tag liegt vor. Der Stand bei Teilung wurde noch nicht festgestellt."
    (({external with priorPersonal := some {noPriorLiability with occurredAt := 660}}).rules asset),
  demo "PRIVATVERMOEGEN-AUSSERHALB-DES-HAFTUNGSUMFANGS" "Der im Gläubigerschreiben bezeichnete Gegenstand war stets Privatvermögen und wurde Julia bei der Aufteilung nicht zugeteilt."
    (external.rules unrelatedAsset),
  demo "GEGENSTAND-DEM-ANDEREN-ZUGETEILT" "Das Gerät wurde im selben Vorgang ausschließlich Omar zugeteilt."
    (external.rules differentAsset),
  demo "ERFASSTES-GERAET-VOLLSTRECKUNG-SPAETER-AUSGESCHLOSSEN" "Das Gerät fiel bei der Teilung in Julias Haftungsumfang. Die spätere Vollstreckung in dieses konkrete Gerät ist nach gesonderter Prüfung ausgeschlossen."
    (external.rules noEnforcementNow),
  demo "DUERFTIGKEIT-35-EURO-UND-AUSUEBUNG" "Die vollstreckungsrechtlich berücksichtigte Masse deckt 65 Euro der offenen 100 Euro. Julia hat die Einrede erhoben. Eine später erlangte Vormerkung, der rangbezogene Anspruch aus Vermächtnis und das rechtskräftige Urteil zugunsten eines anderen Gläubigers sind konkret belegt."
    (analogy.rules asset),
  demo "BLOESSE-MOEGLICHKEIT-DER-EINREDE" "Die rechnerische Deckungslücke steht fest. Ob Julia die Einrede tatsächlich erhoben hat, wurde nicht festgestellt."
    (onlyPotentialDefense.rules asset),
  demo "WERTE-DER-GEGENSTAENDE-OFFEN" "Die zusätzlich haftenden Gegenstände sind bezeichnet. Die für den Gläubiger rechtlich verfügbare Masse ist noch nicht vollständig bewertet."
    (unknownValue.rules asset),
  demo "MASSE-DECKT-DIE-FORDERUNG" "Die beschränkte Haftungsmasse reicht zum Prüfzeitpunkt aus, um den bestätigten Forderungsrest zu decken."
    (sufficient.rules asset),
  demo "ALLEINVERWALTUNG-ZWEI-GRENZEN" "Omar verwaltete allein. Die bei Teilung offene und intern dem Gesamtgut zugeordnete Schuld beträgt 100 Euro. Julia erhielt daraus 30 Euro und wird von der Gläubigerin auf volle 100 Euro in Anspruch genommen."
    (withSoleAdministration.rules ++ [withSoleAdministration.excessRule demand]),
  demo "ALLEINVERWALTUNG-ERLANGTER-BETRAG-OFFEN" "Die Schuld von 100 Euro und frühere Alleinverwaltung sind festgestellt. Julias Ertrag aus der Aufteilung ist noch nicht beziffert."
    (missingAllocation.rules ++ [missingAllocation.excessRule demand]),
  demo "FORDERUNG-UNTER-HALBGRENZE-ERLANGTES-NOCH-OFFEN" "Die Halbschwelle der bestätigten Schuld beträgt 50 Euro. Die Gläubigerin verlangt 40 Euro. Der bei Teilung erlangte Wert bleibt offen und kann eine niedrigere Schwelle ergeben."
    (missingAllocation.rules ++ [missingAllocation.excessRule belowHalfButAboveKnownReceipt]),
  demo "GEMEINSAME-VERWALTUNG-BEIDE-RICHTUNGEN" "Julia und Omar waren gemeinsam verwaltungsberechtigt. Die offene Schuld ist im Innenverhältnis dem Gesamtgut zugeordnet."
    (joint.rules ++ otherJoint.rules ++ [joint.excessRule demand]),
  demo "INTERN-ALLEINIGE-LAST-VOLLSTAENDIGE-FREISTELLUNG" "Die bei der Teilung offene Verbindlichkeit in Höhe von 100 Euro fällt Omar im Innenverhältnis allein zur Last."
    (exclusivelyBorne.rules ++ [exclusivelyBorne.excessRule demand]),
  demo "INNENABREDE-FUER-BEZEICHNETE-SCHULD" "Die Ehegatten vereinbaren wirksam für die bezeichnete Restschuld eine andere interne Behandlung. Der selbstständige Außenanspruch der Gläubigerin wird getrennt geprüft."
    (alternative.rules ++ external.rules asset)]

def package : Package :=
  ⟨"community-post-division","Außen- und Innenhaftung nach Teilung des Gesamtguts (§§ 1480–1481 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityPostDivisionCases
