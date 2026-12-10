import GermanLegalLean.Statutes.BGB.PartnershipManagementReimbursement

namespace GermanLegalLean.Verification.IndependentPartnershipManagementReimbursement

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipManagementReimbursement
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 15000
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Kiefernweg Räder-GbR","Geschlossener eigener Vertrag V88"⟩
private def e (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def built : Formation :=
  ⟨r,e "Wirksamkeit der sozialen Gründungsvereinbarung" 90,["Erik","Iva","Kuno"],"Gemeinsamer Werkstattbetrieb",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Festgestellter Außenwille" 102,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨built,.found (some will),.found none⟩
private def inner := {c with actual := .found (some {will with participationAsSociety := .no, servesOnlyRelationsAmongMembers := .yes})}
private def members : Members := ⟨r,190,built.founders,.yes⟩
private def started : Occurrence := e "Tatsächlicher Beginn der Reparatur im Interesse der GbR" 145
private def service : Service := ⟨r,"Vorgang Reparatur Werkstattsäge K3","Erik",members,190,.toCapableSociety,.yes,.found started,.unknown⟩
private def fullyInternal := {service with scope := .internalMembers "Iva" .yes}
private def outlay : Expense := ⟨r,service.matter,"Ersatz P12","Erik",e "Zahlung eines für notwendig haltbaren Ersatzteils" 157,.yes,.yes,.found 8500,.unknown⟩
private def damage : Loss := ⟨r,service.matter,"Verlust L69 des eigenen Werkzeugs","Erik",e "Verlust durch konkrete Funkenbildung" 175,.yes,.yes,.found 9600,.unknown,.unknown⟩
private def request : AdvanceRequest := ⟨r,service.matter,"Erik","Nur für erforderliche noch offene Materialausgabe",e "Gesellschaft erhielt belegtes Vorschussverlangen" 129,
  r.company,.yes,.yes,.yes⟩
private def amount (expected : Nat) : Nat → Guard := fun got => .check "Konkret bezifferter Geldbetrag in EUR-Cent" (got == expected)
private def instant (expected : Tick) : Tick → Guard := fun got => .check "Konkret geprüfter Beginn der gesetzlichen Verzinsung" (got == expected)

theorem reasonable_outlays_immediate_losses_and_requested_advances_have_distinct_requirements :
    (outlay.reimbursableAmount service c (amount 8500)).established ∧
    (outlay.reimbursableAmount fullyInternal inner (amount 8500)).established ∧
    (outlay.reimbursableAmount service inner (amount 8500)).established false ∧
    (damage.reimbursableAmount service c (amount 9600)).established ∧
    ({damage with causedAsImmediateConsequence := .no}.reimbursable service c).established false ∧
    (request.owed service c).established ∧
    ({request with actuallyNecessitatedForPlannedManagement := .no}.owed service c).established false ∧
    ({request with legallyEffectiveRequest := .no}.owed service c).established false ∧
    unresolved ({request with legallyEffectiveRequest := .unknown}.owed service c) :=
  by decide +kernel

private def priorOutlay := {outlay with actuallySpent := e "Auslage im vorvertraglichen Stadium" 82}
private def priorService := {service with firstActualActivity := .found (e "Dienstbeginn für dieselbe Firma vor deren Vertrag" 70)}
private def priorDamage := {damage with suffered := e "Verlust aus der Geschäftsbesorgung vor Gesellschaftsgründung" 81}
private def priorRequest := {request with reached := e "Tatsächlich gegenüber der noch nicht bestehenden Gesellschaft zugegangen" 81}

theorem early_actual_outlays_are_a_distinct_path_that_requires_legal_adoption :
    unresolved (priorOutlay.eligible service c) ∧
    ({priorOutlay with earlierOutlayLegallyAssumedBySameSociety := .yes}.eligible service c).established ∧
    ({priorOutlay with earlierOutlayLegallyAssumedBySameSociety := .no}.eligible service c).established false :=
  by decide +kernel

private def funds : Acquired :=
  ⟨r,service.matter,"Rechtlich erlangter konkreter Barbestand S991","Erik",e "Erik erhält persönlich einen auftragsbezogenen Barbestand" 163,
    .money "EUR" (.found 8500),.yes,.yes,.unknown,.unknown⟩
private def use : PrivateUse :=
  ⟨r,service.matter,funds.benefit,"Erik",e "Erik verbraucht aus dem bestimmten Bestand Geld privat" 183,.found 7000,.yes,.yes,.unknown⟩
private def directCompany := {funds with acquiredBy := r.company}
private def wrongCash := {use with benefit := "Privatbestand der Person aus fremdem Geschäft"}
private def tooEarlyUse := {use with used := e "Verwendung vor Erlangung des fraglichen Geldes" 158}
private def ambiguousOrder := {use with used := e "Zweiter Vorgang bei gleicher Zeitmarke" 163}

theorem surrender_and_interest_for_personal_use_attach_to_the_actual_asset_and_its_own_event_order :
    (funds.toBeSurrendered service c).established ∧ (directCompany.toBeSurrendered service c).established false ∧
    (use.interestSince funds service c (instant 183)).established ∧
    (wrongCash.interestSince funds service c (instant 183)).established false ∧
    (tooEarlyUse.interestSince funds service c (instant 158)).established false ∧
    (use.interestSince {funds with notYetSurrenderedAsOfAssessment := .no} service c (instant 183)).established ∧
    unresolved (ambiguousOrder.interestSince funds service c (instant 163)) ∧
    ({ambiguousOrder with afterObtainingAtSharedMarker := .yes}.interestSince funds service c (instant 163)).established ∧
    (outlay.interestSince service c (instant 157)).established ∧ (damage.interestSince service c (instant 175)).established :=
  by decide +kernel

private def priorFunds := {funds with obtained := e "Erstzufluss angeblich aus der Geschäftsbesorgung vor der Gründung" 80}
private def impossibleFunds := {funds with kind := .money "EUR" (.found 0)}
private def unknownAmountUsed := {use with usedPartCents := .unknown}
private def zeroLoss := {damage with measuredCents := .found 0}
private def zeroExpense := {outlay with securedAmountCents := .found 0}

private def recognizedPriorService := {priorService with activityBeforeFormationLegallyAssumedByThisSociety := .yes}

theorem before_formation_expenses_losses_and_proceeds_need_subsequent_legal_assignment_while_a_preformation_request_is_disputed :
    unresolved (priorDamage.reimbursable priorService c) ∧
    unresolved (priorFunds.toBeSurrendered priorService c) ∧
    ({priorDamage with earlierLossLegallyAssumedByThisSociety := .yes}.reimbursable recognizedPriorService c).established ∧
    ({priorFunds with earlierAcquisitionLegallyAssignedToThisSociety := .yes}.toBeSurrendered recognizedPriorService c).established ∧
    disputed (priorRequest.owed service c) :=
  by decide +kernel

theorem actual_financial_loss_or_use_cannot_be_supported_by_affirmative_zero_amounts :
    disputed (unknownAmountUsed.interestSince impossibleFunds service c (instant 183)) ∧
    disputed (zeroLoss.interestSince service c (instant 175)) ∧
    disputed (zeroExpense.interestSince service c (instant 157)) :=
  by decide +kernel

private def privateUseAndStartAlias := {use with used := e started.name 183}

theorem the_same_event_cannot_establish_start_and_private_use_at_two_different_times :
    disputed (privateUseAndStartAlias.interestSince funds service c (instant 183)) :=
  by decide +kernel

#print axioms reasonable_outlays_immediate_losses_and_requested_advances_have_distinct_requirements
#print axioms early_actual_outlays_are_a_distinct_path_that_requires_legal_adoption
#print axioms surrender_and_interest_for_personal_use_attach_to_the_actual_asset_and_its_own_event_order
#print axioms before_formation_expenses_losses_and_proceeds_need_subsequent_legal_assignment_while_a_preformation_request_is_disputed
#print axioms actual_financial_loss_or_use_cannot_be_supported_by_affirmative_zero_amounts
#print axioms the_same_event_cannot_establish_start_and_private_use_at_two_different_times

end GermanLegalLean.Verification.IndependentPartnershipManagementReimbursement
