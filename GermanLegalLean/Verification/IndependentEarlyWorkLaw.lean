import GermanLegalLean.Statutes.BGB.WorkProgressPayments
import GermanLegalLean.Statutes.BGB.WorkDefectLimitation

namespace GermanLegalLean.BGB.IndependentEarlyWorkLaw

open Std.Time
open AvoidanceGrounds (Moment Observation)
open WorkContracts
open WorkProgressPayments (ComponentRef FinancialSecurity Material Position Itemization ProgressRequest)
open WorkDefects
open WorkDefectLimitation (ClaimRef WorkGroup AcceptanceStart Clock TimeBarEffect CustomerDeclaration Invocation PaymentExtent WithholdingExercise)

set_option maxHeartbeats 18000000
set_option maxRecDepth 11000

private def civil (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,second⟩

private def may (d : Day.Ordinal) : Moment := civil 2028 5 d
private def mayOcc (d : Day.Ordinal) : Observation := .occurred (may d)
private def contractAt := civil 2028 2 10
private def asOf := civil 2040 7 29
private def key : WorkRef := ⟨"Auftrag AW-44","Akustikstudio Eibenau","Ariel Sevim","Aufnahme- und Dämpfungssystem K-5"⟩
private def r : Review := ⟨key,asOf,.occurred contractAt,.yes,.yes,.yes⟩
private def unsigned : Review :=
  {r with concluded := .absent,contractBetweenTheseParties := .no,legallyClassifiedAsWorkContract := .unknown}
private def denied (g : Guard) : Bool := g.established false
private def undetermined (g : Guard) : Bool := !g.established && !g.established false

private def promise : Promise := ⟨key,.otherResultOfWork "Nachgewiesene Pegelreduktion um 7 dB im Prüfraum",.yes⟩
private def pricing : PricingReview := ⟨key,.noExpressTerm .yes,
  some ⟨key,"Fachgewerbliche Messreihe und Montage",.yes⟩,.notDetermined .yes,
  .applicable "Maßgebliche Kostentaxe G-29" (.found 25000) .yes,.found 31000,.yes⟩

theorem possible_result_contractual_promise_and_pricing_have_distinct_evidence :
    (promise.canBeSubject unsigned).established ∧ denied (promise.owed unsigned) ∧
    (promise.owed r).established ∧ denied ({promise with result := .mereServices}.owed r) ∧
    (pricing.implied r).established ∧ pricing.amount r = some (.byTariff 25000) ∧
    ({pricing with tariff := .absent .yes}.amount r) = some (.byCustom 31000) ∧
    ({pricing with tariff := .unknown}.amount r) = none ∧
    denied ({pricing with agreement := .gratuitous .yes}.implied r) ∧
    ({pricing with agreement := .express "Preisabrede C-12" (.agreed (.found 18000) .yes) .yes}.amount r) =
      some (.express 18000) := by decide

private def estimate : EstimateReview := ⟨key,"Kostenanschlag E-27",
  .occurred (civil 2028 1 26),.yes,.genuineDoubtAfterInterpretation .yes⟩

-- Der Unternehmer hat einen Kostenanschlag für das Vorhaben erstellt. Der angebotene
-- Werkvertrag kommt nicht zustande. Die Zweifelsregel betrifft dennoch den Kostenanschlag.
theorem legal_default_for_a_precontractual_estimate_survives_failed_contract_negotiations :
    (estimate.defaultWithoutFee r).established ∧
    (estimate.defaultWithoutFee unsigned).established ∧
    undetermined ({estimate with doubtAfterInterpretingTheEstimateArrangement := .unknown}.defaultWithoutFee r) ∧
    denied ({estimate with
      doubtAfterInterpretingTheEstimateArrangement := .otherwiseDetermined "Gesonderte Preisabrede zum Kostenanschlag" .yes}.defaultWithoutFee r) := by decide

private def installed : ComponentRef := ⟨key,"Kalibrierter Halter H-19"⟩
private def panel : ComponentRef := ⟨key,"Sondergefertigtes Paneel M-32"⟩
private def service : Position := ⟨installed,.yes,.performance (mayOcc 16) .yes,.found 18000,.yes,.no⟩
private def security : FinancialSecurity := ⟨panel,"Garantie Q-32",.otherPaymentPromise,"Kreditversicherer M",
  .creditInsurer,key.customer,mayOcc 18,.yes,.yes⟩
private def material : Material := ⟨panel,.yes,.individuallyMadeAndOffered (mayOcc 17) .yes .yes,
  .security,.financialSecurity security⟩
private def merchandise : Position := ⟨panel,.yes,.material material,.found 9000,.yes,.yes⟩
private def statement (received : Day.Ordinal) : Itemization :=
  ⟨key,"Liste S-11",key.customer,mayOcc received,[installed.id,panel.id],.yes,.yes⟩
private def progress (received : Day.Ordinal := 20) : ProgressRequest :=
  ⟨key,"Abschlag F-21",[service,merchandise],statement received,.notYet .yes⟩
private def offset : WorkProgressPayments.Withholding :=
  ⟨key,(progress 20).id,installed,.yes,.regular 3000 .yes⟩

theorem progress_separates_rendered_value_customer_choice_security_and_burden_of_proof :
    let p := progress 20
    let invalidSecurity := {security with permittedToOperateWithinGermanScope := .no}
    let wrongIssuer := {merchandise with rendered := .material {material with assurance := .financialSecurity invalidSecurity}}
    let wrongChoice := {merchandise with rendered := .material {material with choice := .ownership}}
    let notRendered := {service with rendered := .performance .absent .yes}
    let alreadyAccepted := {p with acceptance := .occurred key (mayOcc 29) .yes}
    p.cents r = some 27000 ∧ (p.conformityBurdenOnContractor r).established ∧
    (offset.amount p r) = some 6000 ∧
    denied ({p with positions := [service,wrongIssuer]}.supported r) ∧
    denied ({p with positions := [service,wrongChoice]}.supported r) ∧
    denied ({p with positions := [notRendered,merchandise]}.supported r) ∧
    denied (alreadyAccepted.conformityBurdenOnContractor r) := by decide

-- Einzig vorgelegte Aufstellung stammt vom 12. Mai. Leistung am 16. Mai,
-- Sonderanfertigung am 17. Mai, Sicherheit am 18. Mai. Es gibt keinen Nachtrag.
theorem an_advance_schedule_cannot_prove_later_rendered_work :
    denied ((progress 12).supported r) ∧ (progress 12).cents r = none ∧ (progress 17).cents r = some 27000 := by decide

private def defectId : DefectRef := ⟨key,"Defekt D-18","Messprüfung H-37"⟩
-- Wirksame Abnahme in der Werkstatt am 29. Februar, Transportübergabe am 2. März.
private def inspected : Examination :=
  ⟨defectId,.occurred (civil 2028 3 2),civil 2028 2 29,.yes⟩
private def breachedQuality : MaterialDefect :=
  ⟨defectId,.agreed "Zugesagte Pegelreduktion um 7 dB" .yes .no,.absentOnReview .yes⟩
private def defect : DefectCase := ⟨inspected,.material breachedQuality⟩
private def cure : CureRequest := ⟨⟨defectId,.cure,.cure635,.yes,.yes,.yes⟩,
  "Nacherfüllung N-22",key.customer,mayOcc 13,.yes⟩
private def vote : CureElection := ⟨defectId,cure.id,key.contractor,.repair,mayOcc 16,.yes⟩
private def replacement : ReplacementReturn := ⟨defectId,cure.id,mayOcc 28,.yes,key.work,.yes,.yes⟩
private def expense : CureExpense := ⟨defectId,cure.id,"Transport T-93",.transport,.found 6200,.yes⟩

theorem legal_work_defect_uses_agreed_quality_and_the_linked_remedy_not_a_different_condition :
    let noneOfThat := {breachedQuality with quality := .ordinary .no .yes .yes .yes .no}
    let short := {breachedQuality with
      quality := .agreed "Farbe" .yes .yes
      equivalence := .insufficientQuantity (.found 10) (.found 7) .yes}
    let thirdRight : ThirdPartyRight := ⟨defectId,"Leasingrecht LG-62","Lara Tran",.yes,.no⟩
    let adverse := ({examination := inspected, basis := .legal ⟨defectId,[thirdRight],.yes⟩} : DefectCase)
    (defect.established r).established ∧
    denied (noneOfThat.established inspected r) ∧
    (short.established inspected r).established ∧ (adverse.established r).established ∧
    (cure.eligibility.available defect r).established ∧
    denied ({cure.eligibility with path := .reduction638}.available defect r) ∧
    undetermined ({cure.eligibility with noControllingContraryProvision := .unknown}.available defect r) := by decide

theorem method_and_costs_belong_to_this_cure_and_replacement_to_the_same_original_work :
    (vote.available cure defect r).established ∧
    denied ({vote with informedCustomer := mayOcc 11}.available cure defect r) ∧
    denied ({vote with maker := key.customer}.available cure defect r) ∧
    (expense.borneByContractor cure defect r).established ∧
    denied ({expense with necessaryForThisCure := .no}.borneByContractor cure defect r) ∧
    (replacement.available cure defect r).established ∧
    denied ({replacement with oldWork := "Anderes Auftragssystem"}.available cure defect r) := by decide

private def claim : ClaimRef := ⟨defectId,"Nacherfüllungsanspruch NA-43",.cure,.yes⟩
private def acceptance : AcceptanceStart := ⟨key,"Werkstattabnahme A-77",.occurred (civil 2028 2 29),.acceptance .yes⟩
private def base (group : WorkGroup) : Clock :=
  let ordinaryBasis := {Limitation.Claim.synthetic claim.id with
    creation := .known (civil 2028 2 29).day, knowledge := .known (civil 2028 5 13).day}
  ⟨claim,group,acceptance,some ⟨claim,ordinaryBasis,.yes⟩,.no,.unchangedAfterReview .yes⟩
private def movable := base (.thing "Aufnahmegerät" (.direct .alteration) .yes .yes)
private def construction := base (.construction "Festes Studioschallbauwerk" .building .yes)
private def serviceResult := base (.other .yes)

private def endsOn (c : Clock) (expected : Moment) : Bool :=
  (c.lastDay defect r).any (fun actual => compare actual expected.day == .eq)

theorem leap_day_acceptance_and_regular_periods_start_at_their_distinct_events :
    endsOn movable (civil 2030 2 28) ∧
    denied (movable.elapsedAt defect r (civil 2030 2 28 86399)) ∧
    (movable.elapsedAt defect r (civil 2030 3 1)).established ∧
    endsOn construction (civil 2033 2 28) ∧
    endsOn serviceResult (civil 2031 12 31) ∧
    ({movable with beginning := {acceptance with receiptOrCompletion := .occurred (civil 2028 2 6)}}.lastDay defect r) = none ∧
    ({movable with beginning := {acceptance with
      receiptOrCompletion := .absent
      basis := .absentAfterReview .yes}}.lastDay defect r) = none := by decide

theorem fraud_keeps_the_construction_floor_and_typed_calendar_adjustments :
    let concealment := {construction with contractorFraudulentlyConcealedThisDefect := .yes}
    let fromMoreRecent := {movable with contractorFraudulentlyConcealedThisDefect := .yes}
    let shortened := {concealment with history := .adjusted (civil 2033 2 28).day (civil 2032 12 31).day .yes}
    let prolonged := {concealment with history := .adjusted (civil 2033 2 28).day (civil 2033 4 6).day .yes}
    endsOn concealment (civil 2033 2 28) ∧
    endsOn fromMoreRecent (civil 2031 12 31) ∧
    (shortened.lastDay defect r).isNone ∧ endsOn prolonged (civil 2033 4 6) ∧
    undetermined ({movable with contractorFraudulentlyConcealedThisDefect := .unknown}.elapsedAt defect r (civil 2032 2 2)) := by decide

-- Die ausdrücklich identifizierte Werkmängelforderung soll laut Fremdfristakte bereits
-- 2024 entstanden und 2027 abgelaufen sein, obwohl dieser Werkvertrag 2028 geschlossen wird.
theorem regular_clock_does_not_establish_creation_and_expiry_before_this_work_contract :
    let early := {Limitation.Claim.synthetic claim.id with
      creation := .known (civil 2024 9 10).day, knowledge := .known (civil 2024 10 10).day}
    let inconsistency := {serviceResult with regular := some ⟨claim,early,.yes⟩}
    (inconsistency.lastDay defect r).isNone ∧
    undetermined (inconsistency.elapsedAt defect r (civil 2028 5 2)) := by decide

private def action (kind : WorkDefectLimitation.ActionKind) (atTime : Moment) : TimeBarEffect :=
  let declaration : CustomerDeclaration :=
    ⟨defectId,"Erklärung V-9",key.customer,key.contractor,kind,.occurred atTime,.yes⟩
  let later : Invocation :=
    ⟨key,key.contractor,claim.id,declaration.id,.occurred (civil 2030 3 6),.yes⟩
  ⟨declaration,.cure movable,.actual .yes,some later,.no⟩

private def payment (e : TimeBarEffect) : PaymentExtent :=
  ⟨key,e.declaration.kind,e.declaration.id,"Vergütung U-73",.found 42000,.found 12500,.yes⟩
private def useWithholding (p : PaymentExtent) : WithholdingExercise :=
  ⟨key,p.declaration,key.customer,p.feeClaim,.occurred (civil 2030 3 8),.found 11000,.yes,.unknown⟩

theorem section_218_depends_on_expiry_at_receipt_specific_invocation_and_actual_exercise :
    let early := action .withdrawal (civil 2030 2 28 86399)
    let late := action .withdrawal (civil 2030 3 1)
    let reduction := action .reduction (civil 2030 3 1)
    let noPlea := {late with invokedByContractor := none}
    denied (early.ineffective defect r) ∧ (late.ineffective defect r).established ∧
    ({late with status := .excusedBy635Three .yes}.ineffective defect r).established ∧
    undetermined (noPlea.ineffective defect r) ∧
    (payment late).amount late defect r = some 12500 ∧
    ((useWithholding (payment late)).contractorMayWithdraw (payment late) late defect r).established ∧
    denied ((useWithholding (payment reduction)).contractorMayWithdraw (payment reduction) reduction defect r) := by decide

#print axioms possible_result_contractual_promise_and_pricing_have_distinct_evidence
#print axioms legal_default_for_a_precontractual_estimate_survives_failed_contract_negotiations
#print axioms progress_separates_rendered_value_customer_choice_security_and_burden_of_proof
#print axioms an_advance_schedule_cannot_prove_later_rendered_work
#print axioms legal_work_defect_uses_agreed_quality_and_the_linked_remedy_not_a_different_condition
#print axioms method_and_costs_belong_to_this_cure_and_replacement_to_the_same_original_work
#print axioms leap_day_acceptance_and_regular_periods_start_at_their_distinct_events
#print axioms fraud_keeps_the_construction_floor_and_typed_calendar_adjustments
#print axioms regular_clock_does_not_establish_creation_and_expiry_before_this_work_contract
#print axioms section_218_depends_on_expiry_at_receipt_specific_invocation_and_actual_exercise

-- Derselbe Chronologiefehler ist beim für § 218 geprüften Primärleistungsanspruch sichtbar.
theorem section_218_keeps_a_primary_expiry_before_formation_unresolved :
    let checked := action .withdrawal (civil 2028 6 4)
    let wrongPrimary : WorkDefectLimitation.OriginalPerformance :=
      ⟨defectId,"Unmögliche Altleistung P-48",(civil 2027 12 31).day,.yes⟩
    let refusal : Invocation := ⟨key,key.contractor,wrongPrimary.claim,checked.declaration.id,.occurred (civil 2028 6 20),.yes⟩
    undetermined ({checked with clock := .primary wrongPrimary,invokedByContractor := some refusal}.ineffective defect r) := by decide

#print axioms section_218_keeps_a_primary_expiry_before_formation_unresolved

theorem itemization_and_security_must_be_present_at_the_relevant_cutoff :
    denied ((progress 16).supported r) ∧
    denied ((progress 17).supported {r with asOf := civil 2028 5 17 86399}) ∧
    (progress 17).cents {r with asOf := civil 2028 5 18 0} = some 27000 := by decide

#print axioms itemization_and_security_must_be_present_at_the_relevant_cutoff

end GermanLegalLean.BGB.IndependentEarlyWorkLaw
