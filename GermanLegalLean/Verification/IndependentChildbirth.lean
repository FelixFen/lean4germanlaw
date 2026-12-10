import GermanLegalLean.Statutes.BGB.ChildbirthSpecialCases

namespace GermanLegalLean.Verification.IndependentChildbirth

open GermanLegalLean GermanLegalLean.BGB
open ChildbirthMaintenance ChildbirthSpecialCases
open MaintenanceOutsideMarriage (FamilyKey FamilyScope)
open MaintenancePerformance (DatedClaimEvent)
open MaintenanceWaiverAndDeath (PartyDeath FuneralGap)
open RelativeSupport (Review Measured)
open Deadlines (Date)
open Std.Time (PlainDate)

set_option maxRecDepth 17000
set_option maxHeartbeats 130000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == .disputed)
private def family : FamilyKey := ⟨"Durin Frey","Selma Frey","Jens Haag","Unverheiratete Eltern des Kindes, Anerkennung A90"⟩
private def date (y : Int) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Date :=
  PlainDate.ofYearMonthDayClip y m d
private def motherReview : Review :=
  ⟨⟨"A90-Betreuung",family.mother,family.father,"Genau zugeordneter Zeitraum oder Ausgabenposten"⟩,65,119,.yes⟩
private def fatherReview : Review :=
  ⟨⟨"A90-Betreuung Vater",family.father,family.mother,"Genau zugeordneter Betreuungsunterhalt"⟩,65,119,.yes⟩
private def burialReview : Review :=
  ⟨⟨"A90-Bestattung", "Inga Mann",family.father,"Konkret zugeordneter Bestattungskostenanteil"⟩,65,119,.yes⟩
private def scope (r : Review) : FamilyScope := ⟨r.context,family,.yes,.yes,.yes,.yes,.yes⟩
private def dated (r : Review) (id : String) (t : Tick) (d : Date) : DatedClaimEvent :=
  ⟨r.context,⟨id,t,.yes⟩,d,.yes⟩
private def birthDay := date 2026 6 10
private def born (r : Review) (kind : BirthKind := .live) (t : Tick := 45) : BirthRecord :=
  .occurred (dated r "Tatsächliche Geburt A90" t birthDay) kind .yes
private def c (r : Review) (day : Date) (b : BirthRecord := born r) : BirthContext :=
  ⟨scope r,b,day,.yes⟩

theorem statutory_birth_window_has_the_calculated_ends_and_correct_roles :
    ((c motherReview (date 2026 4 29) (born motherReview .live 78)).basicSupport motherReview).established = true ∧
    ((c motherReview (date 2026 4 28) (born motherReview .live 78)).basicSupport motherReview).established false = true ∧
    ((c motherReview (date 2026 8 5)).basicSupport motherReview).established = true ∧
    ((c motherReview (date 2026 8 6)).basicSupport motherReview).established false = true ∧
    ((c fatherReview (date 2026 7 1)).basicSupport fatherReview).established false = true := by decide +kernel

private def medicalDay := date 2026 8 7
private def medical : MedicalCost :=
  ⟨motherReview.context,family,dated motherReview "Nachgewiesene Rechnung A90-H" 65 medicalDay,
    "Ausgaben für entbindungsbedingte Nachversorgung",.childbirth,.yes,⟨motherReview.context,125000,.yes⟩⟩
private def finance : AnalogousFinancialReview :=
  ⟨motherReview.context,⟨motherReview.context,120000,.yes⟩,⟨motherReview.context,20000,.yes⟩,
    ⟨motherReview.context,70000,.yes⟩,.yes⟩
private def exactMedicalContext := c motherReview medicalDay

theorem separately_proved_medical_cost_does_not_require_the_basic_window :
    (medical.withAmount exactMedicalContext motherReview (fun amount => .check "Entbindungskosten 1250 EUR" (amount == 125000))).established = true ∧
    (finance.withAmount (.medical medical) exactMedicalContext motherReview
      (fun amount => .check "Nach Bedürftigkeit und Leistungsfähigkeit 700 EUR" (amount == 70000))).established = true ∧
    (({finance with benefitBeforeOwnResources.cents := 130000}).withAmount (.medical medical)
      exactMedicalContext motherReview (fun _ => .top)).established false = true ∧
    (({medical with expenseActuallyDueToThisExactPregnancyOrDelivery := .no}).withAmount
      exactMedicalContext motherReview (fun _ => .top)).established false = true := by decide +kernel

private def illness : WorkIncapacity :=
  ⟨motherReview.context,family,.pregnancyRelatedIllness,"Medizinisch bestätigte Schwangerschaftsfolgen",.yes,.yes⟩
private def motherEquity : EquityExtension :=
  ⟨motherReview.context,family,"Individuell bestimmter Verlängerungstag",.yes,.yes,.yes⟩
private def maternityEarliest := date 2026 2 10
private def afterThreeYears := date 2029 6 11
private def maternityScenario (d : Date) := c motherReview d
private def prenatalScenario (d : Date) := c motherReview d (born motherReview .live 78)

theorem four_month_gate_and_three_year_extension_are_not_unconditional_entitlements :
    (illness.support (prenatalScenario maternityEarliest) motherReview .unknown).established = true ∧
    (illness.support (prenatalScenario (date 2026 2 9)) motherReview .unknown).established false = true ∧
    (illness.support (maternityScenario maternityEarliest) motherReview .unknown).established false = true ∧
    (({illness with notWorkingBecauseOfEstablishedIncapacity := .no}).support
      (maternityScenario (date 2027 6 10)) motherReview .unknown).established false = true ∧
    (illness.support (maternityScenario (date 2029 6 10)) motherReview .unknown).established = true ∧
    unresolved (illness.support (maternityScenario afterThreeYears) motherReview .unknown) = true ∧
    (illness.support (maternityScenario afterThreeYears) motherReview (.found motherEquity)).established = true ∧
    (illness.support (maternityScenario afterThreeYears) motherReview
      (.found {motherEquity with existingCareOptionsConsidered := .no})).established false = true := by decide +kernel

private def fatherCare : ChildCareReview :=
  ⟨fatherReview.context,family,family.father,dated fatherReview "Aufnahme der tatsächlichen Betreuungsarbeit" 50 (date 2026 6 12),
    .yes,.yes,.unknown⟩
private def julyFatherContext := c fatherReview (date 2026 7 2)
private def lateSummerFather := c fatherReview (date 2026 8 12)

theorem fathers_case_is_limited_to_proven_child_care_and_profiled_start :
    (fatherCare.fathersCareSupport julyFatherContext fatherReview .unknown .fromActualCare).established = true ∧
    (fatherCare.fathersCareSupport julyFatherContext fatherReview .unknown .afterMothersEightWeekPeriod).established false = true ∧
    unresolved (fatherCare.fathersCareSupport julyFatherContext fatherReview .unknown .unresolved) = true ∧
    (fatherCare.fathersCareSupport lateSummerFather fatherReview .unknown .afterMothersEightWeekPeriod).established = true ∧
    (({fatherCare with providingCare := family.mother}).fathersCareSupport
      julyFatherContext fatherReview .unknown .fromActualCare).established false = true ∧
    (({fatherCare with employmentCannotReasonablyBeExpectedDueToCare := .no}).fathersCareSupport
      julyFatherContext fatherReview .unknown .fromActualCare).established false = true := by decide +kernel

private def motherDeath : MaternalDeath :=
  ⟨burialReview.context,family,family.mother,dated burialReview "Dokumentierter Tod im Wochenbett" 63 birthDay,
    .delivery,.yes,.yes,.unknown,.found none⟩
private def burialCost : FuneralGap :=
  ⟨burialReview.context,family.mother,"X26 Bestattung",⟨burialReview.context,240000,.yes⟩,
    ⟨burialReview.context,85000,.yes⟩,.yes,.yes⟩
private def funeral : MaternalFuneralCosts := ⟨motherDeath,burialCost,.yes⟩
private def burialContext := c burialReview birthDay

theorem maternal_causal_relation_and_residual_costs_are_both_necessary :
    (funeral.withDebt burialContext burialReview (fun amount => .check "1.550 EUR" (amount == 155000))).established = true ∧
    (({funeral with death.deathActuallyCausedByThisPregnancyOrDelivery := .no}).withDebt
      burialContext burialReview (fun _ => .top)).established false = true ∧
    (({funeral with costs.recoverableFromHeir.cents := 240000}).withDebt
      burialContext burialReview (fun _ => .top)).established false = true ∧
    unresolved (({funeral with costs.recoverableFromHeir.correctlyAssessedForThisPart := .unknown}).withDebt
      burialContext burialReview (fun _ => .top)) = true := by decide +kernel

private def aliasedDelivery : BirthRecord :=
  .occurred (dated burialReview motherDeath.actual.event.name 45 birthDay) .live .yes
private def combinedDelivery : BirthRecord := .occurred motherDeath.actual .live .yes
private def atSharedMarker := c burialReview birthDay (born burialReview .live 63)
private def laterDelivery := c burialReview birthDay (born burialReview .live 78)
private def earlierPhase : EarlierDeliveryPhase :=
  ⟨family,"Tatsächliche Geburt A90",dated burialReview "Vorgezogene kausale Phase der Entbindung" 44 birthDay,.yes,.unknown⟩

theorem maternal_funeral_distinguishes_actual_identity_and_legally_causal_delivery_phase :
    disputed (funeral.withDebt (c burialReview birthDay aliasedDelivery) burialReview (fun _ => .top)) = true ∧
    (funeral.withDebt (c burialReview birthDay combinedDelivery) burialReview (fun _ => .top)).established = true ∧
    unresolved (funeral.withDebt atSharedMarker burialReview (fun _ => .top)) = true ∧
    (({funeral with death.deliveryBeforeDeathAtSharedMarker := .yes}).withDebt
      atSharedMarker burialReview (fun _ => .top)).established = true ∧
    (funeral.withDebt laterDelivery burialReview (fun _ => .top)).established false = true ∧
    (({funeral with death.earlierDeliveryPhase := .found (some earlierPhase)}).withDebt
      laterDelivery burialReview (fun _ => .top)).established = true ∧
    unresolved (({funeral with death.earlierDeliveryPhase := .found (some {earlierPhase with sameDelivery := "Geburt anderer Familie"})}).withDebt
      laterDelivery burialReview (fun _ => .top)) = true :=
  by decide +kernel

private def fatherDeath : Father'sDeathBeforeBirth :=
  ⟨motherReview.context,family,family.father,dated motherReview "Nachweis Vater verstorben" 35 (date 2026 6 9),
    .yes,.unknown,.yes⟩
private def dobContext := c motherReview birthDay
private def adapted : MiscarriageApplication :=
  ⟨motherReview.context,.normalPeriod,"Rechtlich bestätigte entsprechende Unterhaltsberechnung für diesen Fehlgeburtsfall",
    birthDay,.yes⟩
private def loss (a : MiscarriageApplication) : BirthRecord :=
  .miscarriage (dated motherReview "Fehlgeburtsereignis A90-M" 45 birthDay) .yes (.found a)
private def ordinary : SpecificClaim := .childbirth .basic

private def followsDeath : ParentDeathReview :=
  ⟨⟨motherReview.context,.debtor,family.father,
    dated motherReview "Tatsächlicher Tod des unterhaltspflichtigen Vaters" 70 (date 2026 6 12),.yes⟩,.yes⟩
private def aliasDeath : ParentDeathReview :=
  {followsDeath with theDeath.death.event.name := "Tatsächliche Geburt A90"}

theorem preexisting_debt_has_separate_death_and_requires_consistent_bound_occurrence_data :
    (followsDeath.doesNotExtinguish .basic dobContext motherReview).established = true ∧
    disputed (aliasDeath.doesNotExtinguish .basic dobContext motherReview) = true := by decide +kernel

theorem special_continuation_has_separate_prior_death_stillbirth_and_miscarriage_routes :
    (fatherDeath.withClaim ordinary dobContext motherReview).established = true ∧
    (({fatherDeath with death := dated motherReview "Vater erst nach der Geburt verstorben" 67 birthDay}).withClaim
      ordinary dobContext motherReview).established false = true ∧
    (ChildbirthSpecialCases.BirthContext.stillbornClaim (c motherReview birthDay (born motherReview .stillborn))
      ordinary motherReview).established = true ∧
    (ChildbirthSpecialCases.BirthContext.stillbornClaim dobContext ordinary motherReview).established false = true ∧
    (ChildbirthSpecialCases.BirthContext.miscarriageClaim (c motherReview birthDay (loss adapted))
      ordinary motherReview).established = true ∧
    unresolved (ChildbirthSpecialCases.BirthContext.miscarriageClaim
      (c motherReview birthDay (loss {adapted with purpose := .burial})) ordinary motherReview) = true := by
  decide +kernel

#print axioms statutory_birth_window_has_the_calculated_ends_and_correct_roles
#print axioms separately_proved_medical_cost_does_not_require_the_basic_window
#print axioms four_month_gate_and_three_year_extension_are_not_unconditional_entitlements
#print axioms fathers_case_is_limited_to_proven_child_care_and_profiled_start
#print axioms maternal_causal_relation_and_residual_costs_are_both_necessary
#print axioms maternal_funeral_distinguishes_actual_identity_and_legally_causal_delivery_phase
#print axioms preexisting_debt_has_separate_death_and_requires_consistent_bound_occurrence_data
#print axioms special_continuation_has_separate_prior_death_stillbirth_and_miscarriage_routes

end GermanLegalLean.Verification.IndependentChildbirth
