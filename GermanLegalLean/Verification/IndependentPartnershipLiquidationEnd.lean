import GermanLegalLean.Statutes.BGB.PartnershipLiabilityLimitation

namespace GermanLegalLean.Verification.IndependentPartnershipLiquidationEnd

open GermanLegalLean GermanLegalLean.BGB
open PartnershipFormationAndSeat PartnershipDissolutionGrounds PartnershipLiquidationBasis
open PartnershipLiquidatorAuthority PartnershipLiquidationEnd PartnershipLiabilityLimitation
open PerformanceBreach (Occurrence)
open Deadlines (Date)

set_option maxRecDepth 17000
set_option maxHeartbeats 115000000

private def undecided (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := undecided g && g.gaps.any (·.evidence == Evidence.disputed)
private def e (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def refId : Ref := ⟨"Lichtwerk-GbR","Gesellschaftsvertrag L9"⟩
private def formed : Formation :=
  ⟨refId,e "Wirksamer Schluss des Gesellschaftsvertrags" 20,["Fiona","Gökhan"],"Betrieb einer Bildwerkstatt",110,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨refId,e "Belegter Wille zur Teilnahme als Gesellschaft" 23,.yes,.unknown,.yes,.no,.unknown⟩
private def company : Company := ⟨formed,.found (some will),.found none⟩
private def terminationCause : Expiration := ⟨⟨refId,e "Rechtlich wirksamer Ablauf der vereinbarten Vertragsdauer" 48,.unknown⟩,
  "Dauerbestimmung im Vertrag L9",.yes⟩
private def liquidationPhase : Phase := ⟨.expiration terminationCause,54,.yes,.unknown,.yes⟩
private def liquidation : WindingUp := ⟨liquidationPhase,.noApplicableProceeding liquidationPhase.key 54 .yes,.unknown,.found none,.yes⟩
private def closeout : LiquidationCloseout := ⟨liquidation,e "Tatsächliche vollständige Beendigung der Liquidation" 60,.yes,.yes,.unknown,.unknown⟩
private def extinction : ExtinctionEvidence := .completedLiquidation closeout
private def initialEntry : Registration := ⟨refId,.society,"Amtsgericht am Registerort","GsR L9",e "Erster Gesellschaftseintrag" 31,
  .yes,.found 90,.yes,.yes,.unknown⟩

private def liquidator := "Heide als einzige wirksam berufene Liquidatorin"
private def liquidatorRoster : ActingRoster :=
  ⟨liquidationPhase.key,60,[⟨"Alleiniger Liquidatorensitz",liquidator,liquidator,.yes⟩],.yes,.unknown⟩
private def filingDuty : RequiredFiling := ⟨closeout,.entered initialEntry,liquidatorRoster,.yes⟩
private def closingKey := "Tatsächliche Anmeldung des Erlöschens"
private def participation (person : String) (time : Tick := 72) : ClosingParticipation :=
  ⟨refId,closeout.completion.name,closingKey,person,e (person ++ " wirkt an der Anmeldung mit") time,.yes,.unknown⟩
private def application (actions : List ClosingParticipation) : ClosingApplication :=
  ⟨refId,closeout.completion.name,closingKey,initialEntry.court,e "Zugang der Anmeldung beim zuständigen Gericht" 74,actions,
    .yes,.yes,.unknown⟩

theorem the_sole_effective_liquidator_reports_even_if_neither_founder_signed :
    (filingDuty.mustReport company 97).established ∧
    !(filingDuty.mustReport company 59).established ∧
    ((application [participation liquidator]).reportedByAllLiquidators filingDuty company 97).established ∧
    ((application [participation "Fiona",participation "Gökhan"]).reportedByAllLiquidators filingDuty company 97).established false ∧
    ({application [participation liquidator] with court := "Zweifelsfrei anderes Gericht"}.reportedByAllLiquidators
      filingDuty company 97).established false ∧
    disputed (ClosingApplication.reportedByAllLiquidators
      (application [participation liquidator,{participation liquidator with legallyRepresentsThisLiquidatorHere := .no}])
      filingDuty company 97) := by decide +kernel

private def newLiquidator := "Emel als wirksam berufene Nachfolgerin seit t58"
private def changedBeforeCompletion : RequiredFiling := {filingDuty with roster :=
  ⟨liquidationPhase.key,60,[⟨"Alleiniger Liquidatorensitz",newLiquidator,newLiquidator,.yes⟩],.yes,.unknown⟩}

theorem a_liquidator_newly_appointed_after_the_verified_liquidation_phase_can_report_at_actual_completion :
    (changedBeforeCompletion.mustReport company 97).established ∧
    ((application [participation newLiquidator]).reportedByAllLiquidators changedBeforeCompletion company 97).established ∧
    ((application [participation liquidator]).reportedByAllLiquidators changedBeforeCompletion company 97).established false ∧
    undecided ({changedBeforeCompletion with roster.atTime := 54}.mustReport company 97) := by decide +kernel

private def independentlyEffectiveAction : ClosingParticipation := {participation liquidator with
  acted := e "Selbständig bestätigte zweite Unterschrift der einzigen Liquidatorin" 73}

theorem a_separate_confirmed_act_can_carry_the_filing_despite_a_dispute_over_one_other_act :
    (ClosingApplication.reportedByAllLiquidators
      (application [participation liquidator,{participation liquidator with legallyRepresentsThisLiquidatorHere := .no},
        independentlyEffectiveAction]) filingDuty company 97).established ∧
    ((application [independentlyEffectiveAction]).reportedByAllLiquidators filingDuty company 97).established := by decide +kernel

private def liability : LiabilityClaim := ⟨refId,"Gesellschaftsverbindlichkeit D9","Konkrete persönliche Haftung von Fiona für D9",
  "Fiona","Nordtechnik eG",.yes,.yes⟩
private def closeDay : Date := Std.Time.PlainDate.ofYearMonthDayClip 2026 1 15
private def recordedDay : Date := Std.Time.PlainDate.ofYearMonthDayClip 2026 3 2
private def fiveYearsAfterKnowledge : Date := Std.Time.PlainDate.ofYearMonthDayClip 2031 1 15
private def earlierCompanyEnd : Date := Std.Time.PlainDate.ofYearMonthDayClip 2029 12 31
private def laterCompanyEnd : Date := Std.Time.PlainDate.ofYearMonthDayClip 2033 12 31

private def knowledge : CreditorKnowledge := ⟨refId,closeout.completion.name,liability.creditor,liability.claimAgainstPartner,
  ⟨e "Nordtechnik erkennt das nachgewiesene Erlöschen" 65,closeDay,.yes⟩,.yes,.yes,.unknown⟩
private def entry : ExtinctionRegistration := ⟨refId,closeout.completion.name,initialEntry,
  ⟨e "Rechtlich wirksame Eintragung genau dieses Erlöschens" 85,recordedDay,.yes⟩,.yes,.yes,.unknown,.unknown⟩
private def clock : LimitationStart := ⟨extinction,100,.found (some knowledge),.found (some entry),.found 100,.found 100⟩
private def usesDay (expected : Date) (start : DatedMoment) : Guard := .check "Rechtlich bestimmter erster Tag" (start.day == expected)
private def isDay (expected date : Date) : Guard := .check "Rechtlich bestimmtes Fristende" (date == expected)

theorem earlier_knowledge_drives_the_calendar_and_the_later_record_does_not_restart_it :
    ({clock with through := 75}.byThisDate liability company).established ∧
    ({clock with through := 62}.byThisDate liability company).established false ∧
    (clock.withFirst liability company (usesDay closeDay)).established ∧
    (clock.withFirst liability company (usesDay recordedDay)).established false ∧
    undecided (LimitationStart.withFirst {clock with knowledge := .found (some {knowledge with creditor := "Eine andere Gläubigerin"})}
      liability company (usesDay recordedDay)) ∧
    ({clock with knowledge := .found none}.withFirst liability company (usesDay recordedDay)).established := by decide +kernel

private def period : PeriodQuery := ⟨clock,.found none,.found 100⟩
private def companyPeriod (ending : Date) : CompanyPeriod := ⟨refId,liability.companyDebt,clock.through,.found ending,.yes,.yes,.found none⟩
private def earlierIndividualTitle : PersonalTitle := ⟨refId,liability.companyDebt,liability.claimAgainstPartner,liability.liablePartner,
  liability.creditor,e "Rechtskräftiges Urteil gerade gegen Fiona schon vor dem Auslöser" 64,.yes,.unknown,.unknown⟩

theorem an_individual_title_and_the_actual_earlier_company_deadline_are_separate :
    (period.withCalendarEnd liability company (isDay fiveYearsAfterKnowledge)).established ∧
    ((companyPeriod earlierCompanyEnd).withEnd period liability company (isDay earlierCompanyEnd)).established ∧
    ((companyPeriod laterCompanyEnd).withEnd period liability company (isDay fiveYearsAfterKnowledge)).established ∧
    undecided (CompanyPeriod.withEnd {companyPeriod earlierCompanyEnd with companyDebt := "Verjährung der Verbindlichkeit D4"}
      period liability company (isDay earlierCompanyEnd)) ∧
    ({period with title := .found (some earlierIndividualTitle)}.withCalendarEnd liability company (isDay fiveYearsAfterKnowledge)).established false ∧
    undecided (PeriodQuery.withCalendarEnd {period with title := .found (some {earlierIndividualTitle with liablePartner := "Gökhan"})}
      liability company (isDay fiveYearsAfterKnowledge)) := by decide +kernel

private def lenderNegotiation : CompanyLimitationEffect :=
  ⟨refId,liability.companyDebt,liability.creditor,closeout.completion.name,.negotiating,e "Festgestellte Verhandlung mit Nordtechnik" 56,
    ⟨refId,"Fiona",60,.yes⟩,.yes,.found none,.unknown⟩

theorem negotiations_and_membership_must_be_bound_to_the_particular_company_debt_and_time :
    (lenderNegotiation.alsoAppliesToPartner liability extinction company 100 .negotiating).established ∧
    (lenderNegotiation.alsoAppliesToPartner liability extinction company 100 .renewal).established false ∧
    (CompanyLimitationEffect.alsoAppliesToPartner {lenderNegotiation with membershipAtExtinction.legalMembershipAtMarker := .no}
      liability extinction company 100 .negotiating).established false ∧
    undecided ({lenderNegotiation with debt := "Anderer Anspruch D4"}.alsoAppliesToPartner liability extinction company 100 .negotiating) :=
  by decide +kernel

private def recordedBeforeItsRegisterExisted : ExtinctionRegistration := {entry with
  existingRegisterPosition.entered := e "Festgestellte erste Registrierung erst nach dem behaupteten Erlöschenseintrag" 96
  existingRegisterPosition.remainsEnteredThrough := .found 108
}

private def sharedRegisterTime : ExtinctionRegistration := {entry with
  existingRegisterPosition.entered := e "Rechtlicher Erstvollzug mit nur grob belegter Zeit" 85}

theorem a_later_first_registration_does_not_supply_an_earlier_statutory_limitation_trigger :
    !(recordedBeforeItsRegisterExisted.applies extinction company).established ∧
    undecided (LimitationStart.withFirst {clock with knowledge := .found none, register := .found (some recordedBeforeItsRegisterExisted)}
      liability company (usesDay recordedDay)) ∧
    undecided (sharedRegisterTime.applies extinction company) ∧
    ({sharedRegisterTime with recordedAfterPriorRegistrationAtSharedMarker := .yes}.applies extinction company).established :=
  by decide +kernel

private def crossingRecords : LimitationStart := {clock with
  through := 75
  register := .found (some {entry with recorded.occurred.name := knowledge.acquired.occurred.name})
}

theorem inconsistent_dates_for_the_same_trigger_are_reported_in_both_clock_queries :
    disputed (crossingRecords.withFirst liability company (usesDay closeDay)) ∧
    disputed (crossingRecords.byThisDate liability company) := by decide +kernel

private def negotiatedBeforeCreation : CompanyLimitationEffect := {lenderNegotiation with
  event := e "Behauptete frühere Verhandlung vor Existenz der GbR" 12}
private def preciselyAdopted : TransferOfEarlierEffect := ⟨refId,liability.companyDebt,"Eigenständiger Rechtsvorgänger K1",
  negotiatedBeforeCreation.event.name,e "Wirksamer Übergang genau der Verjährungswirkung für D9" 29,.yes,.unknown⟩
private def negotiationAtCreation : CompanyLimitationEffect := {lenderNegotiation with
  event := e "Anderer Vorgang an derselben groben Zeitmarke" 20}

theorem earlier_acts_need_proven_legal_continuity_and_orders_at_creation_need_evidence :
    (negotiatedBeforeCreation.alsoAppliesToPartner liability extinction company 100 .negotiating).established false ∧
    undecided (CompanyLimitationEffect.alsoAppliesToPartner {negotiatedBeforeCreation with earlierContinuation := .unknown}
      liability extinction company 100 .negotiating) ∧
    (CompanyLimitationEffect.alsoAppliesToPartner {negotiatedBeforeCreation with earlierContinuation := .found (some preciselyAdopted)}
      liability extinction company 100 .negotiating).established ∧
    (CompanyLimitationEffect.alsoAppliesToPartner
      {negotiatedBeforeCreation with earlierContinuation := .found (some {preciselyAdopted with companyDebt := "Fremde Verbindlichkeit"})}
      liability extinction company 100 .negotiating).established false ∧
    undecided (negotiationAtCreation.alsoAppliesToPartner liability extinction company 100 .negotiating) ∧
    (CompanyLimitationEffect.alsoAppliesToPartner {negotiationAtCreation with effectAfterFormationAtSharedMarker := .yes}
      liability extinction company 100 .negotiating).established := by decide +kernel

#print axioms the_sole_effective_liquidator_reports_even_if_neither_founder_signed
#print axioms a_liquidator_newly_appointed_after_the_verified_liquidation_phase_can_report_at_actual_completion
#print axioms a_separate_confirmed_act_can_carry_the_filing_despite_a_dispute_over_one_other_act
#print axioms earlier_knowledge_drives_the_calendar_and_the_later_record_does_not_restart_it
#print axioms an_individual_title_and_the_actual_earlier_company_deadline_are_separate
#print axioms negotiations_and_membership_must_be_bound_to_the_particular_company_debt_and_time
#print axioms a_later_first_registration_does_not_supply_an_earlier_statutory_limitation_trigger
#print axioms inconsistent_dates_for_the_same_trigger_are_reported_in_both_clock_queries
#print axioms earlier_acts_need_proven_legal_continuity_and_orders_at_creation_need_evidence

end GermanLegalLean.Verification.IndependentPartnershipLiquidationEnd
