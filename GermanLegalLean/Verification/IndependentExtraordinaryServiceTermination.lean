import GermanLegalLean.Statutes.BGB.ExtraordinaryServiceTerminationCases

open GermanLegalLean GermanLegalLean.BGB
open ServiceContractDuration (Review Notice)
open ServiceContracts (ServiceRef)
open AvoidanceGrounds (Moment)
open ExtraordinaryServiceTermination ServiceTerminationConsequences
open Std.Time

namespace GermanLegalLean.BGB.IndependentExtraordinaryServiceTermination

private def moment (m : Month.Ordinal) (d : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2026 m d,second⟩

private def ref : ServiceRef := ⟨"Dienstvertrag D112","Seda Klein","Projekthaus Birke","Beratung im Projekt A113"⟩
private def service : Review := ⟨⟨ref,moment 5 20,.occurred (moment 1 2),.yes,.yes,.yes⟩,.otherService .yes⟩
private def employee : Review := {service with kind := .employment .yes}
private def paper : Form.Facts := {declarations := .single {
  actualDocument := .yes
  handwrittenNameSignature := .yes }}
private def qualifiedElectronic : Form.Facts := {declarations := .single {
  actualElectronicDocument := .yes
  addedName := .yes
  ownQualifiedSignature := .yes }}
private def simplePdf : Form.Facts := {declarations := .single {
  actualElectronicDocument := .yes
  addedName := .yes
  ownQualifiedSignature := .no
  certifiedQualifiedSignature := .no
  otherElectronicSignature := .yes }}

private def notice (r : Review) (day : Moment) (fromProvider : Bool := true) : TerminationReview :=
  let sender := if fromProvider then ref.provider else ref.recipient
  let receiver := if fromProvider then ref.recipient else ref.provider
  let id := if fromProvider then "Kündigung K10" else "Kündigung K11"
  let n : Notice := ⟨ref,id,sender,receiver,.occurred day,
    some (.assessed ⟨id,receiver,Stamp.known (day.tick?.getD 0),.yes⟩),
    .termination,paper,.yes⟩
  ⟨r,n,day,.yes,.yes⟩

private def ground (r : TerminationReview) : ForCause :=
  ⟨r,⟨r.key,"Belegte erhebliche Pflichtverletzung M15",.occurred (moment 1 10),.yes,.yes,.yes,.yes,
    .ordinaryNoticeEnds (moment 4 1) .yes⟩,
    ⟨r.key,"Belegte erhebliche Pflichtverletzung M15",r.notice.sender,.occurred (moment 1 17 35520),.yes,.yes,
      "Beteiligter Erklärungsort Q",.yes,[⟨(moment 2 2).day,"Beteiligter Erklärungsort Q",.no⟩]⟩⟩

private def monday := ground (notice employee (moment 2 2 81000))
private def tuesday := ground (notice employee (moment 2 3 9600))
private def early := ground (notice employee (moment 1 20 6200))
private def opened (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem actual_knowledge_starts_the_legally_calculated_two_weeks_and_the_weekend_boundary :
    let fraudReport := {monday.timeLimit with genuinelyAllDecisiveFactsKnown := .unknown}
    let earlyRumor := {monday.timeLimit with earliestSufficientKnowledge := .occurred (moment 1 8)}
    let wrongActor := {monday.timeLimit with knownBy := "Kollege ohne Kündigungsberechtigung"}
    let unknownCalendar := {monday.timeLimit with calendar := []}
    monday.effect.established ∧ tuesday.effect.established false ∧
    (monday.timeLimit.firstAfter monday.cause monday.review).map Moment.display = some (moment 2 3).display ∧
    opened (fraudReport.within monday.cause monday.review) ∧ (earlyRumor.anchors monday.cause monday.review).established false ∧
    (wrongActor.anchors monday.cause monday.review).established false ∧
    opened (unknownCalendar.within monday.cause monday.review) := by decide

private def requested (x : ForCause) (d : Moment) : ReasonDemand :=
  ⟨x.review.key,"Frage Q25",x.review.notice.recipient,x.review.notice.sender,.occurred d,.yes⟩
private def asks := requested monday (moment 2 5)
private def sends : ReasonResponse := ⟨asks.key,asks.id,ref.provider,ref.recipient,.occurred (moment 2 6),.yes,.yes,paper⟩

theorem a_real_written_request_for_reasons_is_separate_from_validity_of_the_notice :
    let wrongRequester := {asks with demander := ref.provider}
    let tooLate := {sends with promptlyGivenAfterDemand := .no}
    (asks.requiresResponse monday).established ∧ (sends.complies asks monday).established ∧
    (tooLate.complies asks monday).established false ∧ monday.effect.established ∧
    opened (wrongRequester.requiresResponse monday) ∧
    ((requested tuesday (moment 2 5)).requiresResponse tuesday).established := by decide

private def trust (r : TerminationReview) : HighTrustService := ⟨r.key,r,.yes,.yes,.no,.unknown⟩
private def providerServed := notice service (moment 1 22)
private def providerTrust := trust providerServed
private def noReplacement : ReplacementAccess := ⟨providerServed.key,.no,.no⟩
private def lossFromTiming : IllTimedLoss := ⟨providerServed.key,ref.recipient,.occurred (moment 1 24),.yes⟩

theorem trust_based_exercise_is_distinct_from_an_untimely_providers_liability :
    let fixed := {providerTrust with permanent := .yes, fixedPayments := .yes}
    let ongoingVariable := {providerTrust with permanent := .yes, fixedPayments := .no}
    let unclear := {providerTrust with permanent := .yes, fixedPayments := .unknown}
    let fixedProject := {providerTrust with permanent := .no, fixedPayments := .yes}
    let recipientTrust := trust (notice service (moment 1 22) false)
    let recipientVariant := {noReplacement with key := recipientTrust.key}
    providerTrust.exercised.established ∧ fixed.exercised.established false ∧ opened unclear.exercised ∧
    ongoingVariable.exercised.established ∧ fixedProject.exercised.established ∧
    (noReplacement.unjustifiedIllTiming providerTrust).established ∧
    (lossFromTiming.mustCompensate providerTrust noReplacement).established ∧
    ({lossFromTiming with legallyAttributableLossFromIllTiming := .no}.mustCompensate providerTrust noReplacement).established false ∧
    ({noReplacement with importantGroundEvenForIllTiming := .yes}.permitted providerTrust).established ∧
    (recipientVariant.unjustifiedIllTiming recipientTrust).established false := by decide

private def provided := PerformancePeriod.mk providerServed.key (.occurred (moment 1 6)) .yes
private def endedAsTrust : EndingFacts := ⟨.trust providerTrust,.occurred (moment 1 22),.yes⟩
private def fee : PartFee := ⟨provided,.found 12000,.yes⟩
private def discounted : InterestLoss := ⟨providerServed.key,.yes,.found 2200,.yes⟩
private def breach (causal : Evidence) : TerminationProvocation := ⟨providerServed.key,causal,"Benannter Vergütungsverstoß W7",.yes⟩
private def advance : AdvanceFee := ⟨providerServed.key,.occurred (moment 1 8),ref.recipient,ref.provider,.yes,.yes,.no⟩
private def employerCause := ground (notice employee (moment 1 24) false)
private def employerEnded : EndingFacts := ⟨.important employerCause,.occurred (moment 1 24),.yes⟩
private def employeePart : PartFee := {fee with period := {provided with key := employerCause.review.key}}

theorem only_causal_loss_of_interest_reduces_the_precisely_attributable_fee :
    let otherDidNotCause := breach .no
    let otherDidCause := breach .yes
    let employeeLoss := {discounted with key := employerCause.review.key}
    let employeeBreach := {otherDidCause with key := employerCause.review.key}
    let loss : EndingDamage := ⟨providerServed.key,ref.recipient,ref.provider,.occurred (moment 1 29),.yes⟩
    fee.remaining discounted otherDidNotCause endedAsTrust = some 9800 ∧
    fee.remaining discounted otherDidCause endedAsTrust = some 12000 ∧
    fee.remaining {discounted with previousServiceNoLongerOfInterestBecauseOfEnding := .no} otherDidNotCause endedAsTrust = some 12000 ∧
    employeePart.remaining employeeLoss employeeBreach employerEnded = some 9800 ∧
    employeePart.remaining employeeLoss {employeeBreach with conductOfOtherPartyInducedSpecificTermination := .no} employerEnded = some 12000 ∧
    (advance.byEnrichment endedAsTrust provided).established ∧
    ({advance with providerResponsibleForTheTerminationCause := .yes}.bySection346 endedAsTrust provided).established ∧
    (loss.recoverable otherDidCause endedAsTrust).established ∧ (loss.recoverable otherDidNotCause endedAsTrust).established false := by decide

private def seek (r : TerminationReview) : SearchRequest :=
  ⟨r.key,"Freizeitbegehren S71",ref.provider,ref.recipient,.occurred (moment 2 9),
    moment 2 15 36000,moment 2 15 43200,.yes,.yes,.yes⟩

private def completeNotice (r : TerminationReview) : SearchLimit :=
  .otherEffectiveNotice r.key (.found (moment 3 1)) .yes

private def endedService : CertificateReview := ⟨ref,service,.occurred (moment 2 28),.yes,.yes⟩
private def certificate : CertificateDemand := ⟨ref,"Zeugniswunsch F10",ref.provider,ref.recipient,.occurred (moment 3 2),.yes,.yes,.yes⟩
private def issued : CertificateIssued := ⟨ref,certificate.id,"Zeugnis X8",ref.recipient,ref.provider,
  .occurred (moment 3 5),.yes,.yes,true,qualifiedElectronic⟩

theorem job_search_is_direction_neutral_and_certificates_keep_the_special_employment_regime :
    let ordinary1 := notice service (moment 2 6) true
    let ordinary2 := notice service (moment 2 6) false
    let nonpermanent := {seek ordinary2 with longTermRelationshipEstablished := .no}
    let laborCertificate := {endedService with context := employee}
    ((seek ordinary1).timeOwed ordinary1 (completeNotice ordinary1)).established ∧
    ((seek ordinary2).timeOwed ordinary2 (completeNotice ordinary2)).established ∧
    (nonpermanent.timeOwed ordinary2 (completeNotice ordinary2)).established false ∧
    ({seek ordinary2 with requestedUntil := moment 3 1 60}.timeOwed
      ordinary2 (completeNotice ordinary2)).established false ∧
    ({seek ordinary1 with requestedFrom := moment 2 8}.timeOwed
      ordinary1 (completeNotice ordinary1)).established false ∧
    opened ((seek ordinary2).timeOwed ordinary2 (completeNotice ordinary1)) ∧
    opened ((seek ordinary2).timeOwed ordinary2 (.otherEffectiveNotice ordinary2.key .unknown .yes)) ∧
    (certificate.basicOwed endedService).established ∧ (certificate.qualifiedOwed endedService).established ∧
    (issued.complies certificate endedService).established ∧
    (issued.complies {certificate with consentToElectronicIssue := .no} endedService).established false ∧
    ({issued with form := simplePdf}.complies certificate endedService).established false ∧
    laborCertificate.employeeRegime.established ∧ (certificate.basicOwed laborCertificate).established false := by decide

theorem the_certified_early_cancellation_is_timely_even_without_a_holiday_calendar :
    let lacksHolidayCalendar := {early with timeLimit := {early.timeLimit with calendar := []}}
    (lacksHolidayCalendar.timeLimit.anchors lacksHolidayCalendar.cause lacksHolidayCalendar.review).established ∧
    lacksHolidayCalendar.effect.established := by decide

theorem the_proven_end_of_the_same_service_excludes_the_later_job_search_request :
    let q := seek providerServed
    (endedAsTrust.confirmed jobSearchSource).established ∧
    (q.timeOwed providerServed (.extraordinary endedAsTrust)).established false := by decide

#print axioms actual_knowledge_starts_the_legally_calculated_two_weeks_and_the_weekend_boundary
#print axioms a_real_written_request_for_reasons_is_separate_from_validity_of_the_notice
#print axioms trust_based_exercise_is_distinct_from_an_untimely_providers_liability
#print axioms only_causal_loss_of_interest_reduces_the_precisely_attributable_fee
#print axioms job_search_is_direction_neutral_and_certificates_keep_the_special_employment_regime
#print axioms the_certified_early_cancellation_is_timely_even_without_a_holiday_calendar
#print axioms the_proven_end_of_the_same_service_excludes_the_later_job_search_request

end GermanLegalLean.BGB.IndependentExtraordinaryServiceTermination
