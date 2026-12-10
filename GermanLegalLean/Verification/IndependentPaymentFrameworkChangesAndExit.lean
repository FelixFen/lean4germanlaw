import GermanLegalLean.Statutes.BGB.PaymentFrameworkExit


/-!
Unabhängige Gegenproben zu §§ 675g und 675h BGB mit konkret datierten Vertragsereignissen.
Die Proben unterscheiden Zustimmungsfiktion, Vertragsfortbestand, ordentliche Kündigung
und die zeitlich zugeordneten Entgeltanteile.
-/

namespace GermanLegalLean.Verification.IndependentPaymentFrameworkChangesAndExit

open GermanLegalLean GermanLegalLean.BGB
open PaymentFrameworkChange PaymentFrameworkExit
open PaymentFrameworkProtection (Application)
open PaymentServiceAgreements (DatedEvent Agreement FrameworkTerms)
open PaymentServiceScope (Reference Contract PaymentTerms)
open PaymentInformationRoles (Presentation)
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 9200
set_option maxHeartbeats 60000000

private def atDate (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month day,0⟩
private def tick (time : Moment) : Tick := time.tick?.getD 0
private def event (id : String) (time : Moment) : Occurrence := ⟨id,tick time,.yes⟩
private def dated (id : String) (time : Moment) : DatedEvent := ⟨event id time,.found time⟩
private def asOf := atDate 7 20
private def ref : Reference := ⟨"Rahmen B-200","Kundin T","Zahlungsdienstleister Z","Zahlungsdienst im Inland"⟩
private def service : PaymentTerms := ⟨ref,.paymentWithoutCredit,.yes,.yes,.no⟩
private def contract : Contract := ⟨ref,event "Konkreter Abschluss des Rahmens B-200" (atDate 3 10),tick asOf,.yes,.yes,.yes,.paymentService service⟩
private def context : PaymentServiceAgreements.Context :=
  ⟨contract,.both,.framework ⟨.yes,.found none,.independent⟩,asOf,.directlyAssigned .yes,.yes,.yes⟩
private def statutory : Application := .ordinary .yes
private def form : Presentation := ⟨.officialInEeaStateOfOffer .yes,.paper,.yes,.yes⟩
private def fleeting : Presentation := {form with medium := .accessible .yes}
private def unknownBoth (g : Guard) : Bool := !g.established && !g.established false

private def offer : Offer := ⟨ref,"Neuer Preis für B-200",ref.serviceProvider,ref.user,
  dated "Konkretes Änderungsangebot wurde zugestellt" (atDate 4 14),.found (atDate 6 15),.standardPresentation form,
  statutory,.yes,.unknown⟩
private def deadline : LeadTime := ⟨ref,offer.id,offer.effectiveAt,.found (atDate 4 14),.yes⟩
private def lateOffer : Offer := {offer with communicated := dated offer.communicated.event.name (atDate 4 15)}
private def specialForm : OfferForm := .smallInstrumentException "Bezeichnetes vereinbartes Kleinbetragsinstrument" .yes .yes

private def ordinaryOfferBySmallInstrument := {offer with form := specialForm}
private def tooLateEvenForInstrument := {lateOffer with form := specialForm}

theorem the_legal_two_month_cutoff_is_independent_of_the_information_medium :
    (offer.admissible context deadline).established ∧
    (lateOffer.admissible context deadline).established false ∧
    ({offer with form := .standardPresentation fleeting}.admissible context deadline).established false ∧
    (ordinaryOfferBySmallInstrument.admissible context deadline).established ∧
    (tooLateEvenForInstrument.admissible context deadline).established false ∧
    unknownBoth (offer.admissible context {deadline with exactProposedEffectiveTime := .found (atDate 6 16)}) := by decide +kernel

private def agreement : SilenceAgreement := ⟨ref,offer.id,contract.concluded,.yes,.yes,.unknown,.individuallyAgreed .yes⟩
private def termsNotDetermined : SilenceAgreement := {
  agreement with validity := .standardTerm "Allgemeine Preisanpassungsklausel" .yes .unknown }
private def information : Warnings := ⟨ref,offer.id,offer.communicated.event,.yes,.yes,.yes⟩
private def warning : WarningCondition := .requiredAsValidityCondition information statutory
private def emptyReplies : ReplyFile := ⟨ref,offer.id,[],.found (atDate 6 15),.yes⟩
private def normalRefusal : Refusal := ⟨ref,offer.id,ref.user,ref.serviceProvider,
  dated "Ablehnung des neuen Preises ging zu" (atDate 5 12),.yes,.unknown⟩
private def bindingAfterEffectiveTime := {normalRefusal with reached := dated normalRefusal.reached.event.name (atDate 6 20)}
private def falseEarlyReading := {normalRefusal with reached.event.established := .no}
private def confirmedLateAndRefutedEarlier : ReplyFile := {
  emptyReplies with refusals := [bindingAfterEffectiveTime,falseEarlyReading] }
private def twoPositiveReadings : ReplyFile := {emptyReplies with refusals := [bindingAfterEffectiveTime,normalRefusal]}

theorem silence_requires_a_concrete_valid_clause_required_warnings_and_a_complete_reply_record :
    (deemedConsent offer context deadline agreement warning emptyReplies statutory).established ∧
    (deemedConsent offer context deadline agreement warning {emptyReplies with refusals := [normalRefusal]} statutory).established false ∧
    (deemedConsent offer context deadline agreement warning {emptyReplies with refusals := [bindingAfterEffectiveTime]} statutory).established ∧
    unknownBoth (deemedConsent offer context deadline termsNotDetermined warning emptyReplies statutory) ∧
    unknownBoth (deemedConsent offer context deadline agreement warning {emptyReplies with completeThrough := .unknown} statutory) ∧
    (deemedConsent offer context deadline agreement (.requiredAsValidityCondition
      {information with usersAttentionDrawnToCostFreeImmediateTermination := .no} statutory) emptyReplies statutory).established false := by decide +kernel

theorem a_refuted_timestamp_does_not_conflict_but_two_affirmative_times_leave_the_reply_open :
    (confirmedLateAndRefutedEarlier.noEffectiveRejection offer context).established ∧
    unknownBoth (twoPositiveReadings.noEffectiveRejection offer context) ∧
    (twoPositiveReadings.noEffectiveRejection offer context).gaps.any (·.evidence == .disputed) ∧
    (deemedConsent offer context deadline agreement warning confirmedLateAndRefutedEarlier statutory).established ∧
    unknownBoth (deemedConsent offer context deadline agreement warning twoPositiveReadings statutory) := by decide +kernel

private def changeExit : SpecialCancellation := ⟨ref,offer.id,ref.user,ref.serviceProvider,
  dated "Kundin kündigt fristlos anlässlich des Änderungsangebots" (atDate 5 8),.yes,.yes,.unknown⟩

theorem a_special_cancellation_prevents_the_effective_amendment_even_when_silence_is_examined :
    (changeExit.immediatelyEndsFramework offer agreement context statutory).established ∧
    (deemedConsent offer context deadline agreement warning emptyReplies statutory).established ∧
    (effectiveAmendmentBySilence offer context deadline agreement warning emptyReplies statutory
      (.specialCancellation changeExit statutory)).established false ∧
    (effectiveAmendmentBySilence offer context deadline agreement warning emptyReplies statutory
      (.lawfullyContinues ref offer.id offer.effectiveAt .yes)).established ∧
    unknownBoth (effectiveAmendmentBySilence offer context deadline agreement warning emptyReplies statutory .unknown) := by decide +kernel

private def rates : RateAgreement := ⟨ref,"Sollzinssatz",
  contract.concluded,.interest "Veröffentlichter Index R" "Gemeinsame zugängliche Quelle" .yes .yes,.yes,.yes,.no,.yes⟩
private def rateChange : RateAdjustment := ⟨ref,rates.item,"Veröffentlichter Index R",
  event "Zinsänderung anhand dieses Index eingetreten" (atDate 3 14),.yes,.unknown⟩
private def earlierTerms := {rates with agreed := event "Berechnungsabrede im Angebot vor Rahmenabschluss" (atDate 3 4)}
private def beforeExists : RateAdjustment := {rateChange with becomesEffective := event "Zinsänderung noch vor Vertrag" (atDate 3 8)}

theorem a_reference_adjustment_needs_a_formed_agreement_on_the_correct_index_and_calculation :
    (beforeExists.immediateWithoutPriorNotice earlierTerms context statutory statutory).established false ∧
    (rateChange.immediateWithoutPriorNotice rates context statutory statutory).established ∧
    ({rateChange with actualReferenceValueUsed := "Ein anderer Index"}.immediateWithoutPriorNotice rates context statutory statutory).established false ∧
    (rateChange.immediateWithoutPriorNotice {rates with disadvantageFromTheCalculationForThisUser := .yes} context statutory statutory).established false := by decide +kernel

private def userExit : Exit := ⟨ref,"Ordentliche Nutzerkündigung",.user,ref.user,ref.serviceProvider,
  dated "Nutzerkündigung tatsächlich erhalten" (atDate 4 21),.found (atDate 4 21),.yes,.unknown⟩
private def userBasis : ExitBasis := .user (.noAgreedPeriod .yes) statutory statutory
private def notice : Exit := ⟨ref,"Ordentliche Anbieterkündigung",.provider,ref.serviceProvider,ref.user,
  dated "Anbieterkündigung tatsächlich erhalten" (atDate 4 15),.found (atDate 6 16),.yes,.unknown⟩
private def authority : ProviderAuthority := ⟨ref,.forAnIndefiniteTerm,contract.concluded,.yes⟩
private def aliasedAuthority : ProviderAuthority := {authority with consent.atTime := tick (atDate 3 12)}
private def oneMonth : UserPeriod := ⟨ref,"Nutzerfrist in ordentlicher Kündigung",contract.concluded,.months 1,.yes⟩
private def twoMonth : UserPeriod := {oneMonth with duration := .months 2}

theorem conditional_termination_rights_and_calendar_end_behave_separately :
    (userExit.byUser context (.noAgreedPeriod .yes) statutory statutory).established ∧
    unknownBoth (userExit.byUser context .unknown statutory statutory) ∧
    (oneMonth.ineffective context statutory).established false ∧
    (twoMonth.ineffective context statutory).established ∧
    (notice.byProvider context authority form statutory statutory statutory).established ∧
    ({notice with contractualEnd := .found (atDate 6 15)}.byProvider context authority form statutory statutory statutory).established false ∧
    (notice.byProvider context {authority with duration := .fixed} form statutory statutory statutory).established false ∧
    (notice.byProvider context authority fleeting statutory statutory statutory).established false := by decide +kernel

private def separatelyAgreedAuthority := {
  authority with consent := event "Eigene ordentliche Kündigungsbefugnis vereinbart" (atDate 3 12) }

theorem exit_authority_does_not_override_conflicting_dates_for_the_same_framework_closure :
    unknownBoth (notice.byProvider context aliasedAuthority form statutory statutory statutory) ∧
    (notice.byProvider context aliasedAuthority form statutory statutory statutory).gaps.any (·.evidence == .disputed) ∧
    (notice.byProvider context authority form statutory statutory statutory).established ∧
    (notice.byProvider context separatelyAgreedAuthority form statutory statutory statutory).established := by decide +kernel

private def charge : RegularCharge := ⟨ref,userExit.id,"Regelmäßige 12-EUR-Gebühr",.found 1200,
  .found (atDate 4 1),.found (atDate 5 1),.yes,.yes,.exactPerEqualTick .yes⟩
private def prepaid : Prepayment := ⟨ref,charge.id,dated "Gebühr tatsächlich im Voraus entrichtet" (atDate 4 10),
  .yes,.yes,.allRegularCharges (.found 1200),.unknown⟩
private def wrongAdvance : Prepayment := {
  prepaid with paid := dated userExit.delivered.event.name (atDate 4 10) }
private def exitFee : ExitFee := ⟨ref,"Gebühr für Ausstieg binnen eines Monats",contract.concluded,.yes,.yes⟩

theorem lawful_exit_allocates_explicit_exact_shares_of_periodic_and_prepaid_charges :
    (charge.beforeEnd userExit context userBasis statutory).2 = some 800 ∧
    (prepaid.refundAfterEnd charge userExit context userBasis statutory).2 = some 400 ∧
    ({prepaid with regularCharge := "Andere abgerechnete Gebühr"}.refundAfterEnd charge userExit context userBasis statutory).2 = none ∧
    ({charge with wholePeriodCents := .found 1201}.beforeEnd userExit context userBasis statutory).2 = none ∧
    (exitFee.prohibited context statutory).established ∧
    ({exitFee with feeChargedForTerminationAsSuch := .no}.prohibited context statutory).established false := by decide +kernel

theorem the_same_receipt_occurrence_cannot_be_prepayment_on_a_different_date :
    (wrongAdvance.refundAfterEnd charge userExit context userBasis statutory).2 = none ∧
    (wrongAdvance.refundAfterEnd charge userExit context userBasis statutory).1.gaps.any (·.evidence == .disputed) ∧
    (prepaid.refundAfterEnd charge userExit context userBasis statutory).2 = some 400 := by decide +kernel

#print axioms the_legal_two_month_cutoff_is_independent_of_the_information_medium
#print axioms silence_requires_a_concrete_valid_clause_required_warnings_and_a_complete_reply_record
#print axioms a_refuted_timestamp_does_not_conflict_but_two_affirmative_times_leave_the_reply_open
#print axioms a_special_cancellation_prevents_the_effective_amendment_even_when_silence_is_examined
#print axioms a_reference_adjustment_needs_a_formed_agreement_on_the_correct_index_and_calculation
#print axioms conditional_termination_rights_and_calendar_end_behave_separately
#print axioms exit_authority_does_not_override_conflicting_dates_for_the_same_framework_closure
#print axioms lawful_exit_allocates_explicit_exact_shares_of_periodic_and_prepaid_charges
#print axioms the_same_receipt_occurrence_cannot_be_prepayment_on_a_different_date

end GermanLegalLean.Verification.IndependentPaymentFrameworkChangesAndExit
