import GermanLegalLean.Statutes.BGB.PaymentInstrumentBlocking

/-!
Unabhängige Gegenproben zu §§ 675j und 675k BGB. Die Fälle prüfen
Autorisierung, Widerruf, Sperrgrund, konkrete Sperrabrede und Unterrichtung
mit jeweils zugeordneten Zahlungsdiensten, Instrumenten und Zeitpunkten.
-/

namespace GermanLegalLean.Verification.IndependentAuthorizationAndBlocking

open GermanLegalLean GermanLegalLean.BGB
open PaymentAuthorization PaymentInstrumentBlocking
open PaymentInstrument (Instrument InstrumentReference)
open PaymentServiceScope (Reference Contract PaymentTerms)
open PaymentServiceAgreements (Account Order Transaction)
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 14000
set_option maxHeartbeats 65000000

private def october (dom : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 10 dom,0⟩
private def tick (time : Moment) : Tick := time.tick?.getD 0
private def located (id : String) (dom : Std.Time.Day.Ordinal) : Occurrence := ⟨id,tick (october dom),.yes⟩
private def ref : Reference := ⟨"Rahmen B17 für Zahler Z19","Zahler Z19","Kontoführer D14","Überweisungen des Zahlers"⟩
private def terms : PaymentTerms := ⟨ref,.paymentWithoutCredit,.yes,.yes,.no⟩
private def contract : Contract := ⟨ref,located "Rahmenvertrag entsteht" 2,tick (october 30),.yes,.yes,.yes,.paymentService terms⟩
private def context : PaymentServiceAgreements.Context := ⟨contract,.payer,.framework ⟨.yes,.found none,.independent⟩,
  october 30,.directlyAssigned .yes,.yes,.yes⟩
private def target : InstrumentReference := ⟨ref,"Zugang mit Nutzerkarte zu Instrument I8"⟩
private def card : Instrument := ⟨target,.personalizedInstrument .yes,located "Verwendung gerade dieses Instruments ist vereinbart" 3,.yes,.yes⟩
private def t : Transaction := ⟨"Zahlung P801",ref.user,"Empfänger E5",.transmits,.yes,.unknown,.yes⟩
private def order : Order := ⟨ref,"Auftrag A801",t.id,ref.user,ref.serviceProvider,
  located "Konkret formulierter Zahlungsauftrag ist erteilt" 6,.direct ref.serviceProvider,.yes,.yes⟩
private def subject : PaymentAuthorization.Subject := ⟨ref,t,order,.found (some (located "Tatsächlich ausgeführte Gutschrift" 8)),.found none,.yes,.unknown⟩
private def method : MethodAgreement := ⟨ref,located "Form der Zustimmung vereinbart" 4,.procedure "Freigabe im vereinbarten Verfahren",.yes⟩
private def grant : Grant := ⟨ref,"Eigene Zustimmungserklärung G",.singleOrder order.id,ref.user,located "Zahler stimmt konkret zu" 5,
  .procedure "Freigabe im vereinbarten Verfahren",method,.priorConsent .unknown,.yes,.unknown,.unknown⟩
private def caseRecord : File := ⟨ref,order.id,.found (some grant),[],.yes⟩
private def unknownBoth (g : Guard) : Bool := !g.established && !g.established false

private def earlierExecution : PaymentAuthorization.Subject := {subject with order.issued.atTime := tick (october 12)}
private def methodWithCard := {method with channel := .instrument target}
private def usingCard : Grant := {grant with method := methodWithCard, channel := .instrument card .yes}
private def lateCard : Instrument := {card with agreement.atTime := tick (october 12)}
private def usingLateCard : Grant := {usingCard with channel := .instrument lateCard .yes}

theorem actual_consent_and_agreed_method_have_distinct_positive_negative_and_unresolved_cases :
    (caseRecord.paymentAuthorized subject context).established ∧
    ({caseRecord with selectedConsent := .found none}.paymentAuthorized subject context).established false ∧
    ({caseRecord with selectedConsent := .found none}.paymentAuthorized
      {subject with order.issued.established := .no} context).established false ∧
    unknownBoth ({caseRecord with selectedConsent := .unknown}.paymentAuthorized subject context) ∧
    (({grant with channel := .procedure "anderes Verfahren"} : Grant).authorizesAtExecution subject context).established false ∧
    (({grant with issuer := t.payee} : Grant).authorizesAtExecution subject context).established false ∧
    (usingCard.authorizesAtExecution subject context).established := by decide +kernel

private def orderedAtSameMark : PaymentAuthorization.Subject := {subject with order.issued.atTime := tick (october 8)}

theorem authorization_checks_a_positive_order_time_and_that_the_card_was_already_agreed :
    (grant.authorizesAtExecution earlierExecution context).established false ∧
    unknownBoth (grant.authorizesAtExecution orderedAtSameMark context) ∧
    (grant.authorizesAtExecution {orderedAtSameMark with recordedOrderBeforeExecutionAtSharedMark := .yes} context).established ∧
    (usingLateCard.authorizesAtExecution subject context).established false := by decide +kernel

private def allowLateApproval : ApprovalAgreement := ⟨ref,grant.extent,located "Vereinbarung über spätere Genehmigung" 4,.yes,.unknown,.unknown⟩
private def approveAfter (a : ApprovalAgreement) (p : ApprovalProfile) : Grant := {
  grant with
  made := located "Zahler genehmigt nach Ausführung" 11
  timing := .subsequentApproval a .unknown p}
private def gapApproval : ApprovalAgreement := {allowLateApproval with agreement.atTime := tick (october 10)}

theorem an_approval_acquires_a_later_time_and_is_scoped_to_the_actual_prior_agreement :
    ((approveAfter allowLateApproval .legallyOpenIfDifferent).authorizesAtExecution subject context).established ∧
    ((approveAfter gapApproval .priorToApproval).authorizesAtExecution subject context).established ∧
    ((approveAfter gapApproval .priorToExecution).authorizesAtExecution subject context).established false ∧
    unknownBoth ((approveAfter gapApproval .legallyOpenIfDifferent).authorizesAtExecution subject context) ∧
    ((approveAfter {allowLateApproval with allowsSubsequentApprovalForThesePayments := .no} .priorToExecution).authorizesAtExecution subject context).established false :=
  by decide +kernel

private def withdrawal : Withdrawal := ⟨ref,"Konkreter Widerruf",ref.user,ref.serviceProvider,grant.extent,
  located "Widerruf für genau dieselbe Zustimmung geht zu" 7,.yes,.unknown,.unknown,.decidedUnderSection675p order.id .yes,.ordinary .yes⟩
private def seriesSubject := {subject with belongsToSeries := .found (some "Ratenserie Z19-3")}
private def seriesGrant : Grant := {grant with extent := .series "Ratenserie Z19-3"}
private def seriesWithdrawal := {withdrawal with target := seriesGrant.extent,revocable := .unknown}
private def olderSeriesPayment : PaymentAuthorization.Subject := {seriesSubject with executed := .found (some (located "Frühere Rate durchgeführt" 7))}
private def laterSeriesWithdrawal := {seriesWithdrawal with received := located "Serienwiderruf ist zugegangen" 9}

theorem revocation_depends_on_the_payer_the_recipient_and_the_appropriate_order_or_series :
    (withdrawal.revokesIndividual grant subject context).established ∧
    ({withdrawal with receiver := t.payee}.revokesIndividual grant subject context).established false ∧
    ({withdrawal with revocable := .decidedUnderSection675p order.id .no}.revokesIndividual grant subject context).established false ∧
    ({caseRecord with withdrawals := [withdrawal]}.paymentAuthorized subject context).established false ∧
    unknownBoth ({caseRecord with withdrawals := [{withdrawal with revocable := .unknown}]}.paymentAuthorized subject context) ∧
    (seriesWithdrawal.seriesRemovesAuthorization seriesGrant seriesSubject context).established ∧
    (laterSeriesWithdrawal.seriesRemovesAuthorization seriesGrant olderSeriesPayment context).established false ∧
    (seriesWithdrawal.seriesRemovesAuthorization seriesGrant subject context).established false := by decide +kernel

private def limitMethod := {methodWithCard with agreement := located "Vereinbarung der Nutzung für die Zustimmung" 4}
private def limit : SpendingLimit := ⟨target,located "Grenze für die Karte vereinbart" 5,limitMethod,.found 4000,.yes,.unknown⟩
private def charged : LimitUse := ⟨target,order.id,located "Karte wird für diese Zahlung genutzt" 8,.found 4001,.yes,.unknown⟩
private def scenario : Block := ⟨target,"Instrumentensperre I8-9",located "Instrument tatsächlich gesperrt" 10,
  located "Recht auf Sperre konkret vereinbart" 4,[⟨"konkreter Verdacht",.suspectedUnauthorized .yes,.yes⟩],.yes,.yes,.unknown,.unknown,.unknown,.unknown⟩
private def basicRisk := {scenario with grounds := [⟨"erhöhtes Ausfallrisiko",.creditRisk .no .yes,.yes⟩]}
private def actualCredit := {scenario with grounds := [⟨"erhöhtes Ausfallrisiko",.creditRisk .yes .yes,.yes⟩]}

theorem the_threshold_and_each_legal_condition_for_blocking_are_independent :
    (charged.exceeds limit card context).established ∧
    ({charged with reviewedAmountInSameLegalUnit := .found 4000}.exceeds limit card context).established false ∧
    ({charged with instrument.tool := "Fremdes Instrument"}.exceeds limit card context).established false ∧
    (scenario.permitted card context).established ∧ (basicRisk.permitted card context).established false ∧
    (actualCredit.permitted card context).established ∧
    ({scenario with contractAllowsBlockingOnTheRelevantGround := .no}.permitted card context).established false := by decide +kernel

private def securityNamedButAbsent : GroundReview := ⟨"Vertrag deckt Sicherheitsgrund A",.security .no,.yes⟩
private def creditOutsideClause : GroundReview :=
  ⟨"Erhöhtes Risiko B gehört ausdrücklich nicht zur Sperrabrede",.creditRisk .yes .yes,.no⟩
private def mixedGrounds : Block := {scenario with grounds := [securityNamedButAbsent,creditOutsideClause]}
private def provablyCoveredGround : Block := {
  scenario with grounds := [securityNamedButAbsent,{creditOutsideClause with actualClauseCoversThisGround := .yes}]}
private def inadequatelyScopedGround : Block := {
  scenario with grounds := [securityNamedButAbsent,{creditOutsideClause with actualClauseCoversThisGround := .unknown}]}

theorem an_admissible_reason_cannot_substitute_for_a_different_contracted_ground :
    (mixedGrounds.permitted card context).established false ∧
    (provablyCoveredGround.permitted card context).established ∧
    unknownBoth (inadequatelyScopedGround.permitted card context) := by decide +kernel

private def message : Notice := ⟨ref,scenario.id,ref.serviceProvider,ref.user,located "Konkrete Sperrmitteilung erreicht Zahler" 9,
  .yes,.unknown,.unknown,.unknown,.yes,.allApplicableReasonsGiven⟩
private def lateJustified : Notice := {
  message with
  reached.atTime := tick (october 11)
  couldNotifyBeforeReference := .no
  promptlyAfterReference := .yes}
private def reasonWithheldConcretely : Notice := {message with reasons := .restricted "§ 47 Abs. 1 Nr. 1 GwG" .yes .yes}
private def tooMuchWithheld : Notice := {message with reasons := .restricted "§ 47 Abs. 1 Nr. 1 GwG" .yes .no}
private def unresolvedGrounds : Notice := {message with reasons := .restricted "§ 47 Abs. 1 Nr. 1 GwG" .unknown .yes}
private def dualOrdering : Notice := {
  message with
  reached.atTime := scenario.blocked.atTime
  beforeReferenceAtSharedMark := .yes
  afterReferenceAtSharedMark := .yes }

theorem prior_notice_or_partial_lawful_reasons_and_independent_timing_are_checked_for_this_block :
    (message.forBlock scenario card context).established ∧ (lateJustified.forBlock scenario card context).established ∧
    ({lateJustified with couldNotifyBeforeReference := .yes}.forBlock scenario card context).established false ∧
    (reasonWithheldConcretely.forBlock scenario card context).established ∧
    (tooMuchWithheld.forBlock scenario card context).established false ∧
    unknownBoth (unresolvedGrounds.forBlock scenario card context) ∧
    ({message with reasons := .omittedWithoutGround}.forBlock scenario card context).established false := by decide +kernel

private def sameMarkButPrior := {dualOrdering with afterReferenceAtSharedMark := .no}
private def sameMarkButLater : Notice := {
  dualOrdering with
  beforeReferenceAtSharedMark := .no
  couldNotifyBeforeReference := .no
  promptlyAfterReference := .yes}

theorem opposite_temporal_directions_at_the_same_timestamp_keep_the_notice_disputed :
    unknownBoth (dualOrdering.forBlock scenario card context) ∧
    (dualOrdering.forBlock scenario card context).gaps.any (·.evidence == .disputed) ∧
    (sameMarkButPrior.forBlock scenario card context).established ∧
    (sameMarkButLater.forBlock scenario card context).established := by decide +kernel

private def cleared : Clearance := ⟨target,scenario.id,located "Alle für I8 belegten Gründe weggefallen" 13,.yes,.unknown⟩
private def unlocked : Restoration := ⟨target,scenario.id,located "Konkretes I8 wieder freigegeben" 14,.unlocks target,.yes,.unknown,.unknown⟩
private def replaced : Restoration := {unlocked with kind := .replaces target {target with tool := "Ersatzinstrument"}}
private def release : Notice := {
  message with reached := located "Mitteilung über konkrete Entsperrung zugestellt" 15, promptlyAfterReference := .yes}
private def aliasRelease : Notice := {release with reached.name := scenario.blocked.name}

theorem lifting_and_replacing_the_instrument_are_distinct_and_receipt_is_required_for_the_notice :
    (cleared.mustRestore scenario card context).established ∧
    ({cleared with knownAllGroundsHaveCeased := .no}.mustRestore scenario card context).established false ∧
    (unlocked.releaseNotice scenario card context release).established ∧
    (replaced.performed cleared scenario card context).established ∧
    (replaced.owesReleaseNotice scenario card context).established false := by decide +kernel

theorem the_notice_of_restoration_cannot_reuse_the_initial_block_identity_at_a_different_time :
    unknownBoth (unlocked.releaseNotice scenario card context aliasRelease) ∧
    (unlocked.releaseNotice scenario card context aliasRelease).gaps.any (·.evidence == .disputed) ∧
    (unlocked.releaseNotice scenario card context release).established := by decide +kernel

private def account : Account := ⟨ref,"Zahlungskonto A3 des Zahlers",[ref.user],.yes⟩
private def denial : AccessRefusal := ⟨ref,"Verweigerung V17 für Auslöser",account,"Beteiligter Zahlungsauslösedienst X",.initiation,
  located "Kontoführer verweigert Zugang des Zahlungsinitiators" 10,.yes,.yes,.yes,.no,.unknown⟩
private def accessMail : Notice := {message with caseId := denial.id}
private def accessForm : AccessNoticeForm := ⟨ref,denial.id,accessMail.reached,.yes,.yes⟩

theorem refusing_account_access_ties_the_separate_legal_information_to_the_actual_roles_and_form :
    (denial.owed context).established ∧ (denial.allowedUnderSection52Zag context).established false ∧
    (accessMail.forAccessRefusal denial context accessForm).established ∧
    (accessMail.forAccessRefusal denial context {accessForm with noticeWasActuallyInTheAgreedForm := .no}).established false ∧
    (accessMail.forAccessRefusal denial context {accessForm with refusal := scenario.id}).established false := by decide +kernel

private def methodWithReusedIdentity := {methodWithCard with agreement.name := card.agreement.name}
private def aliasForCardAndMethod : Grant := {usingCard with method := methodWithReusedIdentity}

private def sameInstrumentAndMethodEvent : Grant := {usingCard with method.agreement := card.agreement}

theorem one_identified_agreement_cannot_have_different_dates_when_proving_this_method_and_instrument :
    unknownBoth (aliasForCardAndMethod.authorizesAtExecution subject context) ∧
    (aliasForCardAndMethod.authorizesAtExecution subject context).gaps.any (·.evidence == .disputed) ∧
    (usingCard.authorizesAtExecution subject context).established ∧
    (sameInstrumentAndMethodEvent.authorizesAtExecution subject context).established := by decide +kernel

#print axioms actual_consent_and_agreed_method_have_distinct_positive_negative_and_unresolved_cases
#print axioms authorization_checks_a_positive_order_time_and_that_the_card_was_already_agreed
#print axioms an_approval_acquires_a_later_time_and_is_scoped_to_the_actual_prior_agreement
#print axioms revocation_depends_on_the_payer_the_recipient_and_the_appropriate_order_or_series
#print axioms the_threshold_and_each_legal_condition_for_blocking_are_independent
#print axioms an_admissible_reason_cannot_substitute_for_a_different_contracted_ground
#print axioms prior_notice_or_partial_lawful_reasons_and_independent_timing_are_checked_for_this_block
#print axioms opposite_temporal_directions_at_the_same_timestamp_keep_the_notice_disputed
#print axioms lifting_and_replacing_the_instrument_are_distinct_and_receipt_is_required_for_the_notice
#print axioms the_notice_of_restoration_cannot_reuse_the_initial_block_identity_at_a_different_time
#print axioms refusing_account_access_ties_the_separate_legal_information_to_the_actual_roles_and_form

#print axioms one_identified_agreement_cannot_have_different_dates_when_proving_this_method_and_instrument

end GermanLegalLean.Verification.IndependentAuthorizationAndBlocking
