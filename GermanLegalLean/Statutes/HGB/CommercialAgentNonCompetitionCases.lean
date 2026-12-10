import GermanLegalLean.Statutes.HGB.CommercialAgentNonCompetition
import GermanLegalLean.Statutes.HGB.CommercialAgentStatusCases

namespace GermanLegalLean.HGB.CommercialAgentNonCompetition
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def agent := CommercialAgentStatus.Examples.regular

def atDate (day : BGB.Deadlines.Date) : Moment := ⟨day,0⟩
def atEnd (day : BGB.Deadlines.Date) : Moment := ⟨day,86399⟩
def endOfAgency := atEnd date("2026-03-31")

def sampleDocument : Document :=
  ⟨agent.principal,agent.operation.business.operator,.yes,.occurred (atDate date("2025-01-15"))⟩
def beforeEnd : Declaration := ⟨.principal,.yes,.occurred (atDate date("2026-02-28"))⟩
def absentWaiver : Declaration := ⟨.principal,.no,.absent⟩
def absentRenunciation : Declaration := ⟨.agent,.no,.absent⟩
def absentTermination : TerminationNotice := ⟨.agent,.absent,.no,.no⟩
def culpableTermination : TerminationNotice :=
  ⟨.agent,.occurred (atDate date("2026-01-27")),.yes,.yes⟩

def leapTarget (checkAt : Moment) : CommercialAgentStatus.Relationship :=
  { agent with operation := { agent.operation with
      atTime := checkAt } }

def base : Review := ⟨agent,.occurred (atDate date("2025-01-14")),.duringAgency,.yes,.yes,sampleDocument,.occurred endOfAgency,atDate date("2026-04-04"),.yes,.yes,.no,.yes,.yes,.yes,absentWaiver,absentTermination,absentRenunciation,some "Berlin",[],.no,.no,.no⟩
def agreedEssentials : Review := { base with concluded := .occurred (atDate date("2026-04-02")), conclusionContext := .atOrAfterFormalEnd .yes, document := { sampleDocument with handedOver := .occurred (atDate date("2026-04-02")) } }
def firstNegotiatedLater : Review := { agreedEssentials with conclusionContext := .atOrAfterFormalEnd .no }
def laterOpen : Review := { agreedEssentials with conclusionContext := .atOrAfterFormalEnd .unknown }
def onlyDuring : Review := { base with restrictsCommercialActivityAfterEnd := .no }
def oral : Review := { base with writtenAgreement := .no }
def formOpen : Review := { base with writtenAgreement := .disputed }
def wrongRecipient : Review := { base with document := { sampleDocument with recipient := "anderer Vertreter" } }
def differentSignature : Review := { base with document := { sampleDocument with signer := agent.operation.business.operator } }
def missingTerms : Review := { base with document := { sampleDocument with containsAgreedTerms := .no } }
def undelivered : Review := { base with document := { sampleDocument with handedOver := .absent } }
def sameDayBeforeEnd : Review := { base with testedAt := atDate date("2026-03-31") }
def limitDay : Review := { base with relationship := leapTarget (atEnd date("2028-03-31")), testedAt := atEnd date("2028-03-31") }
def afterLimit : Review := { limitDay with relationship := leapTarget (atDate date("2028-04-01")), testedAt := atDate date("2028-04-01") }
def endUnknown : Review := { base with contractEnd := .unknown }
def assignedCustomer : Review := { base with assignedDistrict := .no, assignedGroup := .yes }
def outsideMarket : Review := { base with assignedDistrict := .no, assignedGroup := .no }
def marketOpen : Review := { outsideMarket with assignedGroup := .disputed }
def differentSubject : Review := { base with assignedSubjectMatter := .no }
def subjectOpen : Review := { base with assignedSubjectMatter := .unknown }
def waiverBeforeRelease : Review := { base with waiver := beforeEnd, testedAt := atEnd date("2026-08-28") }
def waiverAfterRelease : Review := { waiverBeforeRelease with testedAt := atDate date("2026-08-29") }
def earlyWaiver : Review := { base with waiver := { beforeEnd with access := .occurred (atDate date("2025-09-30")) } }
def waiverOnEnd : Review := { base with waiver := { beforeEnd with access := .occurred endOfAgency } }
def lateWaiver : Review := { base with waiver := { beforeEnd with access := .occurred (atDate date("2026-04-01")) } }
def oralWaiver : Review := { base with waiver := { beforeEnd with written := .no } }
def wrongWaiverParty : Review := { base with waiver := { beforeEnd with party := .agent } }
def waiverReceiptOpen : Review := { base with waiver := { beforeEnd with access := .unknown } }
def renunciationByAgent : Review := { base with termination := culpableTermination, renunciation := ⟨.agent,.yes,.occurred (atDate date("2026-02-27"))⟩ }
def renunciationByPrincipal : Review := { renunciationByAgent with termination := { culpableTermination with party := .principal }, renunciation := { renunciationByAgent.renunciation with party := .principal } }
def ordinaryTermination : Review := { renunciationByAgent with termination := { culpableTermination with importantReason := .no } }
def ownFault : Review := { renunciationByAgent with termination := { culpableTermination with reasonIsCulpableConductOfCounterparty := .no } }
def faultOpen : Review := { renunciationByAgent with termination := { culpableTermination with reasonIsCulpableConductOfCounterparty := .disputed } }
def renunciationOnExtendedDay : Review := { renunciationByAgent with termination := { culpableTermination with access := .occurred (atDate date("2026-01-31")) }, renunciation := { renunciationByAgent.renunciation with access := .occurred (atEnd date("2026-03-02")) }, holidays := [⟨date("2026-03-02"),"Berlin",.no⟩] }
def renunciationTooLate : Review := { renunciationOnExtendedDay with renunciation := { renunciationByAgent.renunciation with access := .occurred (atDate date("2026-03-03")) } }
def oralRenunciation : Review := { renunciationByAgent with renunciation := { renunciationByAgent.renunciation with written := .no } }
def beforeNotice : Review := { renunciationByAgent with renunciation := { renunciationByAgent.renunciation with access := .occurred (atDate date("2026-01-26")) } }
def holidayUnknown : Review := { renunciationOnExtendedDay with holidays := [] }
def adverse : Review := { base with derogatesFromProtection := .yes, disadvantageToAgent := .yes }
def noPaymentTerm : Review := { adverse with disadvantageToAgent := .yes }
def beneficial : Review := { adverse with disadvantageToAgent := .no }
def deviationOpen : Review := { adverse with disadvantageToAgent := .disputed }
def permittedException : Review := { adverse with effectiveDerogationUnder92c := .yes }
def independentInvalidity : Review := { base with remainingValidity := .no }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem post_contract_commercial_restraint_cases :
    (base.applies).established ∧
    (agreedEssentials.applies).established ∧
    (firstNegotiatedLater.applies).established false ∧
    !((laterOpen.applies).established || (laterOpen.applies).established false) ∧
    (onlyDuring.applies).established false := by decide

theorem written_form_of_agreement_cases :
    (base.writtenFormHeld).established ∧
    (oral.writtenFormHeld).established false ∧
    !((formOpen.writtenFormHeld).established || (formOpen.writtenFormHeld).established false) := by decide

theorem deliver_signed_copy_with_agreed_terms_cases :
    (base.documentDelivered).established ∧
    (wrongRecipient.documentDelivered).established false ∧
    (differentSignature.documentDelivered).established false ∧
    (missingTerms.documentDelivered).established false ∧
    (undelivered.documentDelivered).established false := by decide

theorem maximum_two_years_after_end_cases :
    (base.withinDurationLimit).established ∧
    (limitDay.withinDurationLimit).established ∧
    (afterLimit.withinDurationLimit).established false ∧
    (sameDayBeforeEnd.withinDurationLimit).established false ∧
    !((endUnknown.withinDurationLimit).established || (endUnknown.withinDurationLimit).established false) := by decide

theorem assigned_district_or_customers_cases :
    (base.withinMarket).established ∧
    (assignedCustomer.withinMarket).established ∧
    (outsideMarket.withinMarket).established false ∧
    !((marketOpen.withinMarket).established || (marketOpen.withinMarket).established false) := by decide

theorem assigned_business_subjects_cases :
    (base.withinSubject).established ∧
    (differentSubject.withinSubject).established false ∧
    !((subjectOpen.withinSubject).established || (subjectOpen.withinSubject).established false) := by decide

theorem reasonable_compensation_for_restriction_period_cases :
    (base.compensationObligation).established ∧
    (waiverBeforeRelease.compensationObligation).established ∧
    (noPaymentTerm.compensationObligation).established ∧
    (afterLimit.compensationObligation).established false ∧
    (waiverAfterRelease.compensationObligation).established false ∧
    (renunciationByPrincipal.compensationObligation).established false ∧
    (independentInvalidity.compensationObligation).established false := by decide

theorem written_waiver_before_contract_end_cases :
    (waiverBeforeRelease.waiverEffective).established ∧
    (waiverOnEnd.waiverEffective).established ∧
    (lateWaiver.waiverEffective).established false ∧
    (oralWaiver.waiverEffective).established false ∧
    (wrongWaiverParty.waiverEffective).established false ∧
    !((waiverReceiptOpen.waiverEffective).established || (waiverReceiptOpen.waiverEffective).established false) := by decide

theorem release_from_payment_after_six_months_cases :
    (waiverAfterRelease.waiverReleasesPayment).established ∧
    (earlyWaiver.waiverReleasesPayment).established ∧
    (waiverBeforeRelease.waiverReleasesPayment).established false ∧
    (lateWaiver.waiverReleasesPayment).established false := by decide

theorem termination_for_other_partys_culpable_conduct_cases :
    (renunciationByAgent.mayRenounceAfterTermination).established ∧
    (renunciationByPrincipal.mayRenounceAfterTermination).established ∧
    (ordinaryTermination.mayRenounceAfterTermination).established false ∧
    (ownFault.mayRenounceAfterTermination).established false ∧
    !((faultOpen.mayRenounceAfterTermination).established || (faultOpen.mayRenounceAfterTermination).established false) := by decide

theorem written_renunciation_within_one_month_cases :
    (renunciationByAgent.renunciationEffective).established ∧
    (renunciationByPrincipal.renunciationEffective).established ∧
    (renunciationOnExtendedDay.renunciationEffective).established ∧
    (renunciationTooLate.renunciationEffective).established false ∧
    (oralRenunciation.renunciationEffective).established false ∧
    (beforeNotice.renunciationEffective).established false ∧
    !((holidayUnknown.renunciationEffective).established || (holidayUnknown.renunciationEffective).established false) := by decide

theorem adverse_deviation_barred_cases :
    (adverse.adverseDeviationBarred).established ∧
    (noPaymentTerm.adverseDeviationBarred).established ∧
    (beneficial.adverseDeviationBarred).established false ∧
    !((deviationOpen.adverseDeviationBarred).established || (deviationOpen.adverseDeviationBarred).established false) ∧
    (permittedException.adverseDeviationBarred).established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := r.relationship.assessment
  ⟨"hgb-agent-noncompetition-" ++ id,details,[
    a.finding scopeSource [scopeSource] "Die nachvertragliche Wettbewerbsabrede fällt unter § 90a HGB" (r.applies),
    a.finding formSource [formSource] "Die Vereinbarung wahrt die gesetzliche Schriftform" (r.writtenFormHeld),
    a.finding documentSource [documentSource] "Die vollständige und unterzeichnete Urkunde wurde dem Vertreter ausgehändigt" (r.documentDelivered),
    a.finding durationSource [durationSource] "Die geprüfte Handlung liegt in der gesetzlichen Höchstdauer" (r.withinDurationLimit),
    a.finding marketSource [marketSource] "Der Vorgang liegt im zugewiesenen Bezirk oder Kundenkreis" (r.withinMarket),
    a.finding matterSource [matterSource] "Der Gegenstand gehört zum bisherigen Vermittlungs- oder Abschlussauftrag" (r.withinSubject),
    a.finding paymentSource [paymentSource] "Der Unternehmer schuldet für den geprüften Karenztag angemessene Entschädigung" (r.compensationObligation),
    a.finding waiverSource [waiverSource] "Der Unternehmer hat wirksam auf die Wettbewerbsbeschränkung verzichtet" (r.waiverEffective),
    a.finding releaseSource [releaseSource] "Seit dem wirksamen Verzicht sind sechs Monate abgelaufen" (r.waiverReleasesPayment),
    a.finding dismissalSource [dismissalSource] "Die kündigende Partei kann sich wegen schuldhaften Verhaltens der Gegenseite lossagen" (r.mayRenounceAfterTermination),
    a.finding renunciationSource [renunciationSource] "Die kündigende Partei hat sich fristgerecht schriftlich losgesagt" (r.renunciationEffective),
    a.finding mandatorySource [mandatorySource] "Die abweichende nachteilige Regelung ist durch § 90a Abs. 4 ausgeschlossen" (r.adverseDeviationBarred)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "base" "Schriftliche, ausgehändigte und wirksame Abrede. Die Tätigkeit wird nach Vertragsende im zugewiesenen Bezirk ausgeübt." base,
  row "agreed-essentials" "Wesentliche Inhalte waren während des Vertretervertrags abgestimmt. Die Ausfertigung erfolgt erst nach Vertragsende." agreedEssentials,
  row "first-negotiated-later" "Die erstmals nach Vertragsende verhandelte Abrede wurde zwischen voneinander unabhängigen Parteien geschlossen." firstNegotiatedLater,
  row "later-open" "Ob die wesentlichen Einigungspunkte bereits während des Vertrags feststanden, ist offen." laterOpen,
  row "only-during" "Eine Wettbewerbsbeschränkung gilt allein während des Vertragsverhältnisses." onlyDuring,
  row "oral" "Die Abrede wahrt die gesetzliche Schriftform nicht." oral,
  row "form-open" "Die Einhaltung der Schriftform wird bestritten." formOpen,
  row "wrong-recipient" "Die Ausfertigung wurde einer anderen Person übergeben." wrongRecipient,
  row "different-signature" "Die Urkunde trägt nur die Unterschrift des Vertreters." differentSignature,
  row "missing-terms" "Die Ausfertigung lässt einen vereinbarten Teil weg." missingTerms,
  row "undelivered" "Der Unternehmer hat die Urkunde behalten." undelivered,
  row "same-day-before-end" "Am letzten Vertragstag liegt der Prüfzeitpunkt noch vor Vertragsende." sameDayBeforeEnd,
  row "limit-day" "Der letzte Tag der gesetzlichen Höchstdauer ist erreicht." limitDay,
  row "after-limit" "Der Vertragstext erfasst die Tätigkeit auch noch nach Ablauf der Zwei-Jahres-Frist." afterLimit,
  row "end-unknown" "Das Ende des Handelsvertretervertrags ist ungeklärt." endUnknown,
  row "assigned-customer" "Ein Kunde fällt auch außerhalb des Bezirks in den zugewiesenen Kundenkreis." assignedCustomer,
  row "outside-market" "Die Tätigkeit betrifft weder den zugewiesenen Bezirk noch einen zugewiesenen Kunden." outsideMarket,
  row "market-open" "Die Zugehörigkeit zum vertraglichen Kundenkreis ist streitig." marketOpen,
  row "different-subject" "Die neu angebotene Dienstleistung war nicht Gegenstand des früheren Auftrags." differentSubject,
  row "subject-open" "Der Gegenstand des damaligen Auftrags ist ungeklärt." subjectOpen,
  row "waiver-before-release" "Die Verzichtserklärung beseitigt die Beschränkung, während am letzten Tag der sechs Monate die Zahlungspflicht fortbesteht." waiverBeforeRelease,
  row "waiver-after-release" "Nach Ablauf von sechs Monaten seit Zugang ist der Unternehmer von der Zahlungspflicht frei." waiverAfterRelease,
  row "early-waiver" "Der Unternehmer hat mehr als sechs Monate vor dem Vertragsende verzichtet." earlyWaiver,
  row "waiver-on-end" "Die Erklärung geht dem Vertreter noch am letzten Vertragszeitpunkt zu." waiverOnEnd,
  row "late-waiver" "Der Verzicht geht dem Vertreter erstmals nach dem Vertragsende zu." lateWaiver,
  row "oral-waiver" "Der Unternehmer erklärt den Verzicht nur mündlich." oralWaiver,
  row "wrong-waiver-party" "Die Verzichtserklärung stammt vom Vertreter." wrongWaiverParty,
  row "waiver-receipt-open" "Der Zugang einer behaupteten schriftlichen Verzichtserklärung ist offen." waiverReceiptOpen,
  row "renunciation-by-agent" "Der Vertreter kündigt aus wichtigem Grund wegen Verschuldens des Unternehmers und sagt sich binnen eines Monats los." renunciationByAgent,
  row "renunciation-by-principal" "Der Unternehmer kündigt aus wichtigem Grund wegen Verschuldens des Vertreters und sagt sich fristgerecht los." renunciationByPrincipal,
  row "ordinary-termination" "Die Kündigung stützt sich nicht auf einen wichtigen Grund." ordinaryTermination,
  row "own-fault" "Die kündigende Partei weist kein Verschulden der Gegenseite nach." ownFault,
  row "fault-open" "Das Verschulden der Gegenseite ist streitig." faultOpen,
  row "renunciation-on-extended-day" "Die Erklärungsfrist endet kalendarisch am Samstag, 28. Februar. Zugang erfolgt am folgenden, als Werktag festgestellten Montag." renunciationOnExtendedDay,
  row "renunciation-too-late" "Zugang am Dienstag nach dem festgestellten Fristende am Montag." renunciationTooLate,
  row "oral-renunciation" "Eine mündliche Mitteilung wahrt die vorgeschriebene Form nicht." oralRenunciation,
  row "before-notice" "Der Vertreter sagt sich schon vor der Kündigung los." beforeNotice,
  row "holiday-unknown" "Für den Montag fehlt der Feiertagsbefund. Die Rechtzeitigkeit bleibt offen." holidayUnknown,
  row "adverse" "Eine Einzelregelung verschlechtert den zwingenden gesetzlichen Schutz des Vertreters." adverse,
  row "no-payment-term" "Die Abrede enthält einen für den Vertreter nachteiligen Ausschluss der gesetzlichen Entschädigung." noPaymentTerm,
  row "beneficial" "Die Abweichung verbessert den gesetzlichen Schutz des Vertreters." beneficial,
  row "deviation-open" "Ob die Abweichung nachteilig ist, ist streitig." deviationOpen,
  row "permitted-exception" "Die Parteien haben für diese Konstellation nach § 92c wirksam die Anwendung der gesetzlichen Beschränkung ausgeschlossen." permittedException,
  row "independent-invalidity" "Der konkrete Ausschnitt der Abrede kann nach den übrigen Wirksamkeitsregeln nicht durchgesetzt werden." independentInvalidity
]

end Examples

def package : BGB.Package :=
  ⟨"agent-noncompetition","Nachvertragliche Wettbewerbsabrede nach § 90a HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgentNonCompetition
