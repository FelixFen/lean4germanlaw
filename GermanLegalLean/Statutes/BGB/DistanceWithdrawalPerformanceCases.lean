import GermanLegalLean.Statutes.BGB.DistanceWithdrawalPeriodCases
import GermanLegalLean.Statutes.BGB.DistanceWithdrawalPerformance

namespace GermanLegalLean.BGB.DistanceWithdrawalPerformanceCases

open DistanceWithdrawalPerformance
open DistanceWithdrawalPeriod (Scope)
open DistanceWithdrawalPeriodCases (scopeFor shopper trader assessor tick moment event finance openG disputed)
open PerformanceBreach (Record)

set_option maxRecDepth 16000
set_option maxHeartbeats 40000000

def onDemand := scopeFor "Sprachberatung S12"
def inspectionVisit : ConsumerContractScope.Contact :=
  ⟨event "Abschluss im Wohnhaus" 4,.business,⟨"Privatwohnung",.neither,.business,.no,.no⟩,.yes⟩
def homeRepair : Scope := { (scopeFor "Reparatur R5") with sales := {
  faceAtConclusion := ⟨some inspectionVisit,.yes⟩
  distanceAtConclusion := ⟨none,.yes⟩
  consumerOffer := ⟨none,.yes⟩
  precedingApproach := ⟨none,.yes⟩
  trip := ⟨none,.yes⟩
  negotiationsExhaustive := .yes
  organisedDistanceSalesOrService := .no } }
def software := scopeFor "Download Lernmaterial D12"
def serviceId := "Vertraglich zugesagte Leistung E4"

def performance (s : Scope) (name : String) (when : Std.Time.Day.Ordinal) (business : Bool) : PerformanceEvent :=
  ⟨s.withdrawal.contract.id,serviceId,if business then trader else shopper,event name when,.yes⟩
def single (value : α) : Record α := ⟨some value,.yes⟩
def history (s : Scope) : PerformanceHistory := ⟨serviceId,
  single (performance s "Beginn der Leistung" 8 true),
  single (performance s "Leistung vollständig erbracht" 12 true),
  single (performance s "Verbraucherleistung vollständig erbracht" 14 false)⟩
def decision (s : Scope) (title : String) (when : Std.Time.Day.Ordinal) : ConsumerDecision :=
  ⟨s.withdrawal.contract.id,serviceId,shopper,event title when,.yes,.unknown,DistanceWithdrawalPeriodCases.medium⟩
def service (s : Scope) : ServiceFile := {
  scope := s,history := history s,serviceContract := .yes, consumerOwesPrice := .yes,
  expressAdvanceConsent := single (decision s "Ausdrücklich vorzeitig einverstanden" 6),
  acknowledgementOfLossAtCompletion := single (decision s "Rechtsverlust bei vollständiger Leistung bestätigt" 7) }
def chargeable := service onDemand
def repair : ServiceFile := {
  (service homeRepair) with
    consumerRequestedRepairVisit := single (decision homeRepair "Verbraucherin bestellt Express-Reparatur in Wohnung" 5)
    acknowledgementOfLossAtCompletion := single {decision homeRepair "Kenntnis nicht bestätigt" 7 with exactExpressMeaning := .no}
}
def transientConsent : ConsumerDecision :=
  {decision homeRepair "Einverständnis im flüchtigen Fenster" 7 with medium.unchangedReproduction := .no}
def badRepairMedium : ServiceFile := {repair with expressAdvanceConsent := single transientConsent}
def incompleteService : ServiceFile := {chargeable with history.finished := ⟨none,.yes⟩}
def bothFinancial : ServiceFile := {
  (service finance) with
    expressRequestForFullPerformance := single (decision finance "Kunde verlangt vollständige Erfüllung beider Seiten" 7)
    exercise := .noExerciseThrough finance.withdrawal.contract.id assessor .yes
}
def financialNotice : ConsumerWithdrawalBasics.Notice :=
  ⟨finance.withdrawal.contract.id,finance.withdrawal.originalDeclaration.name,event "Widerruf des Finanzvertrags" 13,shopper,trader,
    .yes,.no,none,none⟩
def aliasedFinancialNotice : ConsumerWithdrawalBasics.Notice :=
  {financialNotice with made := event "Verbraucherleistung vollständig erbracht" 17}
def financialNoticeAtSameTick : ConsumerWithdrawalBasics.Notice :=
  {financialNotice with made := event "Widerruf zur Zeitmarke des Empfangs" 14}
def properDocument : ExternalDigitalDocument :=
  ⟨software.withdrawal.contract.id,shopper,trader,event "Bestätigung zur Verfügung gestellt" 7,.yes⟩
def digital : DigitalFile := {
  scope := software, history := history software, digitalContentWithoutPhysicalMedium := .yes,
  consumerOwesPrice := .yes,
  expressAdvanceConsent := single (decision software "Vorzeitigen Download ausdrücklich erlaubt" 6),
  acknowledgedLossAtBeginning := single (decision software "Kenntnis des Verlustes ab Downloadbeginn bestätigt" 7),
  confirmation := .external properDocument }
def failureToAcknowledge : ConsumerDecision :=
  {decision software "Verlust war nicht bestätigt" 7 with exactExpressMeaning := .no}
def noDigitalKnowledge : DigitalFile := {digital with acknowledgedLossAtBeginning := single failureToAcknowledge}
def digitalSameId : DigitalFile :=
  {digital with confirmation := .external {properDocument with provision.name := "Beginn der Leistung"}}
def reusedConsumerDecision := decision software "Derselbe Eintrag für Zustimmung und Kenntnis" 6
def twoDecisionTimes : DigitalFile := {digital with
  expressAdvanceConsent := single reusedConsumerDecision
  acknowledgedLossAtBeginning := single {reusedConsumerDecision with act.atTime := tick 4 7} }

def checkedDocument : ConsumerContractDuties.DeliveredDocument := {
  event := event "Bereitgestellte Bestätigung nach § 312f" 7
  medium := .other "Speicherbares Dokument" .yes
  reproducesContractContent := .yes
  statesArt246a := .yes
  statesPriorExpressConsent := .yes
  statesPriorAcknowledgment := .yes
  withinReasonableTime := .yes }
def detailsForDocument : ConsumerContractDuties.DigitalDocumentation :=
  let declaration (r : Record ConsumerDecision) : Record ConsumerContractDuties.DigitalDeclaration :=
    ⟨r.selected.map (fun d => ⟨d.act,d.exactExpressMeaning⟩),r.closed⟩
  ⟨.yes,.yes,declaration digital.expressAdvanceConsent,declaration digital.acknowledgedLossAtBeginning,
    ⟨digital.history.underway.selected.map (·.act),.yes⟩⟩
def checkedForDigital : ConsumerContractDuties.Facts :=
  let default := ConsumerContractDuties.Examples.base
  {default with
    scope := {default.scope with contract := software.withdrawal.contract,asOf := software.withdrawal.asOf,sales := software.sales}
    subject := serviceId
    confirmations := {confirmation := single checkedDocument,deadlines := ⟨.neither,{},{}⟩,digital := detailsForDocument}}
def checkedDigital : DigitalFile := {digital with confirmation := .checked checkedForDigital}
def checkedForContradictedMedia : ConsumerContractDuties.Facts :=
  {checkedForDigital with confirmations.digital.noPhysicalMedium := .no}
def contradictoryMedia : DigitalFile := {digital with confirmation := .checked checkedForContradictedMedia}
def incompleteCheckedDocument : ConsumerContractDuties.DeliveredDocument :=
  {checkedDocument with statesPriorAcknowledgment := .no}
def incompletelyCheckedDigital : DigitalFile :=
  let f := {checkedForDigital with confirmations.confirmation := single incompleteCheckedDocument}
  {digital with confirmation := .checked f}

theorem service_start_is_insufficient_and_price_changes_the_necessary_prerequisites :
    (({chargeable with consumerOwesPrice := .no,expressAdvanceConsent := {},acknowledgementOfLossAtCompletion := {}}
      : ServiceFile).completeFree.2 = some (tick 4 12)) ∧
    chargeable.completeFree.1.established false ∧
    chargeable.completePaid.2 = some (tick 4 12) ∧
    incompleteService.completePaid.1.established false ∧
    ({chargeable with expressAdvanceConsent := single (decision onDemand "Späte Zustimmung" 9)}.completePaid.1).established false ∧
    openG ({chargeable with expressAdvanceConsent := single (decision onDemand "Unklare Reihenfolge" 8)}.completePaid.1) ∧
    ({chargeable with acknowledgementOfLossAtCompletion := ⟨none,.yes⟩}.completePaid.1).established false :=
  by decide +kernel

theorem specific_requested_repair_still_requires_prior_consent_and_any_durable_medium :
    repair.completeRequestedRepair.2 = some (tick 4 12) ∧
    repair.completePaid.1.established false ∧
    repair.outsideConsent.established ∧
    badRepairMedium.outsideConsent.established false ∧
    badRepairMedium.completeRequestedRepair.1.established false ∧
    ({repair with consumerRequestedRepairVisit := ⟨none,.yes⟩}.completeRequestedRepair.1).established false ∧
    ({repair with expressAdvanceConsent := ⟨none,.yes⟩}.completeRequestedRepair.1).established false :=
  by decide +kernel

theorem finance_needs_the_consumer_request_and_full_performance_of_each_side_before_exercise :
    bothFinancial.fullyPerformedFinancial.2 = some (tick 4 14) ∧
    ({bothFinancial with history.finishedByConsumer := ⟨none,.yes⟩}.fullyPerformedFinancial.1).established false ∧
    ({bothFinancial with expressRequestForFullPerformance := ⟨none,.yes⟩}.fullyPerformedFinancial.1).established false ∧
    ({bothFinancial with exercise := .exercised financialNotice .yes}.fullyPerformedFinancial.1).established false ∧
    openG ({bothFinancial with exercise := .unknown}.fullyPerformedFinancial.1) := by decide +kernel

theorem digital_content_without_a_price_expires_at_start_and_not_on_a_physical_medium :
    ({digital with consumerOwesPrice := .no, expressAdvanceConsent := {},confirmation := .unknown}.freeStarted.2) = some (tick 4 8) ∧
    digital.freeStarted.1.established false ∧
    ({digital with consumerOwesPrice := .no, history.underway := ⟨none,.yes⟩}.freeStarted.1).established false ∧
    ({digital with consumerOwesPrice := .no, digitalContentWithoutPhysicalMedium := .no}.freeStarted.1).established false :=
  by decide +kernel

theorem paid_digital_content_requires_each_witness_in_addition_to_actual_start :
    digital.paidStarted.2 = some (tick 4 8) ∧
    noDigitalKnowledge.paidStarted.1.established false ∧
    ({digital with expressAdvanceConsent := single (decision software "Erst nach Beginn eingeholt" 10)}.paidStarted.1).established false ∧
    openG ({digital with confirmation := .unknown}.paidStarted.1) ∧
    ({digital with confirmation := .external {properDocument with qualifiedUnder312f := .no}}.paidStarted.1).established false ∧
    ({digital with history.underway := ⟨none,.yes⟩}.paidStarted.1).established false ∧
    disputed digitalSameId.paidStarted.1 :=
  by decide +kernel

theorem independently_named_events_must_have_coherent_times_and_known_order :
    disputed ({chargeable with consumerOwesPrice := .no,history.underway := ⟨none,.yes⟩}.completeFree.1) ∧
    disputed ({bothFinancial with exercise := .exercised aliasedFinancialNotice .yes}.fullyPerformedFinancial.1) ∧
    openG ({bothFinancial with exercise := .exercised financialNoticeAtSameTick .yes}.fullyPerformedFinancial.1) ∧
    ({bothFinancial with exercise := .exercised financialNoticeAtSameTick .yes .yes}.fullyPerformedFinancial.2) = some (tick 4 14) ∧
    ({bothFinancial with exercise := .exercised financialNoticeAtSameTick .yes .no}.fullyPerformedFinancial.1).established false ∧
    disputed twoDecisionTimes.paidStarted.1 := by decide +kernel

theorem contract_documentation_tracks_the_same_digital_content_and_both_earlier_declarations :
    checkedDigital.properConfirmation.1.established ∧
    checkedDigital.paidStarted.2 = some (tick 4 8) ∧
    disputed contradictoryMedia.paidStarted.1 ∧
    openG ({digital with confirmation := .checked {checkedForDigital with subject := "Fremde digitale Leistung"}}.paidStarted.1) ∧
    incompletelyCheckedDigital.paidStarted.1.established false :=
  by decide +kernel

private def detail (id source meaning : String) (s : Scope) (g : Guard) (when : Option Tick := none) : Branch String :=
  ⟨id,[source],s.withdrawal.contract.id,meaning,g,if g.established then when else none⟩

private def serviceCase (id description : String) (s : ServiceFile) : PackageCase :=
  let (free,freedAt) := s.completeFree
  let (paid,paidAt) := s.completePaid
  let (repair,repairAt) := s.completeRequestedRepair
  let (financial,financialAt) := s.fullyPerformedFinancial
  ⟨"356-" ++ id,description,[
    detail "free-service-expiry" freeServiceSource "Die belegte vollständige unentgeltliche Dienstleistung lässt ein noch bestehendes Widerrufsrecht erlöschen."
      s.scope free freedAt,
    detail "paid-service-expiry" paidServiceSource "Vollständige entgeltliche Dienstleistung und nachgewiesene vorherige Erklärungen lassen ein noch bestehendes Recht erlöschen."
      s.scope paid paidAt,
    detail "express-consent-to-early-service" earlyServiceSource "Vorzeitiger Beginn war vor der Leistung ausdrücklich gestattet."
      s.scope (.all [s.base earlyServiceSource,s.advanceConsent]),
    detail "durable-consent-off-premises" outsideConsentSource "Eine erforderliche Zustimmung bei einem Außergeschäftsraumvertrag ist dauerhaft übermittelt."
      s.scope (.all [s.base outsideConsentSource,s.outsideConsent]),
    detail "acknowledgement-about-completion" serviceKnowledgeSource "Vor Beginn bestätigte der Verbraucher seine Kenntnis vom Rechtsverlust bei vollständiger Leistung."
      s.scope (.all [s.base serviceKnowledgeSource,s.acknowledgedFullCompletionLoss]),
    detail "requested-repair-expiry" repairSource "Die vollständig erbrachte bestellte Besuchsreparatur erfüllt die besonderen Erlöschensvoraussetzungen."
      s.scope repair repairAt,
    detail "fully-performed-financial-expiry" financialFullSource "Das Recht erlischt nach beiderseitiger Erfüllung auf ausdrücklichen Wunsch vor Ausübung."
      s.scope financial financialAt
  ],some s.scope.withdrawal.asOf,[],[]⟩

private def digitalCase (id description : String) (d : DigitalFile) : PackageCase :=
  let (free,freeAt) := d.freeStarted
  let (paid,paidAt) := d.paidStarted
  let (started,startEvent) := d.begun
  let (confirmed,_) := d.properConfirmation
  ⟨"356-" ++ id,description,[
    detail "free-digital-expiry" freeDigitalSource "Der Beginn der preisfreien digitalen Leistung ohne körperlichen Datenträger lässt ein noch bestehendes Widerrufsrecht erlöschen."
      d.scope free freeAt,
    detail "paid-digital-expiry" paidDigitalSource "Beginn und alle übrigen Voraussetzungen für den Rechtsverlust im entgeltlichen Fall sind belegt."
      d.scope paid paidAt,
    detail "digital-performance-started" digitalStartSource "Der Unternehmer hat mit der Leistung für den bezeichneten digitalen Inhalt begonnen."
      d.scope (.all [d.base digitalStartSource,started]) (startEvent.map (·.atTime)),
    detail "express-consent-to-early-digital-performance" digitalConsentSource "Der Verbraucher hat den vorzeitigen Beginn vorher ausdrücklich gestattet."
      d.scope (.all [d.base digitalConsentSource,d.advanceConsent]),
    detail "acknowledgement-of-digital-loss" digitalKnowledgeSource "Der Verbraucher hat die konkrete Kenntnis vom Verlust bei Leistungsbeginn bestätigt."
      d.scope (.all [d.base digitalKnowledgeSource,d.lossAcknowledged]),
    detail "provided-confirmation-under-312f" digitalConfirmationSource "Unternehmer hat eine zugeordnete Bestätigung nach § 312f zur Verfügung gestellt."
      d.scope (.all [d.base digitalConfirmationSource,confirmed])
  ],some d.scope.withdrawal.asOf,[],[]⟩

def examples : List PackageCase := [
  serviceCase "COMPLETE-FREE-SERVICE" "Ein nachweislich kostenloser Dienst ist vollständig erbracht."
    {chargeable with consumerOwesPrice := .no,expressAdvanceConsent := {},acknowledgementOfLossAtCompletion := {}},
  serviceCase "COMPLETE-PAID-SERVICE" "Die mit Zustimmung vorzeitig begonnene, entgeltliche Fernabsatzleistung wird vollständig erbracht. Die Kenntnis ist vorher bestätigt."
    chargeable,
  serviceCase "INCOMPLETE-SERVICE" "Der Unternehmer hat begonnen, aber bis zum Prüftag nicht vollständig geleistet."
    incompleteService,
  serviceCase "COMPLETE-WITHOUT-START-DISPUTED" "Die Akte meldet vollständige Erbringung, schließt einen Beginn der Leistung aber ausdrücklich aus."
    {chargeable with consumerOwesPrice := .no,history.underway := ⟨none,.yes⟩},
  serviceCase "LATE-SERVICE-CONSENT" "Verbraucher stimmt einem angeblich vorzeitigen Beginn erst nach seinem tatsächlichen Eintritt zu."
    {chargeable with expressAdvanceConsent := single (decision onDemand "Verspätete Zustimmung" 10)},
  serviceCase "KNOWLEDGE-REPAIR" "Eine ausdrücklich gewünschte Besuchsreparatur wurde vollständig erbracht und die Zustimmung dauerhaft gegeben. Die Kenntnis vom Rechtsverlust wurde nicht erklärt."
    repair,
  serviceCase "OFF-PREMISES-CONSENT-NOT-DURABLE" "Die Zustimmung zur vorzeitigen Wohnungsreparatur lag nur in flüchtiger Anzeige vor."
    badRepairMedium,
  serviceCase "FINANCE-BOTH-PERFORMANCE" "Beide Seiten erfüllten auf ausdrücklichen Wunsch des Verbrauchers vollständig vor einem Widerruf."
    bothFinancial,
  serviceCase "FINANCE-EXERCISE-BEFORE-BOTH-PERFORMANCE" "Die Ausübung des Widerrufs liegt vor der vollständigen Leistung des Verbrauchers."
    {bothFinancial with exercise := .exercised financialNotice .yes},
  serviceCase "FINANCE-ONLY-ONE-SIDE" "Die Finanzdienstleistung wurde vollständig erbracht, die Leistung des Verbrauchers nachweislich noch nicht."
    {bothFinancial with history.finishedByConsumer := ⟨none,.yes⟩},
  serviceCase "FINANCE-FULL-PERFORMANCE-AND-EXERCISE-SAME-MARK" "Vollständige Leistung und Widerruf teilen eine Zeitmarke. Eine genaue Reihenfolge ist nicht festgestellt."
    {bothFinancial with exercise := .exercised financialNoticeAtSameTick .yes},
  serviceCase "FINANCE-SAME-EVENT-TWO-TIMES" "Die Vollleistung des Verbrauchers und sein Widerruf tragen bei verschiedenen Zeitpunkten dieselbe Kennung."
    {bothFinancial with exercise := .exercised aliasedFinancialNotice .yes},
  digitalCase "FREE-DIGITAL-BEGINNING" "Der Verbraucher schuldet keinen Preis. Der konkret bezeichnete körperlose digitale Inhalt wird erstmals bereitgestellt."
    {digital with consumerOwesPrice := .no, expressAdvanceConsent := {}, confirmation := .unknown},
  digitalCase "NOT-UNTANGIBLE" "Ein Auslieferungsvorgang betrifft ausdrücklich einen körperlichen Datenträger."
    {digital with consumerOwesPrice := .no, digitalContentWithoutPhysicalMedium := .no},
  digitalCase "PAID-DIGITAL-BEGINNING" "Der entgeltliche körperlose Inhalt wird nach ausdrücklicher vorheriger Zustimmung und Kenntnisbestätigung begonnen. Die Vertragsbestätigung ist rechtmäßig bereitgestellt."
    digital,
  digitalCase "PAID-DIGITAL-KNOWLEDGE-MISSING" "Der Verbraucher hat vorzeitige Bereitstellung erlaubt, aber keine Kenntnis vom Rechtsverlust bestätigt."
    noDigitalKnowledge,
  digitalCase "PAID-DIGITAL-CONFIRMATION-OPEN" "Die Bestätigung des Unternehmers nach § 312f ist noch nicht geprüft."
    {digital with confirmation := .unknown},
  digitalCase "PAID-DIGITAL-CONFIRMATION-VERIFIED" "Das bestehende §-312f-Modul prüft die digital geprägte, konkret zugeordnete Vertragsakte und die festgehaltenen Erklärungen."
    checkedDigital,
  digitalCase "PAID-DIGITAL-DOCUMENTATION-TYPE-CONFLICT" "Leistungs- und Bestätigungsakte widersprechen sich für dieselbe Leistung zum verwendeten körperlichen Datenträger."
    contradictoryMedia,
  digitalCase "PAID-DIGITAL-CONSENT-AND-KNOWLEDGE-CONFLICT" "Dasselbe Ereignis soll Zustimmung und Kenntnisbestätigung an zwei verschiedenen Tagen belegen."
    twoDecisionTimes,
  digitalCase "PAID-DIGITAL-TIMELINE-CONFLICT" "Bestätigung und Beginn des Downloads tragen dieselbe Ereigniskennung mit zwei belegten Zeiten."
    digitalSameId
]

def package : Package := ⟨"distance-withdrawal","Beginn und Erlöschen des Widerrufs bei Außergeschäftsraum- und Fernabsatzverträgen nach § 356 BGB",
  DistanceWithdrawalPeriodCases.cases ++ examples⟩

end GermanLegalLean.BGB.DistanceWithdrawalPerformanceCases
