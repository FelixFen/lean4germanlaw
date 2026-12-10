import GermanLegalLean.Statutes.BGB.PaymentUserInstrumentDuties
import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstrumentsCases

namespace GermanLegalLean.BGB.PaymentUserInstrumentDutiesCases

open PaymentUserInstrumentDuties
open PaymentServiceAgreements (Fee)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework conclusion unsettled)
open SmallValuePaymentInstrumentsCases (card small)
open PerformanceBreach (Occurrence)

def receipt : Receipt := ⟨card.ref,scope.user,(dateEvent "Tatsächlich überlassene Karte" (date 2026 9 1 36000)).event,
  .yes,.unknown,.unknown⟩
def protectedMeasures : Precautions := ⟨card.ref,receipt.receipt.name,
  (dateEvent "Geeignete Sicherung nach Empfang festgestellt" (date 2026 9 1 36200)).event,.yes,.yes,.unknown⟩
def theft := dateEvent "Instrument am konkreten Ort gestohlen" (date 2026 10 8 36000)
def learned := dateEvent "Karteninhaber erfährt den konkret geprüften Verlust" (date 2026 10 9 36000)
def incident : Incident := ⟨card.ref,"Kartenverlust L11",.stolen,.found theft.event,.found (some learned.event),
  .yes,.unknown,.unknown,.unknown⟩
def ordinaryNotice : NoticeDuty := .reviewedNoEffectiveDerogation .yes
def recorded := dateEvent "Anzeige des Nutzers geht tatsächlich ein" (date 2026 10 9 36110)
def notice : LossNotice := ⟨card.ref,incident.id,scope.user,scope.serviceProvider,recorded.event,.provider,.yes,.unknown,.yes,.unknown,.unknown⟩
def alternateRecipient : LossNotice := {notice with
  deliveredTo := "Benannte Annahmestelle L5"
  selectedRecipient := .designated
    (dateEvent "Zuständige Annahmestelle ist benannt" (date 2026 7 9 36000)).event .yes .unknown}
def noKnowledge : Incident := {incident with knowledge := .found none}

private def smallDeparture : SmallValuePaymentInstruments.Deviation := ⟨card.ref,incident.id,.userLossNotice,
  conclusion.event,learned.event,.yes,.unknown,.loss ⟨card.ref,.no,.no,.unknown,.unknown⟩,.unknown,.unknown⟩
private def waiver : NoticeDuty := .smallInstrument small smallDeparture
private def laterRelationship : PaymentServiceAgreements.Context := {framework with
  contract := {framework.contract with concluded := (dateEvent "Der Vertrag entstand tatsächlich erst nach der Meldung" (date 2026 10 11 36000)).event}}
private def replacement : Replacement := ⟨card.ref,{card.ref with tool := "Ausgestelltes Ersatzinstrument E-552"},
  incident.id,(dateEvent "Karte tatsächlich neu ausgegeben" (date 2026 10 12 36000)).event,.yes,.unknown,.found 220⟩
private def charged : Fee := ⟨scope,incident.id,
  (dateEvent "Ersatzentgelt für diese Karte vereinbart" (date 2026 10 10 36000)).event,.ancillary .unknown,
  .found 220,.found 300,.yes,.yes,.yes⟩
private def unsubstantiatedTotal : Fee := {charged with amountCents := .found 221,actualCostsCents := .unknown}
private def contradictoryTotal : Fee := {charged with actualCostsCents := .found 219}
private def baseClause : Condition := ⟨card.ref,"Klausel G45","Bezeichneter Teil der Nutzungsbedingung",
  conclusion.event,.yes,.yes,.yes,.yes⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 67000000

theorem duty_from_receipt_is_distinct_from_executing_the_reasonable_precautions :
    (receipt.protectObligation card framework).established ∧
    (protectedMeasures.satisfied receipt card framework).established ∧
    ({protectedMeasures with directlyAfterReceipt := .no}.satisfied receipt card framework).established false ∧
    unsettled ({protectedMeasures with allReasonableMeasuresForTheseSecurityFeatures := .unknown}.satisfied receipt card framework) ∧
    ({receipt with receivedBy := "Andere Person"}.protectObligation card framework).established false := by decide +kernel

theorem report_to_the_provider_or_designated_center_differs_from_knowledge_and_timeliness :
    (incident.noticeOwed card framework ordinaryNotice).established ∧
    (notice.punctuallyReported incident card framework ordinaryNotice).established ∧
    (alternateRecipient.punctuallyReported incident card framework ordinaryNotice).established ∧
    ({alternateRecipient with selectedRecipient := .provider}.received incident card framework).established false ∧
    (noKnowledge.noticeOwed card framework ordinaryNotice).established false ∧
    (incident.noticeOwed card laterRelationship ordinaryNotice).established false ∧
    (notice.received incident card laterRelationship).established false ∧
    (incident.noticeOwed card framework waiver).established false ∧
    (notice.received incident card framework).established := by decide +kernel

theorem only_the_exclusive_direct_costs_of_the_actual_replacement_are_payable :
    (replacement.performed incident card framework).established ∧
    (replacement.feeOwed incident card framework charged).2 = some 220 ∧
    (replacement.feeOwed incident card framework {charged with amountCents := .found 221}).1.established false ∧
    (replacement.feeNotAboveCosts incident card framework unsubstantiatedTotal).established false ∧
    unsettled (replacement.feeOwed incident card framework contradictoryTotal).1 ∧
    (replacement.feeOwed incident card framework {charged with item := "Kosten bloß für Meldung"}).2 = none ∧
    unsettled ({replacement with exclusiveAndImmediateCostsCents := .unknown}.feeOwed incident card framework charged).1 :=
  by decide +kernel

theorem validity_is_the_conjunction_of_all_three_requirements_for_the_specific_clause_part :
    (baseClause.effectiveToThisExtent card framework).established ∧
    ({baseClause with objectivelyJustified := .no}.ineffectiveToThisExtent card framework).established ∧
    ({baseClause with proportionate := .no}.ineffectiveToThisExtent card framework).established ∧
    ({baseClause with notDisadvantaging := .no}.ineffectiveToThisExtent card framework).established ∧
    unsettled ({baseClause with notDisadvantaging := .unknown}.effectiveToThisExtent card framework) :=
  by decide +kernel

private def finding (id : String) (sources : List String) (subject outcome : String) (g : Guard) :
    Branch String := ⟨id,sources,subject,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675l-SCHUTZ-NACH-ERHALT" "Der Nutzer erhält sein Instrument. Tatsächlich ergriffene und als zumutbar geprüfte Maßnahmen folgen auf dieses Ereignis." [
    finding "pflicht" [protectSource] card.ref.tool "Der tatsächliche Empfang des Instruments begründet die Schutzpflicht"
      (receipt.protectObligation card framework),
    finding "erfuellt" [protectSource] card.ref.tool "Zumutbare Schutzmaßnahmen sind unmittelbar mit dem Empfang umgesetzt"
      (protectedMeasures.satisfied receipt card framework),
    finding "nicht-unmittelbar" [protectSource] card.ref.tool "Nachweislich verspätete Maßnahmen erfüllen den zeitlichen Teil derselben Pflicht"
      ({protectedMeasures with directlyAfterReceipt := .no}.satisfied receipt card framework)],
  demo "675l-MELDUNG-AN-ZUSTAENDIGE-STELLE" "Diebstahl, eigene Kenntnis, Absendung und tatsächlich rechtlich zugeordneter Empfang sind getrennt. Zusätzlich wird eine wirksam benannte Annahmestelle angesetzt." [
    finding "unverzueglich" [notifySource] incident.id "Zuordnung und unverzügliche Anzeige beim Anbieter erfüllen die Pflicht"
      (notice.punctuallyReported incident card framework ordinaryNotice),
    finding "benannte-stelle" [notifySource] incident.id "Dieselbe Meldung an die nachweislich benannte Stelle ist gesetzlich geeignet"
      (alternateRecipient.punctuallyReported incident card framework ordinaryNotice),
    finding "ohne-kenntnis" [notifySource] incident.id "Meldepflicht ist bei belegter fehlender Kenntnis bereits ausgelöst"
      (noKnowledge.noticeOwed card framework ordinaryNotice),
    finding "kleinbetrag-abrede" [notifySource] incident.id "Anzeige ist trotz konkret einschlägiger wirksamer Kleinbetragsausnahme geschuldet"
      (incident.noticeOwed card framework waiver),
    finding "vertrag-erst-danach" [notifySource] incident.id "Vor Entstehung des zugeordneten Zahlungsdienstevertrags löst die Meldung schon dessen Pflichten aus"
      (notice.received incident card laterRelationship)],
  demo "675l-ERSATZ-NUR-UNMITTELBARE-KOSTEN" "Der Anbieter ersetzt tatsächlich die gestohlene Karte. Von 300 Cent Aufwand sind 220 Cent als ausschließliche und unmittelbare Ersatzkosten nachgewiesen." [
    finding "obergrenze" [replacementSource] incident.id "Das tatsächlich vereinbarte Entgelt in Höhe der unmittelbar zugeordneten Ersatzkosten ist geschuldet"
      (replacement.feeOwed incident card framework charged).1,
    finding "einen-cent-darueber" [replacementSource] incident.id "221 Cent sind trotz 220 Cent ausschließlich und unmittelbar entstandener Ersatzkosten zulässig"
      (replacement.feeOwed incident card framework {charged with amountCents := .found 221}).1,
    finding "gesamtaufwand-unbekannt" [replacementSource] incident.id "Die bekannte Obergrenze wird bei einem Entgelt von 221 Cent eingehalten, sobald der Gesamtaufwand unbekannt ist"
      (replacement.feeNotAboveCosts incident card framework unsubstantiatedTotal),
    finding "widersprechende-ersatzkosten" [replacementSource] incident.id "Die unmittelbaren Teilkosten sind höher als der bestätigte Gesamtaufwand und tragen dennoch einen sicheren Gebührenanspruch"
      (replacement.feeOwed incident card framework contradictoryTotal).1],
  demo "675l-WIRKSAMKEIT-EINZELNER-BEDINGUNGEN" "Ein genau bezeichneter Klauselteil wird auf sachliche Rechtfertigung, Verhältnismäßigkeit und Benachteiligung geprüft." [
    finding "alle-drei" [conditionsSource] baseClause.assessedPart "Alle drei konkret für den Klauselteil bejahten Voraussetzungen tragen seine Wirksamkeit nach § 675l Abs. 2"
      (baseClause.effectiveToThisExtent card framework),
    finding "unverhaeltnismaessig" [conditionsSource] baseClause.assessedPart "Der nachweislich unverhältnismäßige Teil ist unwirksam"
      ({baseClause with proportionate := .no}.ineffectiveToThisExtent card framework),
    finding "offene-benachteiligung" [conditionsSource] baseClause.assessedPart "Die Klausel ist bei offener Benachteiligung als wirksam belegt"
      ({baseClause with notDisadvantaging := .unknown}.effectiveToThisExtent card framework)]]

def package : Package := ⟨"payment-user-instrument-duties","Pflichten des Nutzers, Ersatzkosten und Bedingungen nach § 675l BGB",cases⟩

end GermanLegalLean.BGB.PaymentUserInstrumentDutiesCases
