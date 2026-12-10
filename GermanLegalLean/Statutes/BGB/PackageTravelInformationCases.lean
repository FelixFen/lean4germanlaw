import GermanLegalLean.Statutes.BGB.PackageTravelInformation
import GermanLegalLean.Statutes.BGB.LinkedOnlineTravelCases

namespace GermanLegalLean.BGB.PackageTravelInformationCases

open PackageTravelInformation
open PackageTravelInformationContents
open PackageTravelContractCases (trip tick event rider standard limits)
open LinkedOnlineTravel (PackageBasis)
open LinkedOnlineTravelCases (linked followUp portal hotelTrader firstService)
open PackageTravelContracts (caseFor finding)
open PerformanceBreach (Occurrence)

def contract : PackageBasis := .ordinary rider standard limits
def offer : Offer := ⟨trip.id,rider.id,trip.traveller,rider.organiser,event "Reiseangebot O4" 31,
  .established contract,.yes,.no,.unknown⟩
def declaration : TravellerDeclaration := ⟨rider.id,trip.traveller,event "Vertragserklärung A37" 205,.yes⟩
def quality : PresentationQuality := ⟨.yes,.yes,.yes,.yes,.yes⟩
def allTravelTopics : List (ItemEvidence Topic) := Topic.all.map (fun t => ⟨t,.yes,.yes⟩)
def allCopyTopics (online : Evidence) : List (ItemEvidence CopyTopic) :=
  CopyTopic.all.map (fun t => if t == .euOnlineDisputePlatform then ⟨t,online,.unknown⟩ else ⟨t,.yes,.yes⟩)
def message (o : Offer) (id : String) (n : Nat) : PackageTravelInformation.Communication :=
  ⟨o.contract,o.organiser,o.traveller,event id n,.yes,.unknown⟩
def initial : PackageTravelInformation.Communication := message offer "Information I9" 180
def notice : Notice := ⟨initial,quality,.standardSheet .standard11 .yes,allTravelTopics,.noRelevantChange .yes,.unknown⟩
def noticeLate : Notice := {notice with original.receipt := event "Angabe erst nach Erklärung" 207}
def charge : AdditionalCharge := ⟨"Gebühr G3",initial,quality,.exactAmount 2500 .yes,.yes,.unknown,.organiser⟩
def unknownCost : AdditionalCharge := {charge with basis := .typeOfCost "Optionale Hafengebühr" .yes .yes}
def term : Term := ⟨"Bestimmter Übernachtungsort",.destinations,initial,.yes,.no,.unknown,.organiser⟩
def digitallyDelivered : DurableDelivery := .other {
  declarationOnMedium := .yes, personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes,
  unchangedReproduction := .yes}
def contractCopy : ContractCopy := ⟨message offer "Vertragsabschrift K7" 215,rider.concluded,
  .yes,.yes,quality,.paper .yes,⟨.yes,.no,.no⟩,allTravelTopics,allCopyTopics .no,.unknown⟩
def travelFile : TravelFile := ⟨message offer "Reiseunterlagen U3" 3200,.found (tick 6000),.found (tick 4500),
  .yes,.yes,.yes,.no⟩
def joined : PackageBasis := .linked linked limits
def onlineOffer : Offer := ⟨trip.id,firstService.id,trip.traveller,portal,event "Verknüpftes Reiseangebot H7" 350,
  .established joined,.yes,.no,.unknown⟩
def transportDeclaration : TravellerDeclaration :=
  ⟨firstService.id,trip.traveller,event "Erklärung zum ersten Fahrvertrag" 475,.yes⟩
def hotelDeclaration : TravellerDeclaration :=
  ⟨followUp.contract.id,trip.traveller,event "Erklärung zum verknüpften Hotelvertrag" 3000,.yes⟩
def supplierNotice : Notice :=
  {notice with
    original := {message onlineOffer "Hotel-Mitteilung M2" 1500 with
      sender := hotelTrader
      contract := followUp.contract.id}
    form := .standardSheet .linked13 .yes}
def onlineNotice : Notice :=
  {notice with
    original := message onlineOffer "Veranstalterinformation H12" 430
    form := .standardSheet .linked13 .yes
    organiserItemsConcernOwnPerformance := .yes}
def lateOnlineNotice : Notice :=
  {onlineNotice with original := message onlineOffer "Veranstalterinformation nach erster Buchung" 1540}
def reportWithoutDetails : LinkCompletionNotice
    := ⟨portal,hotelTrader,followUp.contract.id,event "Abschlussmeldung ohne die geschuldeten Details" 87300,.no⟩
def completedNotice : LinkCompletionNotice := ⟨portal,hotelTrader,followUp.contract.id,
  event "Hotel informiert Veranstalter" 87300,.yes⟩
def reply : PackageTravelInformation.Communication := message onlineOffer "Ergänzung vom Veranstalter" 87400
def updatedNotice : Notice :=
  {notice with changes := .notified (message offer "Vor Abschluss mitgeteilte Korrektur" 207) rider.concluded .yes quality}
def falseClosing : Occurrence := event "Fälschlich dem Paket zugeordneter Abschluss" 230
def retrospectiveNotice : Notice := {notice with
  changes := .notified (message offer "Erst nach Abschluss mitgeteilte Korrektur" 220) falseClosing .yes quality}
def prematureCopy : ContractCopy := {contractCopy with
  delivered := message offer "Bestätigung vor dem belegten Vertragsschluss" 101
  contractConclusion := event "Akte behauptet früheren Vertragsabschluss" 100}
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 4096
set_option maxHeartbeats 19000000

theorem precontract_information_requires_timing_appropriate_sheet_and_relevant_topics :
    (Notice.owed offer trip).established ∧
    (notice.fulfilled offer trip declaration).established ∧
    (notice.alsoSatisfiesMediator offer trip declaration "Reisevermittlung V18" .yes).established ∧
    (noticeLate.fulfilled offer trip declaration).established false ∧
    ({notice with form := .standardSheet .guestSchool12 .yes}.fulfilled offer trip declaration).established false ∧
    ({notice with form := .readByTelephone .standard11 .yes .yes}.fulfilled offer trip declaration).established ∧
    ({notice with form := .standardSheet .guestSchool12 .yes}.fulfilled
      {offer with basis := .proposedGuestSchool .yes .yes,guestSchoolStay651u := .yes} trip declaration).established ∧
    openIssue ({notice with information := []}.fulfilled offer trip declaration) ∧
    (proofBurden offer trip rider.organiser).established :=
  by decide

theorem cost_and_incorporation_are_per_position_and_independent_of_unrelated_information :
    (charge.canBurdenTraveller offer trip declaration).established ∧
    (unknownCost.canBurdenTraveller offer trip declaration).established ∧
    ({charge with notice := noticeLate.original}.canBurdenTraveller offer trip declaration).established false ∧
    ({unknownCost with basis := .typeOfCost "Hafengebühr" .no .yes}.canBurdenTraveller offer trip declaration).established false ∧
    (term.incorporated offer trip declaration contract).established ∧
    ({term with topic := .traders}.incorporated offer trip declaration contract).established false ∧
    ({term with expressAgreementOtherwiseForThisTerm := .yes}.incorporated offer trip declaration contract).established false ∧
    openIssue ({term with expressAgreementOtherwiseForThisTerm := .unknown}.incorporated offer trip declaration contract) :=
  by decide

theorem copy_timing_paper_and_required_document_delivery_are_distinct :
    (contractCopy.fulfilled offer contract trip).established ∧
    ({contractCopy with medium := digitallyDelivered}.fulfilled offer contract trip).established false ∧
    ({contractCopy with medium := digitallyDelivered,paper := ⟨.no,.yes,.yes⟩}.fulfilled offer contract trip).established ∧
    openIssue ({contractCopy with addedTopics := allCopyTopics .unknown}.fulfilled offer contract trip) ∧
    ({contractCopy with atConclusionOrLegallyPrompt := .no}.fulfilled offer contract trip).established false ∧
    (travelFile.fulfilled offer contract trip).established ∧
    ({travelFile with delivered := message offer "Reiseunterlagen verspätet" 4501}.fulfilled offer contract trip).established false ∧
    ({travelFile with
      containsRequiredTravelTimesAndConnections := .no
      timingInformationAlreadyInEarlierQualifyingNoticeAndUnchanged := .yes}.timesCovered offer contract trip).established :=
  by decide

theorem linked_recipients_have_own_scope_and_organiser_obligation_after_the_contract_report :
    (onlineNotice.fulfilled onlineOffer trip transportDeclaration).established ∧
    (lateOnlineNotice.fulfilled onlineOffer trip {hotelDeclaration with contract := firstService.id}).established false ∧
    (linkedRecipient linked followUp onlineOffer trip).established ∧
    (recipientProofBurden linked followUp onlineOffer trip).established ∧
    (linkedOwnServiceNotice supplierNotice linked followUp onlineOffer trip hotelDeclaration .yes).established ∧
    (linkedOwnServiceNotice supplierNotice linked followUp onlineOffer trip hotelDeclaration .no).established false ∧
    ({charge with
      notice := supplierNotice.original
      withinInformantsOwnServiceForLinkedBooking := .yes
      informant := .linkedServiceProvider linked followUp}.canBurdenTraveller onlineOffer trip hotelDeclaration).established ∧
    ({term with
      disclosure := supplierNotice.original
      withinInformantsOwnServiceForLinkedBooking := .yes
      informant := .linkedServiceProvider linked followUp}.incorporated onlineOffer trip hotelDeclaration joined).established ∧
    (completedNotice.communicated linked followUp onlineOffer trip).established ∧
    (completedNotice.organiserResponded reply linked followUp onlineOffer trip digitallyDelivered (allCopyTopics .no)
      quality .yes).established ∧
    ({completedNotice with booking := "Anderer Vertrag"}.communicated linked followUp onlineOffer trip).established false ∧
    (remainingRulesApply onlineOffer trip).established :=
  by decide

theorem article_250_distinguishes_annex_13_from_the_two_telephone_forms :
    ({onlineNotice with form := .readByTelephone .linked13 .yes .yes}.fulfilled
      onlineOffer trip transportDeclaration).established false ∧
    openIssue (onlineNotice.fulfilled {onlineOffer with guestSchoolStay651u := .yes} trip transportDeclaration) ∧
    ({notice with form := .readByTelephone .guestSchool12 .yes .yes}.fulfilled
      {offer with basis := .proposedGuestSchool .yes .yes,guestSchoolStay651u := .yes} trip declaration).established := by
  decide

theorem a_report_of_the_concluded_contract_triggers_the_organiser_duty_without_the_separate_details :
    (reportWithoutDetails.reportReceived linked followUp onlineOffer trip).established ∧
    (reportWithoutDetails.communicated linked followUp onlineOffer trip).established false ∧
    (reportWithoutDetails.organiserResponded reply linked followUp onlineOffer trip digitallyDelivered (allCopyTopics .no)
      quality .yes).established := by
  decide

theorem contract_copy_and_changed_information_use_the_proved_contract_conclusion :
    (contractCopy.belongs offer contract trip).established ∧
    (prematureCopy.belongs offer contract trip).established false ∧
    (updatedNotice.fulfilled offer trip declaration).established ∧
    (retrospectiveNotice.fulfilled offer trip declaration).established false := by
  decide

private def pre (id description : String) (o : Offer) (n : Notice) (d : TravellerDeclaration) (a : AdditionalCharge)
    (w : Term) : PackageCase := caseFor trip id description [
  finding trip "organiser-owes-precontract-information" [priorSource]
    "Der Veranstalter schuldet vor Abgabe der Vertragserklärung die zugeordnete Unterrichtung."
    (Notice.owed o trip),
  finding trip "organiser-fulfilled-precontract-information" [priorSource]
    "Die Unterrichtung erfüllt den geprüften Zeitpunkt, die Form und die relevanten Pflichtangaben."
    (n.fulfilled o trip d),
  finding trip "fulfilled-notice-also-covers-mediator" [mediatorSource]
    "Die rechtzeitige ordnungsgemäße Unterrichtung erfüllt im geprüften Verhältnis zugleich die Pflicht des Reisevermittlers."
    (n.alsoSatisfiesMediator o trip d "Reisevermittlung V18" .yes),
  finding trip "extra-position-precontractually-shown" [costSource]
    "Für die bezeichnete Zusatzposition ist die gesetzliche Informationsvoraussetzung belegt."
    (a.canBurdenTraveller o trip d),
  finding trip "specific-precontract-term-incorporated" [termsSource]
    "Die bezeichnete vorvertragliche Angabe wird Vertragsinhalt."
    (w.incorporated o trip d contract),
  finding trip "organiser-bears-evidence-burden" [burdenSource]
    "Der Reiseveranstalter trägt für seine Information die Beweislast gegenüber dem Reisenden."
    (proofBurden o trip o.organiser)]

private def after (id description : String) (c : ContractCopy) (r : TravelFile) : PackageCase :=
  caseFor trip id description [
    finding trip "organiser-owes-copy-or-confirmation" [copySource]
      "Der Veranstalter schuldet eine Abschrift oder Bestätigung des Vertrags."
      (ContractCopy.owed contract trip),
    finding trip "traveller-entitled-to-paper-copy" [copySource]
      "Der Reisende hat im vorliegenden Fall Anspruch auf Papier."
      c.paper.applies,
    finding trip "copy-or-confirmation-complies" [copySource]
      "Abschrift oder Bestätigung wurde zeitgerecht mit geeignetem Medium und den erforderlichen Angaben bereitgestellt."
      (c.fulfilled offer contract trip),
    finding trip "travel-documents-owed-before-departure" [laterSource]
      "Die notwendigen Reiseunterlagen sind rechtzeitig vor Reisebeginn zu übermitteln."
      (TravelFile.owed contract trip),
    finding trip "travel-documents-provided-on-time" [laterSource]
      "Der Veranstalter hat die vollständigen notwendigen Reiseunterlagen rechtzeitig übermittelt."
      (r.fulfilled offer contract trip),
    finding trip "travel-times-covered-on-time" [laterSource]
      "Die gesetzlich verlangten Reisezeiten und Anschlussinformationen sind rechtzeitig abgedeckt."
      (r.timesCovered offer contract trip)]

private def linkedCase (id description : String) (m : LinkCompletionNotice) (own : Evidence)
    (n : Notice := supplierNotice) : PackageCase := caseFor trip id description [
  finding trip "special-information-of-data-recipient" [specialSource]
    "Der Datenempfänger trägt die besondere Unterrichtung nach Art. 250 für seine Leistung."
    (linkedRecipient linked followUp onlineOffer trip),
  finding trip "precontract-recipient-notice-complete" [specialSource]
    "Die Angaben zu der von ihm geschuldeten Leistung sind vor der Erklärung ordnungsgemäß vermittelt."
    (linkedOwnServiceNotice n linked followUp onlineOffer trip hotelDeclaration own),
  finding trip "recipient-proof-burden" [specialSource]
    "Der Datenempfänger trägt für seine Informationspflichten die Beweislast."
    (recipientProofBurden linked followUp onlineOffer trip),
  finding trip "recipient-reports-completion-and-necessary-information" [specialSource]
    "Der verknüpfte Unternehmer hat den Veranstalter über den weiteren Vertrag und die erforderlichen Einzelheiten unterrichtet."
    (m.communicated linked followUp onlineOffer trip),
  finding trip "organiser-provides-required-post-link-details" [specialSource]
    "Der Veranstalter übermittelt nach der Mitteilung die erforderlichen Angaben auf einem dauerhaften Datenträger."
    (m.organiserResponded reply linked followUp onlineOffer trip digitallyDelivered (allCopyTopics .no) quality .yes),
  finding trip "remaining-information-rules-continue" [remainderSource]
    "Die besonderen Online-Vorschriften treten neben die im Übrigen weiterhin einschlägigen Informationspflichten."
    (remainingRulesApply onlineOffer trip)]

private def linkedOrganiser (id description : String) (o : Offer) (n : Notice)
    (d : TravellerDeclaration := transportDeclaration) : PackageCase := caseFor trip id description [
  finding trip "organiser-linked-information-during-first-booking" [specialSource,priorSource]
    "Formblatt und einschlägige Leistungsangaben wurden dem Reisenden vor seiner Erklärung im ersten Vertrag erteilt."
    (n.fulfilled o trip d)]

def cases : List PackageCase := [
  pre "651d-VORAB-INFO-GEBUEHR-VERTRAGSINHALT" "Der Reisende erhält die vollständige Unterrichtung samt Zusatzkosten vor seiner Erklärung."
    offer notice declaration charge term,
  pre "651d-VORVERTRAGLICHES-ANGEBOT" "Die Unterrichtung betrifft ein bereits als Pauschalreise qualifiziertes Angebot vor Vertragsschluss."
    {offer with basis := .proposedOrdinary standard limits .yes} notice declaration charge term,
  pre "651d-INFO-ERST-NACH-ERKLAERUNG" "Veranstalterinformationen und die Zusatzgebühr werden dem Reisenden erst nach seiner Erklärung mitgeteilt."
    offer noticeLate declaration {charge with notice := noticeLate.original} {term with disclosure := noticeLate.original},
  pre "651d-ART-UNBESTIMMBARER-KOSTEN" "Die Höhe möglicher Zusatzkosten ist vorab nicht bestimmbar. Ihre Art wird konkret benannt."
    offer notice declaration unknownCost term,
  pre "651d-AUSDRUECKLICHE-ABWEICHUNG" "Die Parteien vereinbaren ausdrücklich eine andere Position als ursprünglich mitgeteilt."
    offer notice declaration charge {term with expressAgreementOtherwiseForThisTerm := .yes},
  pre "651d-ANSCHRIFT-KEIN-VERTRAGSINHALT" "Die vorvertragliche Angabe betrifft die Anschrift des Veranstalters."
    offer notice declaration charge {term with topic := .traders},
  pre "651d-VORAB-TOPIC-OFFEN" "Ob die Angaben nach Art. 250 § 3 vollständig sind, bleibt offen. Diese einzelne Zusatzgebühr ist belegt."
    offer {notice with information := []} declaration charge term,
  pre "651d-BERICHTIGUNG-BEIM-TATSAECHLICHEN-ABSCHLUSS" "Eine vor Vertragsschluss erteilte Berichtigung ist dem bestätigten Vertrag zugeordnet."
    offer updatedNotice declaration charge term,
  pre "651d-BERICHTIGUNG-NACH-TATSAECHLICHEM-ABSCHLUSS" "Die Berichtigung erfolgt nach Vertragsschluss. Die frei später angesetzte Abschlussangabe trägt nicht."
    offer retrospectiveNotice declaration charge term,
  after "651d-PAPIER-UND-REISEUNTERLAGEN" "Papierabschrift und Reisepapiere werden rechtzeitig übergeben. Die Rechtslage zum EU-Verweis ist als Testprämisse vorgegeben."
    contractCopy travelFile,
  after "651d-DAUERHAFTE-DATEI-TROTZ-PAPIERANSPRUCH" "Bei persönlichem Vertragsschluss wird nur eine digitale Kopie versandt."
    {contractCopy with medium := digitallyDelivered} travelFile,
  after "651d-EU-PLATTFORM-VERWEIS-OFFEN" "Der rechtliche Befund zum Verweis auf die EU-Streitbeilegungsplattform ist offen. Reiseunterlagen sind unabhängig vollständig."
    {contractCopy with addedTopics := allCopyTopics .unknown} travelFile,
  after "651d-UNTERLAGEN-VERSPAETET" "Die Zuordnung der Abschrift ist belegt. Die notwendigen Unterlagen gehen nach dem rechtzeitigen Termin zu."
    contractCopy {travelFile with delivered := message offer "Unterlagen zu spät" 4501},
  after "651d-ABSCHRIFT-VOR-TATSAECHLICHEM-ABSCHLUSS" "Eine vorzeitige Bestätigung mit einem fremden Abschlussereignis erfüllt die Pflicht zur Vertragsabschrift nicht."
    prematureCopy travelFile,
  linkedOrganiser "651d-ONLINE-FORMBLATT-VOR-ERSTBUCHUNG" "Der Veranstalter stellt Anlage 13 und die Angaben zu seiner Reiseleistung vor Abgabe der Erklärung bereit."
    onlineOffer onlineNotice,
  linkedOrganiser "651d-ONLINE-FORMBLATT-NACH-ERSTBUCHUNG" "Der Veranstalter beruft sich auf eine spätere Erklärung, als der erste Vertrag schon geschlossen war."
    onlineOffer lateOnlineNotice {hotelDeclaration with contract := firstService.id},
  linkedOrganiser "651d-ONLINE-TELEFONFORMBLATT" "Die Angaben aus Anlage 13 werden nur telefonisch vorgelesen."
    onlineOffer {onlineNotice with form := .readByTelephone .linked13 .yes .yes},
  linkedOrganiser "651d-ONLINE-ZUSAMMENTREFFEN-MIT-GASTSCHULE" "Für den zugeordneten Vorgang liegen Belege für § 651c und § 651u vor. Die erforderliche Anlage bleibt offen."
    {onlineOffer with guestSchoolStay651u := .yes} onlineNotice,
  linkedCase "651d-ONLINE-DATENEMPFAENGER-EIGENE-LEISTUNG" "Der Hotelanbieter informiert über seine Leistung und meldet den Abschluss dem Veranstalter."
    completedNotice .yes,
  linkedCase "651d-ONLINE-MELDUNG-FREMDER-VERTRAG" "Eine Mitteilung betrifft einen anderen Vertrag. Der Reisende erhält die davon unabhängige Vorabinformation."
    {completedNotice with booking := "Anderer Vertrag"} .yes,
  linkedCase "651d-ONLINE-ABSCHLUSS-DATEN-FEHLEN" "Der Hotelanbieter meldet den Abschluss ohne die einzeln geschuldeten Zusatzangaben. Die Veranstalterinformation wird bereits ausgelöst."
    reportWithoutDetails .yes,
  linkedCase "651d-ONLINE-EIGENE-LEISTUNG-OFFEN" "Welche Leistung die Mitteilung des Datenempfängers betrifft, bleibt offen."
    completedNotice .unknown]

def package : Package := ⟨"package-travel-information","Informationspflichten bei Pauschalreisen nach § 651d BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelInformationCases
