import GermanLegalLean.Statutes.BGB.StandardBusinessInformation
import GermanLegalLean.Statutes.BGB.SecuritiesOrderFinality

namespace GermanLegalLean.BGB.PaidBusinessManagementCases

open PaidBusinessManagement
open StandardBusinessInformation
open SecuritiesOrderFinality
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open MandatePerformance (Offer NonAcceptance)

private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def unsettled (g : Guard) : Bool := !(g.established || g.established false)
private def now : Tick := 900
private def management : Agreement :=
  ⟨⟨"Geschäftsbesorgung K34","Kundin K34","Dienststelle D34","Verwaltung der genau bezeichneten Unterlagen"⟩,
    .service,event "Wirksamer Abschluss des Geschäftsbesorgungsvertrags" 155,now,.yes,.yes,.yes⟩
private def ordinaryTargets : List MandateProvision :=
  [.rejectionNotice,.instructionDeviation,.information,.surrender,.interest,.advance,.expenses,.principalDeath,.agentDeath,.relianceOnContinuance]
private def reference (which : MandateProvision) : ReferenceReview :=
  ⟨management.ref.id,which,.noneInScope .yes,.unknown⟩
private def exception : ReferenceReview := {reference .information with
  exception := .identified (.businessManagement .general) "Im synthetischen Fall festgestellter Sonderumfang" .yes .yes}
private def anotherSubtitle : ReferenceReview := {reference .information with
  exception := .identified (.payment675 'c') "Abs. 1" .yes .yes}
private def earlierExit : ReferenceReview := {reference .terminationProtection with obligatedPartyCanTerminateWithoutNotice := .yes}
private def ordinaryExit : ReferenceReview := {earlierExit with obligatedPartyCanTerminateWithoutNotice := .no}
private def rejectedOffer : Offer := ⟨management.ref,now,
  ⟨⟨management.ref,event "Entgeltliche Geschäftsbesorgung beantragt" 120⟩,management.ref.principal,
    management.ref.agent,management.ref.business,.yes⟩,.yes,.yes,.no,.yes⟩
private def refusal : NonAcceptance := ⟨rejectedOffer,
  ⟨"Öffentliches Erbieten für solche Geschäfte",management.ref,.yes,.no,.yes,.no⟩,
  event "Der Geschäftsbesorger nimmt diesen Antrag nicht an" 140,.yes,
  ⟨some ⟨⟨management.ref,event "Ablehnungsanzeige erreicht die Antragstellerin" 150⟩,
    management.ref.agent,management.ref.principal,"Der Geschäftsbesorger nimmt diesen Antrag nicht an",.yes⟩,.yes⟩,.yes⟩
private def rejected : RejectedOfferReview := ⟨refusal,.service,.yes,.noneInScope .yes,.unknown,.unknown⟩

private def advice : AdviceCase := ⟨"Rat R34","Klara","Jun","Ersetzter Aufwand S34",.recommendation,now,
  event "Klara empfiehlt die konkrete Maßnahme an Jun" 110,event "Jun folgt genau dieser Empfehlung" 125,
  event "Konkreter Aufwand wegen der Befolgung" 205,.yes,.yes,.yes,.yes,.unknown,.unknown⟩
private def responsibility (ground : OtherResponsibility) (supports : Evidence := .yes) : ResponsibilityReview :=
  ⟨advice.id,advice.adviser,advice.addressee,advice.damageId,ground,supports⟩

private def thirdPartyGame : GameRegistration := ⟨management.ref.id,management.ref.agent,management.ref.principal,
  "Spielveranstalter T78","Bezeichnetes Gewinnspiel N34",management.concluded,now,.yes,.yes,.yes⟩
private def statement : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }
private def documents : RegistrationDocuments := ⟨thirdPartyGame.contract,thirdPartyGame.serviceProvider,
  thirdPartyGame.customer,thirdPartyGame.conclusion,statement,statement,.yes⟩
private def oralAcceptance := {documents with declarationOfCustomer.declarationOnMedium := .no}
private def missingAcceptance := {documents with declarationOfCustomer.declarationOnMedium := .unknown}
private def operatorIsProvider := {thirdPartyGame with externalOperator := thirdPartyGame.serviceProvider}

private def regular : Review := ⟨management.ref.agent,"Regelmäßig standardisierte Depotübersicht V34",now,
  .offered (event "Stelle bietet Standardbearbeitung öffentlich an" 30) .yes,.yes,.yes⟩
private def fee : PricePosition := ⟨regular.provider,regular.standardOperation,"Normales Bearbeitungsentgelt F34",.fee,.yes⟩
private def postage : PricePosition := ⟨regular.provider,regular.standardOperation,"Zugeordnete Versandkosten F35",.expense,.yes⟩
private def assessedRegular : Exceptions := ⟨.found none,.found none⟩
private def provided : Disclosure := ⟨regular.provider,regular.standardOperation,fee.component,fee.kind,
  event "Die Stelle stellt die Auskunft tatsächlich bereit" 245,.addressed statement,.found 0,.yes,.yes⟩
private def publicOnly := {provided with distribution := .generallyAvailable statement .unknown}
private def inContext (issuedAt receivedAt : Tick) : PriceDetermination :=
  let identifying := "Preisbestimmung nach dem Vertragsrecht erklärt"
  ⟨regular.provider,regular.standardOperation,fee.component,.fee,
    .partyDeclaration regular.provider management.ref.principal (event identifying issuedAt)
      (some (.assessed ⟨identifying,management.ref.principal,⟨issuedAt,receivedAt,.yes,.yes⟩,.yes⟩)) .yes,.yes⟩
private def byParty : Exceptions := ⟨.found (some (inContext 420 460)),.found none⟩
private def onlyPower : Exceptions := ⟨.found none,.found none⟩
private def byJudgment : Exceptions := ⟨.found (some {inContext 420 460 with
  route := .judgment (event "Rechtswirksames preisbestimmendes Urteil" 650) .yes}),.found none⟩
private def prescribed : Exceptions := ⟨.found none,.found (some
  ⟨regular.provider,regular.standardOperation,postage.component,postage.kind,
    "Im synthetischen Fall rechtlich geprüfte verbindliche Auslagenregel",.yes⟩)⟩

private def securities : Order := ⟨"Prüfsystem Wertpapierabrechnung G34","Institut P34","Auftrag R82-F",
  .securities "Bestimmte Wertpapierposition H42",.byAccountEntry,event "Teilnehmer erteilt Auftrag" 240,now,.yes,.yes,.yes,.yes⟩
private def threshold : SystemCutoff := ⟨securities.system,securities.id,"Im synthetischen Fall belegte Systemregel R4",
  .found 500,.yes⟩
private def cancel (sent operative : Tick) : WithdrawalAttempt := ⟨securities.system,securities.id,securities.participant,
  event "Teilnehmer schickt Widerruf" sent,.found (event "Rechtlich maßgeblicher Vorgang im System" operative),.yes,.yes,.unknown⟩

set_option maxRecDepth 17000
set_option maxHeartbeats 60000000

theorem only_the_listed_mandate_rules_are_incorporated_and_the_special_rule_is_scoped :
    ordinaryTargets.all (fun p => ((reference p).corresponds management).established) ∧
    ordinaryTargets.all (fun p => ((reference p).corresponds {management with kind := .work}).established) ∧
    ((reference .expenses).corresponds {management with kind := .other}).established false ∧
    (exception.preempted management).established ∧ (exception.corresponds management).established false ∧
    (anotherSubtitle.preempted management).established false ∧ (anotherSubtitle.corresponds management).established ∧
    unsettled ({reference .information with exception := .unknown}.corresponds management) ∧
    (earlierExit.corresponds management).established ∧ (ordinaryExit.corresponds management).established false ∧
    unsettled ((reference .terminationProtection).corresponds management) :=
  by decide +kernel

theorem a_declined_offer_for_paid_business_needs_notice_without_a_concluded_contract :
    rejected.request.offer.gratuitous = .no ∧ rejected.mustReportRejection.established ∧
    rejected.reportedPromptly.established ∧
    ({rejected with request.definitiveNonAcceptance := .no}.mustReportRejection).established false ∧
    ({rejected with request.coverage.publicOffer := .no}.mustReportRejection).established false ∧
    unsettled ({rejected with request.offer.gratuitous := .yes}.mustReportRejection) ∧
    ({rejected with request.offer.gratuitous := .unknown}.mustReportRejection).established ∧
    ({rejected with request.indication := ⟨none,.yes⟩}.reportedPromptly).established false ∧
    ({rejected with exception := .identified (.payment675 'c') "Abs. 1" .yes .yes}.mustReportRejection).established :=
  by decide +kernel

theorem mere_advice_and_an_independent_damages_ground_can_coexist :
    advice.adviceAloneCreatesNoLiability.established ∧
    ((responsibility (.contract "Wirksamer Beratungsvertrag")).remainsApplicable advice).established ∧
    ((responsibility (.tort "Eigenständig geprüfte deliktische Pflicht")).remainsApplicable advice).established ∧
    ((responsibility (.statute "Eigenständig anwendbare gesetzliche Pflicht")).remainsApplicable advice).established ∧
    ((responsibility (.contract "Vertrag") .no).remainsApplicable advice).established false ∧
    unsettled ((responsibility (.contract "Vertrag") .unknown).remainsApplicable advice) ∧
    ({advice with identifiedDamageResultsFromThisFollowing := .no}.context).established false :=
  by decide +kernel

theorem third_party_registration_uses_bilateral_text_and_the_existing_form_defect_rule :
    thirdPartyGame.textFormRequired.established ∧ (documents.textFormComplied thirdPartyGame).established ∧
    (documents.invalidForMissingTextForm thirdPartyGame .no).established false ∧
    (oralAcceptance.invalidForMissingTextForm thirdPartyGame .no).established ∧
    (oralAcceptance.invalidForMissingTextForm thirdPartyGame .yes).established false ∧
    unsettled (missingAcceptance.invalidForMissingTextForm thirdPartyGame .no) ∧
    operatorIsProvider.textFormRequired.established false ∧
    ({documents with first := "Fremde Stelle"}.textFormComplied thirdPartyGame).established false :=
  by decide +kernel

theorem regular_public_business_requires_free_and_durable_text_information :
    (fee.informationOwed regular assessedRegular).established ∧ (provided.suffices fee regular assessedRegular).established ∧
    (fee.informationOwed {regular with role := .appointed "Öffentliche Bestellung P34" .yes} assessedRegular).established ∧
    (fee.informationOwed {regular with role := .privateOnly} assessedRegular).established false ∧
    (fee.informationOwed {regular with regularlyRecurringStandardBusiness := .no} assessedRegular).established false ∧
    ({provided with informationChargeCents := .found 99}.suffices fee regular assessedRegular).established false ∧
    ({provided with distribution := .addressed {statement with unchangedReproduction := .no}}.suffices fee regular assessedRegular).established false ∧
    unsettled (publicOnly.suffices fee regular assessedRegular) :=
  by decide +kernel

theorem actual_price_determination_and_binding_legal_price_are_position_specific :
    (byParty.applies fee regular).established ∧ (fee.informationOwed regular byParty).established false ∧
    (byJudgment.applies fee regular).established ∧
    (fee.informationOwed regular onlyPower).established ∧
    (fee.informationOwed {regular with asOf := 410} byParty).established ∧
    (prescribed.applies postage regular).established ∧
    (postage.informationOwed regular prescribed).established false ∧
    unsettled (fee.informationOwed regular prescribed) ∧
    unsettled (fee.informationOwed regular {byParty with determination := .unknown}) := by decide +kernel

theorem finality_depends_on_the_relevant_system_order_and_includes_the_boundary :
    ((cancel 445 499).barred securities threshold).established false ∧
    ((cancel 445 500).barred securities threshold).established ∧
    ((cancel 485 530).barred securities threshold).established ∧
    ((cancel 485 530).barred {securities with
      subjectMatter := .claimsToDeliveryOfSecurities "Anspruch auf Herausgabe der Papiere"} threshold).established ∧
    ((cancel 485 530).barred {securities with subjectMatter := .other} threshold).established false ∧
    ((cancel 485 530).barred {securities with personIsRelevantParticipantForThisSystem := .no} threshold).established false ∧
    ((cancel 485 530).barred securities {threshold with system := "Fremde Systemregeln"}).established false ∧
    unsettled ((cancel 485 530).barred securities {threshold with finalityFrom := .unknown}) ∧
    unsettled ((cancel 240 530).barred securities threshold) :=
  by decide +kernel

private def finding (id : String) (sources : List String) (subject outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,subject,outcome,g,none⟩
private def exhibit (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,some now,[],[]⟩

private def quote (id : String) (sources : List String) (outcome : String) (g : Guard) :=
  finding id sources management.ref.id outcome g
private def info (id : String) (sources : List String) (p : PricePosition) (outcome : String) (g : Guard) :=
  finding id sources p.component outcome g
private def stop (id outcome : String) (w : WithdrawalAttempt) (o : Order) (s : SystemCutoff) :=
  finding id [participantSource,cutoffSource] o.id outcome (w.barred o s)

def cases : List PackageCase := [
  exhibit "675-ENTGELTLICHER-DIENST-UND-WERK" "Die Geschäftsbesorgung ist Gegenstand eines Dienst- oder Werkvertrags. Die Variante betrifft einen anderen Vertragstyp." [
    quote "dienst" [importSource] "Die Aufwendungsregel des Auftragsrechts ist auf den Dienstvertrag entsprechend anwendbar"
      ((reference .expenses).corresponds management),
    quote "werk" [importSource] "Die Auskunftsregel des Auftragsrechts ist auf den Werkvertrag entsprechend anwendbar"
      ((reference .information).corresponds {management with kind := .work}),
    quote "fremder-typ" [importSource] "Ein anderer Vertragstyp unterliegt der geprüften Verweisung"
      ((reference .expenses).corresponds {management with kind := .other})],
  exhibit "675-ABWEICHENDE-SONDERREGEL" "Eine abweichende Vorschrift dieses Untertitels ist für genau die geprüfte Auskunftsfrage belegt." [
    quote "vorrang" [specialSource] "Die konkret ermittelte abweichende Regel verdrängt die entsprechende Verweisung"
      (exception.preempted management),
    quote "auskunft" [importSource,specialSource] "§ 666 ist trotz abweichender Regel entsprechend anwendbar"
      (exception.corresponds management),
    quote "anderer-untertitel" [specialSource] "§ 675c aus dem folgenden Untertitel verdrängt in dieser Prüfung die Verweisung auf § 666"
      (anotherSubtitle.preempted management)],
  exhibit "675-NICHTANNAHME-ENTGELTLICH" "Ein zur Geschäftsbesorgung öffentlich aufgetretener Anbieter lehnt die konkret angetragene entgeltliche Tätigkeit ab." [
    quote "anzeigepflicht" [importSource,MandatePerformance.publicRejectionSource] "Die entsprechende Pflicht zur Anzeige der Ablehnung ist trotz fehlenden Vertragsschlusses entstanden"
      rejected.mustReportRejection,
    quote "anzeige" [importSource,MandatePerformance.publicRejectionSource] "Die Ablehnung ist rechtzeitig angezeigt worden"
      rejected.reportedPromptly,
    quote "widerspruch" [importSource,MandatePerformance.publicRejectionSource] "Die Anzeige nach der entgeltlichen Regel ist trotz widersprüchlicher Angaben zur Vergütung geschuldet"
      ({rejected with request.offer.gratuitous := .yes}.mustReportRejection),
    quote "keine-anzeige" [importSource,MandatePerformance.publicRejectionSource] "Die rechtzeitige Anzeige liegt auch im Vergleichsfall ohne Nachricht vor"
      ({rejected with request.indication := ⟨none,.yes⟩}.reportedPromptly)],
  exhibit "675-KUENDIGUNG-OHNE-FRIST" "Der Verpflichtete kann je nach Fallbeleg ohne Frist kündigen oder nur mit Frist." [
    quote "fristlos" [terminationSource] "§ 671 Abs. 2 ist entsprechend anwendbar"
      (earlierExit.corresponds management),
    quote "frist" [terminationSource] "§ 671 Abs. 2 ist bei bloßer Kündigungsmöglichkeit mit Frist entsprechend anwendbar"
      (ordinaryExit.corresponds management),
    quote "offen" [terminationSource] "§ 671 Abs. 2 ist bei unbekannter Kündigungsbefugnis entsprechend anwendbar"
      ((reference .terminationProtection).corresponds management)],
  exhibit "675-RAT-UND-BERATUNGSVERTRAG" "Jun befolgt die Empfehlung und erleidet daraus einen konkreten Schaden. Für den Vergleich liegt eine eigenständig geprüfte Beratungsvertragshaftung vor." [
    finding "rat-allein" [adviceSource] advice.id "Aus dem Rat allein folgt keine Ersatzpflicht"
      advice.adviceAloneCreatesNoLiability,
    finding "eigenstaendiger-grund" [liabilitySource] advice.id "Eigenständig geprüfte vertragliche Ersatzpflicht bleibt anwendbar"
      ((responsibility (.contract "Beratungsvertrag K34")).remainsApplicable advice),
    finding "andere-grundlage-offen" [liabilitySource] advice.id "Der behauptete deliktische Anspruch ist unabhängig geklärt"
      ((responsibility (.tort "Geprüfter deliktischer Anknüpfungspunkt") .unknown).remainsApplicable advice)],
  exhibit "675-GEWINNSPIEL-DRITTER-TEXTFORM" "Beide Parteien erklären ihre Zustimmung zum Registrierungsvertrag in Textform. Im Gegenfall liegt nur eine mündliche Annahme vor." [
    quote "textform" [competitionSource] "Die Registrierung zum Gewinnspiel des Dritten bedarf der Textform"
      thirdPartyGame.textFormRequired,
    quote "erfuellt" [competitionSource] "Die wirksamen Erklärungen beider Beteiligten wahren die Textform"
      (documents.textFormComplied thirdPartyGame),
    quote "mangel" [competitionSource] "Der nur mündlich angenommene Registrierungsvertrag ist wegen gesetzlichen Formmangels nichtig"
      (oralAcceptance.invalidForMissingTextForm thirdPartyGame .no),
    quote "offen" [competitionSource] "Ein gesetzlicher Formmangel führt bei unbekannter Form der Annahme zur Nichtigkeit"
      (missingAcceptance.invalidForMissingTextForm thirdPartyGame .no)],
  exhibit "675-GEWINNSPIEL-EIGENER-VERANSTALTER" "Die andere Partei führt das Gewinnspiel selbst durch." [
    quote "drittbezug" [competitionSource] "Der Vertrag fällt unter die Textformregel für die Registrierung bei Dritten"
      operatorIsProvider.textFormRequired],
  exhibit "675a-STANDARDKOSTEN-KOSTENLOS" "Öffentlich angebotene Standardübersichten enthalten belegt zugängliche, kostenlose und dauerhafte Entgeltinformationen in Textform." [
    info "pflicht" [standardSource] fee "Die Information für das Standardentgelt ist geschuldet"
      (fee.informationOwed regular assessedRegular),
    info "textform" [mannerSource] fee "Die konkrete Textinformation erfüllt die unentgeltliche Bereitstellung"
      (provided.suffices fee regular assessedRegular),
    info "gebuehr" [mannerSource] fee "Auch die kostenpflichtige Information erfüllt die Bereitstellung"
      ({provided with informationChargeCents := .found 99}.suffices fee regular assessedRegular)],
  exhibit "675a-PRIVATE-BESORGUNG-ODER-ADRESSAT-OFFEN" "Der erste Fall betrifft eine rein private Besorgung. Im zweiten ist die öffentliche Publikation zugänglich, ihre textformrechtliche Adressierung offen." [
    info "privat" [standardSource] fee "Das bezeichnete private Handeln verpflichtet zur Entgeltinformation"
      (fee.informationOwed {regular with role := .privateOnly} assessedRegular),
    info "offene-textform" [mannerSource] fee "Die konkrete Publikation erfüllt die Textformanforderungen"
      (publicOnly.suffices fee regular assessedRegular)],
  exhibit "675a-PREISBESTIMMUNG-NACH-315" "Geprüft werden wirksame wirkliche Preisfestsetzung, Urteil und das bloße Bestehen einer Preisbestimmungsmöglichkeit." [
    info "ausnahme" [individualSource] fee "Die rechtlich feststehende einzelne Preisbestimmung erfasst dieses konkrete Entgelt"
      (byParty.applies fee regular),
    info "urteil" [individualSource] fee "Das preisbestimmende Urteil erfasst das konkrete Entgelt"
      (byJudgment.applies fee regular),
    info "blosse-befugnis" [individualSource,standardSource] fee "Mangels tatsächlich erfolgter Preisbestimmung bleibt die Information geschuldet"
      (fee.informationOwed regular onlyPower)],
  exhibit "675a-BINDEND-GEREGELTE-AUSLAGE" "Die verbindlich geregelte Auslage hat eine eigene Zuordnung. Über das separate Bearbeitungsentgelt liegt dazu keine Prüfung vor." [
    info "gesetzlich" [statutorySource] postage "Die geprüfte Rechtsgrundlage regelt diese Auslage bereits verbindlich"
      (prescribed.applies postage regular),
    info "auslagenpflicht" [statutorySource] postage "Die entsprechende Informationspflicht für die verbindlich geregelte Auslage besteht"
      (postage.informationOwed regular prescribed),
    info "fremdes-entgelt" [statutorySource] fee "Die Auskunftspflicht für das andere Bearbeitungsentgelt ist geklärt"
      (fee.informationOwed regular prescribed)],
  exhibit "675b-VOR-GENAU-UND-NACH-GRENZE" "Der wirksame Vorschriftszeitpunkt des konkreten Systems ist belegt. Der tatsächliche Widerrufszeitpunkt liegt einmal davor, einmal auf der Grenze und einmal später." [
    stop "vorher" "§ 675b schließt den Versuch vor der Grenze aus" (cancel 445 499) securities threshold,
    stop "genau" "Auf der Grenze ist der Widerruf ausgeschlossen" (cancel 445 500) securities threshold,
    stop "spaet" "Rechtlich erst nach der Grenze maßgeblicher Widerruf ist ausgeschlossen" (cancel 485 530) securities threshold],
  exhibit "675b-HERAUSGABEANSPRUCH-UND-GRENZE-OFFEN" "Eine Abrechnung betrifft einen Herausgabeanspruch auf Wertpapiere. Im Gegenfall bleibt der konkrete Ausschlusszeitpunkt offen." [
    stop "herausgabeanspruch" "Der Widerruf des so bezeichneten Auftrags ist ausgeschlossen" (cancel 485 530)
      {securities with subjectMatter := .claimsToDeliveryOfSecurities "Anspruch auf Herausgabe der Papiere",through := .otherTransfer} threshold,
    stop "offene-grenze" "Der Widerruf ist bei fehlendem Zeitpunkt der maßgeblichen Systemregel ausgeschlossen"
      (cancel 485 530) securities {threshold with finalityFrom := .unknown},
    stop "fremdes-system" "Die Grenze einer fremden Systemregel sperrt den Widerruf hier"
      (cancel 485 530) securities {threshold with system := "Anderes System"}]]

def package : Package := ⟨"paid-business-management","Entgeltliche Geschäftsbesorgung nach §§ 675–675b BGB",cases⟩

end GermanLegalLean.BGB.PaidBusinessManagementCases
