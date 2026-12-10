import GermanLegalLean.Statutes.BGB.PackageTravelAgencyPayments
import GermanLegalLean.Statutes.BGB.PackageTravelInformationCases
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases

namespace GermanLegalLean.BGB.PackageTravelAgencyCases

open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick event rider openIssue)
open PackageTravelUnilateralChangesCases (expedition booking delivery day)
open PackageTravelInformation (Notice ContractCopy)
open PackageTravelInformationCases (offer notice declaration contractCopy quality)
open PackageTravelDefectNotification (DefectRef)
open PackageTravelCureCases (problem)
open PackageTravelInsolvency (ProtectionAgreement Turnover)
open TravelPrepaymentAndReturn (Contact Disclosure DomesticOption)
open PackageTravelAgency
open PackageTravelAgencyPayments

private def actor := "Eigenständiger Reisevermittler V8"
private def mediation : Brokerage := ⟨offer,actor,event "Vermittlung dieses Angebots beginnt" 65,.yes,.yes⟩
private def actualNotice : Notice := {notice with original.sender := actor}
private def incompleteNotice : Notice := {actualNotice with information := []}
private def updateNotice (when : Nat) : Notice :=
  let communication := {actualNotice.original with receipt := event "Vermittler teilt Änderungen mit" when}
  {actualNotice with changes := .notified communication rider.concluded .yes quality}
private def timelyUpdate := updateNotice 207
private def updateAfterClosing := updateNotice 215
private def updateBeforeOriginal := updateNotice 50
private def caseData : PackageTravelInsolvency.Context := ⟨booking,expedition,.unknown⟩
private def paid : ReceivedPrice := ⟨rider.id,expedition.traveller,actor,event "Vermittler nimmt Reisepreis an" 500,.yes,.unknown,.yes⟩
private def sameContractCopy : ContractCopy := {contractCopy with delivered.sender := actor}
private def providedCopy : SuppliedContractCopy := ⟨sameContractCopy,.unknown,.yes⟩
private def differentCopy : SuppliedContractCopy := {providedCopy with
  document.contractConclusion := event "Anderer vermeintlicher Abschluss" 200}
private def copyPowers : AuthorityFile := ⟨.found (some providedCopy),.found none,.found none⟩
private def tasked : Entrustment := ⟨rider.id,rider.organiser,actor,event "Dem Veranstalter zugeordnete Betrauung" 155,.yes,.yes,.unknown⟩
private def mandatePowers : AuthorityFile := ⟨.found none,.found (some tasked),.found none⟩
private def duplicateMandate : AuthorityFile := {mandatePowers with
  entrustment := .found (some {tasked with factEvent.name := rider.concluded.name})}
private def explicitRejection : HighlightedExclusion := ⟨actor,
  delivery "Ausschluss der Annahme durch Vermittler" rider.organiser expedition.traveller 248 280,.yes,.yes,.unknown,.yes⟩
private def excludedDespiteCopy : AuthorityFile := {copyPowers with exclusion := .found (some explicitRejection)}
private def noEarlierExclusion : AuthorityFile := {copyPowers with exclusion := .found (some {explicitRejection with
  explanation := delivery "Ausschluss erst nach der Annahme" rider.organiser expedition.traveller 505 525})}
private def fiscal : Turnover := ⟨rider.organiser,event "Letztes Geschäftsjahr endet" 0,.found (tick 1),.found (tick (365 * day)),.unknown,.yes,.yes⟩
private def namedProtection : ProtectionAgreement := ⟨rider.id,rider.organiser,"Einrichtung F10","Sicherung F10",.fund .unknown,
  event "Mitgeteilter Versicherungsbeginn" 210,.unknown,.unknown,.unknown,.unknown⟩
private def details : Contact := ⟨namedProtection.provider,"Sicherungseinrichtung F10",["Zugeordnete Anschrift"],.yes⟩
private def message : Disclosure := ⟨namedProtection.id,
  delivery "Vermittler erteilt zugeordnete Schutzangaben" actor expedition.traveller 250 295,.yes,details,.found none,.yes,.yes,.yes,.unknown⟩
private def options (msg : Disclosure) : ContactFile :=
  ⟨.found (some ⟨namedProtection,fiscal,.found (some msg),.unknown⟩),.found none⟩
private def contacts := options message
private def lateContacts := options {message with
  declaration := delivery "Angaben erst nach Zahlungsannahme" actor expedition.traveller 510 525}
private def noneDisclosed : ContactFile := ⟨.found none,.found none⟩
private def foreignSeat : OrganiserSeat := ⟨rider.id,rider.organiser,"Beispielstaat außerhalb des EWR",rider.concluded,.outsideTheseStates,.yes⟩
private def localSeat : OrganiserSeat := {foreignSeat with state := "Deutschland", relationship := .germany}
private def helpNeeded : PackageTravelAssistance.Situation := ⟨rider.id,expedition.traveller,"Bekannter Hilfebedarf",
  .other (event "Gesundheitliche Schwierigkeit während der Reise" (36 * day)) .yes,.yes⟩
private def owedByOrganiser : DutyAssignment := DutyAssignment.assistance "Konkrete § 651q Beistandspflicht" helpNeeded booking expedition
private def notProved : ComplianceAssessment := ⟨rider.id,actor,rider.organiser,.assistance,owedByOrganiser.issue,.absentInCheckedProceeding .yes⟩
private def showsHelp : ComplianceAssessment := {notProved with
  proof := .demonstrated (event "Vermittler belegt Beistand des Veranstalters" (38 * day)) .yes
    (.found (event "Veranstalter führt den zugeordneten Beistand durch" (36 * day + 850)))}
private def prematureProof : ComplianceAssessment := {notProved with
  proof := .demonstrated (event "Vermeintlicher Nachweis bereits vor der Schwierigkeit" (35 * day)) .yes
    (.found (event "Späterer tatsächlicher Beistand in der Schwierigkeit" (36 * day + 850)))}
private def insufficientProof : ComplianceAssessment := {notProved with
  proof := .demonstrated (event "Vermittler legt ein ungeeignetes Dokument vor" (38 * day)) .no
    (.found (event "Bezeichnete Handlung des Veranstalters" (36 * day + 850)))}
private def notifiedDefect : IncomingDeclaration := ⟨
  delivery "Mängelanzeige gegenüber dem Vermittler" expedition.traveller actor (36 * day + 80) (36 * day + 150),
  .defectNotice (DefectRef.ofCase booking problem) .yes,.unknown⟩
private def duplicateClosingDeclaration : IncomingDeclaration := {notifiedDefect with
  delivery := delivery rider.concluded.name expedition.traveller actor (36 * day + 80) (36 * day + 150)}
private def asksCure : IncomingDeclaration := {notifiedDefect with
  subject := .otherPerformanceDeclaration "Abhilfeverlangen wegen konkreter Hotelunterkunft" .yes}
private def relay : Forwarding := ⟨notifiedDefect.delivery.issued.name,
  delivery "Vermittler leitet die Mängelanzeige weiter" actor rider.organiser (36 * day + 230) (36 * day + 245),.yes,.unknown,.yes⟩
private def duplicateClosingRelay : Forwarding := {relay with
  relay := delivery rider.concluded.name actor rider.organiser (36 * day + 230) (36 * day + 245)}

set_option maxRecDepth 9000
set_option maxHeartbeats 75000000

theorem brokerage_information_is_independent_and_complete_disclosure_satisfies_the_organiser :
    (mediation.noticeOwed expedition).established ∧ (mediation.bearsProof expedition).established ∧
    (mediation.informed actualNotice declaration (some booking) expedition).established ∧
    (mediation.alsoSatisfiesOrganiser actualNotice declaration (some booking) expedition).established ∧
    (mediation.informed timelyUpdate declaration (some booking) expedition).established ∧
    (mediation.informed updateAfterClosing declaration (some booking) expedition).established false ∧
    (mediation.alsoSatisfiesOrganiser updateBeforeOriginal declaration (some booking) expedition).established false ∧
    openIssue (mediation.alsoSatisfiesOrganiser incompleteNotice declaration (some booking) expedition) ∧
    (mediation.informed notice declaration (some booking) expedition).established false := by decide

theorem agency_contact_information_requires_actual_provision_before_payment_independent_of_cover_or_collection_authority :
    (paid.contactsSufficient mediation caseData contacts).established ∧
    (paid.missingRequiredContacts mediation caseData lateContacts).established ∧
    (paid.missingRequiredContacts mediation caseData noneDisclosed).established ∧
    openIssue (paid.contactsSufficient mediation caseData {}) ∧
    openIssue ({paid with withinCorrespondingScopeOfPaymentInformationDuty := .unknown}.contactsSufficient mediation caseData contacts) ∧
    (copyPowers.deemedAuthority paid mediation caseData).established := by decide

theorem two_distinct_evidentiary_routes_can_support_collection_authority_and_highlighted_exclusion_can_displace_either :
    (copyPowers.copyBasis paid mediation caseData).established ∧
    (copyPowers.deemedAuthority paid mediation caseData).established ∧
    (mandatePowers.otherBasis paid mediation caseData).established ∧
    (mandatePowers.deemedAuthority paid mediation caseData).established ∧
    ({copyPowers with copy := .found (some differentCopy)}.deemedAuthority paid mediation caseData).established false ∧
    (excludedDespiteCopy.excluded paid mediation caseData).established ∧
    (excludedDespiteCopy.deemedAuthority paid mediation caseData).established false ∧
    ({mandatePowers with exclusion := .found (some explicitRejection)}.deemedAuthority paid mediation caseData).established false ∧
    (noEarlierExclusion.deemedAuthority paid mediation caseData).established ∧
    openIssue ({copyPowers with exclusion := .unknown}.deemedAuthority paid mediation caseData) := by decide

theorem outside_eea_seat_triggers_substitution_for_the_specific_duty_unless_performance_proved :
    (foreignSeat.outside booking expedition).established ∧
    (owedByOrganiser.bound booking expedition).established ∧
    (mediation.substituteDuty foreignSeat owedByOrganiser notProved booking expedition).established ∧
    (mediation.substituteDuty localSeat owedByOrganiser notProved booking expedition).established false ∧
    (showsHelp.organiserPerformanceShown owedByOrganiser mediation booking expedition).established ∧
    (mediation.substituteDuty foreignSeat owedByOrganiser showsHelp booking expedition).established false ∧
    openIssue (mediation.substituteDuty foreignSeat owedByOrganiser {showsHelp with issue := "Andere Pflichterfüllung"} booking expedition) := by decide

theorem an_early_or_unsuitable_single_document_cannot_settle_the_proof_question :
    openIssue (prematureProof.organiserPerformanceShown owedByOrganiser mediation booking expedition) ∧
    openIssue (insufficientProof.organiserPerformanceShown owedByOrganiser mediation booking expedition) ∧
    openIssue (mediation.substituteDuty foreignSeat owedByOrganiser prematureProof booking expedition) ∧
    openIssue (mediation.substituteDuty foreignSeat owedByOrganiser insufficientProof booking expedition) ∧
    (notProved.organiserPerformanceShown owedByOrganiser mediation booking expedition).established false :=
  by decide +kernel

theorem receipt_by_the_right_broker_is_effective_at_receipt_independent_of_late_forwarding :
    (notifiedDefect.authority mediation booking expedition).established ∧
    (notifiedDefect.receipt mediation booking expedition).2 = some (tick (36 * day + 150)) ∧
    (asksCure.receipt mediation booking expedition).1.established ∧
    ((notifiedDefect.asTravellerCommunication mediation booking expedition).received booking expedition receiveSource).1.established ∧
    (notifiedDefect.forwardingOwed mediation booking expedition).established ∧
    (relay.promptlyInformed notifiedDefect mediation booking expedition).established ∧
    ({relay with legallyPromptForThisNotification := .no}.promptlyInformed notifiedDefect mediation booking expedition).established false ∧
    ({notifiedDefect with subject := .unrelated}.authority mediation booking expedition).established false := by decide

theorem the_conclusion_marker_cannot_be_reused_at_another_time_for_different_events :
    openIssue (duplicateClosingDeclaration.receipt mediation booking expedition).1 ∧
    (duplicateClosingDeclaration.receipt mediation booking expedition).2 = none ∧
    openIssue (duplicateClosingRelay.promptlyInformed notifiedDefect mediation booking expedition) ∧
    openIssue (duplicateMandate.otherBasis paid mediation caseData) ∧
    openIssue (duplicateMandate.deemedAuthority paid mediation caseData) := by decide +kernel

private def noticeCase (id description : String) (given : Notice) : PackageCase := caseFor expedition id description [
  finding expedition "agency-owes-full-precontractual-information" [agencySource,noticeSource]
    "Der Reisevermittler schuldet vollständige vorvertragliche Unterrichtung für denselben Vertrag." (mediation.noticeOwed expedition),
  finding expedition "agency-proves-full-and-timely-compliance" [noticeSource]
    "Der Reisevermittler hat die rechtzeitige vollständige Unterrichtung einschließlich etwaiger Änderungen geleistet."
    (mediation.informed given declaration (some booking) expedition),
  finding expedition "same-disclosure-satisfies-organiser" [organiseSource]
    "Die vollständige rechtzeitige Unterrichtung erfüllt auch die entsprechende Pflicht des Veranstalters."
    (mediation.alsoSatisfiesOrganiser given declaration (some booking) expedition),
  finding expedition "agency-bears-proof-of-information" [burdenSource]
    "Der Reisevermittler trägt gegenüber dem Reisenden die Beweislast für seine Unterrichtung." (mediation.bearsProof expedition)]

private def paymentCase (id description : String) (powers : AuthorityFile) (info : ContactFile := contacts) : PackageCase :=
  caseFor expedition id description [
    finding expedition "payment-contact-information-actually-provided" [informationSource]
      "Der Vermittler erfüllt für diese Annahme die entsprechende Pflicht zur vorangehenden Information über den Absicherer."
      (paid.contactsSufficient mediation caseData info),
    finding expedition "payment-contact-information-definitely-missing" [informationSource]
      "Die Zahlungsannahme durch den Vermittler verstößt gegen die konkrete Pflicht zur Angabe des Absicherers."
      (paid.missingRequiredContacts mediation caseData info),
    finding expedition "conforming-copy-supports-deemed-authority" [copySource]
      "Die Bestätigung dieses Vertrags ist als Grundlage der gesetzlichen Annahmeermächtigung belegt."
      (powers.copyBasis paid mediation caseData),
    finding expedition "other-entrustment-supports-deemed-authority" [entrustSource]
      "Dem Veranstalter zuzurechnende Umstände ergeben das Betrauen dieses Vermittlers."
      (powers.otherBasis paid mediation caseData),
    finding expedition "prominently-disclosed-exclusion-applies" [exclusionSource]
      "Die Annahme durch diesen Vermittler ist im konkreten Fall gegenüber dem Reisenden hervorgehoben ausgeschlossen."
      (powers.excluded paid mediation caseData),
    finding expedition "broker-deemed-empowered-to-accept-this-price" [copySource,entrustSource,exclusionSource]
      "Der Vermittler gilt für diesen Reisepreis als zur Annahme ermächtigt."
      (powers.deemedAuthority paid mediation caseData)]

private def dutyCase (id description : String) (seat : OrganiserSeat) (compliance : ComplianceAssessment) : PackageCase :=
  caseFor expedition id description [
    finding expedition "assistance-duty-transfers-to-the-broker" [seatSource]
      "Der Reisevermittler übernimmt hier die konkret hergeleitete Beistandspflicht des Veranstalters mit Sitz außerhalb der EU und des EWR."
      (mediation.substituteDuty seat owedByOrganiser compliance booking expedition),
    finding expedition "proof-of-organisers-performance-provided" [demonstratedSource]
      "Der Vermittler hat die Erfüllung genau dieser Veranstalterpflicht nachgewiesen."
      (compliance.organiserPerformanceShown owedByOrganiser mediation booking expedition)]

private def receiptCase (id description : String) (message : IncomingDeclaration) (sent : Forwarding) : PackageCase :=
  caseFor expedition id description [
    finding expedition "broker-receives-this-performance-related-declaration" [receiveSource]
      "Der Vermittler empfängt für den Veranstalter. Der wirksame Zugang ist dem Zeitpunkt der Mitteilung an den Vermittler zugeordnet."
      (message.receipt mediation booking expedition).1,
    finding expedition "must-relay-without-undue-delay" [relaySource]
      "Der Vermittler muss den Veranstalter unverzüglich von dieser Erklärung in Kenntnis setzen."
      (message.forwardingOwed mediation booking expedition),
    finding expedition "agency-relayed-this-notice-promptly" [relaySource]
      "Die anschließende Weiterleitung ist dem Veranstalter nach rechtlichem Befund unverzüglich zugegangen."
      (sent.promptlyInformed message mediation booking expedition)]

def cases : List PackageCase := [
  noticeCase "651v-VOLLSTAENDIGE-VERMITTLERAUSKUNFT" "Der Reisevermittler informiert vor der Vertragserklärung vollständig und im richtigen Format." actualNotice,
  noticeCase "651v-AENDERUNG-RECHTZEITIG" "Der Reisevermittler hat die vollständige Änderung vor dem bestätigten Vertragsschluss mitgeteilt." timelyUpdate,
  noticeCase "651v-AENDERUNG-ZU-SPAET" "Der Reisevermittler legt die Änderung erst nach Abschluss offen." updateAfterClosing,
  noticeCase "651v-AENDERUNG-VOR-URSPRUNG" "Die angebliche Änderung ist schon vor Vermittlungsbeginn und vor der ursprünglich erteilten Auskunft eingetragen." updateBeforeOriginal,
  noticeCase "651v-ANGABEN-NICHT-BELEGT" "Die thematischen Angaben sind im vorgelegten Datensatz nicht belegt." incompleteNotice,
  paymentCase "651v-BESTAETIGUNG-UND-KONTAKTE" "Vermittler hat rechtzeitig eine vollständige Vertragsbestätigung und passende Kontaktangaben bereitgestellt."
    copyPowers,
  paymentCase "651v-BETRAUUNG-ALS-ANDERER-GRUND" "Dem Veranstalter zugeordnete Umstände ergeben die Vermittlungsbetrauung. Eine Bestätigung ist nicht belegt."
    mandatePowers,
  paymentCase "651v-BETRAUUNG-WIDERSPRUCH-ABSCHLUSS" "Die Kennung des tatsächlichen Vertragsschlusses wird zu einem anderen Zeitpunkt für die Vermittlungsbetrauung benutzt."
    duplicateMandate,
  paymentCase "651v-HERVORGEHOBENER-AUSSCHLUSS" "Eine vollständige Bestätigung liegt vor. Die Annahme durch diesen Vermittler ist vorher deutlich ausgeschlossen worden."
    excludedDespiteCopy,
  paymentCase "651v-KONTAKTANGABEN-ZU-SPAET" "Die Ermächtigung ist belegt. Der Vermittler hat erst nach der Zahlung die Kontaktangaben bereitgestellt."
    copyPowers lateContacts,
  paymentCase "651v-AUSSCHLUSS-ERST-NACH-ZAHLUNG" "Der hervorgehobene Ausschluss ging erst nach der tatsächlichen Zahlungsannahme zu."
    noEarlierExclusion,
  paymentCase "651v-WIRKUNG-UNBEKANNTER-AUSSCHLUSS" "Eine Bestätigung ist belegt. Ein wirksamer Ausschluss kann mangels Angaben noch nicht geprüft werden."
    {copyPowers with exclusion := .unknown},
  dutyCase "651v-SITZ-AUSSERHALB-EWR" "Der außerhalb des EWR ansässige Veranstalter schuldet konkreten Beistand. Der Vermittler hat eine Erfüllung nicht nachgewiesen."
    foreignSeat notProved,
  dutyCase "651v-ERFUELLUNGSNACHWEIS" "Der außerhalb des EWR ansässige Veranstalter hat konkret Beistand geleistet. Der Vermittler weist dies für dieselbe Pflicht nach."
    foreignSeat showsHelp,
  dutyCase "651v-VORZEITIGER-EINZELNACHWEIS" "Ein als Nachweis bezeichneter Vorgang liegt vor Entstehen der späteren Beistandspflicht. Andere Belege bleiben ungeklärt."
    foreignSeat prematureProof,
  dutyCase "651v-UNZUREICHENDER-EINZELNACHWEIS" "Ein konkretes Dokument ist ungeeignet. Ob es weitere ausreichende Belege gibt, steht offen."
    foreignSeat insufficientProof,
  dutyCase "651v-SITZ-IM-EWR" "Die Beistandspflicht des Veranstalters besteht. Sein tatsächlicher Sitz liegt innerhalb des EWR."
    localSeat notProved,
  dutyCase "651v-NACHWEIS-OFFEN" "Es fehlen Unterlagen zum eigenen Nachweis des Vermittlers für die bezeichnete Pflicht."
    foreignSeat {notProved with proof := .unknown},
  receiptCase "651v-MAENGELANZEIGE-AN-VERMITTLER" "Eine Mängelanzeige geht beim zuständigen Reisevermittler ein und wird unverzüglich weitergeleitet."
    notifiedDefect relay,
  receiptCase "651v-ZUGANG-ABSCHLUSSKENNUNG" "Eine angeblich später erklärte Mängelanzeige benutzt die Kennung des früheren Vertragsschlusses."
    duplicateClosingDeclaration relay,
  receiptCase "651v-WEITERLEITUNG-ABSCHLUSSKENNUNG" "Der Zugang der Mängelanzeige steht fest. Dieselbe Kennung wie beim Vertragsschluss bezeichnet eine angeblich spätere Weiterleitung."
    notifiedDefect duplicateClosingRelay,
  receiptCase "651v-ABHILFEVERLANGEN-WEITERLEITUNG-VERSPAETET" "Ein konkretes Abhilfeverlangen geht wirksam beim Vermittler zu. Seine Weiterleitung ist verspätet."
    asksCure {relay with legallyPromptForThisNotification := .no},
  receiptCase "651v-SACHFREMDE-ERKLAERUNG" "Die Erklärung betrifft keinen Leistungsgegenstand der Pauschalreise."
    {notifiedDefect with subject := .unrelated} relay]

def package : Package := ⟨"package-travel-agency","Vermittlung von Pauschalreiseverträgen nach § 651v BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelAgencyCases
