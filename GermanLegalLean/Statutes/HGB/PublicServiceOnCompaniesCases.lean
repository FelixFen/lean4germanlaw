import GermanLegalLean.Statutes.HGB.PublicServiceOnCompanies
import GermanLegalLean.Statutes.HGB.CommercialRegisterFilingCases

namespace GermanLegalLean.HGB.PublicServiceOnCompanies.Examples

open BGB (Branch PackageCase)
open BGB.AdditionalFormation.Service (Court Facts)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CommercialRegisterFiling.Examples.review with subject := "Handelsregister · Öffentliche Zustellung" }
def beforeExpiry : Moment := ⟨date("2026-03-02"), 86399⟩
def exactExpiry : Moment := ⟨date("2026-03-03"), 0⟩
def approved : Moment := ⟨date("2026-01-30"), 0⟩
def posted : Moment := ⟨date("2026-01-31"), 3600⟩
def removed : Moment := ⟨date("2026-05-01"), 0⟩
def extended : Moment := ⟨date("2026-03-16"), 0⟩
def earlierThanOrdinary : Moment := ⟨date("2026-02-25"), 0⟩

def districtCourt : Court := ⟨"Amtsgericht Kiel", some "Kiel", .yes⟩
def wrongDistrict : Court := ⟨"Amtsgericht Lübeck", some "Lübeck", .yes⟩
def wrongCourtKind : Court := ⟨"Landgericht Kiel", some "Kiel", .no⟩

def registered : Address := ⟨"Registrierstraße 1, Kiel", "Kiel", .yes, .yes, .no⟩
def serviceAgent : AlternativeAddress :=
  ⟨⟨"Kanzleiweg 1, Lübeck", "Lübeck", .yes, .yes, .no⟩,.registeredAgent,.yes⟩
def knownAddress : AlternativeAddress :=
  ⟨⟨"Bürostraße 1, Kiel", "Kiel", .yes, .yes, .no⟩,.knownWithoutInquiry,.yes⟩
def overseasAddress : AlternativeAddress :=
  ⟨⟨"Adresse im Ausland", "Ausland", .yes, .no, .yes⟩,.knownWithoutInquiry,.yes⟩

def application : ServiceApplication :=
  ⟨review,"Person A","Gesellschaft B","Kündigung 12",.yes,.yes,.yes,some registered,[serviceAgent,knownAddress],.yes⟩
def registeredReachable : ServiceApplication :=
  { application with registeredAddress := some { registered with deliveryPossible := .yes } }
def registeredNotChecked : ServiceApplication :=
  { application with registeredAddress := some { registered with deliveryPossible := .unknown } }
def agentReachable : ServiceApplication :=
  { application with alternativeAddresses := [{ serviceAgent with place := { serviceAgent.place with deliveryPossible := .yes } }] }
def otherReachable : ServiceApplication :=
  { application with alternativeAddresses := [{ knownAddress with place := { knownAddress.place with deliveryPossible := .yes } }] }
def overseasReachable : ServiceApplication :=
  { application with alternativeAddresses := [serviceAgent,overseasAddress] }
def agentsNotChecked : ServiceApplication := { application with requirementsKnown := .unknown }
def individual : ServiceApplication := { application with recipientLegalPerson := .no }
def noRegistrationDuty : ServiceApplication := { application with mustRegisterDomesticAddress := .no }
def unidentifiedAddress : ServiceApplication := { application with registeredAddress := none }
def courtNoticeOnly : ServiceApplication := { application with concernsDeclaration := .no }

def notice : ServiceNotice := {
  application := application
  court := districtCourt
  documentId := application.statementId
  approvedAt := .occurred approved
  judicialApproval := .yes
  method := .courtBoard
  postedAt := .occurred posted
  recordedInFile := .yes
  removedAt := .occurred removed
  statesSender := .yes
  statesRecipientAndLastKnownAddress := .yes
  statesDocumentDateReferenceMatter := .yes
  statesViewingLocation := .yes
  warnsOfPublicServiceAndLoss := .yes
  additionalPublicationComplied := .yes
  holidays := [⟨date("2026-03-02"), "Kiel", .no⟩]
}
def legallyElectronic : ServiceNotice := { notice with method := .electronicSystem .yes }
def closedSystem : ServiceNotice := { notice with method := .electronicSystem .no }
def newspaper : ServiceNotice := { notice with method := .newspaperOnly }
def wrongDocument : ServiceNotice := { notice with documentId := "Andere Erklärung" }
def laterApproval : ServiceNotice := { notice with approvedAt := .occurred extended }
def withoutWarning : ServiceNotice := { notice with warnsOfPublicServiceAndLoss := .no }
def additionalMissing : ServiceNotice := { notice with additionalPublicationComplied := .no }
def unauthorised : ServiceNotice := { notice with court := wrongDistrict }
def notElapsed : ServiceNotice :=
  { notice with application := { application with assessment := { review with asOf := beforeExpiry } } }
def elapsed : ServiceNotice :=
  { notice with application := { application with assessment := { review with asOf := exactExpiry } } }
def holidayStatusUnknown : ServiceNotice := { elapsed with holidays := [] }
def tookDownTooEarly : ServiceNotice := { notice with removedAt := .occurred beforeExpiry }
def extensionNotElapsed : ServiceNotice := { elapsed with period := .courtExtended .yes extended }
def extensionElapsed : ServiceNotice := { notice with period := .courtExtended .yes extended }
def unlawfulShortening : ServiceNotice := { notice with period := .courtExtended .yes earlierThanOrdinary }

def civilContext : BGB.AdditionalFormation.Context :=
  ⟨"hgb-public-service-civil-facts","Dieselbe Erklärung",application.statementId,
    review.asOf.tick?.getD 0,.yes⟩
def civilFacts : Facts := {
  context := civilContext
  forExaminedDeclaration := .yes
  recipientWhereaboutsUnknown := .yes
  lastRecipientPlaces := ⟨.yes, some "Kiel", none⟩
  bailiff := ⟨.yes, .yes, exactExpiry.tick?⟩
}
def otherCivilRoute : GeneralServiceAlternative := ⟨individual,civilFacts,.yes⟩
def unrelatedCivilRoute : GeneralServiceAlternative := { otherCivilRoute with concernsSameStatement := .no }
def whereaboutsKnown : GeneralServiceAlternative :=
  { otherCivilRoute with civilFacts := { civilFacts with recipientWhereaboutsUnknown := .no } }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem public_service_requires_the_legal_persons_full_domestic_address_check :
    application.eligible.established ∧ registeredReachable.eligible.established false ∧
    agentReachable.eligible.established false ∧ otherReachable.eligible.established false ∧
    overseasReachable.eligible.established ∧ noRegistrationDuty.eligible.established false ∧
    individual.eligible.established false ∧ courtNoticeOnly.eligible.established false ∧
    !(agentsNotChecked.eligible.established || agentsNotChecked.eligible.established false) ∧
    !(registeredNotChecked.eligible.established || registeredNotChecked.eligible.established false) := by decide

theorem the_district_of_the_registered_business_address_controls_the_court :
    (application.venue districtCourt).established ∧ (application.venue wrongDistrict).established false ∧
    (application.venue wrongCourtKind).established false ∧
    (unidentifiedAddress.venue districtCourt).established false ∧
    unauthorised.correctlyPublished.established false := by decide

theorem court_approval_public_notice_and_the_month_boundary_form_one_procedure :
    notice.correctlyPublished.established ∧ legallyElectronic.correctlyPublished.established ∧
    closedSystem.correctlyPublished.established false ∧ newspaper.correctlyPublished.established false ∧
    wrongDocument.correctlyPublished.established false ∧ laterApproval.correctlyPublished.established false ∧
    withoutWarning.correctlyPublished.established false ∧ additionalMissing.correctlyPublished.established false ∧
    notElapsed.deemedReceipt.established false ∧ elapsed.deemedReceipt.established ∧
    !(holidayStatusUnknown.deemedReceipt.established || holidayStatusUnknown.deemedReceipt.established false) ∧
    tookDownTooEarly.deemedReceipt.established false ∧ extensionNotElapsed.deemedReceipt.established false ∧
    extensionElapsed.deemedReceipt.established ∧ unlawfulShortening.deemedReceipt.established false := by decide

theorem civil_service_routes_remain_available_for_the_same_declaration :
    individual.eligible.established false ∧
    (otherCivilRoute.independentPublicRoute .unknownWhereabouts .domicile).established ∧
    (unrelatedCivilRoute.independentPublicRoute .unknownWhereabouts .domicile).established false ∧
    (whereaboutsKnown.independentPublicRoute .unknownWhereabouts .domicile).established false ∧
    otherCivilRoute.independentBailiffReceipt.established ∧
    unrelatedCivilRoute.independentBailiffReceipt.established false := by decide

private def row (id details : String) (answers : List (Branch String)) : PackageCase :=
  ⟨"hgb-public-service-" ++ id, details, answers, review.asOf.tick?, [], []⟩

private def outcome (source text : String) (guard : Guard) : Branch String :=
  review.finding source [source] text guard

private def eligible (id text : String) (a : ServiceApplication) : PackageCase :=
  row id text [outcome publicRouteSource "Die Erklärung darf nach § 15a öffentlich zugestellt werden" a.eligible]

private def jurisdiction (id text : String) (a : ServiceApplication) (court : Court) : PackageCase :=
  row id text [outcome courtSource "Das Amtsgericht der eingetragenen Geschäftsanschrift ist zuständig" (a.venue court)]

private def execution (id text : String) (n : ServiceNotice) : PackageCase := row id text [
  review.finding "proper-public-notice" [procedureSource] "Die Benachrichtigung wurde nach Bewilligung ordnungsgemäß veröffentlicht" n.correctlyPublished,
  review.finding "deemed-receipt" [procedureSource] "Die Erklärung gilt als zugestellt" n.deemedReceipt]

private def civil (id text : String) (a : GeneralServiceAlternative) : PackageCase := row id text [
  review.finding "civil-public-service-route" [preservedRouteSource] "§ 132 BGB eröffnet eine eigenständige öffentliche Zustellung"
    (a.independentPublicRoute .unknownWhereabouts .domicile),
  review.finding "civil-bailiff-service" [preservedRouteSource] "§ 132 BGB trägt den Zugang durch Gerichtsvollzieherzustellung"
    a.independentBailiffReceipt]

def cases : List PackageCase := [
  eligible "domestic-addressees-unreachable" "Eingetragene Geschäftsanschrift, Empfangsanschrift und die ohne Ermittlungen bekannte inländische Anschrift sind unerreichbar." application,
  eligible "business-address-works" "Die Erklärung kann an der eingetragenen Geschäftsanschrift zugehen." registeredReachable,
  eligible "registered-address-unchecked" "Die Erreichbarkeit an der eingetragenen Geschäftsanschrift ist noch nicht geprüft." registeredNotChecked,
  eligible "agent-address-works" "Zugang bei der eingetragenen Empfangsperson ist möglich." agentReachable,
  eligible "another-address-works" "Die bekannte andere inländische Anschrift ist geeignet." otherReachable,
  eligible "overseas-address" "Nur eine Auslandsanschrift ist erreichbar." overseasReachable,
  eligible "investigation-open" "Welche relevanten inländischen Empfangsanschriften bekannt sind, ist offen." agentsNotChecked,
  eligible "individual" "Der Empfänger ist eine natürliche Person." individual,
  eligible "no-register-duty" "Die juristische Person unterliegt keiner Anmeldepflicht für eine inländische Geschäftsanschrift." noRegistrationDuty,
  eligible "not-declaration" "Das Dokument enthält keine empfangsbedürftige Willenserklärung." courtNoticeOnly,
  jurisdiction "registered-business-district" "Das Amtsgericht der eingetragenen Geschäftsanschrift wird angerufen." application districtCourt,
  jurisdiction "agent-district" "Das Amtsgericht am Ort der Empfangsperson wird angerufen." application wrongDistrict,
  jurisdiction "regional-court" "Ein Landgericht desselben Orts soll bewilligen." application wrongCourtKind,
  jurisdiction "no-registered-address" "Eine eingetragene Geschäftsanschrift fehlt." unidentifiedAddress districtCourt,
  execution "proper-board-notice" "Das Amtsgericht bewilligt und hängt eine vollständige Benachrichtigung aus." notice,
  execution "proper-electronic-notice" "Die elektronische Benachrichtigung ist im Gericht öffentlich zugänglich." legallyElectronic,
  execution "private-electronic-notice" "Das elektronische System ist nur gerichtsintern zugänglich." closedSystem,
  execution "newspaper-only" "Die Bekanntmachung erscheint ausschließlich in einer Zeitung." newspaper,
  execution "different-document" "Das Aktenstück gehört zu einer anderen Erklärung." wrongDocument,
  execution "approval-after-posting" "Die Bewilligung erfolgte erst nach dem Aushang." laterApproval,
  execution "missing-loss-warning" "Die Benachrichtigung weist nicht auf möglichen Rechtsverlust hin." withoutWarning,
  execution "missing-additional-publication" "Die zusätzlich angeordnete Veröffentlichung ist unterblieben." additionalMissing,
  execution "wrong-approving-court" "Das Amtsgericht am Ort der Empfangsperson bewilligt." unauthorised,
  execution "too-early-for-receipt" "Der durch Aushang am Monatsende ausgelöste Zustellungsmonat läuft noch." notElapsed,
  execution "receipt-at-exact-boundary" "Die Monatsfrist mit einem Samstag als rechnerischem Endtag läuft am Ende des nächsten Werktags ab." elapsed,
  execution "holiday-status-open" "Der Feiertagsstatus des ersten Werktags nach dem Wochenende ist offen." holidayStatusUnknown,
  execution "removed-before-expiry" "Der Aushang wurde vor Ablauf der Zustellungsfrist abgenommen." tookDownTooEarly,
  execution "longer-period-still-open" "Der gesetzliche Monat ist abgelaufen, die wirksam verlängerte Frist läuft weiterhin." extensionNotElapsed,
  execution "extension-elapsed" "Auch die längere gerichtlich bestimmte Frist ist abgelaufen." extensionElapsed,
  execution "shorter-than-month" "Der Beschluss bestimmt eine kürzere Frist als den gesetzlichen Monat." unlawfulShortening,
  civil "independent-civil-routes" "§ 132 BGB wird für dieselbe Erklärung unabhängig von der fehlenden handelsrechtlichen Zuständigkeit geprüft." otherCivilRoute,
  civil "unrelated-civil-declaration" "Die vorgelegten BGB-Zustellungsunterlagen betreffen eine andere Erklärung." unrelatedCivilRoute,
  civil "known-whereabouts" "Der Aufenthaltsort ist bekannt. Eine gerichtsvollzieherliche Zustellung derselben Erklärung ist nachgewiesen." whereaboutsKnown
]

end GermanLegalLean.HGB.PublicServiceOnCompanies.Examples

namespace GermanLegalLean.HGB.PublicServiceOnCompanies

def package : BGB.Package :=
  ⟨"public-service-on-companies", "Öffentliche Zustellung an juristische Personen nach § 15a HGB", Examples.cases⟩

end GermanLegalLean.HGB.PublicServiceOnCompanies
