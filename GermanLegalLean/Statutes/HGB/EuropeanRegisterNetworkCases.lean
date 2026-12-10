import GermanLegalLean.Statutes.HGB.EuropeanRegisterNetwork
import GermanLegalLean.Statutes.HGB.CommercialRegisterAccessCases

namespace GermanLegalLean.HGB.EuropeanRegisterNetwork.Examples

open BGB (Package PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CompanyRegister.Examples.review with subject := "Kapitaleigenschaft · HRB 9b" }
def occurred : Observation := .occurred review.asOf
def official : CommercialRegister.Assessment := CommercialRegister.Examples.official
def entity : Entity := ⟨review,.capitalCompany,official,"Land A","HRB 9b"⟩
def branch : Entity := {
  entity with
  assessment := { review with subject := "Zweigniederlassung · HRB 9b B" }
  kind := .branchOfCapitalCompany "Société B" .otherEU
  registerNumber := "HRB 9b B"
}
def thirdCountryBranch : Entity :=
  { branch with kind := .branchOfCapitalCompany "Drittstaat Ltd." .thirdCountry }

def item (material : PublicMaterial) : PortalItem := ⟨entity,material,"Unterlage HRB 9b",.yes,.yes,.yes,.yes⟩
def entry : PortalItem := item .registerEntry
def accounts : PortalItem := item .annualAccounts
def unrelatedItem : PortalItem := { entry with belongsToEntity := .no }
def doubtfulItem : PortalItem := { entry with availableForPublicInspection := .unknown }
def branchItem : PortalItem := { entry with entity := branch }
def thirdCountryItem : PortalItem := { entry with entity := thirdCountryBranch }
def portalWithoutProtocol : PortalItem := { entry with euProceduresFollowed := .no }
def operator : Supplier := .companyRegister CompanyRegister.Examples.delegated

def stateSupply : OriginalDataSupply := ⟨entry,.stateJusticeAdministration "Land A",.centralEuropean,.yes⟩
def wrongState : OriginalDataSupply := { stateSupply with actor := .stateJusticeAdministration "Land B" }
def unnecessaryCopy : OriginalDataSupply := { stateSupply with neededForSearchServiceAccess := .no }
def accountingSupply : OriginalDataSupply := ⟨accounts,operator,.centralEuropean,.yes⟩
def accountingWrongActor : OriginalDataSupply := { accountingSupply with actor := stateSupply.actor }
def needOpen : OriginalDataSupply := { accountingSupply with neededForSearchServiceAccess := .unknown }

def court : CourtFile := ⟨entity,official.collection.keeper,.yes⟩
def wrongCourt : CourtFile := { court with court := "Fremdes Registergericht" }
def properId : EUID := ⟨"DE","Registerstelle A","HRB 9b",none⟩
def assignment : IdentifierAssignment := ⟨entity,some properId,.yes,.yes,.yes⟩
def missingId : IdentifierAssignment := { assignment with identifier := none }
def wrongNumber : IdentifierAssignment :=
  { assignment with identifier := some { properId with registrationNumber := "HRB 999" } }
def wrongEntityId : IdentifierAssignment :=
  { assignment with entity := { entity with assessment := { review with subject := "Anderer Rechtsträger" } } }
def outsideAssignment : IdentifierAssignment := { assignment with entity := thirdCountryBranch }

def dispatch (message : RegisterMessage) : Dispatch :=
  match message with
  | .branchRegistration _ | .dataChange .branchBusinessAddress .. =>
    let branchEuid := { properId with registrationNumber := branch.registerNumber }
    let branchAssignment := { assignment with entity := branch, identifier := some branchEuid }
    ⟨{ court with entity := branch },branchAssignment,message,occurred,.yes,.centralEuropean,.yes⟩
  | _ => ⟨court,assignment,message,occurred,.yes,.centralEuropean,.yes⟩
def deletion : Dispatch := dispatch .companyDeletion
def wrongRecipient : Dispatch := { deletion with destination := .other }
def wrongProtocol : Dispatch := { deletion with euProcedureFollowed := .no }
def dispatchOpen : Dispatch := { deletion with event := .unknown }
def unverifiableIdentifier : Dispatch := { deletion with identification := missingId }
def unchanged : Dispatch := dispatch (.dataChange .companyOrBranchName "Firma A" "Firma A")

def stateCase : NetworkAdministration :=
  ⟨CommercialRegisterAccess.Examples.stateOffice,.yes,.no⟩
def exceptionForCompanyRegister : NetworkAdministration :=
  { stateCase with companyRegisterResponsibleForTraffic := .yes }
def otherSystem : NetworkAdministration := { stateCase with commercialRegisterSystem := .no }
def economyOfAuthority : StateArrangement :=
  .ordinance CommercialRegisterAccess.Examples.delegatedOrdinance
def centralArrangement : StateArrangement :=
  .jointSystem CommercialRegisterAccess.Examples.jointSystem
def companyArrangement : StateArrangement :=
  .processingAgreement CommercialRegisterAccess.Examples.operatorAgreement

def amend : AccountingAmendment := {
  assessment := review
  registerOperator := operator
  companyId := "Kapitalgesellschaft A"
  branchId := "Zweigniederlassung A"
  branchBelongsToCompany := .yes
  companyIsCapitalCompany := .yes
  domesticSeat := .yes
  branchLaw := .otherEEA
  actuallyEstablished := .yes
  amendmentId := "Abschlusskorrektur 1"
  changeConcernsAccounts := .yes
  disclosureUnderSection325 := occurred
  destination := .centralEuropean
  transmission := occurred
  timingWithoutCulpableDelay := .yes
  euProcedureFollowed := .yes
}
def delayed : AccountingAmendment := { amend with timingWithoutCulpableDelay := .no }
def noDisclosure : AccountingAmendment := { amend with disclosureUnderSection325 := .absent }
def wrongBranch : AccountingAmendment := { amend with branchLaw := .thirdCountry }
def receiveAmendment : AccountingAmendment := {
  amend with
  domesticSeat := .no
  domesticBranch := .yes
  companyLaw := .otherEU
  disclosureUnderSection325 := .unknown
  transmission := .unknown
  networkReceipt := occurred
}
def wrongRegistryChannel : AccountingAmendment := { receiveAmendment with networkReceipt := .absent }
def parentLawOpen : AccountingAmendment := { receiveAmendment with companyLaw := .unknown }

private def items : List (String × String × PortalItem) := [
  ("entry","Handelsregistereintragung", entry),
  ("notice","Registerbekanntmachung",item .registerNotice),
  ("filed-document","Zum Handelsregister eingereichtes Dokument",item .filedDocument),
  ("accounts","Unterlage der Rechnungslegung nach § 325 HGB",accounts),
  ("merger-certificate","Verschmelzungsbescheinigung nach § 316 Abs. 1 Satz 4 UmwG",item (.certificate .merger)),
  ("division-certificate","Spaltungsbescheinigung nach § 329 Satz 3 UmwG",item (.certificate .division)),
  ("conversion-certificate","Formwechselbescheinigung nach § 343 Abs. 1 Satz 4 UmwG",item (.certificate .conversion))
]

private def casesForDispatch : List (String × String × RegisterMessage) := [
  ("insolvency-opened","Eintragung der Eröffnung eines Insolvenzverfahrens",.insolvency .opened),
  ("insolvency-discontinued","Eintragung der Einstellung eines Insolvenzverfahrens",.insolvency .discontinued),
  ("insolvency-lifted","Eintragung der Aufhebung eines Insolvenzverfahrens",.insolvency .lifted),
  ("dissolution","Eintragung der Auflösung der Kapitalgesellschaft",.windingUp .dissolution),
  ("liquidation-ended","Eintragung des Schlusses der Liquidation",.windingUp .endedLiquidation),
  ("winding-up-ended","Eintragung des Schlusses der Abwicklung",.windingUp .endedWindingUp),
  ("continuation","Eintragung der Fortsetzung der Kapitalgesellschaft",.windingUp .continuation),
  ("deletion","Löschung der Kapitalgesellschaft",.companyDeletion),
  ("merger-certificate-dispatch","Gerichtliche Bescheinigung über grenzüberschreitende Verschmelzung",.certificate .merger),
  ("division-certificate-dispatch","Gerichtliche Spaltungsbescheinigung",.certificate .division),
  ("conversion-certificate-dispatch","Gerichtliche Formwechselbescheinigung",.certificate .conversion),
  ("transformation-effective","Wirksamwerden eines grenzüberschreitenden Formwechsels",.transformationEffective .conversion),
  ("new-company-from-division","Eintragung der neuen aus grenzüberschreitender Spaltung hervorgehenden Gesellschaft",
    .newCompanyFromDivision),
  ("division-by-acquisition","Eintragung der grenzüberschreitenden Spaltung im Register der übernehmenden Gesellschaft",
    .divisionByAcquisition),
  ("branch-established","Eintragung der Errichtung der Zweigniederlassung",.branchRegistration .established),
  ("branch-closed","Eintragung der Aufhebung der Zweigniederlassung",.branchRegistration .closed),
  ("name-change","Änderung der Firma",.dataChange .companyOrBranchName "Firma A" "Firma B"),
  ("seat-change","Änderung des Sitzes der Kapitalgesellschaft",.dataChange .companySeat "Stadt A" "Stadt B"),
  ("branch-address-change","Änderung der Geschäftsanschrift der Zweigniederlassung",
    .dataChange .branchBusinessAddress "Straße A" "Straße B"),
  ("legal-form-change","Änderung der Rechtsform",.dataChange .companyLegalForm "GmbH" "AG"),
  ("registration-number-change","Änderung der Eintragungsnummer",.dataChange .registrationNumber "HRB 1" "HRB 2"),
  ("representation-change","Wechsel des vertretungsbefugten Organs",
    .dataChange .representatives "Organ A" "Organ B"),
  ("management-change","Wechsel einer Personenangabe zur Verwaltung",
    .dataChange .management "Person A" "Person B"),
  ("supervision-change","Wechsel einer Personenangabe zur Beaufsichtigung",
    .dataChange .supervision "Person A" "Person B"),
  ("control-change","Wechsel einer Personenangabe zur Kontrolle",
    .dataChange .control "Person A" "Person B")
]

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem portal_access_depends_on_entity_material_and_eu_procedure :
    items.all (fun (_, _, datum) => datum.accessViaEUProcedure.established) = true ∧
    items.all (fun (_, _, datum) =>
      ({ datum with belongsToEntity := .no } : PortalItem).access.established false) = true ∧
    branchItem.access.established ∧ thirdCountryItem.access.established false ∧
    !(doubtfulItem.access.established || doubtfulItem.access.established false) ∧
    portalWithoutProtocol.access.established ∧ portalWithoutProtocol.accessViaEUProcedure.established false := by decide

theorem source_records_are_supplied_only_when_needed_and_by_the_correct_authority :
    stateSupply.commercialRegister.established ∧ wrongState.commercialRegister.established false ∧
    unnecessaryCopy.commercialRegister.established false ∧ accountingSupply.companyRegister.established ∧
    accountingWrongActor.companyRegister.established false ∧
    !(needOpen.companyRegister.established || needOpen.companyRegister.established false) := by decide

theorem euid_identifies_the_actual_register_subject :
    court.participates.established ∧ wrongCourt.participates.established false ∧
    assignment.required.established ∧ assignment.valid.established ∧ wrongNumber.valid.established false ∧
    outsideAssignment.required.established false ∧
    !(missingId.valid.established || missingId.valid.established false) := by decide

theorem listed_events_are_transmitted_with_subject_and_protocol_checks :
    casesForDispatch.all (fun (_, _, message) => (dispatch message).viaEUProcedure.established) = true ∧
    casesForDispatch.all (fun (_, _, message) =>
      ({ dispatch message with concernsSubjectAndCategory := .no } : Dispatch).required.established false) = true ∧
    wrongRecipient.required.established false ∧ wrongProtocol.viaEUProcedure.established false ∧
    !(dispatchOpen.required.established || dispatchOpen.required.established false) ∧ unchanged.required.established false ∧
    ({ deletion with identification := wrongEntityId } : Dispatch).viaEUProcedure.established false ∧
    unverifiableIdentifier.required.established ∧ !unverifiableIdentifier.viaEUProcedure.established := by decide

theorem data_traffic_uses_the_state_system_subject_to_company_register_competence :
    stateCase.selectSystem.established ∧ stateCase.manageTraffic.established ∧
    exceptionForCompanyRegister.selectSystem.established ∧ exceptionForCompanyRegister.manageTraffic.established false ∧
    otherSystem.selectSystem.established false ∧ (economyOfAuthority.corresponds .yes).established ∧
    (centralArrangement.corresponds .yes).established ∧ (companyArrangement.corresponds .yes).established ∧
    (companyArrangement.corresponds .no).established false := by decide

theorem accounting_update_and_receipt_follow_different_cross_border_conditions :
    amend.sendPromptly.established ∧ amend.sentInCompliance.established ∧ delayed.sendPromptly.established ∧
    delayed.sentInCompliance.established false ∧ noDisclosure.sendPromptly.established false ∧
    wrongBranch.sendPromptly.established false ∧ receiveAmendment.acknowledgeReceipt.established ∧
    wrongRegistryChannel.acknowledgeReceipt.established false ∧
    !(parentLawOpen.acknowledgeReceipt.established || parentLawOpen.acknowledgeReceipt.established false) := by decide

private def row (id description : String) (answers : List (BGB.Branch String)) : PackageCase :=
  ⟨"hgb-european-register-" ++ id,description,answers,review.asOf.tick?,[],[]⟩

private def finding (id source outcome : String) (guard : Guard) : BGB.Branch String :=
  review.finding id [source] outcome guard

private def portalCase (id description : String) (p : PortalItem) : PackageCase :=
  row id description [
    review.finding "portal-access" [publicSource,p.material.source]
      "Die bezeichnete Unterlage gehört zum Zugangsbestand des Europäischen Justizportals" p.access,
    finding "portal-eu-procedure" portalProcedureSource
      "Der Zugang entspricht dem europäischen Zugänglichmachungsverfahren" p.accessViaEUProcedure]

private def supplyCase (id description : String) (s : OriginalDataSupply) : PackageCase :=
  row id description [
    finding "state-supply" stateSupplySource "Zuständige Landesjustizverwaltung hat die erforderlichen Originalzugangsdaten zu übermitteln"
      s.commercialRegister,
    finding "company-register-supply" accountingSupplySource "Unternehmensregister hat die erforderlichen Rechnungslegungsdaten zu übermitteln"
      s.companyRegister]

private def identifierCase (id description : String) (c : CourtFile) (a : IdentifierAssignment) : PackageCase :=
  row id description [
    finding "court-participates" participationSource "Für das Registerblatt zuständiges Gericht nimmt am EU-Austausch teil" c.participates,
    finding "euid-required" euidSource "Dem Rechtsträger ist eine einheitliche europäische Kennung zuzuordnen" a.required,
    finding "euid-valid" euidSource "Die zugeordnete EUID bezeichnet genau diesen Rechtsträger" a.valid]

private def dispatchCase (id description : String) (d : Dispatch) : PackageCase :=
  row id description [
    review.finding "register-court-dispatch" (dispatchSource :: d.message.sources)
      "Das Registergericht hat die Informationen zur zentralen Europäischen Plattform zu übermitteln" d.required,
    finding "dispatch-eu-procedure" exchangeProcedureSource "Die konkrete Übermittlung folgt dem europäischen Verfahren"
      d.viaEUProcedure]

private def administrationCase (id description : String) (a : NetworkAdministration) : PackageCase :=
  row id description [
    finding "state-network-selection" administrationSource "Landesjustizverwaltung bestimmt das System" a.selectSystem,
    finding "state-network-traffic" administrationSource "Landesjustizverwaltung wickelt den konkreten Datenverkehr ab" a.manageTraffic]

private def arrangementCase (id description : String) (r : StateArrangement) (covers : Evidence) : PackageCase :=
  row id description [finding "corresponding-state-arrangement" correspondingSource
    "Die Zuständigkeitsregel oder Vereinbarung gilt entsprechend für BRIS" (r.corresponds covers)]

private def accountsCase (id description : String) (a : AccountingAmendment) : PackageCase :=
  row id description [
    finding "outbound-amended-accounts" outboundAccountingSource "Unternehmensregister muss die Änderung unverzüglich übermitteln"
      a.sendPromptly,
    finding "outbound-amendment-compliance" outboundAccountingSource "Änderung wurde unverzüglich und verfahrensgerecht übermittelt"
      a.sentInCompliance,
    finding "acknowledge-amended-accounts" inboundAccountingSource "Unternehmensregister bestätigt den Eingang über BRIS"
      a.acknowledgeReceipt]

def cases : List PackageCase :=
  items.flatMap (fun (id, description, datum) => [
    portalCase id description datum,
    portalCase (id ++ "-unrelated") ("Unterlage betrifft einen anderen Rechtsträger. Prüfart: " ++ description)
      { datum with belongsToEntity := .no }]) ++ [
    portalCase "foreign-eu-branch" "Eintragung betrifft Zweigniederlassung einer Gesellschaft aus einem anderen EU-Staat." branchItem,
    portalCase "third-country-branch" "Eintragung betrifft Zweigniederlassung einer Gesellschaft aus einem Drittstaat." thirdCountryItem,
    portalCase "public-status-open" "Umfang der zulässigen öffentlichen Einsicht in die Unterlage ist ungeklärt." doubtfulItem,
    portalCase "portal-wrong-procedure" "Die Veröffentlichung entspricht dem vorgeschriebenen Portalverfahren nicht." portalWithoutProtocol,
    supplyCase "state-supplies" "Landeszuständigkeit und Bedarf zum Zugang über den EU-Suchdienst sind geklärt." stateSupply,
    supplyCase "wrong-state-supplies" "Eine unzuständige Landesjustizverwaltung soll übermitteln." wrongState,
    supplyCase "unnecessary-supply" "Zugang zu den Originaldaten erfordert die geplante Übermittlung nicht." unnecessaryCopy,
    supplyCase "accounting-supply" "Unternehmensregister übermittelt Originalzugangsdaten für die Rechnungslegung." accountingSupply,
    supplyCase "accounting-wrong-actor" "Eine Landesjustizverwaltung soll die Rechnungslegungsunterlagen liefern." accountingWrongActor,
    supplyCase "necessity-unresolved" "Erforderlichkeit der Übermittlung von Rechnungslegungsdaten ist offen." needOpen,
    identifierCase "competent-court" "Das zuständige Registergericht führt das Registerblatt und ordnet die EUID zu." court assignment,
    identifierCase "foreign-court" "Ein fremdes Gericht beruft sich auf eine EUID mit falscher Registereintragungsnummer." wrongCourt wrongNumber,
    identifierCase "euid-missing" "Die EUID ist zuzuordnen, liegt aber im Beleg noch nicht vor." court missingId,
    identifierCase "not-euid-scope" "Die Zweigniederlassung einer Drittstaatsgesellschaft fällt nicht in den Anwendungsbereich."
      { court with entity := thirdCountryBranch } outsideAssignment
  ] ++ casesForDispatch.flatMap (fun (id, description, message) => [
    dispatchCase id description (dispatch message),
    dispatchCase (id ++ "-unrelated") ("Das Ereignis betrifft einen anderen Rechtsträger. Prüfart: " ++ description)
      { dispatch message with concernsSubjectAndCategory := .no }]) ++ [
    dispatchCase "wrong-platform" "Die Mitteilung soll an einen anderen Empfänger gehen." wrongRecipient,
    dispatchCase "wrong-protocol" "Registergericht muss übermitteln. Die konkret geplante Übermittlung folgt dem EU-Verfahren nicht." wrongProtocol,
    dispatchCase "register-event-open" "Ob die Löschung eingetreten ist, bleibt offen." dispatchOpen,
    dispatchCase "unchanged" "Alte und neue Firma lauten gleich." unchanged,
    dispatchCase "wrong-euid" "Die EUID gehört zu einem anderen Rechtsträger." { deletion with identification := wrongEntityId },
    dispatchCase "dispatch-euid-open" "Löschung steht fest. EUID für die Übermittlung liegt noch nicht vor." unverifiableIdentifier,
    administrationCase "state-network" "Landesjustizverwaltung bestimmt das Registersystem und wickelt den Registerdatenverkehr ab." stateCase,
    administrationCase "company-register-exception" "Rechnungslegungsdaten fallen in die Zuständigkeit des Unternehmensregisters."
      exceptionForCompanyRegister,
    administrationCase "unrelated-system" "Das bezeichnete System ist für diesen EU-Registerdatenverkehr nicht bestimmt." otherSystem,
    arrangementCase "state-ordinance" "Landesregierung oder ermächtigte Landesjustizverwaltung regelt die Zuständigkeit für den BRIS-Verkehr."
      economyOfAuthority .yes,
    arrangementCase "central-arrangement" "Die beteiligten Länder bestimmen ein länderübergreifendes BRIS-System." centralArrangement .yes,
    arrangementCase "company-operator-agreement" "Abwicklungsaufgaben werden durch Vereinbarung an den zuständigen Betreiber übertragen."
      companyArrangement .yes,
    arrangementCase "arrangement-outside-scope" "Die Vereinbarung betrifft einen anderen Verfahrensbereich." companyArrangement .no,
    accountsCase "send-amendment" "Inländische Kapitalgesellschaft hat geänderte Rechnungslegung offengelegt und eine EWR-Auslandsniederlassung."
      amend,
    accountsCase "send-delayed" "Die Übermittlung der Änderung verzögert sich schuldhaft." delayed,
    accountsCase "amendment-not-disclosed" "Die Änderung ist noch nicht nach § 325 Abs. 1b Satz 1 offengelegt." noDisclosure,
    accountsCase "third-country-amendment" "Die Niederlassung unterliegt dem Recht eines Drittstaats." wrongBranch,
    accountsCase "received-amendment" "Die Änderung der Rechnungslegung einer EU-Gesellschaft mit Inlandsniederlassung geht über BRIS ein."
      receiveAmendment,
    accountsCase "not-received-through-bris" "Die ausländische Rechnungslegungsänderung ist nicht über BRIS eingegangen."
      wrongRegistryChannel,
    accountsCase "company-law-unresolved" "Das Recht der ausländischen Gesellschaft ist streitig oder unbekannt." parentLawOpen
  ]

end GermanLegalLean.HGB.EuropeanRegisterNetwork.Examples

namespace GermanLegalLean.HGB.EuropeanRegisterNetwork

def package : BGB.Package :=
  ⟨"european-register-network","Zugang und Austausch über das Europäische System der Registervernetzung",Examples.cases⟩

end GermanLegalLean.HGB.EuropeanRegisterNetwork
