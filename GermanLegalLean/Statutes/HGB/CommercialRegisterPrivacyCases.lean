import GermanLegalLean.Statutes.HGB.CommercialRegisterPrivacy
import GermanLegalLean.Statutes.HGB.CommercialRegisterAccessCases

namespace GermanLegalLean.HGB.CommercialRegisterPrivacy.Examples

open BGB (PackageCase Branch)
open BGB.AvoidanceGrounds (Observation)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CommercialRegisterAccess.Examples.review with subject := "Handelsregister · Personenbezogene Daten" }

def entryMaterial := CommercialRegisterAccess.Examples.entry

def filedMaterial := CommercialRegisterAccess.Examples.document

def datum : RegisterDatum := ⟨review,entryMaterial.register,entryMaterial.id,"Person A","Wohnort",.entry,.yes,.yes⟩

def request : Request := ⟨datum,datum.personId,.no⟩

def filedRequest : Request :=
  { request with datum := { datum with recordId := filedMaterial.id, item := "Wohnanschrift", kind := .requiredFiling } }

def noticeRequest : Request :=
  { request with datum := { datum with recordId := "Bekanntmachung 1", kind := .notice } }

def unrelatedRequest : Request := { request with datum := { datum with recordId := "Vorgang A", kind := .other } }

def event : Observation := .occurred review.asOf

def inspection : Inspection := ⟨request,entryMaterial,.yes,.yes⟩

def filedInspection : Inspection := ⟨filedRequest,filedMaterial,.yes,.yes⟩

def authorisedInspection : Inspection :=
  { inspection with request := { request with requester := "Person B", onBehalfOfPerson := .yes } }

def unknownAuthority : Inspection :=
  { inspection with request := { request with requester := "Person B", onBehalfOfPerson := .unknown } }

def unavailableInspection : Inspection := { inspection with inspectionAvailable := .no }

def mismatch : Inspection := { inspection with material := filedMaterial }

def recipientRequest : Disclosure := ⟨request,event,.no,.yes,.yes⟩

def plannedRecipient : Disclosure := { recipientRequest with disclosed := .absent, plannedDisclosure := .yes }

def generalQuery : Disclosure := { recipientRequest with specificRecipientRequested := .no }

def externalTransfer : Disclosure := { recipientRequest with originatesFromRegisterRecord := .no }

def unclearTransfer : Disclosure := { recipientRequest with originatesFromRegisterRecord := .unknown }

def obviousError : Rectification := ⟨request,.yes,.yes,.obviousEntryError .yes .yes .yes⟩

def substantialError : Rectification := { obviousError with route := .obviousEntryError .no .yes .yes }

def uncertainError : Rectification := { obviousError with route := .obviousEntryError .unknown .yes .yes }

def correctedMark : Rectification := { obviousError with route := .mistakenMark .yes .yes }

def inadmissibleEntry : Rectification := { obviousError with route := .courtProcedure .inadmissibleEntry .yes .yes }

def improperDeletion : Rectification := { inadmissibleEntry with route := .courtProcedure .inadmissibleEntry .no .yes }

def pendingProcedure : Rectification := { inadmissibleEntry with route := .courtProcedure .inadmissibleEntry .yes .unknown }

def replacement : Rectification := ⟨filedRequest,.yes,.yes,.updatedDocument event .yes .yes⟩

def unrecordedExchange : Rectification := { replacement with route := .updatedDocument event .yes .no }

def directOverwrite : Rectification := { obviousError with route := .immediateOverwrite }

def separateErasure : Rectification :=
  { replacement with concernsCorrectionOfPersonalData := .no, route := .independentErasure }

def entryObjection : Objection := ⟨request,.yes,.yes,.yes⟩

def noticeObjection : Objection := ⟨noticeRequest,.yes,.yes,.yes⟩

def filedObjection : Objection := ⟨filedRequest,.yes,.yes,.yes⟩

def outsideObjection : Objection := ⟨unrelatedRequest,.yes,.yes,.yes⟩

def statutoryDuty : Objection := { entryObjection with publicTaskOrLegitimateInterest := .no }

def differentRemedy : Objection := { filedObjection with madeUnderArticle21 := .no }

def uncertainObjection : Objection := { filedObjection with targetsRegisterProcessing := .unknown }

set_option maxRecDepth 8192

theorem access_and_copy_require_inspection_that_covers_the_same_record_and_subject :
    inspection.accessFulfilled.established ∧ filedInspection.accessFulfilled.established ∧
    filedInspection.copyFulfilled.established ∧ authorisedInspection.copyFulfilled.established ∧
    unavailableInspection.copyFulfilled.established false ∧ mismatch.accessFulfilled.established false ∧
    !(unknownAuthority.accessFulfilled.established || unknownAuthority.accessFulfilled.established false) := by decide

theorem restriction_is_specific_to_recipients_of_the_register_disclosure :
    recipientRequest.excludesRecipientNotice.established ∧ plannedRecipient.excludesRecipientNotice.established ∧
    generalQuery.excludesRecipientNotice.established false ∧ externalTransfer.excludesRecipientNotice.established false ∧
    !(unclearTransfer.excludesRecipientNotice.established || unclearTransfer.excludesRecipientNotice.established false) := by decide

theorem rectification_preserves_the_required_register_procedure :
    obviousError.registerRouteAvailable.established ∧ substantialError.registerRouteAvailable.established false ∧
    correctedMark.registerRouteAvailable.established ∧ inadmissibleEntry.registerRouteAvailable.established ∧
    improperDeletion.registerRouteAvailable.established false ∧ replacement.registerRouteAvailable.established ∧
    unrecordedExchange.registerRouteAvailable.established false ∧ directOverwrite.registerRouteAvailable.established false ∧
    separateErasure.registerRouteAvailable.established false ∧ !pendingProcedure.registerRouteAvailable.established := by decide

theorem objection_exclusion_is_confined_to_article_twenty_one_and_the_covered_record :
    entryObjection.excluded.established ∧ noticeObjection.excluded.established ∧ filedObjection.excluded.established ∧
    outsideObjection.excluded.established false ∧ statutoryDuty.excluded.established false ∧
    differentRemedy.excluded.established false ∧
    !(uncertainObjection.excluded.established || uncertainObjection.excluded.established false) := by decide

private def caseRow (id details : String) (answers : List (Branch String)) : PackageCase :=
  ⟨"hgb-register-privacy-" ++ id,details,answers,review.asOf.tick?,[],[]⟩

private def inspectionCase (id details : String) (i : Inspection) : PackageCase :=
  caseRow id details [
    review.finding "access-via-inspection" [accessSource] "Die Einsichtsmöglichkeit erfüllt das Auskunftsrecht nach Art. 15 Abs. 1 DS-GVO" i.accessFulfilled,
    review.finding "copy-via-inspection" [copySource] "Die Einsichtsmöglichkeit erfüllt das Recht auf Kopie nach Art. 15 Abs. 3 DS-GVO" i.copyFulfilled]

private def disclosureCase (id details : String) (d : Disclosure) : PackageCase :=
  caseRow id details [review.finding "recipient-notice-excluded" [recipientsSource]
    "Die nationale Registerregel schließt die Information über diese konkreten Empfänger aus" d.excludesRecipientNotice]

private def correctionCase (id details : String) (c : Rectification) : PackageCase :=
  caseRow id details [review.finding "rectification-through-register-procedure" [correctionSource]
    "Die Berichtigung nach Art. 16 DS-GVO ist auf dem geprüften Registerweg möglich" c.registerRouteAvailable]

private def objectionCase (id details : String) (o : Objection) : PackageCase :=
  caseRow id details [review.finding "article-twenty-one-excluded" [oppositionSource]
    "Die nationale Registerregel schließt das Widerspruchsrecht nach Art. 21 DS-GVO für diese Verarbeitung aus" o.excluded]

def cases : List PackageCase := [
  inspectionCase "register-access" "Person A kann die Eintragung mit ihrem Wohnort einsehen." inspection,
  inspectionCase "filing-access" "Die eingereichte Unterlage mit dem erfragten Datum ist einsehbar." filedInspection,
  inspectionCase "authorised-representative" "Die andere Person handelt für die betroffene Person mit nachgewiesener Vertretungsmacht." authorisedInspection,
  inspectionCase "authority-open" "Die Vertretungsmacht der anfragenden Person ist ungeklärt." unknownAuthority,
  inspectionCase "no-access" "Die einschlägige Information ist für die betroffene Person gesperrt." unavailableInspection,
  inspectionCase "wrong-record" "Die angebotene Unterlage ist einsehbar und gehört zum Register. Sie betrifft einen anderen Gegenstand." mismatch,
  disclosureCase "individual-recipient" "Erfragt ist ein konkreter Empfänger eines bereits erfolgten Registerabrufs." recipientRequest,
  disclosureCase "planned-recipient" "Erfragt ist ein konkreter Empfänger einer nachweislich beabsichtigten Registeroffenlegung." plannedRecipient,
  disclosureCase "recipient-categories" "Erfragt sind nur Empfängerkategorien." generalQuery,
  disclosureCase "external-recipient" "Die Offenlegung stammt aus einem anderen Verarbeitungsvorgang." externalTransfer,
  disclosureCase "origin-open" "Die Herkunft des offengelegten Datums ist ungeklärt." unclearTransfer,
  correctionCase "visible-typo" "Das Gericht ordnet die Berichtigung eines offenbaren Schreibversehens an. Sie ist eindeutig kenntlich gemacht und wird mitgeteilt." obviousError,
  correctionCase "substantive-error" "Ein Sachverhaltsstreit erfüllt den Tatbestand eines offenbaren Schreibversehens nicht." substantialError,
  correctionCase "error-open" "Ob es sich um ein offenbares Versehen handelt, ist offen." uncertainError,
  correctionCase "mistaken-mark" "Die versehentliche Rötung wird nachvollziehbar beseitigt." correctedMark,
  correctionCase "inadmissible-entry" "Ein wesentlicher Eintragungsmangel und die Verfahrensvoraussetzungen nach § 395 FamFG sind festgestellt." inadmissibleEntry,
  correctionCase "missing-deletion-ground" "Beim bezeichneten § 395 FamFG fehlt ein wesentlicher Eintragungsmangel." improperDeletion,
  correctionCase "procedure-open" "Ein Mangel ist festgestellt. Die Verfahrensvoraussetzungen stehen noch offen." pendingProcedure,
  correctionCase "substitute-document" "Die rechtlich zulässige Berichtigung im Ersatzdokument und der Austausch sind vermerkt." replacement,
  correctionCase "unrecorded-exchange" "Das Dokument wurde ausgetauscht, ohne den Austausch zu vermerken." unrecordedExchange,
  correctionCase "direct-overwrite" "Der Anbieter soll die alte Eintragung ohne Nachvollziehbarkeit überschreiben." directOverwrite,
  correctionCase "independent-erasure" "Der Antrag ist eigenständig auf Art. 17 DS-GVO gestützt." separateErasure,
  objectionCase "entry-objection" "Art. 21 DS-GVO wird gegen die Verarbeitung eines Datums in der Eintragung geltend gemacht." entryObjection,
  objectionCase "notice-objection" "Der Widerspruch betrifft ein Datum in der Registerbekanntmachung." noticeObjection,
  objectionCase "filing-objection" "Der Widerspruch betrifft ein erforderliches Registerdokument." filedObjection,
  objectionCase "non-register-processing" "Die betroffene Person widerspricht einem rechtlich anderen Verarbeitungsvorgang." outsideObjection,
  objectionCase "statutory-duty" "Erfüllung einer rechtlichen Pflicht ist als alleinige Verarbeitungsgrundlage festgestellt. Die Voraussetzungen des Widerspruchsrechts nach Art. 21 Abs. 1 fehlen bereits." statutoryDuty,
  objectionCase "other-remedy" "Der Antrag zielt auf ein anderes Datenschutzrecht als Art. 21 DS-GVO." differentRemedy,
  objectionCase "processing-open" "Die Zuordnung zur erfassten Registerverarbeitung steht offen." uncertainObjection
]

end GermanLegalLean.HGB.CommercialRegisterPrivacy.Examples

namespace GermanLegalLean.HGB.CommercialRegisterPrivacy

def package : BGB.Package :=
  ⟨"commercial-register-privacy","Betroffenenrechte im Handelsregister nach § 10a HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialRegisterPrivacy
