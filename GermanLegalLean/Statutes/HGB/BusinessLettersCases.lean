import GermanLegalLean.Statutes.HGB.BusinessLetters
import GermanLegalLean.Statutes.HGB.CommercialFirmCases
import GermanLegalLean.Statutes.HGB.LegalEntityRegistrationCases

namespace GermanLegalLean.HGB.BusinessLetters

namespace Examples

def merchant := CommercialFirm.Examples.adopted
def sender : Sender := .individual merchant
def official : SenderRecord :=
  ⟨sender.id,"Leipzig","Amtsgericht Leipzig","HRA 123",["e.K.","e.Kfm.","e.Kfr."]⟩

def email : Letter :=
  ⟨CompanyRegister.Examples.review,sender,"B 42","Geschäftspartner B",.correspondence,.email,
    .occurred ⟨date("2026-03-10"),0⟩,.yes,.no,.no,.no,
    ⟨sender.name,"e.K.","Leipzig","Amtsgericht Leipzig","HRA 123"⟩⟩

def paper : Letter := { email with medium := .paper }
def fax : Letter := { email with medium := .fax }
def textMessage : Letter := { email with medium := .otherText }
def oral : Letter := { email with medium := .oral }
def internal : Letter := { email with externalBusinessCommunication := .no }
def untargeted : Letter := { email with recipient := "" }
def nonMerchant : Letter := { email with sender := .individual CommercialFirm.Examples.nonMerchant }
def missingFirm : Letter := { email with details := { email.details with firm := "" } }
def wrongForm : Letter := { email with details := { email.details with designation := "GmbH" } }
def recognisedForm : Letter := { email with details := { email.details with designation := "e.Kfm." } }
def noPlace : Letter := { email with details := { email.details with place := "" } }
def wrongCourt : Letter := { email with details := { email.details with court := "Amtsgericht Dresden" } }
def wrongNumber : Letter := { email with details := { email.details with registerNumber := "HRA 456" } }
def wrongSenderRecord : SenderRecord := { official with senderId := "Andere Person" }

def routine : Letter :=
  { missingFirm with
    kind := .reportOrNotification
    existingBusinessRelationship := .yes
    customaryForm := .yes
    onlySpecificDetailsAdded := .yes }
def firstReport : Letter := { routine with existingBusinessRelationship := .no }
def freeFormReport : Letter := { routine with customaryForm := .no }
def additionalContent : Letter := { routine with onlySpecificDetailsAdded := .no }
def relationshipOpen : Letter := { routine with existingBusinessRelationship := .unknown }
def orderForm : Letter := { routine with kind := .orderForm }
def completeOrderForm : Letter := { orderForm with details := email.details }

def entitySender : Sender := .legalEntity LegalEntityRegistration.Examples.entity
def entityRecord : SenderRecord := { official with senderId := entitySender.id, permittedDesignations := ["Stiftung"] }
def enterpriseLetter : Letter :=
  { email with sender := entitySender, details := { email.details with firm := entitySender.name, designation := "Stiftung" } }

def penalty : Enforcement :=
  ⟨missingFirm.id,official.court,sender.id,sender.id,.yes,.yes,
    .occurred ⟨date("2026-03-12"),0⟩,⟨date("2026-03-25"),0⟩,.yes,.yes,.occurred ⟨date("2026-04-04"),0⟩,500000⟩

def excessive : Enforcement := { penalty with cents := 500001 }
def noAmount : Enforcement := { penalty with cents := 0 }
def cured : Enforcement := { penalty with noncomplianceContinues := .no }
def objectionPending : Enforcement := { penalty with objectionResolvedOrAbsent := .no }
def noThreat : Enforcement := { penalty with noticeEffective := .no }
def wrongProsecution : Enforcement := { penalty with court := "Amtsgericht Dresden" }
def beforeDeadline : Enforcement := { penalty with decisionIssued := .occurred ⟨date("2026-03-18"),0⟩ }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem all_addressed_external_text_formats_require_the_same_five_details :
    email.detailsRequired.established ∧ paper.detailsRequired.established ∧ fax.detailsRequired.established ∧
    textMessage.detailsRequired.established ∧ oral.detailsRequired.established false ∧
    internal.detailsRequired.established false ∧ untargeted.detailsRequired.established false ∧
    (email.compliant official).established ∧ (recognisedForm.compliant official).established ∧
    (enterpriseLetter.compliant entityRecord).established ∧ (missingFirm.violatesDuty official).established ∧
    (wrongForm.violatesDuty official).established ∧ (noPlace.violatesDuty official).established ∧
    (wrongCourt.violatesDuty official).established ∧ (wrongNumber.violatesDuty official).established ∧
    (missingFirm.violatesDuty wrongSenderRecord).established false := by decide

theorem templated_reports_need_a_preexisting_relationship_and_only_specific_entries :
    routine.formExemption.established ∧ routine.detailsRequired.established false ∧
    firstReport.formExemption.established false ∧ freeFormReport.formExemption.established false ∧
    additionalContent.formExemption.established false ∧
    !(relationshipOpen.formExemption.established || relationshipOpen.formExemption.established false) := by decide

theorem order_forms_are_business_letters_even_when_routine_conditions_are_met :
    orderForm.orderForm.established ∧ orderForm.orderFormOverridesExemption.established ∧
    orderForm.formExemption.established false ∧ (orderForm.violatesDuty official).established ∧
    (completeOrderForm.compliant official).established ∧ routine.orderForm.established false := by decide

theorem coercion_requires_an_outstanding_violation_due_process_and_a_lawful_amount :
    (penalty.mayImpose missingFirm official).established ∧ (penalty.mayImpose email official).established false ∧
    (penalty.mayImpose routine official).established false ∧ (excessive.mayImpose missingFirm official).established false ∧
    (noAmount.mayImpose missingFirm official).established false ∧ (cured.mayImpose missingFirm official).established false ∧
    (objectionPending.mayImpose missingFirm official).established false ∧ (noThreat.mayImpose missingFirm official).established false ∧
    (wrongProsecution.mayImpose missingFirm official).established false ∧ (beforeDeadline.mayImpose missingFirm official).established false := by decide

private def row (id details : String) (l : Letter := email) (e : Enforcement := penalty)
    (registered : SenderRecord := official) : BGB.PackageCase :=
  let a := l.assessment
  ⟨"hgb-business-letters-" ++ id,details,[
    a.finding dutySource [dutySource] "Das Schreiben unterliegt der Angabepflicht für Geschäftsbriefe" l.detailsRequired,
    a.finding (dutySource ++ ".compliant") [dutySource] "Der Geschäftsbrief enthält alle vorgeschriebenen Angaben" (l.compliant registered),
    a.finding formSource [formSource] "Die Mitteilung ist als Vordruck in einer bestehenden Geschäftsverbindung ausgenommen" l.formExemption,
    a.finding orderSource [orderSource] "Der Bestellschein gilt als Geschäftsbrief" l.orderForm,
    a.finding noExceptionSource [noExceptionSource] "Für den Bestellschein greift die Vordruckausnahme trotz der einschlägigen Umstände nicht" l.orderFormOverridesExemption,
    a.finding coercionSource [coercionSource] "Das Registergericht darf das Zwangsgeld festsetzen" (e.mayImpose l registered),
    a.finding capSource [capSource] "Das einzelne Zwangsgeld hält den gesetzlichen Höchstbetrag ein" (CommercialRegisterCoercion.amountAllowed e.cents)],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "email" "Die geschäftliche E-Mail an einen bestimmten Empfänger enthält alle fünf Angaben.",
  row "paper" "Der adressierte Geschäftsbrief auf Papier enthält die Pflichtangaben." (l := paper),
  row "fax" "Der Geschäftsbrief wird als Fax verschickt." (l := fax),
  row "electronic-message" "Der Absender sendet eine andere geschäftliche Textnachricht an einen bestimmten Empfänger." (l := textMessage),
  row "oral" "Die Mitteilung wird ausschließlich mündlich weitergegeben." (l := oral),
  row "internal" "Die Nachricht betrifft den internen Schriftverkehr des Unternehmens." (l := internal),
  row "untargeted" "Die Mitteilung richtet sich an die Allgemeinheit." (l := untargeted),
  row "sender-not-a-merchant" "Der Absender ist kein Kaufmann und keine juristische Person im Sinne des § 33 HGB." (l := nonMerchant),
  row "legal-entity" "Die Geschäftsbriefpflicht gilt entsprechend für die juristische Person im Sinne des § 33 HGB." (l := enterpriseLetter) (registered := entityRecord),
  row "firm-missing" "Die Firma fehlt im adressierten Schreiben, das Gericht setzt nach Fristablauf 5.000 Euro Zwangsgeld fest." (l := missingFirm),
  row "designation-wrong" "Das Schreiben enthält eine unzutreffende Rechtsformbezeichnung." (l := wrongForm),
  row "designation-valid-alternative" "Der Einzelkaufmann verwendet eine gesetzlich anerkannte alternative Bezeichnung." (l := recognisedForm),
  row "place-missing" "Der Ort der Handelsniederlassung fehlt." (l := noPlace),
  row "court-wrong" "Die E-Mail nennt ein falsches Registergericht." (l := wrongCourt),
  row "number-wrong" "Der Geschäftsbrief nennt eine nicht zum Absender gehörende Registernummer." (l := wrongNumber),
  row "other-sender-record" "Der vorgelegte Registerdatensatz betrifft einen anderen Absender." (l := missingFirm) (registered := wrongSenderRecord),
  row "routine-form" "Ein standardisierter Bericht in einer bestehenden Geschäftsverbindung wird nur um Einzelfallangaben ergänzt." (l := routine),
  row "new-relationship" "Der Bericht wird mit Standardvordruck vor Beginn einer Geschäftsverbindung verschickt." (l := firstReport),
  row "no-customary-form" "Der Bericht geht zwar an einen Bestandskunden, üblicherweise wird dafür kein Vordruck verwendet." (l := freeFormReport),
  row "beyond-individual-fields" "Der Vordruck wird über den Einzelfall hinaus inhaltlich ergänzt." (l := additionalContent),
  row "relationship-unknown" "Eine bestehende Geschäftsverbindung ist ungeklärt." (l := relationshipOpen),
  row "routine-order-form" "Ein vorgefertigter Bestellschein an einen Bestandskunden enthält keine Firma." (l := orderForm),
  row "complete-order-form" "Der vorgefertigte Bestellschein enthält alle Pflichtangaben." (l := completeOrderForm),
  row "amount-too-high" "Das Gericht setzt ein einzelnes Zwangsgeld von 5.000,01 Euro fest." (l := missingFirm) (e := excessive),
  row "amount-zero" "Der Beschluss enthält keinen positiven Zwangsgeldbetrag." (l := missingFirm) (e := noAmount),
  row "corrected" "Nach dem Hinweis erfüllt der Kaufmann die Pflicht vor der Festsetzung." (l := missingFirm) (e := cured),
  row "pending-objection" "Ein wirksamer Einspruch gegen die Festsetzungsvoraussetzungen ist noch anhängig." (l := missingFirm) (e := objectionPending),
  row "no-threat" "Der Festsetzung ging keine wirksame Androhung voraus." (l := missingFirm) (e := noThreat),
  row "wrong-coercive-court" "Das Zwangsgeld soll von einem anderen Gericht als dem Registergericht festgesetzt werden." (l := missingFirm) (e := wrongProsecution),
  row "coercion-premature" "Die Festsetzung ergeht vor Ablauf der in der Androhung bestimmten Frist." (l := missingFirm) (e := beforeDeadline)
]

end Examples

def package : BGB.Package :=
  ⟨"business-letters","Pflichtangaben, Bestellscheine und Zwangsgeld nach § 37a HGB",Examples.cases⟩

end GermanLegalLean.HGB.BusinessLetters
