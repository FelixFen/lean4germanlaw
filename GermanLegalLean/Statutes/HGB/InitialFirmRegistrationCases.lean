import GermanLegalLean.Statutes.HGB.InitialFirmRegistration
import GermanLegalLean.Statutes.HGB.CommercialFirmCases
import GermanLegalLean.Statutes.HGB.CommercialRegisterFilingCases

namespace GermanLegalLean.HGB.InitialFirmRegistration

namespace Examples

def merchant : InitialRegistration :=
  ⟨CommercialFirm.Examples.adopted,⟨"Leipzig","Nordstraße 1, 04105 Leipzig","Amtsgericht Leipzig",.yes⟩⟩

def electiveBeforeEntry : InitialRegistration :=
  { merchant with firm := CommercialFirm.Examples.electiveNotRegistered }

def noFirmEvidence : InitialRegistration :=
  { merchant with firm := CommercialFirm.Examples.undeterminedName }

def openMerchant : InitialRegistration :=
  { merchant with firm := CommercialFirm.Examples.unknownMerchant }

def foreignAddress : InitialRegistration :=
  { merchant with establishment := { merchant.establishment with domesticAddress := .no } }

def addressOpen : InitialRegistration :=
  { merchant with establishment := { merchant.establishment with domesticAddress := .unknown } }

private def atCourt (application : CommercialRegisterFiling.RegisterApplication) (court : String) :
    CommercialRegisterFiling.RegisterApplication :=
  let register := application.filing.register
  { application with filing := { application.filing with
      register := { register with collection := { register.collection with keeper := court } } } }

def standard : Filing :=
  ⟨merchant.firm.operation.business,merchant.establishment.competentCourt,merchant.firm.name,
    merchant.establishment.place,merchant.establishment.address,
    atCourt CommercialRegisterFiling.Examples.standard merchant.establishment.competentCourt⟩

def wrongCourt : Filing := { standard with court := "Amtsgericht Dresden" }
def routedElsewhere : Filing :=
  { standard with application := atCourt standard.application wrongCourt.court }

def legalName : Filing := { standard with firm := merchant.firm.operation.business.operator }
def missingFirm : Filing := { standard with firm := "" }
def missingPlace : Filing := { standard with place := "" }
def wrongPlace : Filing := { standard with place := "Dresden" }
def missingAddress : Filing := { standard with address := "" }
def wrongAddress : Filing := { standard with address := "Nordstraße 2, 04105 Leipzig" }

def differentBusiness : Filing :=
  { standard with business := { standard.business with id := "Anderes Handelsgeschäft" } }

def paper : Filing := { standard with application := atCourt CommercialRegisterFiling.Examples.writtenOnly standard.court }
def unsigned : Filing := { standard with application := atCourt CommercialRegisterFiling.Examples.ordinarySignature standard.court }
def video : Filing := { standard with application := atCourt CommercialRegisterFiling.Examples.video standard.court }
def later : Filing :=
  let app := standard.application
  { standard with application := { app with filing := { app.filing with acted := .occurred ⟨date("2026-12-11"),0⟩ } } }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem statutory_duty_depends_on_merchant_status_independently_of_the_application :
    merchant.duty.established ∧ noFirmEvidence.duty.established ∧
    electiveBeforeEntry.duty.established false ∧
    !(openMerchant.duty.established || openMerchant.duty.established false) := by decide

theorem competent_court_is_for_the_identified_establishment :
    (standard.correctCourt merchant).established ∧ (wrongCourt.correctCourt merchant).established false ∧
    (differentBusiness.correctCourt merchant).established false ∧
    (routedElsewhere.correctCourt merchant).established false := by decide

theorem reports_the_firm_place_and_exact_domestic_address_separately :
    (standard.correctFirm merchant).established ∧ (standard.correctPlace merchant).established ∧
    (standard.correctAddress merchant).established ∧ (missingFirm.correctFirm merchant).established false ∧
    (legalName.correctFirm merchant).established false ∧ (missingPlace.correctPlace merchant).established false ∧
    (wrongPlace.correctPlace merchant).established false ∧ (missingAddress.correctAddress merchant).established false ∧
    (wrongAddress.correctAddress merchant).established false ∧ (standard.correctAddress foreignAddress).established false ∧
    !((standard.correctAddress addressOpen).established || (standard.correctAddress addressOpen).established false) := by decide

theorem filing_satisfies_the_duty_only_on_timely_valid_receipt_with_required_details :
    (standard.fulfilled merchant).established ∧ (video.fulfilled merchant).established ∧
    (paper.fulfilled merchant).established false ∧ (unsigned.fulfilled merchant).established false ∧
    (later.fulfilled merchant).established false ∧ (wrongCourt.fulfilled merchant).established false ∧
    (missingAddress.fulfilled merchant).established false := by decide

private def row (id details : String) (r : InitialRegistration) (f : Option Filing) : BGB.PackageCase :=
  let operation := r.firm.operation
  let assessment : CompanyRegister.Assessment := ⟨operation.business.operator,operation.atTime,operation.pinnedVersionApplies⟩
  let fulfills := f.map (·.fulfilled r) |>.getD .bottom
  let findings := [
    assessment.finding dutySource [dutySource] "Der Kaufmann ist zur Anmeldung zur Eintragung verpflichtet" r.duty,
    assessment.finding (dutySource ++ ".fulfilled") [dutySource]
      "Die Anmeldepflicht ist am Prüfzeitpunkt formgerecht erfüllt" fulfills]
  let filingFindings := f.toList.flatMap fun filed => [
    assessment.finding courtSource [courtSource] "Die Anmeldung ist an das zuständige Registergericht gerichtet" (filed.correctCourt r),
    assessment.finding firmSource [firmSource] "Die Anmeldung bezeichnet die Firma des Kaufmanns" (filed.correctFirm r),
    assessment.finding placeSource [placeSource] "Die Anmeldung bezeichnet den Ort der Handelsniederlassung" (filed.correctPlace r),
    assessment.finding addressSource [addressSource] "Die Anmeldung enthält die inländische Geschäftsanschrift" (filed.correctAddress r)]
  ⟨"hgb-initial-firm-registration-" ++ id,details,findings ++ filingFindings,operation.atTime.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "standard" "Ein bereits kraft Betriebsstellung bestehender Kaufmann meldet seine Firma mit Ort und inländischer Geschäftsanschrift an." merchant (some standard),
  row "application-absent" "Ein Kaufmann hat noch keine Anmeldung zur Eintragung eingereicht." merchant none,
  row "optional-before-entry" "Ein Kleingewerbe hat sein Wahlrecht nach § 2 HGB noch nicht ausgeübt." electiveBeforeEntry none,
  row "merchant-status-open" "Die Kaufmannseigenschaft des Unternehmensträgers ist noch offen." openMerchant none,
  row "firm-evidence-open" "Der Kaufmann meldet an, die rechtliche Zuordnung der angegebenen Bezeichnung als Firma ist ungeklärt." noFirmEvidence (some standard),
  row "wrong-court" "Die Anmeldung geht bei einem anderen Registergericht ein." merchant (some wrongCourt),
  row "other-business" "Die Anmeldung betrifft ein anderes Handelsgeschäft des Kaufmanns." merchant (some differentBusiness),
  row "name-absent" "Die Anmeldung enthält keine Firma." merchant (some missingFirm),
  row "civil-name-only" "Die Anmeldung nennt statt der geführten Firma lediglich den bürgerlichen Namen des Inhabers." merchant (some legalName),
  row "place-absent" "Der Ort der Niederlassung fehlt im vorgesehenen Feld." merchant (some missingPlace),
  row "different-place" "Die Anmeldung bezeichnet einen anderen Ort als den der Handelsniederlassung." merchant (some wrongPlace),
  row "address-absent" "Die Anmeldung enthält den Ort, die genaue Geschäftsanschrift fehlt." merchant (some missingAddress),
  row "address-mismatch" "Die Anmeldung gibt eine andere Hausnummer an." merchant (some wrongAddress),
  row "foreign-address" "Die angegebene Geschäftsanschrift liegt im Ausland." foreignAddress (some standard),
  row "address-country-open" "Ob die angegebene Geschäftsanschrift im Inland liegt, ist offen." addressOpen (some standard),
  row "paper-only" "Die öffentliche Beglaubigung liegt vor, das Gericht erhält die Anmeldung nur auf Papier." merchant (some paper),
  row "ordinary-signature" "Die Anmeldung geht elektronisch mit einfacher Unterschrift ein." merchant (some unsigned),
  row "official-video" "Die Anmeldung geht nach ordnungsgemäßer Videobeglaubigung elektronisch ein." merchant (some video),
  row "future-filing" "Der elektronisch beglaubigte Antrag geht erst nach dem Prüfzeitpunkt ein." merchant (some later)
]

end Examples

def package : BGB.Package :=
  ⟨"initial-firm-registration","Anmeldung der Handelsfirma zur Eintragung nach § 29 HGB",Examples.cases⟩

end GermanLegalLean.HGB.InitialFirmRegistration
