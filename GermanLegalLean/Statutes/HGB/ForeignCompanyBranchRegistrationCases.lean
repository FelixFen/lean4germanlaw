import GermanLegalLean.Statutes.HGB.ForeignCompanyBranchRegistration
import GermanLegalLean.Statutes.HGB.DomesticBranchRegistrationCases

namespace GermanLegalLean.HGB.ForeignCompanyBranchRegistration.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)

def review : Assessment :=
  { DomesticBranchRegistration.Examples.review with subject := "Handelsregister · inländische Zweigstelle eines Auslandsunternehmens" }

def court := DomesticBranchRegistration.Examples.branchForum

def merchant : ForeignHeadOffice :=
  ⟨review,"Inhaber A","Zweigstelle A",.individualMerchant,"CH",some court,.yes,.no,.yes,.yes⟩
def company : ForeignHeadOffice :=
  { merchant with kind := .otherTradingCompany, homeCountry := "AT", companySeatAbroad := .yes, mainOfficeAbroad := .no }
def legalPerson : ForeignHeadOffice := { merchant with kind := .otherLegalPerson }
def jointStock : ForeignHeadOffice := { company with kind := .stockCorporation }
def limitedByShares : ForeignHeadOffice := { company with kind := .partnershipLimitedByShares }
def limitedLiability : ForeignHeadOffice := { company with kind := .limitedLiabilityCompany }
def localCompany : ForeignHeadOffice := { company with companySeatAbroad := .no }

def application : BranchProcess := ⟨merchant,.application,court.court,.yes⟩
def companyFiling : BranchProcess := ⟨company,.filing,court.court,.yes⟩
def entry : BranchProcess := ⟨legalPerson,.entry,court.court,.yes⟩
def wrongCourt : BranchProcess := { application with actorCourt := "Gericht des ausländischen Sitzes" }
def unknownDistrict : BranchProcess := { application with branch := { merchant with districtForum := none } }
def domesticSeat : BranchProcess := { companyFiling with branch := localCompany }
def foreignBranch : BranchProcess := { application with branch := { merchant with domesticBranchEstablished := .no } }

def info : EstablishmentRecord := ⟨entry,DomesticBranchRegistration.Examples.details,.yes⟩
def noPlace : EstablishmentRecord := { info with details := { info.details with location := "" } }
def otherCountryAddress : EstablishmentRecord := { info with details := { info.details with domesticServiceAddress := .no } }
def noAddressProof : EstablishmentRecord := { info with details := { info.details with domesticServiceAddress := .unknown } }
def noSuffix : EstablishmentRecord := { info with details := { info.details with nameSuffix := none, suffixReported := .no } }
def missingNamedSuffix : EstablishmentRecord := { info with details := { info.details with suffixReported := .no } }

def corresponding : CorrespondingRules := ⟨companyFiling,"Dokument bei der Hauptniederlassung",.yes,.no⟩
def publication : CorrespondingRules :=
  { corresponding with process := { companyFiling with operation := .publication }, ruleForHeadOffice := "Bekanntmachung" }
def change : CorrespondingRules :=
  { corresponding with process := { companyFiling with operation := .changedFact }, ruleForHeadOffice := "Eintragung späterer Änderungen" }
def deviation : CorrespondingRules := { corresponding with foreignLawRequiresDeviation := .yes }
def deviationOpen : CorrespondingRules := { corresponding with foreignLawRequiresDeviation := .unknown }
def noCorrespondence : CorrespondingRules := { corresponding with correspondsToBranchOperation := .no }
def stockRules : CorrespondingRules := { corresponding with process := { companyFiling with branch := jointStock } }
def sharePartnershipRules : CorrespondingRules := { corresponding with process := { companyFiling with branch := limitedByShares } }
def limitedRules : CorrespondingRules := { corresponding with process := { companyFiling with branch := limitedLiability } }

set_option maxRecDepth 8192

theorem venue_depends_on_the_domestic_branch_and_the_correct_foreign_location :
    application.venue.established ∧ companyFiling.venue.established ∧ entry.venue.established ∧
    wrongCourt.venue.established false ∧ domesticSeat.venue.established false ∧ foreignBranch.venue.established false ∧
    !(unknownDistrict.venue.established || unknownDistrict.venue.established false) := by decide

theorem the_establishment_entry_records_domestic_address_and_any_existing_suffix :
    info.locationAndAddress.established ∧ info.recordsSuffix.established ∧ noSuffix.recordsSuffix.established ∧
    noPlace.locationAndAddress.established false ∧ otherCountryAddress.locationAndAddress.established false ∧
    missingNamedSuffix.recordsSuffix.established false ∧ !noAddressProof.locationAndAddress.established := by decide

theorem corresponding_rules_leave_room_for_necessary_foreign_law_deviations_and_special_company_forms :
    corresponding.applies.established ∧ publication.applies.established ∧ change.applies.established ∧
    deviation.applies.established false ∧ deviation.requiresDeviation.established ∧ corresponding.requiresDeviation.established false ∧
    !(deviationOpen.applies.established || deviationOpen.applies.established false) ∧ noCorrespondence.applies.established false ∧
    stockRules.applies.established false ∧ sharePartnershipRules.applies.established false ∧ limitedRules.applies.established false ∧
    jointStock.specialCapitalCompany.established ∧ limitedByShares.specialCapitalCompany.established ∧ limitedLiability.specialCapitalCompany.established := by decide

private def caseRow (id details : String) (answers : List (Branch String)) : PackageCase :=
  ⟨"hgb-foreign-head-" ++ id,details,answers,review.asOf.tick?,[],[]⟩

private def venueCase (id text : String) (p : BranchProcess) : PackageCase :=
  caseRow id text [review.finding "domestic-branch-court" [venueSource]
    "Die Anmeldung, Einreichung oder Eintragung erfolgt beim Gericht der inländischen Zweigniederlassung" p.venue]

private def recordCase (id text : String) (r : EstablishmentRecord) : PackageCase :=
  caseRow id text [
    review.finding "branch-location-and-address" [addressSource] "Die Eintragung nennt Ort und inländische Geschäftsanschrift" r.locationAndAddress,
    review.finding "branch-suffix" [suffixSource] "Die Eintragung gibt den tatsächlich verwendeten Firmenzusatz gegebenenfalls an" r.recordsSuffix]

private def ruleCase (id text : String) (r : CorrespondingRules) : PackageCase :=
  caseRow id text [
    review.finding "head-office-rule-corresponds" [correspondingSource]
      "Die Vorschrift für die Hauptniederlassung oder den Gesellschaftssitz ist sinngemäß anwendbar" r.applies,
    review.finding "excluded-capital-company-forms" [specialisedSource]
      "Die Gesellschaftsform ist von der allgemeinen entsprechenden Anwendung nach Abs. 3 ausgenommen" r.process.branch.specialCapitalCompany,
    review.finding "foreign-law-deviation" [deviationSource]
      "Ausländisches Recht erfordert eine Abweichung für diese sinngemäße Anwendung" r.requiresDeviation]

def cases : List PackageCase := [
  venueCase "foreign-merchant" "Ein Einzelkaufmann mit Hauptniederlassung in der Schweiz meldet die deutsche Zweigniederlassung am Ort der Zweigniederlassung an." application,
  venueCase "foreign-trading-company" "Eine Handelsgesellschaft mit Sitz in Österreich reicht die Unterlage beim Gericht der deutschen Zweigniederlassung ein." companyFiling,
  venueCase "foreign-legal-person" "Die inländische Zweigniederlassung einer juristischen Person wird im zuständigen Gerichtsbezirk eingetragen." entry,
  venueCase "wrong-court" "Die Anmeldung geht nur beim Gericht am ausländischen Sitz ein." wrongCourt,
  venueCase "district-open" "Der Bezirk der inländischen Zweigniederlassung ist noch ungeklärt." unknownDistrict,
  venueCase "domestic-seat" "Eine Handelsgesellschaft mit inländischem Sitz nutzt den Anmeldeweg nach § 13d." domesticSeat,
  venueCase "foreign-branch" "Die bezeichnete Zweigniederlassung besteht außerhalb Deutschlands." foreignBranch,
  recordCase "location-and-address" "Die Errichtungseintragung nennt den Ort, die inländische Geschäftsanschrift und den verwendeten Zusatz." info,
  recordCase "place-missing" "Die Eintragung enthält die Geschäftsanschrift, aber keinen Ort." noPlace,
  recordCase "foreign-address" "Die als Geschäftsanschrift angegebene Adresse liegt außerhalb Deutschlands." otherCountryAddress,
  recordCase "address-open" "Die Zuordnung der inländischen Geschäftsanschrift zur Zweigniederlassung ist ungeklärt." noAddressProof,
  recordCase "no-suffix" "Die Zweigniederlassung führt die Firma ohne Zusatz." noSuffix,
  recordCase "omitted-suffix" "Der Firma wurde ein Zusatz beigefügt. Die Eintragung lässt ihn aus." missingNamedSuffix,
  ruleCase "corresponding-filing" "Für die Einreichung ist eine entsprechende Hauptniederlassungsregel ermittelt." corresponding,
  ruleCase "corresponding-publication" "Die Bekanntmachung der eingetragenen Tatsache folgt der entsprechenden Sitzregel." publication,
  ruleCase "corresponding-change" "Die spätere Änderung einer einzutragenden Tatsache wird nach der entsprechenden Regel behandelt." change,
  ruleCase "foreign-law-requires-deviation" "Für die konkret geprüfte Angelegenheit macht das maßgebliche ausländische Recht eine Abweichung nötig." deviation,
  ruleCase "foreign-law-open" "Ob das ausländische Recht eine Abweichung erfordert, ist offen." deviationOpen,
  ruleCase "rule-unrelated" "Die bezeichnete Hauptniederlassungsregel betrifft eine andere Angelegenheit." noCorrespondence,
  ruleCase "stock-corporation" "Die Zweigniederlassung ist einer ausländischen Aktiengesellschaft zugeordnet." stockRules,
  ruleCase "partnership-limited-by-shares" "Die Zweigniederlassung ist einer ausländischen Kommanditgesellschaft auf Aktien zugeordnet." sharePartnershipRules,
  ruleCase "limited-liability-company" "Die Zweigniederlassung ist einer ausländischen Gesellschaft mit beschränkter Haftung zugeordnet." limitedRules
]

end GermanLegalLean.HGB.ForeignCompanyBranchRegistration.Examples

namespace GermanLegalLean.HGB.ForeignCompanyBranchRegistration

def package : BGB.Package :=
  ⟨"foreign-company-branch-registration","Inländische Zweigniederlassung eines Auslandsunternehmens nach § 13d HGB",Examples.cases⟩

end GermanLegalLean.HGB.ForeignCompanyBranchRegistration
