import GermanLegalLean.Statutes.HGB.OptionalPartnershipRegistration
import GermanLegalLean.Statutes.HGB.GeneralPartnershipRegistrationCases

namespace GermanLegalLean.HGB.OptionalPartnershipRegistration
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def registration := GeneralPartnershipRegistration.Examples.direct
def directApplication := GeneralPartnershipRegistration.Examples.application
def transferRegistration := GeneralPartnershipRegistration.Examples.transferReview
def receivedTransfer := GeneralPartnershipRegistration.Examples.transferred
def smallBusiness := { registration.company.business with requiresCommercialOrganisation := .no }
def smallCompany := { registration.company with business := smallBusiness }
def unregisteredSmall := { smallCompany with commercialRegisterEntry := .absent }
def nonTradeCompany := { smallCompany with purposeIsTrade := .no }
def small : Review := ⟨smallCompany,.no,.no,.no⟩
def smallBeforeEntry : Review := { small with company := unregisteredSmall }
def large : Review := { small with company := registration.company }
def assets : Review := ⟨nonTradeCompany,.yes,.no,.no⟩
def notOwnAssets : Review := { assets with solelyManagesOwnAssets := .no }
def profession : Review := ⟨nonTradeCompany,.no,.yes,.yes⟩
def barredProfession : Review := { profession with applicableProfessionalLawPermits := .no }
def permissionOpen : Review := { profession with applicableProfessionalLawPermits := .unknown }
def differentScope : Review := { profession with jointLiberalProfession := .no }
def registrationNotYetEffective := { nonTradeCompany with commercialRegisterEntry := .absent }
def professionalBeforeEntry : Review := { profession with company := registrationNotYetEffective }
def incompleteForm := { directApplication with contents := GeneralPartnershipRegistration.Examples.noAssurance }
def wrongProcedure := GeneralPartnershipRegistration.Examples.badSource

def exit : ExitReview :=
  ⟨small,.statusChange,.no,.yes,.occurred ⟨date("2026-03-01"),0⟩,.occurred ⟨date("2026-03-02"),0⟩,
    "AG Köln (GsR)","AG Köln (GsR)",.occurred ⟨date("2026-03-03"),0⟩⟩
def deletion : ExitReview := { exit with route := .simpleRemoval }
def tradeGrew : ExitReview := { exit with currentCommercialTrade := .yes }
def tradeOpen : ExitReview := { exit with currentCommercialTrade := .unknown }
def noApplication : ExitReview := { exit with applicationAtCommercialCourt := .no }
def earlyReferral : ExitReview := { exit with referredToCivilCourt := exit.applicationReceived }
def wrongCourt : ExitReview := { exit with otherCourt := "Ein anderes Amtsgericht" }
def beforeOhgEntry : ExitReview := { exit with review := smallBeforeEntry }
def entryDay : Moment := ⟨date("2026-03-04"),0⟩
def civilEntry : Observation := .occurred entryDay
def updated : Observation := .occurred ⟨date("2026-03-05"),0⟩
def refused : Observation := .occurred ⟨date("2026-03-09"),0⟩
def sameDay : ExitReview := { exit with referredToCivilCourt := exit.notationForGbrAt }

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem small_trade_and_own_asset_management_require_entry_for_ohg_status :
    small.ohgBySmallTradeOrAssets.established ∧ assets.ohgBySmallTradeOrAssets.established ∧
    smallBeforeEntry.ohgBySmallTradeOrAssets.established false ∧
    notOwnAssets.ohgBySmallTradeOrAssets.established false ∧ large.ohgBySmallTradeOrAssets.established false := by decide

theorem professional_entities_need_qualifying_joint_activity_permission_and_entry :
    profession.ohgByProfession.established ∧ barredProfession.ohgByProfession.established false ∧
    differentScope.ohgByProfession.established false ∧ professionalBeforeEntry.ohgByProfession.established false ∧
    !(permissionOpen.ohgByProfession.established || permissionOpen.ohgByProfession.established false) := by decide

theorem voluntary_entry_uses_the_same_ohg_routes :
    smallBeforeEntry.mayElectRegistration.established ∧ assets.mayElectRegistration.established ∧
    large.mayElectRegistration.established false ∧
    (smallBeforeEntry.optionalDirectApplication registration directApplication).established ∧
    (smallBeforeEntry.optionalDirectApplication registration incompleteForm).established false ∧
    (smallBeforeEntry.optionalStatusApplication transferRegistration receivedTransfer).established ∧
    (smallBeforeEntry.optionalStatusApplication transferRegistration wrongProcedure).established false := by decide

theorem registered_company_only_continues_as_gbr_by_status_change_without_trade :
    small.mustUseStatusChange.established ∧ beforeOhgEntry.review.mustUseStatusChange.established false ∧
    exit.originMayRecord.established ∧ deletion.originMayRecord.established false ∧ tradeGrew.originMayRecord.established false ∧
    noApplication.originMayRecord.established false ∧ beforeOhgEntry.originMayRecord.established false ∧
    !(tradeOpen.originMayRecord.established || tradeOpen.originMayRecord.established false) := by decide

theorem analogous_procedure_checks_referral_update_and_removal_of_notation :
    exit.refersToCivilCourt.established ∧ wrongCourt.refersToCivilCourt.established false ∧ earlyReferral.refersToCivilCourt.established false ∧
    (exit.conditionNotationComplies civilEntry .yes).established ∧ (exit.conditionNotationComplies civilEntry .no).established false ∧
    (sameDay.conditionNotationComplies sameDay.notationForGbrAt .no).established ∧
    (exit.recordedCivilEntryDate civilEntry entryDay updated).established ∧
    (exit.recordedCivilEntryDate civilEntry ⟨date("2026-03-05"),0⟩ updated).established false ∧
    (exit.removeNotationRequired .absent refused).established ∧
    (exit.removeNotationRequired .absent .absent).established false := by decide

private def row (id details : String) (r : Review) (x : ExitReview := exit)
    (marker : Evidence := .yes) : BGB.PackageCase :=
  let check := r.company.assessment
  ⟨"hgb-optional-partnership-registration-" ++ id,details,[
    check.finding businessSource [businessSource] "Die kleingewerbliche oder eigenvermögensverwaltende Gesellschaft ist kraft Eintragung OHG"
      r.ohgBySmallTradeOrAssets,
    check.finding professionSource [professionSource] "Die freiberufliche Gesellschaft ist kraft berufsrechtlich zulässiger Eintragung OHG"
      r.ohgByProfession,
    check.finding electionSource [electionSource] "Die Gesellschaft darf die Eintragung als OHG wählen" r.mayElectRegistration,
    check.finding onlyStatusChangeSource [onlyStatusChangeSource] "Die Fortsetzung als GbR setzt den Statuswechsel voraus" x.review.mustUseStatusChange,
    check.finding exitSource [exitSource] "Das Handelsregistergericht kann die Fortsetzung als GbR eintragen" x.originMayRecord,
    check.finding procedureSource [procedureSource] "Das Verfahren und der Vermerk entsprechen der Statuswechselregelung"
      (x.conditionNotationComplies civilEntry marker)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "small-trade" "Das Kleingewerbe wurde freiwillig als OHG eingetragen." small,
  row "small-trade-before-entry" "Die kleingewerbliche Gesellschaft kann sich eintragen lassen. Die Eintragung steht aus." smallBeforeEntry beforeOhgEntry,
  row "requires-commercial-organisation" "Der Gesellschaftszweck betrifft ein Handelsgewerbe nach § 1 Abs. 2 HGB." large tradeGrew,
  row "own-assets" "Die Gesellschaft verwaltet ausschließlich eigenes Vermögen und wurde als OHG eingetragen." assets,
  row "third-party-assets" "Die Gesellschaft verwaltet auch Vermögen Dritter. Ein anderer Eintragungsgrund ist nicht festgestellt." notOwnAssets,
  row "professional" "Die Gesellschafter üben gemeinsam einen freien Beruf aus. Das Berufsrecht erlaubt ihre Eintragung als OHG." profession,
  row "professional-law-bars-entry" "Das anwendbare Berufsrecht schließt die Eintragung als OHG aus." barredProfession,
  row "professional-law-open" "Die berufsrechtliche Zulässigkeit der Eintragung ist ungeklärt." permissionOpen,
  row "no-joint-profession" "Die gemeinsame Ausübung eines freien Berufs ist nicht Gesellschaftszweck." differentScope,
  row "professional-before-entry" "Die berufsrechtlich zulässige Eintragung ist noch nicht erfolgt." professionalBeforeEntry,
  row "simple-removal" "Die Gesellschaft möchte zur GbR werden und beantragt allein die Löschung im Handelsregister." small deletion,
  row "subsequent-commercial-trade" "Vor dem Wechsel zur GbR ist der Betrieb zum Handelsgewerbe angewachsen." small tradeGrew,
  row "commercial-trade-open" "Ob inzwischen ein Handelsgewerbe vorliegt, ist ungeklärt." small tradeOpen,
  row "application-missing" "Beim bisherigen Registergericht liegt keine wirksame Anmeldung zur Fortsetzung als GbR vor." small noApplication,
  row "wrong-destination" "Die Abgabe erfolgt an ein unzuständiges Gesellschaftsregistergericht." small wrongCourt,
  row "premature-referral" "Das Verfahren wird vor Eintragung des Vermerks abgegeben." small earlyReferral,
  row "missing-conditional-notation" "Die Eintragungen liegen an verschiedenen Tagen. Der Wirksamkeitsvermerk fehlt." small exit .no
]

end Examples

def package : BGB.Package :=
  ⟨"optional-partnership-registration","Freiwillige OHG-Eintragung und Fortsetzung als GbR nach § 107 HGB",Examples.cases⟩

end GermanLegalLean.HGB.OptionalPartnershipRegistration
