import GermanLegalLean.Statutes.HGB.EmployeeCommission
import GermanLegalLean.Statutes.HGB.CommercialEmployeeTermsCases

namespace GermanLegalLean.HGB.EmployeeCommission
namespace Examples

def base : Arrangement := ⟨CommercialEmployeeTerms.Examples.employee,.yes,.brokeredTransactions⟩
def brokered : Transaction := ⟨base,.yes,.yes,.no,.yes,.no,.no,.no,.no,.no⟩
def collectiveBonus : Transaction := { brokered with arrangement := { base with basis := .companyTurnoverOnly } }
def scopeOpen : Transaction := { brokered with arrangement := { base with basis := .unresolved } }
def noPromise : Transaction := { brokered with arrangement := { base with agreed := .no } }
def conclusion : Transaction := { brokered with arrangement := { base with basis := .concludedTransactions } }
def repeatOrder : Transaction :=
  { brokered with attributableToEmployee := .no, repeatFromRecruitedCustomerSameKind := .yes }
def otherCustomer : Transaction := { brokered with attributableToEmployee := .no }
def predecessor : Transaction := { repeatOrder with precedingEmployeeHasExclusiveEntitlement := .yes }
def later : Transaction :=
  { brokered with
    concludedDuringEmployment := .no
    concludedAfterEmployment := .yes
    mediatedOrPredominantlyPrepared := .yes
    timelyAfterEnd := .yes }
def offerBeforeEnd : Transaction :=
  { later with mediatedOrPredominantlyPrepared := .no, timelyAfterEnd := .no, coveredOfferReceivedBeforeEnd := .yes }
def late : Transaction := { later with timelyAfterEnd := .no }
def timingOpen : Transaction := { later with timelyAfterEnd := .unknown }

theorem referral_requires_an_agreement_for_employee_transactions :
    brokered.arrangement.qualifies.established ∧ conclusion.arrangement.qualifies.established ∧
    collectiveBonus.arrangement.qualifies.established false ∧ noPromise.arrangement.qualifies.established false ∧
    !(scopeOpen.arrangement.qualifies.established || scopeOpen.arrangement.qualifies.established false) := by decide

theorem referral_includes_only_enumerated_provisions :
    (base.refers .entitlementDuringContract).established ∧ (base.refers .entitlementAfterContract).established ∧
    (base.refers .accrualAndMaturity).established ∧ (base.refers .amount).established ∧
    (base.refers .accounting).established ∧ (base.refers .assignedTerritory).established false ∧
    (base.refers .collectionCommission).established false ∧
    (collectiveBonus.arrangement.refers .accounting).established false := by decide

theorem in_service_and_later_transactions_apply_different_criteria :
    repeatOrder.qualifiesDuring.established ∧ predecessor.qualifiesDuring.established false ∧
    otherCustomer.qualifiesDuring.established false ∧ later.qualifiesAfter.established ∧
    offerBeforeEnd.qualifiesAfter.established ∧ late.qualifiesAfter.established false := by decide

private def row (id details : String) (t : Transaction) (provision : Provision) : BGB.PackageCase :=
  let r := t.arrangement.employee
  let a : CompanyRegister.Assessment := ⟨r.employee,r.operation.atTime,r.operation.pinnedVersionApplies⟩
  ⟨"hgb-employee-commission-" ++ id,details,[
    a.finding agreementSource [agreementSource] "Geschäftsbezogene Provisionsabrede für den Handlungsgehilfen"
      t.arrangement.qualifies,
    a.finding referralSource [agreementSource,referralSource] "§ 65 verweist auf die geprüfte Provisionsregel"
      (t.arrangement.refers provision),
    a.finding "concluded-during" [referralSource] "Die Voraussetzungen des § 87 Abs. 1 für den geprüften Anteil liegen vor"
      t.qualifiesDuring,
    a.finding "concluded-after" [referralSource] "Die Voraussetzungen des § 87 Abs. 3 Satz 1 liegen vor"
      t.qualifiesAfter
  ],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "brokered" "Für selbst vermittelte Geschäfte ist Provision vereinbart." brokered .entitlementDuringContract,
  row "concluded" "Für selbst abgeschlossene Geschäfte ist Provision vereinbart." conclusion .amount,
  row "collective-bonus" "Der Bonus richtet sich allein nach dem gesamten Unternehmensumsatz." collectiveBonus .accounting,
  row "no-promise" "Eine geschäftsbezogene Vergütung wurde besprochen, aber nicht vereinbart." noPromise .accrualAndMaturity,
  row "agreement-open" "Es ist ungeklärt, ob die Abrede ein vom Gehilfen abgeschlossenes oder vermitteltes Geschäft voraussetzt." scopeOpen .accounting,
  row "territory-only" "Der Gehilfe beansprucht einen Anspruch allein für einen zugewiesenen Bezirk." otherCustomer .assignedTerritory,
  row "collection-only" "Der Gehilfe beansprucht aufgrund der Geldeinziehung eine Inkassoprovision." brokered .collectionCommission,
  row "repeat-order" "Ein bereits geworbener Kunde bestellt dieselbe Art von Waren erneut." repeatOrder .entitlementDuringContract,
  row "preceding-entitlement" "Die Provision steht für den geprüften Anteil einer ausgeschiedenen Person zu." predecessor .entitlementDuringContract,
  row "later-contract" "Das überwiegend vorbereitete Geschäft wird in angemessener Frist nach dem Ausscheiden abgeschlossen." later .entitlementAfterContract,
  row "earlier-offer" "Das qualifizierende Angebot des Dritten ging dem Prinzipal vor Dienstende zu." offerBeforeEnd .entitlementAfterContract,
  row "later-out-of-time" "Der Abschluss erfolgt verspätet. Ein rechtzeitig zugegangenes Drittangebot fehlt." late .entitlementAfterContract,
  row "timing-open" "Ob der Abschluss noch innerhalb angemessener Frist nach Dienstende liegt, ist ungeklärt." timingOpen .entitlementAfterContract
]

end Examples

def package : BGB.Package :=
  ⟨"employee-commission","Provisionsabrede beim Handlungsgehilfen nach § 65 HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeCommission
