import GermanLegalLean.Statutes.HGB.Books238

namespace GermanLegalLean.HGB.Books238
namespace Examples

def merchant : Merchant := ⟨CommercialBusiness.Examples.establishedTrade,.ordinary,.no⟩
def exempt : Merchant := { merchant with exemptUnder241a := .yes }
def scopeOpen : Merchant := { merchant with exemptUnder241a := .unknown }
def nonmerchant : Merchant := { merchant with status := .excluded }
def books : Books := ⟨"Betrieb H1",.yes,.yes,.yes,.yes,.yes,.yes,.yes⟩
def noTransactionList : Books := { books with commercialTransactionsDiscernible := .no }
def overviewTooSlow : Books := { books with achievableInReasonableTime := .no }
def expertViewOpen : Books := { books with qualifiedReviewerCanUnderstandFinancialPosition := .unknown }
def trace : TransactionTrace := ⟨"Einkauf 1","Betrieb H1",.yes,.yes⟩
def lostOrigin : TransactionTrace := { trace with originTraceable := .no }
def unclearMovement : TransactionTrace := { trace with processingTraceable := .unknown }
def letter : Letter := ⟨"Handelsbrief 1","Betrieb H1",.yes,.occurred ⟨date("2026-09-11"),0⟩,.yes,.yes⟩
def draft : Letter := { letter with dispatched := .absent }
def wrongWording : Letter := { letter with reproducesOriginalWording := .no }
def wordingOpen : Letter := { letter with reproducesOriginalWording := .unknown }
def otherCompany : Letter := { letter with sentForBusiness := "Andere Gesellschaft" }

theorem books_required_for_nonexempt_merchants_and_reveal_transactions :
    (books.complies merchant).established ∧ (noTransactionList.complies merchant).established false ∧
    (books.complies exempt).established false ∧ (books.complies nonmerchant).established false ∧
    !((books.complies scopeOpen).established || (books.complies scopeOpen).established false) := by decide

theorem expert_overview_and_trace_require_distinct_facts :
    (books.expertOverview merchant).established ∧ (overviewTooSlow.expertOverview merchant).established false ∧
    (trace.complies merchant).established ∧ (lostOrigin.complies merchant).established false ∧
    !((unclearMovement.complies merchant).established || (unclearMovement.complies merchant).established false) := by decide

theorem dispatched_business_letter_requires_copy_with_original_wording :
    (letter.retentionComplies merchant).established ∧ (draft.copyOwed merchant).established false ∧
    (wrongWording.copyOwed merchant).established ∧ (wrongWording.retentionComplies merchant).established false ∧
    (otherCompany.copyOwed merchant).established false := by decide

theorem independentCountercheck :
    (books.complies merchant).established ∧ (lostOrigin.complies merchant).established false ∧
    (wrongWording.retentionComplies merchant).established false := by decide

private def row (id description : String) (m : Merchant) (b : Books := books)
    (t : TransactionTrace := trace) (l : Letter := letter) : BGB.PackageCase :=
  let check := m.assessment
  ⟨"hgb-books-238-" ++ id,description,[
    check.finding dutySource [dutySource] "Ordnungsmäßige Bücher legen Geschäfte und Vermögenslage offen" (b.complies m),
    check.finding overviewSource [overviewSource] "Ein sachverständiger Dritter erhält einen Überblick in angemessener Zeit" (b.expertOverview m),
    check.finding traceSource [traceSource] "Der Geschäftsvorfall ist in Entstehung und Abwicklung nachvollziehbar" (t.complies m),
    check.finding lettersSource [lettersSource] "Die zurückbehaltene Wiedergabe entspricht dem abgesandten Handelsbrief" (l.retentionComplies m)],
    check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "regular" "Der Kaufmann führt ordnungsmäßige Bücher und archiviert den unveränderten Wortlaut des abgesandten Handelsbriefs." merchant,
  row "exempt" "Der Einzelkaufmann ist nach § 241a befreit." exempt,
  row "exemption-open" "Die Voraussetzungen einer Befreiung sind ungeklärt." scopeOpen,
  row "nonmerchant" "Der Betrieb wird von keinem Kaufmann geführt." nonmerchant,
  row "transaction-list-missing" "Die Bücher legen die Handelsgeschäfte nicht offen." merchant (b := noTransactionList),
  row "overview-too-slow" "Ein sachverständiger Dritter kann sich nur mit unverhältnismäßigem Zeitaufwand einen Überblick verschaffen." merchant (b := overviewTooSlow),
  row "expert-view-open" "Ob ein sachverständiger Dritter die Vermögenslage den Aufzeichnungen entnehmen kann, steht nicht fest." merchant (b := expertViewOpen),
  row "trace-origin-missing" "Die Entstehung eines konkret geprüften Einkaufs ist nicht nachvollziehbar." merchant (t := lostOrigin),
  row "trace-processing-open" "Die Abwicklung des Einkaufs ist ungeklärt." merchant (t := unclearMovement),
  row "outgoing-letter-draft" "Das Schreiben liegt nur als Entwurf vor." merchant (l := draft),
  row "copy-wording-changed" "Der archivierte Text enthält eine Abweichung vom versandten Handelsbrief." merchant (l := wrongWording),
  row "copy-wording-open" "Die Übereinstimmung der Wiedergabe mit dem versandten Text ist ungeklärt." merchant (l := wordingOpen),
  row "different-business" "Der Brief gehört einem anderen Betrieb." merchant (l := otherCompany)
]

end Examples

def package : BGB.Package :=
  ⟨"books-238","Kaufmännische Buchführung und Wiedergabe abgesandter Handelsbriefe nach § 238 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Books238
