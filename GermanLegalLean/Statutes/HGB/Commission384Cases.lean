import GermanLegalLean.Statutes.HGB.Commission384
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission384
namespace Examples

def commission := Commission383.Examples.contract
def execution : Execution :=
  ⟨commission,"Verkauf V1","Dritt-GmbH",.occurred ⟨date("2026-06-02"),0⟩,.yes,.yes,.yes,.yes,.yes,.yes⟩
def notice : Notice :=
  ⟨execution.transaction,commission.principal,.occurred ⟨date("2026-06-02"),900⟩,.yes,
    some execution.actualThirdParty,.yes⟩
def missingName : Notice := { notice with identifiedThirdParty := none }
def wrongName : Notice := { notice with identifiedThirdParty := some "Andere KG" }
def lateName : Notice := { notice with withoutCulpableDelay := .no }
def unrelated : Notice := { notice with transaction := "Kauf K2" }
def premature : Notice := { notice with received := .occurred ⟨date("2026-06-01"),1200⟩ }
def noNotice : Notice := { notice with received := .absent }
def unresolved : Notice := { notice with received := .unknown, reportComplete := .unknown }
def failures : Execution :=
  { execution with
    ordinaryMerchantCare := .no
    safeguardedInterest := .no
    fulfilledApplicableInstructions := .no
    necessaryInformationGiven := .no
    accountingComplete := .no
    surrenderComplete := .no }
def openAccounting : Execution := { execution with accountingComplete := .disputed }

theorem commercial_care_interest_and_instructions_require_independent_facts :
    execution.withCare.established ∧ execution.protectsInterest.established ∧ execution.followsInstructions.established ∧
    failures.withCare.established false ∧ failures.protectsInterest.established false ∧ failures.followsInstructions.established false := by decide

theorem information_accounting_and_surrender_are_separate_duties :
    execution.gaveInformation.established ∧ execution.accounts.established ∧ execution.surrenders.established ∧
    failures.gaveInformation.established false ∧ failures.accounts.established false ∧ failures.surrenders.established false ∧
    !(openAccounting.accounts.established || openAccounting.accounts.established false) := by decide

theorem execution_notice_needs_correct_transaction_and_promptness :
    (notice.prompt execution).established ∧ (lateName.prompt execution).established false ∧
    (unrelated.prompt execution).established false ∧ (premature.prompt execution).established false := by decide

theorem missing_counterparty_triggers_performance_liability :
    (execution.liableForPerformance missingName .yes).established ∧ (execution.liableForPerformance wrongName .yes).established ∧
    (execution.liableForPerformance noNotice .yes).established ∧
    (execution.liableForPerformance notice .yes).established false ∧
    !((execution.liableForPerformance unresolved .yes).established ||
      (execution.liableForPerformance unresolved .yes).established false) := by decide

private def row (id description : String) (r : Execution) (notice : Notice) : BGB.PackageCase :=
  let a := r.commission.assessment
  ⟨"hgb-commission-384-" ++ id,description,[
    a.finding careSource [careSource] "Die Ausführung wahrt die kaufmännische Sorgfalt" (r.withCare),
    a.finding interestSource [interestSource] "Der Kommissionär nimmt die Interessen des Kommittenten wahr" (r.protectsInterest),
    a.finding instructionSource [instructionSource] "Die maßgeblichen Weisungen werden eingehalten" (r.followsInstructions),
    a.finding informationSource [informationSource] "Der Kommittent erhält die erforderlichen Nachrichten" (r.gaveInformation),
    a.finding executionNoticeSource [executionNoticeSource] "Der Kommittent erhält unverzüglich die Ausführungsanzeige" (notice.prompt r),
    a.finding accountingSource [accountingSource] "Der Kommissionär legt Rechenschaft ab" (r.accounts),
    a.finding surrenderSource [surrenderSource] "Der Kommissionär gibt das aus der Geschäftsbesorgung Erlangte heraus" (r.surrenders),
    a.finding performanceSource [performanceSource] "Der Kommissionär haftet für die Erfüllung wegen fehlender gleichzeitiger Benennung" (r.liableForPerformance notice .yes)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "compliant" "Das Geschäft wird sorgfaltsgemäß ausgeführt und der Kommittent erhält umgehend alle Informationen sowie den Erlös." execution notice,
  row "obligations-breached" "Der Kommissionär missachtet Weisungen und Interessen und behält den Erlös ein." failures noNotice,
  row "accounting-disputed" "Ob die Abrechnung vollständig ist, bleibt streitig." openAccounting notice,
  row "counterparty-unidentified" "Die erste Ausführungsanzeige enthält keinen Namen des Dritten." execution missingName,
  row "wrong-counterparty" "Die Ausführungsanzeige bezeichnet eine andere Gesellschaft." execution wrongName,
  row "late-full-report" "Die Ausführungsanzeige mit dem richtigen Namen erfolgt schuldhaft verspätet." execution lateName,
  row "wrong-transaction" "Die Mitteilung bezieht sich auf ein anderes Geschäft." execution unrelated,
  row "premature" "Die vermeintliche Ausführungsanzeige geht vor dem Abschluss zu." execution premature,
  row "notice-absent" "Bis zum Prüfzeitpunkt ist keine Ausführungsanzeige zugegangen." execution noNotice,
  row "notice-open" "Zugang und Inhalt der ersten Ausführungsanzeige sind ungeklärt." execution unresolved
]

end Examples

def package : BGB.Package := ⟨"commission-384","Ausführung, Auskunft und Erfüllungshaftung nach § 384 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission384
