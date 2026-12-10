import GermanLegalLean.Statutes.BGB.PaymentCustomerIdentifiers
import GermanLegalLean.Statutes.BGB.PaymentOrderAccessCases

namespace GermanLegalLean.BGB.PaymentCustomerIdentifiersCases

open PaymentCustomerIdentifiers
open PaymentOrderAccessCases (caseData transfer order issuer payer)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework unsettled)
open Obligations (Datum)

def scheme : IdentifierScheme := ⟨framework,"Kontocode K-A",.paymentAccount,
  dateEvent "Der Anbieter teilt konkret die zu verwendende Zahlungskundenkennung mit" (date 2026 10 8 46400),.yes,.yes,.yes,.payerProvider⟩
def supplied : IdentifierEntry := ⟨scope,order.id,transfer.id,scheme.id,payer,
  dateEvent "Zahler erfasst diese konkrete Kontokennung" (date 2026 10 9 45000),"CODE-P77-930",.yes,.unknown⟩
def processing : ActingProvider := ⟨scope,order.id,issuer,.yes⟩
private def foreignScope := {scope with contract := "Fremder Bankvertrag", serviceProvider := "Nicht beteiligte Drittbank"}
private def foreignScheme := {scheme with
  relationship := {framework with contract := {framework.contract with
    ref := foreignScope
    basis := .paymentService ⟨foreignScope,.paymentWithoutCredit,.yes,.yes,.no⟩}}}
private def foreignEntry := {supplied with scope := foreignScope}
def codeRecipient := "Realer Kontoempfänger E-902"
def mappedAccount : Target := .paymentAccount "Konto für E-902" codeRecipient
def executed : Execution := ⟨processing,
  dateEvent "Angewiesenes Geld erreicht das tatsächlich zugeordnete Konto" (date 2026 10 12 48300),
  supplied.input,mappedAccount,.unknown,.yes,.unknown⟩
def matching : CodeMatch := ⟨order.id,transfer.id,scheme.id,supplied.input,issuer,.yes,mappedAccount,executed.actual⟩
def matchingAtEntry := {matching with applicableAt := supplied.supplied}
def priorToOrder : Execution := {executed with
  actual := dateEvent "Geld ist bereits vor dem konkret erteilten Auftrag übertragen" (date 2026 10 9 45600)}
def unallocated : AssignmentAssessment := .apparentlyUnassignable .paymentAccount issuer supplied.input
  (dateEvent "Zahlerbank erkennt den konkreten erfassten Code als unzuordenbar" (date 2026 10 9 47500)) .yes .unknown
def promptNotice : InvalidCodeNotice := ⟨order.id,scheme.id,supplied.input,issuer,payer,
  dateEvent "Zahler wird über die nicht zuordenbare Kennung unverzüglich unterrichtet" (date 2026 10 9 47700),
  .yes,.yes,.unknown⟩
def paid : PaidFunds := ⟨scope,order.id,transfer.id,issuer,payer,
  dateEvent "Für den geprüften Auftrag entrichteter Betrag geht bei der Zahlerbank ein" (date 2026 10 9 47200),
  .found 15300,.yes⟩
private def unresolvedEuRequirement : ExternalRecipientVerification := ⟨scope,order.id,transfer.id,.unknown,.unknown⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 82000000

theorem bounded_execution_fiction_concerns_code_recipient_and_its_actual_later_execution :
    (processing.mayUseCode supplied scheme caseData).established ∧
    (processing.mayUseCode foreignEntry foreignScheme caseData).established false ∧
    (executed.properRegardingRecipient supplied scheme caseData (.found matching) codeRecipient).established ∧
    (executed.properRegardingRecipient supplied scheme caseData (.found matching) transfer.payee).established false ∧
    (priorToOrder.properRegardingRecipient supplied scheme caseData
      (.found {matching with applicableAt := priorToOrder.actual}) codeRecipient).established false ∧
    unsettled (unresolvedEuRequirement.complied caseData) :=
  by decide +kernel

theorem identifiable_account_and_unassignable_code_give_different_notice_outcomes :
    (unallocated.noticeOwed supplied scheme caseData).established ∧
    (promptNotice.fulfilled unallocated supplied scheme caseData).established ∧
    ((AssignmentAssessment.assignable matchingAtEntry).noticeOwed supplied scheme caseData).established false ∧
    unsettled ((AssignmentAssessment.assignable matching).noticeOwed supplied scheme caseData) ∧
    unsettled (AssignmentAssessment.unknown.noticeOwed supplied scheme caseData) ∧
    ({promptNotice with addressee := transfer.payee}.fulfilled unallocated supplied scheme caseData).established false :=
  by decide +kernel

private def hasReturn (amount : Nat) (f : Datum (Option PaidFunds)) :=
  returnedAmountOwed f unallocated supplied scheme caseData fun m => .check "Herauszugebender Betrag gehört genau zum Fall" (m == amount)

theorem refund_needs_its_own_paid_proof_while_notice_does_not :
    (hasReturn 15300 (.found (some paid))).established ∧
    (hasReturn 15300 (.found none)).established false ∧
    unsettled (hasReturn 15300 .unknown) ∧
    unsettled (hasReturn 15300 (.found (some {paid with order := "N-anderer"}))) :=
  by decide +kernel

private def finding (id : String) (sources : List String) (outcome : String) (g : Guard) : Branch String :=
  ⟨id,sources,order.id,outcome,g,none⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675r-CODE-UND-WIRKUNGSUMFANG" "Der mitgeteilte Kontocode bezeichnet eindeutig ein zugeordnetes bestehendes Konto. Der Zahler hat daneben einen anderen Empfängernamen genannt." [
    finding "echte-kennung" [definitionSource] "Das tatsächlich kommunizierte und benutzte Verfahren ist eine Kundenkennung für die Kontozuordnung"
      (supplied.bound scheme caseData),
    finding "verwendung" [permissionSource] "Der beteiligte Zahlungsdienstleister darf den verwendeten Code im Anwendungsbereich des BGB als Grundlage verwenden"
      (processing.mayUseCode supplied scheme caseData),
    finding "ordnungsgemaess-fuer-codeempfaenger" [effectSource] "Der zu dieser Kennung gehörige Empfänger ist von der begrenzten Ordnungsgemäßheitswirkung erfasst"
      (executed.properRegardingRecipient supplied scheme caseData (.found matching) codeRecipient),
    finding "anderer-name" [effectSource] "Die Wirkung der Kundencode-Regel belegt die Ausführung auch bezogen auf einen anderen in Freitext genannten Empfänger"
      (executed.properRegardingRecipient supplied scheme caseData (.found matching) transfer.payee),
    finding "eigener-empfaengerabgleich" [effectSource] "Ein gesonderter europarechtlicher Empfängerabgleich und seine Erfüllung sind im konkreten Fall festgestellt"
      (unresolvedEuRequirement.complied caseData)],
  demo "675r-ERKENNBAR-UNZUORDENBAR" "Für genau diesen Auftrag steht erkennbare Unzuordenbarkeit fest. Vergleichsfälle betreffen eine bekannte Kontozuordnung oder nur eine spätere andere Zuordnungszeit." [
    finding "unterrichtung" [noticeSource] "Konkrete Unzuordbarkeit wurde dem Zahler unverzüglich mitgeteilt"
      (promptNotice.fulfilled unallocated supplied scheme caseData),
    finding "eindeutig-zugeordnet" [noticeSource] "Bei eindeutig zugeordnetem Konto greift die besondere Unterrichtungspflicht wegen erkennbarer Unzuordenbarkeit"
      ((AssignmentAssessment.assignable matchingAtEntry).noticeOwed supplied scheme caseData),
    finding "spaetere-zuordnung" [noticeSource] "Ein erst später feststehender Zuordnungsbefund erledigt die früher aufgeworfene besondere Informationsfrage"
      ((AssignmentAssessment.assignable matching).noticeOwed supplied scheme caseData)],
  demo "675r-GEZAHLTER-BETRAG" "Konkrete für einen nicht zuordenbaren Auftrag entrichtete Mittel werden gesondert von der Mitteilungspflicht geprüft." [
    finding "betrag" [returnSource] "Für den konkret geprüften Auftrag sind gezahlte 153,00 Einheiten herauszugeben"
      (hasReturn 15300 (.found (some paid))),
    finding "noch-nicht-erhalten" [returnSource] "Ausdrücklich noch nicht erhaltene Mittel müssen aus diesem Auftrag herausgegeben werden"
      (hasReturn 15300 (.found none)),
    finding "betrag-offen" [returnSource] "Auch bei offener Mittelakte steht die Herausgabepflicht zur angegebenen Höhe fest"
      (hasReturn 15300 .unknown)]]

def package : Package := ⟨"payment-customer-identifiers","Kundenkennung, Ausführungsumfang und unzuordenbare Angaben nach § 675r BGB",cases⟩

end GermanLegalLean.BGB.PaymentCustomerIdentifiersCases
