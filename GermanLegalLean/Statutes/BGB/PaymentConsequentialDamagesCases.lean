import GermanLegalLean.Statutes.BGB.PaymentConsequentialDamages
import GermanLegalLean.Statutes.BGB.PaymentExecutionRemediesCases

namespace GermanLegalLean.BGB.PaymentConsequentialDamagesCases

open PaymentConsequentialDamages
open PaymentExecutionRemediesCases (push nonPerformance defect)
open PaymentTransferAmountsCases (mixed outside subject intermediary transitSite recipientAgreement)
open PaymentServiceAgreementsCases (framework date dateEvent asOf unsettled)
open PaymentOrderAccessCases (payer issuer)

private def lossId := "Entgangenes sonstiges Geschäft aus demselben Auftrag"
def claim : Claim := ⟨subject,lossId,framework,.additionalLoss .yes,.yes,.payerProvider⟩
def covered := {claim with position := .sameAsExecutionRemedy .yes}
def loss : Loss := ⟨lossId,dateEvent "Dieser Folgeschaden tritt ein" (date 2026 10 14 49000),
  .executionIssue defect,.found 1500000,.yes,.unknown,.unknown,.yes⟩
def evenExtraUnauthorized := {loss with cause := .solelyUnauthorized .yes}
def basis : IndependentBasis := ⟨lossId,payer,issuer,"§ 280 Abs. 1 BGB, Feststellungen für genau diesen Schadensposten",.yes⟩
def substituteBasis := {basis with debtor := intermediary}
def cap : CapAgreement := ⟨subject,claim.relationship.scope,
  dateEvent "Wirksame Haftungshöchstgrenze vereinbart" (date 2026 10 9 34000),.found 1250000,.yes,.unknown,.unknown⟩
def exceptionsNone : CapExceptions := ⟨.no,.no,.no,.no⟩
def noCode : LossIdentifierDefense := ⟨lossId,.yes,.noDefectiveUserIdentifier .yes⟩
def causalCode : LossIdentifierDefense := ⟨lossId,.yes,.wrong ⟨subject,push.component.order.order.id,payer,.yes,.found 500000,.yes⟩⟩
def badRelevance := {claim with relationship := recipientAgreement}
def branchStillUnresolved := {claim with position := .sameAsUnauthorizedPaymentRemedy .no}
def amount (expected : Nat) (actual : Nat) : Guard := .check "Berechneter unabhängiger Schadensbetrag in Euro-Cent" (expected == actual)

def intermediaryFault : Intermediary := ⟨subject,lossId,intermediary,transitSite.site,.yes,.yes,.no,.yes⟩
def nominated := {intermediaryFault with userSpecifiedThisIntermediary := .yes}
def mixedPayment := {push with component := mixed}
def outsidePayment := {push with component := outside}

set_option maxRecDepth 26000
set_option maxHeartbeats 80000000

theorem the_exact_special_position_displaces_another_ground_but_separate_loss_needs_its_own_basis :
    (covered.otherBasisDisplaced push).established ∧
    (claim.otherBasisDisplaced push).established false ∧
    (independentlySupportedClaim claim push loss basis).established ∧
    (independentlySupportedClaim claim push evenExtraUnauthorized basis).established ∧
    (independentlySupportedClaim covered push loss basis).established false ∧
    unsettled (independentlySupportedClaim claim push loss {basis with allRemainingElementsForThisLossEstablished := .unknown}) ∧
    unsettled (branchStillUnresolved.additionalPosition push) ∧
    unsettled (branchStillUnresolved.otherBasisDisplaced push) ∧
    (badRelevance.bound push exclusivitySource).established false := by decide +kernel

theorem the_exact_agreed_cap_and_its_four_exceptions_change_the_same_proved_amount :
    (ordinaryAmount claim push loss basis (.agreed cap exceptionsNone) noCode (amount 1250000)).established ∧
    (ordinaryAmount claim push loss basis (.noAgreement .yes) noCode (amount 1500000)).established ∧
    unsettled (ordinaryAmount claim push loss basis (.noAgreement .no) noCode (amount 1250000)) ∧
    (ordinaryAmount claim push loss basis (.agreed cap {exceptionsNone with intent := .yes}) noCode (amount 1500000)).established ∧
    (ordinaryAmount claim push loss basis (.agreed cap {exceptionsNone with grossNegligence := .yes}) noCode (amount 1500000)).established ∧
    (ordinaryAmount claim push loss basis (.agreed cap {exceptionsNone with interestDamage := .yes}) noCode (amount 1500000)).established ∧
    (ordinaryAmount claim push loss basis (.agreed cap {exceptionsNone with speciallyAssumedRisk := .yes}) noCode (amount 1500000)).established ∧
    unsettled (ordinaryAmount claim push loss basis (.agreed cap {exceptionsNone with interestDamage := .unknown}) noCode (amount 1250000)) ∧
    ((CapReview.agreed cap exceptionsNone).applies claim push evenExtraUnauthorized).established false := by decide +kernel

theorem the_nominated_intermediary_excludes_attribution_while_mixed_territory_excludes_the_specific_rule :
    (intermediaryFault.amountViaAttribution claim push loss basis (.agreed cap exceptionsNone) noCode (amount 1250000)).established ∧
    (nominated.nominationException claim push loss).established ∧
    (nominated.faultAttributed claim push loss).established false ∧
    (nominated.substituteAmount claim push loss substituteBasis noCode (amount 1500000)).established ∧
    (nominated.substituteAmount claim push loss basis noCode (amount 1500000)).established false ∧
    ({nominated with essentialCauseHere := .no}.faultAttributed claim push loss).established ∧
    unsettled ({nominated with essentialCauseHere := .unknown}.faultAttributed claim push loss) ∧
    (attributionTerritoriallyExcluded mixedPayment).established ∧
    (attributionTerritoriallyExcluded outsidePayment).established ∧
    (nominated.substituteAmount claim mixedPayment loss substituteBasis noCode (amount 1500000)).established false := by decide +kernel

theorem only_the_exact_identifier_related_damage_part_is_removed_before_applying_the_cap :
    (ordinaryAmount claim push loss basis (.agreed cap exceptionsNone) causalCode (amount 1000000)).established ∧
    (nominated.substituteAmount claim push loss substituteBasis causalCode (amount 1000000)).established ∧
    (ordinaryAmount claim push loss basis (.agreed cap exceptionsNone) {causalCode with claim := "Fremder Schaden"}
      (amount 1000000)).established false ∧
    unsettled (ordinaryAmount claim push loss basis (.agreed cap exceptionsNone)
      {causalCode with checkedOnEuroBasisOfThisLoss := .unknown} (amount 1000000)) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,lossId,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675z-EIGENER-FOLGESCHADEN" "Der Ausfall derselben Zahlung verursacht einen weiteren finanziellen Schaden. Für diesen Posten ist die sonstige Anspruchsgrundlage ausdrücklich festgestellt." [
    result "gleicher-anspruch" "Eine andere Anspruchsgrundlage für die gesetzlich geregelte, identische Erstattungsposition tritt zurück" [exclusivitySource] (covered.otherBasisDisplaced push),
    result "andere-position" "Die nachgewiesene eigenständige Rechtsgrundlage trägt die zusätzliche Schadensposition" [exclusivitySource] (independentlySupportedClaim claim push loss basis),
    result "grundlage-offen" "Die sonstige Anspruchsgrundlage ist für diesen Folgeschaden ungeklärt" [exclusivitySource]
      (independentlySupportedClaim claim push loss {basis with allRemainingElementsForThisLossEstablished := .unknown})],
  demo "675z-GELTUNG-DER-HAFTUNGSGRENZE" "15.000 Euro zusätzlicher Verlust und der genaue Inhalt einer wirksamen Begrenzung sind belegt. Die Rechtsnatur des Schadens wird in Varianten geprüft." [
    result "vereinbart" "Mit gültiger Abrede und ohne Ausnahme bleiben 12.500 Euro" [capSource]
      (ordinaryAmount claim push loss basis (.agreed cap exceptionsNone) noCode (amount 1250000)),
    result "zinsschaden" "Ein konkret belegter Zinsschaden bleibt in voller Höhe außerhalb der Grenze" [capExceptionsSource]
      (ordinaryAmount claim push loss basis (.agreed cap {exceptionsNone with interestDamage := .yes}) noCode (amount 1500000)),
    result "abrede-fehlt" "Die bloße gesetzliche Erlaubnis trägt die Kürzung ohne Vereinbarung nicht" [capSource]
      (ordinaryAmount claim push loss basis (.noAgreement .yes) noCode (amount 1250000))],
  demo "675z-ZWISCHENBANK-UND-ZURECHNUNG" "Die Verantwortlichkeit einer tatsächlich zwischengeschalteten Stelle ist festgestellt. Die Vorgabe durch den Nutzer und der Ort der beteiligten Zahlungsdienste werden variiert." [
    result "zurechnung" "Die Bank muss den Fehler der nicht vorgegebenen Zwischenstelle wie eigenes Verschulden vertreten" [faultSource]
      (intermediaryFault.faultAttributed claim push loss),
    result "vorgegeben" "Die Zwischenstelle wurde tatsächlich vorgegeben und verursachte den Fehler im Wesentlichen" [nominatedSource]
      (nominated.nominationException claim push loss),
    result "anderer-schuldner" "Die vom Nutzer vorgegebene verantwortliche Zwischenstelle schuldet ihm die belegten 15.000 Euro" [substituteSource]
      (nominated.substituteAmount claim push loss substituteBasis noCode (amount 1500000)),
    result "gemischte-kette" "Bei genau einem EWR-Endanbieter ist die gesetzliche Zurechnung für diesen EWR-Teil nicht anwendbar" [territorySource]
      (mixedInsideAttributionExcluded mixedPayment)],
  demo "675z-TEILBETRAG-AUS-FEHLKENNUNG" "Eine fehlerhafte Kennung des Nutzers betrifft konkret 5.000 Euro des zusätzlichen Verlustes. Für den verbleibenden Schaden ist die übrige Haftungsgrundlage festgestellt." [
    result "restbetrag" "Die belegte Teileinrede lässt einen ersatzfähigen Rest von 10.000 Euro" [codeSource]
      (ordinaryAmount claim push loss basis (.agreed cap exceptionsNone) causalCode (amount 1000000)),
    result "währungsbezug-offen" "Die Einrede bleibt ohne Beleg der gemeinsamen Euro-Bewertung offen" [codeSource]
      (ordinaryAmount claim push loss basis (.agreed cap exceptionsNone) {causalCode with checkedOnEuroBasisOfThisLoss := .unknown} (amount 1000000))]]

def package : Package := ⟨"payment-consequential-damages","Andere Rechtsgrundlagen, Haftungsbegrenzung und Zwischenstellen nach § 675z BGB",cases⟩

end GermanLegalLean.BGB.PaymentConsequentialDamagesCases
