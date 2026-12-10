import GermanLegalLean.Statutes.HGB.Commission386
import GermanLegalLean.Statutes.HGB.Commission384Cases

namespace GermanLegalLean.HGB.Commission386
namespace Examples

def review : Review :=
  ⟨Commission384.Examples.execution,Commission384.Examples.notice,.yes,.yes,.yes,10000,8700,
    .occurred ⟨date("2026-06-02"),1800⟩,.yes,.yes,.yes,.no,0,.yes,1900⟩
def purchaseExecution : Commission384.Execution :=
  { review.execution with
    commission := { review.execution.commission with direction := .purchase }
    transaction := "Einkauf E1" }
def overLimit : Review :=
  { review with
    execution := purchaseExecution
    notice := { review.notice with transaction := purchaseExecution.transaction }
    actualCents := 12000 }
def goodPrice : Review := { review with actualCents := 10000 }
def noRejection : Review := { review with rejection := .absent }
def waiting : Review := { noRejection with sufficientTimeToRejectPassed := .no }
def late : Review := { review with rejectionPrompt := .no }
def offeredCover : Review := { review with offerAccompaniesNotice := .yes, offeredCents := 1300 }
def incompleteCover : Review := { offeredCover with offeredCents := 1299 }
def laterCover : Review := { offeredCover with offerAccompaniesNotice := .no }
def uncertainCover : Review := { offeredCover with offerAccompaniesNotice := .unknown }
def exactLoss : Review := { offeredCover with damageCents := 1300 }
def unprovedLoss : Review := { offeredCover with damagesEstablished := .unknown }
def wrongTransaction : Review := { review with notice := Commission384.Examples.unrelated }
def absentNotice : Review := { noRejection with notice := Commission384.Examples.noNotice }
def insufficientNotice : Review := { noRejection with priceNoticeSufficient := .no }

theorem price_limit_and_prompt_rejection_depend_on_direction_and_notice :
    review.rejected.established ∧ overLimit.rejected.established ∧ goodPrice.rejected.established false ∧
    late.rejected.established false ∧ wrongTransaction.rejected.established false := by decide

theorem deemed_approval_requires_valid_notice_and_concluded_opportunity :
    noRejection.deemedApproved.established ∧ late.deemedApproved.established ∧ waiting.deemedApproved.established false ∧
    absentNotice.deemedApproved.established false ∧ insufficientNotice.deemedApproved.established false ∧
    review.deemedApproved.established false := by decide

theorem contemporaneous_full_cover_bars_rejection :
    offeredCover.coverBarsRejection.established ∧ offeredCover.rejected.established false ∧
    incompleteCover.rejected.established ∧ laterCover.rejected.established ∧
    !(uncertainCover.rejected.established || uncertainCover.rejected.established false) := by decide

theorem excess_over_full_price_difference_can_survive :
    offeredCover.excessDamagesPreserved.established ∧ exactLoss.excessDamagesPreserved.established false ∧
    !(unprovedLoss.excessDamagesPreserved.established || unprovedLoss.excessDamagesPreserved.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.execution.commission.assessment
  ⟨"hgb-commission-386-" ++ id,description,[
    a.finding rejectionSource [rejectionSource] "Der Kommittent hat das Geschäft wegen einer Preisabweichung wirksam zurückgewiesen" (r.rejected),
    a.finding deemedApprovalSource [deemedApprovalSource] "Die Abweichung von der Preisbestimmung gilt als genehmigt" (r.deemedApproved),
    a.finding coverSource [coverSource] "Ein vollständiges gleichzeitiges Deckungsangebot schließt die Zurückweisung aus" (r.coverBarsRejection),
    a.finding excessLossSource [excessLossSource] "Ein über den Preisunterschied hinausgehender Schadensersatzanspruch bleibt bestehen" (r.excessDamagesPreserved)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "prompt-sale-rejection" "Der Kommissionär unterschreitet den Mindestpreis und der Kommittent widerspricht unverzüglich." review,
  row "prompt-purchase-rejection" "Der Kommissionär überschreitet den Höchstpreis und der Kommittent widerspricht unverzüglich." overLimit,
  row "at-limit" "Der Verkaufspreis entspricht der Vorgabe." goodPrice,
  row "no-rejection" "Der Kommittent lässt die Gelegenheit zur unverzüglichen Zurückweisung nach der Anzeige verstreichen." noRejection,
  row "still-time" "Die Gelegenheit zur unverzüglichen Zurückweisung ist nachweislich noch nicht verstrichen." waiting,
  row "late-rejection" "Der Kommittent weist die Preisabweichung schuldhaft verspätet zurück." late,
  row "full-cover" "Der Kommissionär bietet bereits mit der Anzeige vollständige Deckung an." offeredCover,
  row "incomplete-cover" "Das gleichzeitige Angebot deckt den Preisunterschied um einen Cent zu wenig." incompleteCover,
  row "late-cover" "Der Kommissionär bietet die volle Differenz erst nach der Anzeige an." laterCover,
  row "simultaneity-open" "Ob das Deckungsangebot die Anzeige begleitet, ist ungeklärt." uncertainCover,
  row "no-excess" "Der begründete Schaden entspricht exakt dem Preisunterschied." exactLoss,
  row "excess-entitlement-unproved" "Der rechnerische Mehrschaden steht fest, aber die Anspruchsvoraussetzungen sind ungeklärt." unprovedLoss,
  row "unrelated-notice" "Die Ausführungsanzeige betrifft ein anderes Geschäft." wrongTransaction,
  row "no-notice" "Eine Ausführungsanzeige ist noch nicht zugegangen." absentNotice,
  row "notice-insufficient" "Die Anzeige ermöglicht mangels maßgeblicher Preisangaben keine Prüfung der Preisabweichung." insufficientNotice
]

end Examples

def package : BGB.Package := ⟨"commission-386","Preislimit, Zurückweisung und Deckung nach § 386 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission386
