import GermanLegalLean.Statutes.HGB.StorageDuration
import GermanLegalLean.Statutes.HGB.StorageInsuranceCases

namespace GermanLegalLean.HGB.StorageDuration
namespace Examples

def storage := StorageInsurance.Examples.storage
def fromHolder : Notice := ⟨storage.assessment.subject,storage.depositor,
  .occurred ⟨date("2026-09-10"),0⟩,⟨date("2026-10-11"),0⟩,.no⟩
def ordinary : Review := ⟨storage,.indefinite,.none,storage.depositor,fromHolder,fromHolder⟩
def properDepositor : Notice := { fromHolder with sender := storage.depositor, receiver := storage.assessment.subject }
def depositorEnds : Review := { ordinary with termination := properDepositor }
def tooEarly : Notice := { properDepositor with effectiveAt := ⟨date("2026-10-10"),0⟩ }
def lateFixed : Review := { ordinary with duration := .fixed (date("2026-10-10")) }
def stillFixed : Review := { ordinary with duration := .fixed (date("2026-10-11")) }
def earlyDepositorEnds : Review := { depositorEnds with termination := tooEarly }
def urgentTermination : Review := { depositorEnds with termination := { tooEarly with importantReason := .yes } }
def urgentRecall : Review := { stillFixed with recall := { fromHolder with importantReason := .yes } }
def tooEarlyRecall : Review := { ordinary with termination := { fromHolder with effectiveAt := ⟨date("2026-10-10"),0⟩ } }
def outsider : Review := { ordinary with demandBy := "fremde Person" }
def receipt : Receipt := .issued "Jana Becker" .yes
def toHolder : Notice := { fromHolder with receiver := "Jana Becker" }
def correctRecipient : Review := { ordinary with receipt := receipt, termination := toHolder, recall := toHolder }
def missingRecipient : Review := { ordinary with receipt := receipt }
def recipientUnclear : Review := { correctRecipient with receipt := .issued "Jana Becker" .unknown }
def monthEndNotice : Notice :=
  { properDepositor with received := .occurred ⟨date("2026-01-31"),0⟩, effectiveAt := ⟨date("2026-03-01"),0⟩ }
def monthEnd : Review := { depositorEnds with termination := monthEndNotice }

theorem retrieval_is_independent_of_fixed_term_and_ordinary_termination :
    stillFixed.depositorMayDemand.established ∧ earlyDepositorEnds.depositorMayDemand.established ∧
    outsider.depositorMayDemand.established false := by decide

theorem notice_month_or_important_reason_for_depositor :
    depositorEnds.depositorTermination.established ∧ monthEnd.depositorTermination.established ∧
    earlyDepositorEnds.depositorTermination.established false ∧ urgentTermination.depositorTermination.established := by decide

theorem keeper_requires_elapsed_term_or_notice_unless_important_reason :
    ordinary.ordinaryRecall.established ∧ lateFixed.ordinaryRecall.established ∧
    stillFixed.ordinaryRecall.established false ∧ urgentRecall.immediateRecall.established ∧
    tooEarlyRecall.ordinaryRecall.established false ∧ stillFixed.immediateRecall.established false := by decide

theorem title_directs_keeper_to_latest_known_legitimate_holder :
    correctRecipient.receiptNoticesDirected.established ∧ missingRecipient.receiptNoticesDirected.established false ∧
    !(recipientUnclear.receiptNoticesDirected.established || recipientUnclear.receiptNoticesDirected.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let check := r.storage.assessment
  ⟨"hgb-storage-duration-" ++ id,description,[
    check.finding retrievalSource [retrievalSource] "Der Einlagerer kann die Herausgabe verlangen" r.depositorMayDemand,
    check.finding depositorTerminationSource [depositorTerminationSource] "Der Einlagerer wahrt Monatsfrist oder wichtigen Grund" r.depositorTermination,
    check.finding keeperRecallSource [keeperRecallSource] "Der Lagerhalter darf regulär Rücknahme verlangen" r.ordinaryRecall,
    check.finding earlyRecallSource [earlyRecallSource] "Der Lagerhalter darf die sofortige Rücknahme verlangen" r.immediateRecall,
    check.finding receiptAddresseeSource [receiptAddresseeSource] "Die Erklärungen des Lagerhalters erreichen den maßgeblichen Lagerscheinbesitzer"
      r.receiptNoticesDirected],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "open-ended" "Der Lagerhalter beendet die unbefristete Lagerung nach Ablauf der Monatsfrist." ordinary,
  row "depositor-gives-notice" "Der Einlagerer kündigt den unbefristeten Vertrag rechtzeitig." depositorEnds,
  row "depositor-too-early" "Die kündigende Einlagererin unterschreitet die Monatsfrist ohne wichtigen Grund." earlyDepositorEnds,
  row "important-depositor-reason" "Der Einlagerer kann wegen eines wichtigen Grunds fristlos kündigen." urgentTermination,
  row "outsider-demands" "Das Herausgabeverlangen stammt nicht vom Einlagerer." outsider,
  row "fixed-expired" "Die vereinbarte Lagerzeit ist abgelaufen." lateFixed,
  row "fixed-continues" "Die vereinbarte Lagerzeit läuft am beabsichtigten Rücknahmetag noch." stillFixed,
  row "important-keeper-reason" "Ein wichtiger Grund erlaubt Rücknahme während der vereinbarten Lagerzeit." urgentRecall,
  row "keeper-too-early" "Bei unbefristeter Lagerung ist die benötigte Kündigungsfrist zu kurz." tooEarlyRecall,
  row "known-legitimate-holder" "Die Erklärungen gehen an den letzten bekannten legitimierten Scheininhaber." correctRecipient,
  row "addressed-to-depositor" "Der Lagerhalter verkennt den Wechsel zum letzten legitimierten Lagerscheinbesitzer." missingRecipient,
  row "holder-open" "Die Legitimation des bezeichneten Lagerscheinbesitzers bleibt offen." recipientUnclear,
  row "short-month" "Für eine am 31. Januar zugegangene Kündigung zählt im Februar der letzte Monatstag." monthEnd
]
end Examples

def package : BGB.Package := ⟨"storage-duration","Lagerdauer, Kündigung und Rücknahme nach § 473 HGB",Examples.cases⟩
end GermanLegalLean.HGB.StorageDuration
