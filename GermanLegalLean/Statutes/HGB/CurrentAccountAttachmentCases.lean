import GermanLegalLean.Statutes.HGB.CurrentAccountAttachment
import GermanLegalLean.Statutes.HGB.CurrentAccountCases

namespace GermanLegalLean.HGB.CurrentAccountAttachment
namespace Examples

open CurrentAccount.Examples (account)

def base : Review := {
  account := account, enforcementCreditor := "Vollstreckungsgläubigerin",
  attachingDebtor := account.merchant.id, thirdPartyDebtor := account.counterparty,
  attachmentServed := .occurred ⟨date("2026-08-02"),43200⟩,
  transferEffective := .occurred ⟨date("2026-08-03"),0⟩,
  effectiveOrderCoversBalance := .yes, debitAgainstAttachingDebtor := .yes,
  transaction := .occurred ⟨date("2026-08-02"),43201⟩,
  debitArose := .occurred ⟨date("2026-08-02"),43201⟩,
  basedOnEarlierRight := .no, basedOnEarlierThirdPartyDuty := .no
}
def priorRight := { base with basedOnEarlierRight := .yes }
def priorDuty := { base with basedOnEarlierThirdPartyDuty := .yes }
def priorBasisOpen := { base with basedOnEarlierThirdPartyDuty := .unknown }
def simultaneous := { base with transaction := base.attachmentServed, debitArose := base.attachmentServed }
def earlierTransaction := { base with transaction := .occurred ⟨date("2026-08-01"),0⟩ }
def mereCredit := { base with debitAgainstAttachingDebtor := .no }
def transferAbsent := { base with transferEffective := .absent }
def otherAccount := { base with effectiveOrderCoversBalance := .no }
def deliveryDisputed := { base with attachmentServed := .disputed }
def noEntryYet := { base with debitArose := .absent }

set_option maxHeartbeats 600000

theorem only_a_new_debit_strictly_after_attachment_is_excluded :
    base.excludedAgainstCreditor.established ∧ simultaneous.excludedAgainstCreditor.established false ∧
    earlierTransaction.excludedAgainstCreditor.established false ∧ mereCredit.excludedAgainstCreditor.established false ∧
    noEntryYet.excludedAgainstCreditor.established false := by decide

theorem either_preexisting_legal_basis_removes_the_new_transaction_character :
    base.notNewDespiteTiming.established false ∧ priorRight.notNewDespiteTiming.established ∧
    priorDuty.notNewDespiteTiming.established ∧ priorRight.excludedAgainstCreditor.established false ∧
    priorDuty.excludedAgainstCreditor.established false ∧
    !(priorBasisOpen.excludedAgainstCreditor.established || priorBasisOpen.excludedAgainstCreditor.established false) := by decide

theorem protection_requires_attachment_and_transfer_of_this_balance_claim :
    transferAbsent.excludedAgainstCreditor.established false ∧ otherAccount.excludedAgainstCreditor.established false ∧
    !(deliveryDisputed.excludedAgainstCreditor.established || deliveryDisputed.excludedAgainstCreditor.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let check := r.account.assess
  ⟨"hgb-current-account-attachment-" ++ id,description,[
    check.finding debitSource [debitSource] "Der neue Schuldposten bleibt gegenüber dem Pfändungsgläubiger außer Rechnung"
      r.excludedAgainstCreditor,
    check.finding existingSource [existingSource] "Ein vorbestehendes Recht oder eine vorbestehende Drittschuldnerpflicht nimmt dem Geschäft den Charakter eines neuen Geschäfts"
      r.notNewDespiteTiming
  ],check.asOf.tick?,[],[]⟩

def cases := [
  row "new-debit" "Ein Schuldposten beruht auf einem nach Zustellung der Pfändung geschlossenen Neugeschäft." base,
  row "earlier-right" "Das nach Pfändung vorgenommene Geschäft beruht auf einem schon zuvor bestehenden Recht." priorRight,
  row "earlier-third-party-duty" "Das Geschäft erfüllt eine Verpflichtung des Drittschuldners aus der Zeit vor der Pfändung." priorDuty,
  row "earlier-basis-open" "Eine vorbestehende Verpflichtung steht im Raum, ist aber noch ungeklärt." priorBasisOpen,
  row "same-instant" "Geschäft und Schuldposten entstehen mit Zustellung der Pfändung." simultaneous,
  row "earlier-transaction" "Das Geschäft wurde schon vor der Pfändung vorgenommen. Der Posten entsteht erst danach." earlierTransaction,
  row "credit" "Die nach Pfändung vorgenommene Buchung wirkt zugunsten des Vollstreckungsschuldners." mereCredit,
  row "no-transfer" "Der Saldoanspruch ist gepfändet, aber noch nicht überwiesen." transferAbsent,
  row "other-account" "Die Pfändung und Überweisung erfasst einen anderen Saldoanspruch." otherAccount,
  row "service-disputed" "Die Parteien streiten über die Zustellung der Pfändung an den Drittschuldner." deliveryDisputed,
  row "no-debit-yet" "Das neue Geschäft wurde vorgenommen. Ein Schuldposten ist daraus noch nicht entstanden." noEntryYet
]

end Examples

def package : BGB.Package :=
  ⟨"current-account-attachment","Pfändung des Kontokorrentüberschusses nach § 357 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CurrentAccountAttachment
