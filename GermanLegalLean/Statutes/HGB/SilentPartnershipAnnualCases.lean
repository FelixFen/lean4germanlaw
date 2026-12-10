import GermanLegalLean.Statutes.HGB.SilentPartnershipAnnual
import GermanLegalLean.Statutes.HGB.SilentPartnershipSharingCases

namespace GermanLegalLean.HGB.SilentPartnershipAnnual

open Std.Internal (Rat)
namespace Examples

def baseLedger : Ledger := ⟨7_000,3_000,0,2_000,.yes⟩
def profitable : Review := ⟨SilentPartnershipSharing.Examples.fixed,"Geschäftsjahr 2025",
  .occurred ⟨date("2025-12-31"),86399⟩,.yes,.determined 100_000,baseLedger,some 25_000,.no⟩
def laterYear : Review := { profitable with yearClosed := .occurred ⟨date("2026-12-31"),86399⟩ }
def yearEndUnclear : Review := { profitable with yearClosed := .disputed }
def balanceOpen : Review := { profitable with result := .disputed }
def zero : Review := { profitable with result := .determined 0 }
def alternateAccounting : Review := { profitable with statutoryAnnualAccountingApplies := .no }
def unknownAccounting : Review := { profitable with statutoryAnnualAccountingApplies := .unknown }
def damagedLedger : Ledger := { baseLedger with unrecoveredLossCents := 6_000 }
def priorLoss : Review := { profitable with ledger := damagedLedger, withdrawnFromCurrentDistributableProfitCents := some 5_000 }
def profitBelowDeficit : Review := { priorLoss with result := .determined 20_000, withdrawnFromCurrentDistributableProfitCents := some 0 }
def capitalized : Review := { priorLoss with capitalisationAgreed := .yes }
def agreementOpen : Review := { priorLoss with capitalisationAgreed := .disputed }
def withdrawalOpen : Review := { priorLoss with withdrawnFromCurrentDistributableProfitCents := none }
def lossLedger : Ledger := { baseLedger with unrecoveredLossCents := 2_000 }
def loss : Review := { profitable with result := .determined (-80_000), ledger := lossLedger }
def smallerLoss : Review := { loss with result := .determined (-25_000) }
def paidOnlyLedger : Ledger := { lossLedger with outstandingCents := 0 }
def paidOnly : Review := { loss with ledger := paidOnlyLedger }
def exhaustedLedger : Ledger := { lossLedger with unrecoveredLossCents := 10_000 }
def exhausted : Review := { loss with ledger := exhaustedLedger }
def unpaidEarlierProfit : Ledger := { lossLedger with earlierProfitReceivedCents := 0 }
def lossLessEarlierReceipt : Review := { loss with ledger := unpaidEarlierProfit }
def excludedLoss : Review := { loss with terms := SilentPartnershipSharing.Examples.lossExcluded }
def lossShareDisputed : Review := { loss with terms := SilentPartnershipSharing.Examples.exclusionDisputed }
def unclearLedger : Ledger := { lossLedger with proved := .unknown }
def lossLedgerOpen : Review := { loss with ledger := unclearLedger }
def irreconcilableLedger : Ledger := { lossLedger with unrecoveredLossCents := 12_000 }
def wrongLedger : Review := { loss with ledger := irreconcilableLedger }

set_option maxHeartbeats 600000

theorem closing_obligation_requires_an_ended_identified_business_year :
    profitable.calculationRequired.established ∧ laterYear.calculationRequired.established false ∧
    balanceOpen.calculationRequired.established ∧
    !(yearEndUnclear.calculationRequired.established || yearEndUnclear.calculationRequired.established false) := by decide

theorem payout_applies_to_the_proven_profit_share_remaining_after_loss_coverage :
    profitable.payoutAvailable.established ∧ profitable.distributableProfitCents = some 25_000 ∧
    priorLoss.payoutAvailable.established ∧ priorLoss.distributableProfitCents = some 19_000 ∧
    profitBelowDeficit.payoutAvailable.established false ∧ profitBelowDeficit.distributableProfitCents = some 0 ∧
    zero.payoutAvailable.established false := by decide

theorem attributable_loss_is_capped_by_paid_and_outstanding_contribution_less_prior_loss :
    loss.lossParticipatesSubjectToCap.established ∧
    loss.nominalLossCents = some 16_000 ∧ loss.chargeableLossCents = some 8_000 ∧
    smallerLoss.chargeableLossCents = some 5_000 ∧
    paidOnly.chargeableLossCents = some 5_000 ∧ exhausted.chargeableLossCents = some 0 ∧
    excludedLoss.lossParticipatesSubjectToCap.established false ∧
    wrongLedger.lossParticipatesSubjectToCap.established false := by decide

theorem a_subsequent_loss_does_not_require_repayment_of_received_profit :
    loss.noRecoveryOfPreviouslyPaidProfit.established ∧
    lossLessEarlierReceipt.noRecoveryOfPreviouslyPaidProfit.established false ∧
    profitable.noRecoveryOfPreviouslyPaidProfit.established false := by decide

theorem allocation_to_prior_loss_precedes_any_payout_and_is_limited_to_the_deficit :
    priorLoss.replenishesContribution.established ∧ priorLoss.replenishmentCents = some 6_000 ∧
    profitBelowDeficit.replenishesContribution.established ∧ profitBelowDeficit.replenishmentCents = some 5_000 ∧
    profitable.replenishesContribution.established false ∧ profitable.replenishmentCents = some 0 := by decide

theorem unwithdrawn_profit_changes_contribution_only_under_an_effective_agreement :
    priorLoss.unwithdrawnProfitCents = some 14_000 ∧ priorLoss.retentionWithoutIncrease.established ∧
    priorLoss.retentionIncreasesByAgreement.established false ∧
    capitalized.retentionWithoutIncrease.established false ∧ capitalized.retentionIncreasesByAgreement.established ∧
    profitable.retentionWithoutIncrease.established false ∧
    !(agreementOpen.retentionWithoutIncrease.established || agreementOpen.retentionWithoutIncrease.established false) := by decide

private def withAmount (claim : String) (amount : Option Rat) : String :=
  match amount with
  | some cents => s!"{claim}. Der errechnete Betrag lautet {cents} Cent"
  | none => claim

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.terms.assessment
  ⟨"hgb-silent-partnership-annual-" ++ id,details,[
    check.finding closingSource [closingSource] "Gewinn und Verlust sind zum Schluss des bezeichneten Geschäftsjahrs zu berechnen"
      r.calculationRequired,
    check.finding payoutSource [payoutSource,replenishmentSource]
      (withAmount "Ein auszahlbarer Gewinnanteil bleibt nach der Verlustdeckung" r.distributableProfitCents) r.payoutAvailable,
    check.finding lossCapSource [lossCapSource,SilentPartnershipSharing.lossExclusionSource]
      (withAmount "Der rechnerische Verlustanteil ist durch die Einlage begrenzt" r.chargeableLossCents) r.lossParticipatesSubjectToCap,
    check.finding receivedProfitSource [receivedProfitSource] "Der spätere Verlust begründet keine Pflicht zur Rückzahlung des bereits bezogenen Gewinns"
      r.noRecoveryOfPreviouslyPaidProfit,
    check.finding replenishmentSource [replenishmentSource]
      (withAmount "Jahresgewinn ist zur Deckung der Verlustminderung der Einlage zu verwenden" r.replenishmentCents) r.replenishesContribution,
    check.finding retainedSource [retainedSource] "Der nicht erhobene Gewinn wird ohne abweichende Vereinbarung der Einlage nicht zugeschlagen"
      r.retentionWithoutIncrease,
    check.finding "retained-profit-capitalized-by-agreement" [retainedSource]
      (withAmount "Nicht erhobener Gewinn erhöht aufgrund der Vereinbarung die Einlage" r.unwithdrawnProfitCents)
      r.retentionIncreasesByAgreement],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "closed-year-profit" "Das Geschäftsjahr ist beendet. Der volle Gewinnanteil ist auszahlbar und wird erhoben." profitable,
  row "year-still-running" "Das bezeichnete Geschäftsjahr läuft zum Prüfzeitpunkt noch." laterYear,
  row "year-end-disputed" "Der Ablauf des Geschäftsjahrs ist streitig." yearEndUnclear,
  row "result-disputed" "Das Geschäftsjahr ist beendet. Die Parteien streiten über das Ergebnis." balanceOpen,
  row "break-even" "Das abgeschlossene Geschäftsjahr weist weder Gewinn noch Verlust aus." zero,
  row "alternative-accounting" "Eine abweichende wirksame Verlustverrechnungsabrede macht eine gesonderte Abrechnung erforderlich." alternateAccounting,
  row "accounting-agreement-open" "Es ist nicht bekannt, ob die gesetzlichen Abrechnungsregeln für dieses Jahr gelten." unknownAccounting,
  row "partial-restoration" "Ein Teil des Gewinnanteils füllt die durch frühere Verluste verminderte Einlage wieder auf." priorLoss,
  row "full-profit-used-for-loss" "Der gesamte Jahresgewinnanteil dient der teilweisen Deckung des noch offenen Verlustbetrags." profitBelowDeficit,
  row "contract-capitalisation" "Eine wirksame Vereinbarung erhöht die Einlage um den nicht erhobenen Teil des Auszahlungsbetrags." capitalized,
  row "capitalisation-disputed" "Die Parteien streiten über eine wirksame Vereinbarung zur Kapitalisierung." agreementOpen,
  row "withdrawal-open" "Die Höhe des tatsächlich erhobenen Gewinns ist ungeklärt." withdrawalOpen,
  row "loss-over-cap" "Der rechnerische Verlustanteil übersteigt den noch verfügbaren Betrag der bereits gezahlten oder rückständigen Einlage." loss,
  row "loss-within-cap" "Der rechnerische Verlustanteil bleibt unter dem noch verfügbaren Betrag der Einlage." smallerLoss,
  row "paid-contribution-only" "Es ist keine Einlage rückständig. Die Verlustdeckung ist auf den unverbrauchten Teil der Einzahlung begrenzt." paidOnly,
  row "contribution-exhausted" "Frühere Verluste haben die Einlage in voller Höhe vermindert." exhausted,
  row "no-earlier-receipt" "Der stille Gesellschafter hat noch keinen Gewinn bezogen." lossLessEarlierReceipt,
  row "loss-excluded" "Der Vertrag schließt die Verlustbeteiligung wirksam aus." excludedLoss,
  row "loss-share-disputed" "Die Parteien streiten über die anzuwendende Verlustquote." lossShareDisputed,
  row "ledger-open" "Die Beträge der gezahlten und rückständigen Einlage sind noch nicht nachgewiesen." lossLedgerOpen,
  row "inconsistent-ledger" "Der angegebene frühere Verlust übersteigt bereits die ganze Einlage." wrongLedger
]

end Examples

def package : BGB.Package :=
  ⟨"silent-partnership-annual","Jährliche Abrechnung, Verlustgrenze und Gewinnverwendung nach § 232 HGB",Examples.cases⟩

end GermanLegalLean.HGB.SilentPartnershipAnnual
