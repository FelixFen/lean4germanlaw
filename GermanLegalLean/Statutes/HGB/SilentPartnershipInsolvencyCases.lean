import GermanLegalLean.Statutes.HGB.SilentPartnershipInsolvency
import GermanLegalLean.Statutes.HGB.SilentPartnershipCases

namespace GermanLegalLean.HGB.SilentPartnershipInsolvency
namespace Examples

open BGB.AvoidanceGrounds (Moment)

def atOpening : Moment := ⟨date("2026-07-07"),0⟩
def evaluation : Moment := ⟨date("2026-12-10"),0⟩
def historical : SilentPartnership.Participation :=
  let p := SilentPartnership.Examples.participation
  { p with operation := { p.operation with atTime := ⟨date("2026-03-20"),0⟩ } }
def opened : Opening := ⟨historical.operation.business.operator,.occurred atOpening⟩
def surplus : Review := ⟨historical,evaluation,opened,.yes,.yes,.yes,some 10_000,some 6_000⟩
def exactLoss : Review := { surplus with allocatedLossCents := some 10_000 }
def noLoss : Review := { surplus with allocatedLossCents := some 0 }
def partlyPaid : Review := { surplus with paidContributionCents := some 2_000 }
def fullyUnpaid : Review := { partlyPaid with paidContributionCents := some 0 }
def noOpening : Review := { surplus with opening := { opened with courtOpening := .absent } }
def laterOpening : Review := { surplus with opening := { opened with courtOpening := .occurred ⟨date("2027-01-15"),0⟩ } }
def disputedOpening : Review := { surplus with opening := { opened with courtOpening := .disputed } }
def investorInsolvency : Review := { surplus with opening := { opened with debtor := historical.partner } }
def unknownLoss : Review := { surplus with allocatedLossCents := none }
def unknownPaid : Review := { surplus with paidContributionCents := none }
def unknownAccount : Review := { surplus with accountRelevantToOpening := .unknown }
def differentClaimBasis : Review := { surplus with statutoryContributionClaimApplies := .no }
def equityTermsOpen : Review := { partlyPaid with statutoryArrearsDutyApplies := .unknown }
def otherDuty : Review := { partlyPaid with statutoryArrearsDutyApplies := .no }

def largeArrears : Arrears := ⟨6_000,8_000,.unresolved⟩
def smallArrears : Arrears := ⟨1_500,1_500,.dueAtOpening⟩
def noArrears : Arrears := ⟨0,0,.unresolved⟩
def laterArrears : Arrears := ⟨0,3_000,.unresolved⟩
def strictArrears : Arrears := { laterArrears with basis := .dueAtOpening }
def laterDueArrears : Arrears := { laterArrears with basis := .dueByAssessment }
def differingArrears : Arrears := ⟨1_000,3_000,.unresolved⟩
def conflictingArrears : Arrears := ⟨3_000,1_000,.unresolved⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem claim_requires_opening_over_the_proprietor_and_paid_contribution_above_loss :
    surplus.mayAssertContributionClaim.established ∧ surplus.insolvencyClaimCents = some 4_000 ∧
    noLoss.mayAssertContributionClaim.established ∧ noLoss.insolvencyClaimCents = some 10_000 ∧
    exactLoss.mayAssertContributionClaim.established false ∧ exactLoss.insolvencyClaimCents = some 0 ∧
    partlyPaid.mayAssertContributionClaim.established false ∧ partlyPaid.insolvencyClaimCents = some 0 ∧
    fullyUnpaid.mayAssertContributionClaim.established false ∧ fullyUnpaid.insolvencyClaimCents = some 0 ∧
    noOpening.mayAssertContributionClaim.established false ∧ noOpening.insolvencyClaimCents = none ∧
    laterOpening.mayAssertContributionClaim.established false ∧
    investorInsolvency.mayAssertContributionClaim.established false ∧
    differentClaimBasis.mayAssertContributionClaim.established false ∧
    !(disputedOpening.mayAssertContributionClaim.established || disputedOpening.mayAssertContributionClaim.established false) ∧
    !(unknownLoss.mayAssertContributionClaim.established || unknownLoss.mayAssertContributionClaim.established false) ∧
    !(unknownPaid.mayAssertContributionClaim.established || unknownPaid.mayAssertContributionClaim.established false) ∧
    !(unknownAccount.mayAssertContributionClaim.established || unknownAccount.mayAssertContributionClaim.established false) := by decide

theorem contribution_to_estate_is_limited_by_arrears_and_uncovered_allocated_loss :
    (partlyPaid.mustPayArrearsToEstate (some largeArrears)).established ∧
    partlyPaid.arrearsPaymentCents (some largeArrears) = some 4_000 ∧
    (partlyPaid.mustPayArrearsToEstate (some smallArrears)).established ∧
    partlyPaid.arrearsPaymentCents (some smallArrears) = some 1_500 ∧
    fullyUnpaid.arrearsPaymentCents (some largeArrears) = some 6_000 ∧
    (partlyPaid.mustPayArrearsToEstate (some noArrears)).established false ∧
    (exactLoss.mustPayArrearsToEstate (some largeArrears)).established false ∧
    exactLoss.arrearsPaymentCents none = some 0 ∧
    (noOpening.mustPayArrearsToEstate (some largeArrears)).established false ∧
    (investorInsolvency.mustPayArrearsToEstate (some largeArrears)).established false ∧
    (otherDuty.mustPayArrearsToEstate (some largeArrears)).established false ∧
    !((equityTermsOpen.mustPayArrearsToEstate (some largeArrears)).established ||
      (equityTermsOpen.mustPayArrearsToEstate (some largeArrears)).established false) := by decide

theorem unresolved_arrears_basis_leaves_material_difference_open :
    !((partlyPaid.mustPayArrearsToEstate (some laterArrears)).established ||
      (partlyPaid.mustPayArrearsToEstate (some laterArrears)).established false) ∧
    partlyPaid.arrearsPaymentCents (some laterArrears) = none ∧
    (partlyPaid.mustPayArrearsToEstate (some strictArrears)).established false ∧
    partlyPaid.arrearsPaymentCents (some strictArrears) = some 0 ∧
    (partlyPaid.mustPayArrearsToEstate (some laterDueArrears)).established ∧
    partlyPaid.arrearsPaymentCents (some laterDueArrears) = some 3_000 ∧
    (partlyPaid.mustPayArrearsToEstate (some differingArrears)).established ∧
    partlyPaid.arrearsPaymentCents (some differingArrears) = none ∧
    !((partlyPaid.mustPayArrearsToEstate none).established ||
      (partlyPaid.mustPayArrearsToEstate none).established false) ∧
    !((partlyPaid.mustPayArrearsToEstate (some conflictingArrears)).established ||
      (partlyPaid.mustPayArrearsToEstate (some conflictingArrears)).established false) := by decide

private def row (id details : String) (r : Review := surplus)
    (arrears : Option Arrears := some largeArrears) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-silent-partnership-insolvency-" ++ id,details,[
    a.finding claimSource [claimSource]
      "Der stille Gesellschafter kann wegen des nach Verlustanrechnung verbleibenden Teils seiner Einlage eine Forderung als Insolvenzgläubiger geltend machen"
      r.mayAssertContributionClaim,
    a.finding arrearsSource [arrearsSource]
      "Der stille Gesellschafter hat rückständige Einlage zur Deckung seines ungedeckten Verlustanteils in die Insolvenzmasse einzuzahlen"
      (r.mustPayArrearsToEstate arrears)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "positive-contribution-credit" "Von 10.000 Cent geleisteter Einlage bleiben nach Verlustanrechnung 4.000 Cent als Forderung.",
  row "loss-equals-paid" "Der Verlustanteil entspricht der geleisteten Einlage." exactLoss,
  row "no-allocated-loss" "Dem stillen Gesellschafter ist kein Verlustanteil zugewiesen." noLoss,
  row "uncovered-loss-caps-payment" "Von 6.000 Cent Verlust sind 2.000 Cent durch die Einlage gedeckt. Der Zahlungsbetrag ist auf 4.000 Cent begrenzt." partlyPaid,
  row "smaller-arrears-cap-payment" "4.000 Cent Verlust sind ungedeckt. Die rückständige Einlage beträgt 1.500 Cent." partlyPaid (some smallArrears),
  row "fully-unpaid" "Die geschuldete Einlage wurde überhaupt nicht geleistet." fullyUnpaid,
  row "no-arrears" "Ein Verlust bleibt ungedeckt. Rückständige Einlagebeträge bestehen nicht." partlyPaid (some noArrears),
  row "mere-application" "Ein Insolvenzantrag ist eingegangen. Das Gericht hat das Verfahren noch nicht eröffnet." noOpening,
  row "later-opening" "Die Verfahrenseröffnung liegt nach dem Prüfzeitpunkt." laterOpening,
  row "opening-disputed" "Die Verfahrenseröffnung über das Vermögen des Inhabers ist streitig." disputedOpening,
  row "investor-estate" "Eröffnet wurde ein Verfahren über das Vermögen des stillen Gesellschafters." investorInsolvency,
  row "loss-open" "Der auf den stillen Gesellschafter fallende Verlustanteil steht noch nicht fest." unknownLoss,
  row "paid-open" "Die Höhe der wirksam geleisteten Einlage steht nicht fest." unknownPaid,
  row "account-attribution-open" "Die Maßgeblichkeit der Beteiligungsrechnung für das Verfahren steht noch nicht fest." unknownAccount,
  row "other-claim-basis" "Für die geprüfte Forderung steht ein eigenständiger Rechtsgrund fest." differentClaimBasis,
  row "contractual-equity-open" "Es ist ungeklärt, ob die Einlageraten vertraglich als haftendes Eigenkapital zu behandeln sind." equityTermsOpen,
  row "different-contractual-duty" "Für die geprüfte Einzahlungspflicht gilt vertraglich ein anderer Maßstab." otherDuty,
  row "later-due-open" "Erst nach Eröffnung werden weitere Raten fällig. Die maßgebliche rechtliche Behandlung steht offen." partlyPaid (some laterArrears),
  row "only-opening-arrears" "Maßgeblich sind allein die bei Eröffnung bereits fälligen Raten." partlyPaid (some strictArrears),
  row "later-due-covered" "Der maßgebliche rechtliche Maßstab erfasst auch die bis zum Prüfzeitpunkt fällig gewordenen Raten." partlyPaid (some laterDueArrears),
  row "duty-known-amount-open" "Schon zur Eröffnung ist ein Teil fällig. Ob die später fälligen Raten ebenfalls erfasst werden, bleibt offen." partlyPaid (some differingArrears),
  row "contribution-arrears-open" "Welche noch unbezahlten Einlageraten fällig geworden sind, ist ungeklärt." partlyPaid none,
  row "conflicting-arrears" "Die angesetzten unbeglichenen Raten ergeben widersprüchliche Fälligkeitsbeträge." partlyPaid (some conflictingArrears)
]

end Examples

def package : BGB.Package :=
  ⟨"silent-partnership-insolvency","Einlage bei Insolvenz des Geschäftsinhabers nach § 236 HGB",Examples.cases⟩

end GermanLegalLean.HGB.SilentPartnershipInsolvency
