import GermanLegalLean.Statutes.HGB.CurrentAccountSecurities
import GermanLegalLean.Statutes.HGB.CurrentAccountCases

namespace GermanLegalLean.HGB.CurrentAccountSecurities
namespace Examples

open CurrentAccount.Examples (closing noSurplus surplusOpen)

def base : Review := {
  closing := closing, specificClaim := "Kaufpreis F7", creditor := closing.balance.claimant
  recordedInThisClosing := .yes, closingRecognized := .yes, claimMinor := some 20000,
  securityKind := .pledge, validSecurityForClaim := .yes, coveredMinor := some 20000,
  thirdParty := "Dritter", jointlyLiableForClaim := .yes
}
def narrowCover := { base with coveredMinor := some 5000 }
def lowerClaim := { base with claimMinor := some 7000 }
def surety := { base with securityKind := .surety, jointlyLiableForClaim := .no }
def otherSecurity := { base with securityKind := .other }
def noSecurity := { base with securityKind := .absent }
def wrongSecurity := { base with validSecurityForClaim := .no }
def noRecognition := { base with closingRecognized := .no }
def incorrectRecord := { base with recordedInThisClosing := .no }
def noCredit := { base with closing := { closing with balance := noSurplus } }
def amountOpen := { base with closing := { closing with balance := surplusOpen } }
def accountDebtor := { base with thirdParty := closing.account.counterparty }
def thirdPartyStatusOpen := { base with jointlyLiableForClaim := .disputed }

set_option maxHeartbeats 600000

theorem security_enforcement_is_capped_by_the_claim_surplus_and_coverage :
    base.securityContinues.established ∧ base.securityLimitMinor = some 12000 ∧
    narrowCover.securityLimitMinor = some 5000 ∧ lowerClaim.securityLimitMinor = some 7000 ∧
    surety.securityContinues.established ∧ otherSecurity.securityContinues.established := by decide

theorem preservation_depends_on_actual_inclusion_acknowledgment_and_surplus :
    noRecognition.securityContinues.established false ∧ incorrectRecord.securityContinues.established false ∧
    noCredit.securityContinues.established false ∧ wrongSecurity.securityContinues.established false ∧
    !(amountOpen.securityContinues.established || amountOpen.securityContinues.established false) := by decide

theorem third_party_co_debtor_is_an_independent_route :
    base.jointDebtorLimitMinor = some 12000 ∧ lowerClaim.jointDebtorLimitMinor = some 7000 ∧
    noSecurity.jointDebtorContinues.established ∧ accountDebtor.jointDebtorContinues.established false ∧
    !(thirdPartyStatusOpen.jointDebtorContinues.established ||
      thirdPartyStatusOpen.jointDebtorContinues.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let check := r.closing.account.assess
  ⟨"hgb-current-account-securities-" ++ id,description,[
    check.finding securitySource [securitySource] "Die Sicherheit bleibt im Umfang der Deckung trotz Saldoanerkennung verwertbar"
      r.securityContinues,
    check.finding jointSource [jointSource] "Die Forderung bleibt im Umfang der Deckung gegen den dritten Gesamtschuldner durchsetzbar"
      r.jointDebtorContinues
  ],check.asOf.tick?,[],[]⟩

def cases := [
  row "pledge-and-joint-debtor" "Ein Pfand sichert die eingestellte Forderung. Ein Dritter haftet außerdem als Gesamtschuldner." base,
  row "limited-security-cover" "Die Sicherheit hat einen geringeren Deckungsbetrag als der Überschuss." narrowCover,
  row "claim-smaller-than-balance" "Die gesicherte Forderung liegt unter dem anerkannten Überschuss." lowerClaim,
  row "surety" "Eine Bürgschaft sichert die eingestellte Forderung." surety,
  row "other-security" "Die eingestellte Forderung ist in anderer Weise wirksam gesichert." otherSecurity,
  row "bare-joint-liability" "Ein dritter Gesamtschuldner haftet für die ansonsten ungesicherte Forderung." noSecurity,
  row "security-for-a-different-claim" "Die Sicherheit ist für eine andere Forderung bestellt." wrongSecurity,
  row "closing-not-recognized" "Der Rechnungsabschluss wurde noch nicht anerkannt." noRecognition,
  row "not-in-the-closing" "Die konkrete Forderung steht außerhalb des anerkannten Abschlusses." incorrectRecord,
  row "no-positive-balance" "Der anerkannte Abschluss ergibt kein Guthaben für den Forderungsinhaber." noCredit,
  row "balance-amount-open" "Ob und in welcher Höhe ein Guthaben verbleibt, ist offen." amountOpen,
  row "account-participant-is-not-a-third-party" "Die als Dritter bezeichnete Person ist selbst Kontokorrentbeteiligter." accountDebtor,
  row "joint-liability-disputed" "Die Gesamtschuldnerhaftung des Dritten ist streitig." thirdPartyStatusOpen
]

end Examples

def package : BGB.Package :=
  ⟨"current-account-securities","Sicherheiten und Gesamtschuld im Kontokorrent nach § 356 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CurrentAccountSecurities
