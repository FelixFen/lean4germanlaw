import GermanLegalLean.Statutes.HGB.CurrentAccount

namespace GermanLegalLean.HGB.CurrentAccountSecurities

open CurrentAccount (Closing)

abbrev securitySource := "hgb.356.1.1.security-despite-recognized-closing"
abbrev jointSource := "hgb.356.2.1.third-party-joint-debtor"

inductive SecurityKind where
  | pledge | surety | other | absent | unresolved
  deriving Repr

structure Review where
  closing : Closing
  specificClaim : String
  creditor : String
  recordedInThisClosing : Evidence
  closingRecognized : Evidence
  claimMinor : Option Nat
  securityKind : SecurityKind
  validSecurityForClaim : Evidence
  coveredMinor : Option Nat
  thirdParty : String
  jointlyLiableForClaim : Evidence
  deriving Repr

private def positiveAmount (amount : Option Nat) (description source : String) : Guard :=
  match amount with
  | some value => .check description (value > 0)
  | none => .fact description .unknown [source]

def Review.overlaps (r : Review) (source : String) : Guard := .all [
  r.closing.establishedClosing,
  .fact "Der Rechnungsabschluss ist anerkannt" r.closingRecognized [source],
  .check "Die bezeichnete Forderung steht dem Gläubiger des Überschusses zu"
    (!r.specificClaim.isEmpty && !r.creditor.isEmpty && r.creditor == r.closing.balance.claimant),
  .fact "Die bezeichnete Forderung wurde in diesen Abschluss aufgenommen"
    r.recordedInThisClosing [source],
  positiveAmount r.claimMinor "Aus der eingestellten Forderung ist ein Betrag offen" source,
  r.closing.balance.positiveSurplus r.closing.account source]

def Review.securityContinues (r : Review) : Guard := .all [
  r.overlaps securitySource,
  match r.securityKind with
  | .pledge | .surety | .other => .top
  | .absent => .bottom
  | .unresolved => .fact "Eine Sicherheit liegt vor" .unknown [securitySource],
  .fact "Die Sicherheit ist wirksam und deckt die bezeichnete Forderung"
    r.validSecurityForClaim [securitySource],
  positiveAmount r.coveredMinor "Die Sicherheit hat einen positiven Deckungsbetrag" securitySource]

def Review.jointDebtorContinues (r : Review) : Guard := .all [
  r.overlaps jointSource,
  .check "Der bezeichnete Dritte ist außerhalb des Kontokorrentverhältnisses"
    (!r.thirdParty.isEmpty && !r.closing.account.hasParticipant r.thirdParty),
  .fact "Der Dritte haftet für die eingestellte Forderung als Gesamtschuldner"
    r.jointlyLiableForClaim [jointSource]]

def Review.securityLimitMinor (r : Review) : Option Nat := do
  if !r.securityContinues.established then none else
    let claim ← r.claimMinor
    let surplus ← r.closing.balance.surplusMinor
    let cover ← r.coveredMinor
    return min cover (min surplus claim)

def Review.jointDebtorLimitMinor (r : Review) : Option Nat := do
  if !r.jointDebtorContinues.established then none else
    let claim ← r.claimMinor
    let surplus ← r.closing.balance.surplusMinor
    return min surplus claim

end GermanLegalLean.HGB.CurrentAccountSecurities
