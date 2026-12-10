import GermanLegalLean.Statutes.HGB.WarehouseReceiptEffect

namespace GermanLegalLean.HGB.WarehouseReceiptDefenses

abbrev allowedSource := "hgb.475f.1.1.permitted-defences-against-entitled-holder"
abbrev referenceSource := "hgb.475f.1.2.mere-reference-not-document-content"

inductive TermLocation where
  | writtenInReceipt | merelyReferenced | absent | unresolved
  deriving Repr

def TermLocation.inReceipt : TermLocation → Guard
  | .writtenInReceipt => .top
  | .merelyReferenced | .absent => .bottom
  | .unresolved => .fact "Ob die Regelung im Lagerschein steht, ist ungeklärt" .unknown [referenceSource]

def TermLocation.referenceExcluded : TermLocation → Guard
  | .merelyReferenced => .top
  | .writtenInReceipt | .absent => .bottom
  | .unresolved => .fact "Ob lediglich auf eine Vereinbarung verwiesen wird, ist ungeklärt" .unknown [referenceSource]

structure Defense where
  claim : WarehouseReceiptEffect.DocumentaryClaim
  keeperId : String
  defenseId : String
  concernsValidityOfReceiptStatements : Evidence
  followsFromReceiptTerm : Evidence
  location : TermLocation
  directlyAgainstClaimant : Evidence
  deriving Repr

def Defense.scope (d : Defense) : Guard := .all [
  d.claim.mayAssert,
  .check "Der Lagerhalter und die geltend gemachte Einwendung sind bestimmt"
    (!d.defenseId.isEmpty && d.keeperId == d.claim.holder.receipt.issue.keeperId)]

def Defense.fromReceiptContent (d : Defense) : Guard := .all [
  d.location.inReceipt,
  .fact "Die Einwendung ergibt sich aus der konkret bezeichneten Regelung" d.followsFromReceiptTerm [allowedSource]]

def Defense.mayRaise (d : Defense) : Guard := .all [
  d.scope,
  .any [
    .fact "Die Einwendung betrifft die Gültigkeit einer Erklärung im Lagerschein"
      d.concernsValidityOfReceiptStatements [allowedSource],
    d.fromReceiptContent,
    .fact "Die Einwendung steht gerade diesem Lagerhalter unmittelbar gegen den Anspruchsteller zu"
      d.directlyAgainstClaimant [allowedSource]]]

def Defense.excludesMerelyReferencedTerm (d : Defense) : Guard :=
  .all [d.scope,d.location.referenceExcluded,.deny d.fromReceiptContent]

end GermanLegalLean.HGB.WarehouseReceiptDefenses
