import GermanLegalLean.Statutes.HGB.WarehouseReceiptDefenses
import GermanLegalLean.Statutes.HGB.WarehouseReceiptEffectCases

namespace GermanLegalLean.HGB.WarehouseReceiptDefenses
namespace Examples

def receiptTerm : Defense :=
  ⟨WarehouseReceiptEffect.Examples.properClaim,"Lager Nord","Zurückbehaltungsregel",.no,.yes,
    .writtenInReceipt,.no⟩
def mereReference : Defense := { receiptTerm with location := .merelyReferenced }
def directlyApplicable : Defense := { mereReference with directlyAgainstClaimant := .yes }
def otherPerson : Defense := { mereReference with defenseId := "Anspruch gegen früheren Inhaber" }
def documentValidity : Defense :=
  { receiptTerm with
    defenseId := "Gültigkeit der Erklärung"
    concernsValidityOfReceiptStatements := .yes
    followsFromReceiptTerm := .no
    location := .absent }
def followsNoText : Defense := { receiptTerm with followsFromReceiptTerm := .no }
def unknownLocation : Defense := { receiptTerm with location := .unresolved }
def wrongKeeper : Defense := { receiptTerm with keeperId := "Lager Süd" }
def rebuttedClaim : Defense := { receiptTerm with claim := WarehouseReceiptEffect.Examples.refutedClaim }

theorem independent_defence_channels_are_disjunctive :
    receiptTerm.mayRaise.established ∧ documentValidity.mayRaise.established ∧
    directlyApplicable.mayRaise.established ∧ followsNoText.mayRaise.established false ∧
    wrongKeeper.mayRaise.established false ∧ rebuttedClaim.mayRaise.established false := by decide

theorem mere_reference_is_not_a_document_defence :
    mereReference.excludesMerelyReferencedTerm.established ∧
    mereReference.fromReceiptContent.established false ∧
    receiptTerm.excludesMerelyReferencedTerm.established false ∧
    mereReference.mayRaise.established false ∧
    directlyApplicable.mayRaise.established ∧
    !(unknownLocation.mayRaise.established || unknownLocation.mayRaise.established false) := by decide

def row (id details : String) (d : Defense) : BGB.PackageCase :=
  let a := d.claim.holder.receipt.issue.assessment
  ⟨"hgb-warehouse-receipt-defenses-" ++ id,details,[
    a.finding allowedSource [allowedSource] "Die betreffende Einwendung kann dem aus dem Lagerschein Berechtigten entgegengesetzt werden"
      d.mayRaise,
    a.finding referenceSource [referenceSource] "Die bloß in Bezug genommene Vereinbarung ist als Lagerscheininhalt ausgeschlossen"
      d.excludesMerelyReferencedTerm],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "stated-term" "Eine im Lagerschein abgedruckte Regelung stützt die Einwendung des Lagerhalters." receiptTerm,
  row "document-validity" "Der Lagerhalter macht eine Einwendung gegen die Gültigkeit einer im Schein enthaltenen Erklärung geltend." documentValidity,
  row "mere-reference" "Der Schein verweist lediglich auf die AGB des Lagerhalters." mereReference,
  row "direct-against-claimant" "Der Lagerhalter hat eine unmittelbare Einwendung aus eigener Vereinbarung mit dem jetzigen Berechtigten. Der Lagerschein verweist nur auf die Vereinbarung." directlyApplicable,
  row "direct-against-other" "Der persönliche Anspruch richtet sich allein gegen den früheren Inhaber." otherPerson,
  row "printed-but-unrelated" "Der Lagerschein enthält eine Regelung. Sie trägt die konkrete Einwendung nicht." followsNoText,
  row "content-open" "Es ist ungeklärt, ob die nachgereichten Bedingungen im Lagerschein enthalten sind." unknownLocation,
  row "wrong-keeper" "Ein nicht zuständiger Lagerhalter versucht eine Einwendung geltend zu machen." wrongKeeper,
  row "rebutted-claim" "Die Anspruchsperson ist nachweislich nicht aus dem Lagerschein berechtigt." rebuttedClaim
]

end Examples

def package : BGB.Package :=
  ⟨"warehouse-receipt-defenses","Einwendungsgruppen und bloße Verweisungen nach § 475f HGB",Examples.cases⟩

end GermanLegalLean.HGB.WarehouseReceiptDefenses
