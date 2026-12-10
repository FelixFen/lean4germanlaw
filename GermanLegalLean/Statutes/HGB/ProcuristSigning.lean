import GermanLegalLean.Statutes.HGB.ProcurationLimits

namespace GermanLegalLean.HGB.ProcuristSigning

abbrev signingSource := "hgb.51.1.sign-with-firm-name-and-procuration-indication"

structure Signature where
  signer : String
  displayedName : String
  nameIdentifiesSigner : Evidence
  addition : String
  indicatesProcuration : Evidence
  deriving Repr

def Signature.proper (s : Signature) : Guard := .all [
  .check "Name und Zusatz des Prokuristen sind beigefügt"
    (!s.signer.isEmpty && !s.displayedName.isEmpty && !s.addition.isEmpty),
  .fact "Der beigefügte Name bezeichnet diesen Prokuristen" s.nameIdentifiesSigner [signingSource],
  .fact "Der Zusatz deutet Prokura an" s.indicatesProcuration [signingSource]]

structure Review where
  authority : ProcurationLimits.Review
  writtenDeclaration : Evidence
  relevantFirm : String
  displayedFirm : String
  firmBelongsToPrincipal : Evidence
  signatures : List Signature
  deriving Repr

def Review.properlySigned (r : Review) : Guard :=
  let signers := r.authority.scope.signers
  .all [
    r.authority.scope.procurationOperates,
    .fact "Der Prokurist zeichnet eine schriftlich niedergelegte Erklärung" r.writtenDeclaration [signingSource],
    .check "Die Zeichnung führt die vollständige Firma des Vertretenen"
      (!r.relevantFirm.isEmpty && r.displayedFirm == r.relevantFirm),
    .fact "Die bezeichnete Firma gehört zum vertretenen Inhaber" r.firmBelongsToPrincipal [signingSource],
    .check "Die Zeichnung enthält genau die Unterschriften der mitwirkenden Prokuristen"
      (r.signatures.length == signers.length && signers.all (fun signer => r.signatures.any (·.signer == signer))),
    .all (r.signatures.map Signature.proper)]

def Review.bindingDespiteSignatureDefect (r : Review) : Guard := .all [
  .fact "Die Erklärung wurde schriftlich abgegeben" r.writtenDeclaration [signingSource],
  .deny r.properlySigned, r.authority.bindsPrincipal]

end GermanLegalLean.HGB.ProcuristSigning
