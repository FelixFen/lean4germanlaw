import GermanLegalLean.Statutes.HGB.ProcuristSigning
import GermanLegalLean.Statutes.HGB.ProcurationLimitsCases

namespace GermanLegalLean.HGB.ProcuristSigning

namespace Examples

def eva : Signature := ⟨"Eva Brandt","Brandt",.yes,"ppa.",.yes⟩
def franz : Signature := ⟨"Franz Linden","Franz Linden",.yes,"als Prokurist",.yes⟩
def normal : Review :=
  ⟨ProcurationLimits.Examples.ordinary,.yes,"Riedel e.K.","Riedel e.K.",.yes,[eva]⟩
def longForm : Review := { normal with signatures := [{ eva with addition := "per Prokura" }] }
def noFirm : Review := { normal with displayedFirm := "" }
def anotherFirm : Review := { normal with displayedFirm := "Riedel KG" }
def noName : Review := { normal with signatures := [{ eva with displayedName := "" }] }
def wrongName : Review := { normal with signatures := [{ eva with displayedName := "Linden", nameIdentifiesSigner := .no }] }
def noSuffix : Review := { normal with signatures := [{ eva with addition := "" }] }
def generalSuffix : Review := { normal with signatures := [{ eva with addition := "i.V.", indicatesProcuration := .no }] }
def uncertainSuffix : Review :=
  { normal with signatures := [{ eva with addition := "P.", indicatesProcuration := .unknown }] }
def oral : Review := { normal with writtenDeclaration := .no, signatures := [] }
def unusedAuthority : Review := { normal with authority :=
  { ProcurationLimits.Examples.ordinary with scope := ProcurationScope.Examples.afterRevocation } }
def collective : Review := { normal with signatures := [eva,franz], authority :=
  { ProcurationLimits.Examples.ordinary with scope := ProcurationScope.Examples.withBoth } }
def collectiveBadSuffix : Review := { collective with signatures := [eva,{ franz with addition := "" }] }
def missingCoSigner : Review := { collective with signatures := [eva], authority :=
  { ProcurationLimits.Examples.ordinary with scope := ProcurationScope.Examples.loneCollectiveSigner } }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem proper_signing_requires_firm_name_and_procuration_indicator :
    normal.properlySigned.established ∧ longForm.properlySigned.established ∧
    collective.properlySigned.established ∧ noFirm.properlySigned.established false ∧
    anotherFirm.properlySigned.established false ∧ noName.properlySigned.established false ∧
    wrongName.properlySigned.established false ∧ generalSuffix.properlySigned.established false ∧
    !(uncertainSuffix.properlySigned.established || uncertainSuffix.properlySigned.established false) := by decide

theorem signing_defect_does_not_replace_or_negate_actual_authority :
    noSuffix.properlySigned.established false ∧ noSuffix.bindingDespiteSignatureDefect.established ∧
    collectiveBadSuffix.bindingDespiteSignatureDefect.established ∧
    missingCoSigner.bindingDespiteSignatureDefect.established false ∧
    unusedAuthority.bindingDespiteSignatureDefect.established false ∧
    oral.bindingDespiteSignatureDefect.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let scope := r.authority.scope
  let a : CompanyRegister.Assessment := ⟨scope.actingFor,scope.atTime,scope.grant.operation.pinnedVersionApplies⟩
  ⟨"hgb-procurist-signing-" ++ id,details,[
    a.finding signingSource [signingSource] "Die Zeichnung weist Firma, Namen und Prokurazusatz ordnungsgemäß aus" r.properlySigned,
    a.finding "binding-despite-signing-defect" [signingSource]
      "Der Zeichnungsmangel lässt die Bindung im geprüften Vertretungsumfang unberührt" r.bindingDespiteSignatureDefect],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ppa" "Die Prokuristin fügt der Firma ihren Namen mit ppa bei." normal,
  row "long-form" "Die Prokuristin verwendet den ausgeschriebenen Hinweis per Prokura." longForm,
  row "no-firm" "Das Schreiben lässt die Firma des vertretenen Inhabers weg." noFirm,
  row "wrong-firm" "Die bezeichnete Firma stimmt mit der Firma des Inhabers nicht überein." anotherFirm,
  row "missing-name" "Ein Name fehlt in der Zeichnung." noName,
  row "wrong-name" "Der im Schreiben hinzugefügte Name bezeichnet eine andere Person." wrongName,
  row "no-suffix" "Der Prokurazusatz fehlt bei bestehender und ausgeübter Vertretungsmacht." noSuffix,
  row "generic-authority" "Der Zusatz i.V. weist allein auf eine Vertretung hin." generalSuffix,
  row "uncertain-suffix" "Ob die gebrauchte Abkürzung auf Prokura hinweist, ist ungeklärt." uncertainSuffix,
  row "oral" "Die Erklärung wird ausschließlich mündlich abgegeben." oral,
  row "expired-grant" "Der Unterzeichner verwendet ppa nach Erlöschen der Prokura." unusedAuthority,
  row "both-procurists" "Die erforderlichen Gesamtprokuristen zeichnen mit Namen und eindeutigen Zusätzen." collective,
  row "joint-suffix-missing" "Beide erforderlichen Gesamtprokuristen handeln, einer lässt den Zusatz weg." collectiveBadSuffix,
  row "joint-procurist-missing" "Nur ein Gesamtprokurist wirkt mit und verwendet ppa." missingCoSigner
]

end Examples

def package : BGB.Package :=
  ⟨"procurist-signing","Firmenzeichnung des Prokuristen nach § 51 HGB",Examples.cases⟩

end GermanLegalLean.HGB.ProcuristSigning
