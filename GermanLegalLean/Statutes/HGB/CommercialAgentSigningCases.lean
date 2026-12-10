import GermanLegalLean.Statutes.HGB.CommercialAgentSigning
import GermanLegalLean.Statutes.HGB.CommercialAuthorityCases

namespace GermanLegalLean.HGB.CommercialAgentSigning
namespace Examples

def base := CommercialAuthority.Examples.review
def inVollmacht : Review := ⟨base,.yes,base.agent,.no,.yes,.yes⟩
def plain : Review := { inVollmacht with indicatesOrdinaryAuthority := .no }
def mislabelled : Review := { plain with indicatesProcuration := .yes }
def bothIndicators : Review := { inVollmacht with indicatesProcuration := .yes }
def unknownIndicator : Review := { inVollmacht with indicatesProcuration := .unknown }
def principalOpen : Review := { plain with identifiablePrincipal := .unknown }
def noAuthority : Review := { mislabelled with authority := CommercialAuthority.Examples.loan }
def wrongName : Review := { inVollmacht with signedName := "Unbestellte Person" }
def orally : Review := { inVollmacht with writtenSignature := .no }

set_option maxHeartbeats 600000

theorem no_procuration_indicator_may_be_used_even_with_an_ordinary_indicator :
    inVollmacht.omitsProcurationIndicator.established ∧ mislabelled.omitsProcurationIndicator.established false ∧
    bothIndicators.identifiesOrdinaryAuthority.established ∧ bothIndicators.properlySigned.established false := by decide

theorem signature_requires_indicator_expressing_the_actual_authority :
    inVollmacht.properlySigned.established ∧ plain.properlySigned.established false ∧
    wrongName.properlySigned.established false ∧ orally.properlySigned.established false := by decide

theorem signing_defect_does_not_decide_attribution_without_authority_and_context :
    plain.attributableDespiteSigningDefect.established ∧ mislabelled.attributableDespiteSigningDefect.established ∧
    noAuthority.attributableDespiteSigningDefect.established false ∧
    !(principalOpen.attributableDespiteSigningDefect.established ||
      principalOpen.attributableDespiteSigningDefect.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment :=
    ⟨r.authority.actingFor,r.authority.atTime,r.authority.grant.operation.pinnedVersionApplies⟩
  ⟨"hgb-commercial-agent-signing-" ++ id,details,[
    a.finding noProcurationSource [noProcurationSource] "Die Zeichnung enthält keinen Prokura andeutenden Zusatz"
      r.omitsProcurationIndicator,
    a.finding representativeSource [representativeSource] "Die Zeichnung bringt das ausgeübte Vollmachtsverhältnis zum Ausdruck"
      r.identifiesOrdinaryAuthority,
    a.finding "proper-signature" [noProcurationSource,representativeSource] "Die Zeichnung entspricht § 57 HGB" r.properlySigned,
    a.finding "attributable-despite-defect" [noProcurationSource,representativeSource]
      "Die Erklärung ist dem vertretenen Inhaber trotz Zeichnungsmangels zuzurechnen" r.attributableDespiteSigningDefect],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "in-vollmacht" "Der Handlungsbevollmächtigte zeichnet mit dem zutreffenden Vertretungszusatz." inVollmacht,
  row "plain-signature" "Die Zeichnung enthält keinen Vertretungszusatz. Der Prinzipal ist aus den Umständen erkennbar." plain,
  row "procuration-indicator" "Der Handlungsbevollmächtigte verwendet den Prokura andeutenden Zusatz ppa." mislabelled,
  row "combined-indicators" "Der Bevollmächtigte verwendet zusätzlich zum sachlich zutreffenden Zusatz ein Prokurakürzel." bothIndicators,
  row "indicator-open" "Ob ein ungewöhnlicher Zusatz als Prokurahinweis zu verstehen ist, bleibt offen." unknownIndicator,
  row "principal-open" "Ob sich der Vertretene aus den Umständen bestimmen lässt, ist ungeklärt." principalOpen,
  row "indicator-but-no-authority" "Die fehlerhafte Zeichnung betrifft eine Darlehensaufnahme ohne besondere Vollmacht." noAuthority,
  row "different-signer" "Eine andere Person als der geprüfte Bevollmächtigte zeichnet." wrongName,
  row "oral" "Die Erklärung wurde ohne schriftliche Zeichnung abgegeben." orally
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-agent-signing","Zeichnung und Vollmachtszusätze nach § 57 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgentSigning
