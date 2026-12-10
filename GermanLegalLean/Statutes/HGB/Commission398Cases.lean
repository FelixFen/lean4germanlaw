import GermanLegalLean.Statutes.HGB.Commission398
import GermanLegalLean.Statutes.HGB.Commission397Cases

namespace GermanLegalLean.HGB.Commission398
namespace Examples

def purchasedGoods := Commission397.Examples.ownGoods
def owned : Review :=
  ⟨{ purchasedGoods with contract := { purchasedGoods.contract with direction := .purchase } },.yes⟩
def principalOwned : Review := { owned with security := Commission397.Examples.principalGoods }
def consentingThirdParty : Review := { owned with security := Commission397.Examples.thirdPartyGoods }
def missingConsent : Review := { owned with security := Commission397.Examples.noThirdPartyConsent }
def remedyUnavailable : Review := { owned with remediesAvailable := .no }
def remedyDisputed : Review := { owned with remediesAvailable := .disputed }
def noControl : Review := { owned with security := { owned.security with possession := .no } }
def securedTypeMissing : Review :=
  { owned with security := { owned.security with claim := { owned.security.claim with kind := .other } } }
def ownGoodsSecuringAccount : Review :=
  { owned with security := { owned.security with claim := Commission397.Examples.runningClaim } }

theorem priority_from_own_goods_preserves_security_requirements :
    owned.satisfaction.established ∧ owned.security.lien.established false ∧
    principalOwned.satisfaction.established ∧ consentingThirdParty.satisfaction.established ∧
    missingConsent.satisfaction.established false ∧ noControl.satisfaction.established false ∧
    securedTypeMissing.satisfaction.established false ∧ ownGoodsSecuringAccount.satisfaction.established := by decide

theorem eligible_security_can_be_realised_only_under_pledge_remedies :
    remedyUnavailable.satisfaction.established false ∧
    !(remedyDisputed.satisfaction.established || remedyDisputed.satisfaction.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.security.contract.assessment
  ⟨"hgb-commission-398-" ++ id,description,[
    a.finding satisfactionSource [satisfactionSource] "Der Kommissionär kann sich nach Maßgabe der Pfandverwertung aus dem Gut befriedigen"
      r.satisfaction],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "agent-owns-commission-goods" "Der Kommissionär ist selbst Eigentümer und die Pfandverwertungsvoraussetzungen liegen vor." owned,
  row "principal-owns-commission-goods" "Das Kommissionsgut gehört dem Kommittenten und haftet nach § 397." principalOwned,
  row "consenting-third-party-owns-commission-goods" "Ein zustimmender Dritter ist Eigentümer und ein gesetzliches Pfandrecht besteht." consentingThirdParty,
  row "nonconsenting-third-party" "Ein nicht zustimmender Dritter ist Eigentümer." missingConsent,
  row "remedy-unavailable" "Die Verwertungsvoraussetzungen fehlen bei einem Gut des Kommissionärs." remedyUnavailable,
  row "remedy-disputed" "Die Verwertungsreife ist streitig." remedyDisputed,
  row "control-lost" "Der Kommissionär besitzt das eigene Gut nicht mehr und kann auch nicht mittels eines Dokuments darüber verfügen." noControl,
  row "wrong-claim-category" "Der Kommissionär verfolgt eine ungesicherte Forderung gegen den Kommittenten." securedTypeMissing,
  row "running-account-own-goods" "Die zu deckende Forderung gegen den Kommittenten stammt aus laufender Rechnung in Kommissionsgeschäften." ownGoodsSecuringAccount
]

end Examples

def package : BGB.Package :=
  ⟨"commission-398","Befriedigungsrecht aus Kommissionsgut bei eigenem Eigentum nach § 398 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission398
