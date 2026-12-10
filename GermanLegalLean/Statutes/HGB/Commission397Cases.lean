import GermanLegalLean.Statutes.HGB.Commission397
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission397
namespace Examples

def contract := Commission383.Examples.contract
def linkedClaim : Claim := ⟨contract.agent,contract.principal,.yes,.commission,contract.subjectId,.no⟩
def runningClaim : Claim :=
  { linkedClaim with kind := .runningAccount, relatedGoodsId := "Warenlos 2", fromCurrentCommissionAccount := .yes }
def principalGoods : Review := ⟨contract,linkedClaim,.yes,.principal,.yes,.none⟩
def thirdPartyGoods : Review := { principalGoods with owner := .consentingThirdParty .yes }
def noThirdPartyConsent : Review := { principalGoods with owner := .consentingThirdParty .no }
def thirdPartyConsentOpen : Review := { principalGoods with owner := .consentingThirdParty .unknown }
def runningOnPrincipalGoods : Review := { principalGoods with claim := runningClaim }
def runningOnThirdPartyGoods : Review := { thirdPartyGoods with claim := runningClaim }
def outsideCommissionAccount : Review :=
  { runningOnPrincipalGoods with claim := { runningClaim with fromCurrentCommissionAccount := .no } }
def runningAccountOpen : Review :=
  { runningOnPrincipalGoods with claim := { runningClaim with fromCurrentCommissionAccount := .disputed } }
def wrongClaimDebtor : Review := { principalGoods with claim := { linkedClaim with debtor := "Seiler Werk GmbH" } }
def ownGoods : Review := { principalGoods with owner := .agent }
def unrelatedGoods : Review := { principalGoods with isCommissionGoods := .no }
def releasedGoods : Review := { principalGoods with possession := .no }
def billOfLading : Review := { releasedGoods with dispositionViaTitle := .billOfLading .yes }
def loadingNote : Review := { releasedGoods with dispositionViaTitle := .loadingNote .yes }
def warehouseReceipt : Review := { releasedGoods with dispositionViaTitle := .warehouseReceipt .yes }
def pureReceipt : Review := { releasedGoods with dispositionViaTitle := .other }
def lapsedTitle : Review := { releasedGoods with dispositionViaTitle := .warehouseReceipt .no }
def titleOpen : Review := { releasedGoods with dispositionViaTitle := .unknown }

theorem special_lien_against_consenting_third_party_is_limited_to_connected_claims :
    principalGoods.transactionLien.established ∧ thirdPartyGoods.transactionLien.established ∧
    noThirdPartyConsent.transactionLien.established false ∧ ownGoods.transactionLien.established false ∧
    runningOnThirdPartyGoods.lien.established false ∧ wrongClaimDebtor.lien.established false := by decide

theorem running_account_cannot_secure_ordinary_unconnected_claims_or_third_party_goods :
    runningOnPrincipalGoods.runningAccountLien.established ∧ outsideCommissionAccount.runningAccountLien.established false ∧
    runningOnThirdPartyGoods.runningAccountLien.established false ∧
    !(runningAccountOpen.runningAccountLien.established || runningAccountOpen.runningAccountLien.established false) := by decide

theorem possession_or_one_of_three_titles_must_give_control :
    principalGoods.control.established ∧ releasedGoods.control.established false ∧
    billOfLading.control.established ∧ loadingNote.control.established ∧ warehouseReceipt.control.established ∧
    pureReceipt.control.established false ∧ lapsedTitle.control.established false ∧ unrelatedGoods.control.established false ∧
    !(titleOpen.control.established || titleOpen.control.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.contract.assessment
  ⟨"hgb-commission-397-" ++ id,description,[
    a.finding specificSource [specificSource] "Das Gut sichert eine Forderung aus demselben Kommissionsgeschäft" r.transactionLien,
    a.finding accountSource [accountSource] "Das Gut des Kommittenten sichert eine Forderung aus laufender Rechnung"
      r.runningAccountLien,
    a.finding controlSource [controlSource] "Der Kommissionär besitzt das Gut oder kann mittels eines benannten Dokuments darüber verfügen"
      r.control],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "connected-principal-goods" "Die Provision des Kommissionärs betrifft das in seinem Besitz befindliche Gut des Kommittenten." principalGoods,
  row "consenting-third-party" "Der Eigentümer als Dritter hat dem Verkauf des belasteten Gutes zugestimmt." thirdPartyGoods,
  row "no-third-party-consent" "Der Eigentümer als Dritter hat den Verkauf des belasteten Gutes untersagt." noThirdPartyConsent,
  row "consent-unresolved" "Die Zustimmung des dritten Eigentümers steht noch nicht fest." thirdPartyConsentOpen,
  row "running-account-principal-goods" "Das Gut des Kommittenten sichert eine Forderung aus früheren Kommissionsgeschäften der laufenden Rechnung." runningOnPrincipalGoods,
  row "running-account-third-party-goods" "Der Kommissionär will eine Forderung aus der laufenden Rechnung mit dem Gut eines Dritten sichern." runningOnThirdPartyGoods,
  row "unrelated-to-running-account" "Die Forderung stammt weder aus dem konkreten Geschäft noch aus laufender Rechnung in Kommissionsgeschäften." outsideCommissionAccount,
  row "running-account-disputed" "Die Zuordnung zur laufenden Rechnung in Kommissionsgeschäften ist streitig." runningAccountOpen,
  row "another-debtor" "Die zu sichernde Forderung richtet sich gegen eine andere Person als den Kommittenten." wrongClaimDebtor,
  row "agent-owned-goods" "Der Gegenstand gehört dem Kommissionär selbst." ownGoods,
  row "not-commission-goods" "Ein nicht mit der Kommission verknüpfter Gegenstand ist im Besitz des Kommissionärs." unrelatedGoods,
  row "no-possession-or-title" "Das Gut ist herausgegeben und ein Dokument verschafft keine Verfügungsmacht." releasedGoods,
  row "bill-of-lading" "Ein wirksames Konnossement erlaubt die Verfügung über das nicht besessene Gut." billOfLading,
  row "loading-note" "Ein wirksamer Ladeschein erlaubt die Verfügung über das nicht besessene Gut." loadingNote,
  row "warehouse-receipt" "Ein wirksamer Lagerschein erlaubt die Verfügung über das nicht besessene Gut." warehouseReceipt,
  row "ordinary-receipt" "Ein gewöhnlicher Empfangsbeleg ersetzt Besitz oder Verfügungsmacht aus einem benannten Dokument nicht." pureReceipt,
  row "lapsed-title" "Ein Lagerschein begründet keine dauernde Verfügungsmacht mehr." lapsedTitle,
  row "title-unresolved" "Der Kommissionär hat keinen Besitz. Art oder Wirkung des Dokuments sind ungeklärt." titleOpen
]

end Examples

def package : BGB.Package :=
  ⟨"commission-397","Pfandrecht an Kommissionsgut aus Einzelgeschäft oder laufender Rechnung nach § 397 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission397
