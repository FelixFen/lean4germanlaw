import GermanLegalLean.Statutes.HGB.SilentPartnership

namespace GermanLegalLean.HGB.SilentPartnership
namespace Examples

def base := CommercialBusiness.Examples.establishedTrade
def participation : Participation := ⟨base,.ordinary,"Franz Linden",.yes,.yes⟩
def ownBusiness : Participation := { participation with partner := base.business.operator }
def noAgreement : Participation := { participation with agreement := .no }
def noContribution : Participation := { participation with contributionPromised := .no }
def freeProfession : Participation := { participation with merchantBasis := .excluded }
def uncertainMerchant : Participation := { participation with merchantBasis := .unresolved }
def assetDate : BGB.AvoidanceGrounds.Moment := ⟨date("2026-03-01"),0⟩
def performance : Performance :=
  ⟨base.business.id,participation.partner,"Überweisung 115",.proprietor base.business.operator,.occurred assetDate,.yes,.yes⟩
def unpaid : Performance := { performance with performed := .absent }
def wrongEstate : Performance := { performance with destination := .pooledPartnershipAssets }
def differentProprietor : Performance := { performance with destination := .proprietor "Anderer Betriebsinhaber" }
def differentBusiness : Performance := { performance with businessId := "Anderer Betrieb" }
def noConsideration : Performance := { performance with satisfiesPromisedContribution := .no }
def transferUnknown : Performance := { performance with vestedInSpecifiedDestination := .unknown }
def inKind : Performance := { performance with assetId := "Übereignung Maschine A" }
def trade : Transaction := ⟨base.business.id,base.business.operator,"Nora Weber",.occurred assetDate,.yes,.personally⟩
def representativeTrade : Transaction := { trade with action := .representative .yes }
def attemptedTrade : Transaction := { trade with action := .representative .unknown }
def nonBusinessTrade : Transaction := { trade with partOfBusiness := .no }
def ownAccount : Transaction := { trade with action := .forOwnAccount }
def otherOperation : Transaction := { trade with businessId := "Anderer Betrieb" }
def notConcluded : Transaction := { trade with concluded := .absent }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem undertaking_requires_distinct_investor_and_qualifying_business :
    participation.mustContributeToProprietor.established ∧ ownBusiness.mustContributeToProprietor.established false ∧
    noAgreement.mustContributeToProprietor.established false ∧ noContribution.mustContributeToProprietor.established false ∧
    freeProfession.mustContributeToProprietor.established false ∧
    !(uncertainMerchant.mustContributeToProprietor.established || uncertainMerchant.mustContributeToProprietor.established false) := by decide

theorem performance_transfers_the_promised_asset_into_the_right_proprietors_assets :
    (performance.transfersToProprietor participation).established ∧ (inKind.transfersToProprietor participation).established ∧
    (unpaid.transfersToProprietor participation).established false ∧ (wrongEstate.transfersToProprietor participation).established false ∧
    (differentProprietor.transfersToProprietor participation).established false ∧
    (differentBusiness.transfersToProprietor participation).established false ∧
    (noConsideration.transfersToProprietor participation).established false ∧
    !((transferUnknown.transfersToProprietor participation).established ||
      (transferUnknown.transfersToProprietor participation).established false) := by decide

theorem business_transactions_bind_only_proprietor_under_silent_participation :
    (trade.proprietorAloneThroughBusiness participation).established ∧
    (representativeTrade.proprietorAloneThroughBusiness participation).established ∧
    (trade.proprietorAloneThroughBusiness freeProfession).established false ∧
    (nonBusinessTrade.proprietorAloneThroughBusiness participation).established false ∧
    (ownAccount.proprietorAloneThroughBusiness participation).established false ∧
    (otherOperation.proprietorAloneThroughBusiness participation).established false ∧
    (notConcluded.proprietorAloneThroughBusiness participation).established false ∧
    !((attemptedTrade.proprietorAloneThroughBusiness participation).established ||
      (attemptedTrade.proprietorAloneThroughBusiness participation).established false) := by decide

private def row (id details : String) (p : Participation := participation)
    (x : Performance := performance) (t : Transaction := trade) : BGB.PackageCase :=
  let check := p.assessment
  ⟨"hgb-silent-partnership-" ++ id,details,[
    check.finding "contribution-required" [contributionSource] "Die Vermögenseinlage ist in das Vermögen des Geschäftsinhabers zu leisten"
      p.mustContributeToProprietor,
    check.finding contributionSource [contributionSource] "Die geschuldete Einlage ist auf den Geschäftsinhaber übergegangen"
      (x.transfersToProprietor p),
    check.finding externalSource [externalSource] "Aus dem Betriebsgeschäft wird aufgrund der stillen Beteiligung allein der Inhaber berechtigt und verpflichtet"
      (t.proprietorAloneThroughBusiness p)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "regular" "Die vereinbarte Einlage ist dem Geschäftsinhaber wirksam zugeflossen.",
  row "own-business" "Die Person soll sich als stiller Gesellschafter am eigenen Handelsgeschäft beteiligen." ownBusiness,
  row "no-agreement" "Es besteht kein Gesellschaftsvertrag über eine stille Beteiligung." noAgreement,
  row "no-promised-contribution" "Eine Vermögenseinlage wurde nicht vereinbart." noContribution,
  row "no-commercial-business" "Der Inhaber übt einen freien Beruf außerhalb eines Handelsgewerbes aus." freeProfession,
  row "trade-status-open" "Die Einordnung als Handelsgewerbe steht noch nicht fest." uncertainMerchant,
  row "unpaid" "Die Einlage wurde versprochen, aber noch nicht geleistet." (x := unpaid),
  row "pooled-assets" "Die Einlage soll in gemeinschaftliches Gesellschaftsvermögen gelangt sein." (x := wrongEstate),
  row "different-proprietor" "Die Leistung ist in das Vermögen eines anderen Geschäftsinhabers gelangt." (x := differentProprietor),
  row "other-business" "Die Leistung betrifft die Einlage in einen anderen Betrieb." (x := differentBusiness),
  row "nonmatching-performance" "Die Leistung erfüllt den konkreten Einlageanspruch nicht." (x := noConsideration),
  row "transfer-open" "Ob die Leistung wirksam in das Vermögen des Inhabers übergegangen ist, bleibt ungeklärt." (x := transferUnknown),
  row "asset-in-kind" "Die geschuldete Maschine wurde dem Geschäftsinhaber wirksam übereignet." (x := inKind),
  row "representation" "Der stille Gesellschafter schließt mit Vertretungsmacht im Namen des Inhabers ab." (t := representativeTrade),
  row "representation-open" "Die Vertretungsmacht des Handelnden ist noch nicht festgestellt." (t := attemptedTrade),
  row "outside-trade" "Das Geschäft ist ein Privatgeschäft und gehört nicht zu diesem Handelsgewerbe." (t := nonBusinessTrade),
  row "own-account" "Die handelnde Person schließt das Geschäft auf eigene Rechnung ab." (t := ownAccount),
  row "unrelated-operation" "Der Vertrag ist einem anderen Betrieb zuzuordnen." (t := otherOperation),
  row "not-concluded" "Das bezeichnete Geschäft wurde noch nicht abgeschlossen." (t := notConcluded)
]

end Examples

def package : BGB.Package := ⟨"silent-partnership","Vermögenseinlage und Außenwirkung der stillen Gesellschaft nach § 230 HGB",Examples.cases⟩

end GermanLegalLean.HGB.SilentPartnership
