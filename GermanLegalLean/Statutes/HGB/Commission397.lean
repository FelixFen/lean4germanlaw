import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission397

abbrev specificSource := "hgb.397.1.transaction-specific-pledge"
abbrev accountSource := "hgb.397.2.running-commission-account-pledge"
abbrev controlSource := "hgb.397.3.possession-or-title-control"

inductive ClaimKind where
  | costs | commission | advance | loan | bill | otherObligation | runningAccount | other | unresolved
  deriving Repr

structure Claim where
  creditor : String
  debtor : String
  establishedClaim : Evidence
  kind : ClaimKind
  relatedGoodsId : String
  fromCurrentCommissionAccount : Evidence
  deriving Repr

def Claim.scope (c : Claim) (contract : Commission383.Contract) (source : String) : Guard := .all [
  contract.qualifies,
  .check "Das Forderungsverhältnis betrifft denselben Kommissionär und Kommittenten"
    (c.creditor == contract.agent && c.debtor == contract.principal),
  .fact "Die zu sichernde Forderung besteht" c.establishedClaim [source]]

def Claim.forGoods (c : Claim) (contract : Commission383.Contract) : Guard := .all [
  c.scope contract specificSource,
  .check "Die Forderung bezieht sich auf dasselbe Kommissionsgut" (c.relatedGoodsId == contract.subjectId),
  match c.kind with
  | .costs | .commission | .advance | .loan | .bill | .otherObligation => .top
  | .runningAccount | .other => .bottom
  | .unresolved => .fact "Die Forderungskategorie für das Kommissionsgut ist ungeklärt" .unknown [specificSource]]

def Claim.forRunningAccount (c : Claim) (contract : Commission383.Contract) : Guard := .all [
  c.scope contract accountSource,
  .fact "Die Forderung stammt aus laufender Rechnung in Kommissionsgeschäften"
    c.fromCurrentCommissionAccount [accountSource]]

def Claim.securedCategory (c : Claim) (contract : Commission383.Contract) : Guard :=
  .any [c.forGoods contract, c.forRunningAccount contract]

inductive Owner where
  | principal | consentingThirdParty (consent : Evidence) | agent | unknown
  deriving Repr

inductive Title where
  | billOfLading (effectivePower : Evidence)
  | loadingNote (effectivePower : Evidence)
  | warehouseReceipt (effectivePower : Evidence)
  | other | none | unknown
  deriving Repr

def Title.permitsDisposition (t : Title) : Guard :=
  match t with
  | .billOfLading power | .loadingNote power | .warehouseReceipt power =>
    .fact "Der Kommissionär kann mittels des Dokuments über das konkrete Gut verfügen" power [controlSource]
  | .other | .none => .bottom
  | .unknown => .fact "Die Verfügungsmacht aus einem zugelassenen Dokument ist ungeklärt" .unknown [controlSource]

structure Review where
  contract : Commission383.Contract
  claim : Claim
  isCommissionGoods : Evidence
  owner : Owner
  possession : Evidence
  dispositionViaTitle : Title
  deriving Repr

def Review.control (r : Review) : Guard := .all [
  r.contract.qualifies,
  .fact "Der Vermögensgegenstand ist das Kommissionsgut" r.isCommissionGoods [controlSource],
  .any [
    .fact "Der Kommissionär hat das Kommissionsgut im Besitz" r.possession [controlSource],
    r.dispositionViaTitle.permitsDisposition]]

def Review.transactionLien (r : Review) : Guard := .all [
  r.claim.forGoods r.contract, r.control,
  match r.owner with
  | .principal => .top
  | .consentingThirdParty consent =>
    .fact "Der dritte Eigentümer hat dem Kauf oder Verkauf des konkreten Gutes zugestimmt" consent [specificSource]
  | .agent => .bottom
  | .unknown => .fact "Die Eigentumszuordnung des Kommissionsgutes ist ungeklärt" .unknown [specificSource]]

def Review.runningAccountLien (r : Review) : Guard := .all [
  r.claim.forRunningAccount r.contract, r.control,
  match r.owner with
  | .principal => .top
  | .consentingThirdParty _ | .agent => .bottom
  | .unknown => .fact "Das Eigentum des Kommittenten ist ungeklärt" .unknown [accountSource]]

def Review.lien (r : Review) : Guard := .any [r.transactionLien,r.runningAccountLien]

def Review.agentOwnedGoods (r : Review) : Guard :=
  match r.owner with
  | .agent => .top
  | .principal | .consentingThirdParty _ => .bottom
  | .unknown => .fact "Das Eigentum des Kommissionärs ist ungeklärt" .unknown [controlSource]

end GermanLegalLean.HGB.Commission397
