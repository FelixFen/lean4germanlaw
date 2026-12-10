import GermanLegalLean.Statutes.BGB.WorkContracts

namespace GermanLegalLean.BGB.DevelopmentContracts

open WorkContracts (fact gap WorkRef Review)

abbrev contractSource := "bgb.650u.1.1.development-contract-combines-work-and-title"
abbrev constructionSource := "bgb.650u.1.2.work-rules-for-construction-component"
abbrev landSource := "bgb.650u.1.3.purchase-rules-for-title-claim"
abbrev exclusionsSource := "bgb.650u.2.1.excluded-provisions-for-development-contracts"

inductive SiteKind where
  | house
  | comparableBuilding (comparability : Evidence)
  | other | unknown | disputed
  deriving Repr

def SiteKind.qualifies (site : SiteKind) : Guard :=
  match site with
  | .house => .top
  | .comparableBuilding comparable => fact contractSource "Bauwerk ist für diese Regelung mit einem Haus vergleichbar" comparable
  | .other => .bottom
  | .unknown => gap contractSource "Das bezeichnete Bauobjekt ist als Haus oder vergleichbares Bauwerk eingeordnet"
  | .disputed => fact contractSource "Einordnung des Bauobjekts ist streitig" .disputed

inductive WorkKind where
  | construction | conversion | other | unknown | disputed
  deriving Repr

def WorkKind.qualifies : WorkKind → Guard
  | .construction | .conversion => .top
  | .other => .bottom
  | .unknown => gap contractSource "Geschuldete Tätigkeit ist als Errichtung oder Umbau eingeordnet"
  | .disputed => fact contractSource "Rechtliche Einordnung der geschuldeten Tätigkeit ist streitig" .disputed

inductive LandRight where
  | ownershipTransfer | buildingRightEstablishment | buildingRightTransfer
  deriving DecidableEq, Repr

def LandRight.label : LandRight → String
  | .ownershipTransfer => "Übertragung des Grundstückseigentums"
  | .buildingRightEstablishment => "Bestellung des Erbbaurechts"
  | .buildingRightTransfer => "Übertragung des Erbbaurechts"

structure TitleClaim where
  contract : WorkRef
  claimId : String
  claimant : String
  debtor : String
  land : String
  right : LandRight
  deriving BEq, Repr

inductive TitleComponent where
  | duty (claim : TitleClaim) (partOfThisContract : Evidence)
  | noDutyAfterReview | unknown | disputed
  deriving Repr

inductive PurchaserKind where
  | naturalPerson (actsAsConsumerInThisContract : Evidence)
  | publicEntityOrPublicFund
  | otherLegalPerson
  | unknown | disputed
  deriving Repr

structure Case where
  review : Review
  site : SiteKind
  activity : WorkKind
  land : String
  isWorkOwedUnderThisContract : Evidence := .unknown
  title : TitleComponent := .unknown
  purchaserKind : PurchaserKind := .unknown
  deriving Repr

def TitleClaim.matched (claim : TitleClaim) (c : Case) : Guard := .all [
  c.review.ref.identified,
  .check "Der bezeichnete Anspruch knüpft an das Grundstück des Bauvorhabens und die zugeordneten Vertragsparteien an"
    (claim.contract == c.review.ref && !claim.claimId.isEmpty && !c.land.isEmpty && claim.land == c.land &&
      claim.debtor == c.review.ref.contractor && claim.claimant == c.review.ref.customer)]

def Case.workQualified (c : Case) : Guard := .all [
  c.review.scope contractSource,c.site.qualifies,c.activity.qualifies,
  .check "Grundstück des konkret geschuldeten Bauvorhabens ist bezeichnet" !c.land.isEmpty,
  fact contractSource "Unternehmer schuldet die Errichtung oder den Umbau aus genau diesem Vertrag" c.isWorkOwedUnderThisContract]

def Case.titleQualified (c : Case) : Guard :=
  match c.title with
  | .duty claim included => .all [claim.matched c,
    fact contractSource "Unternehmer schuldet die bezeichnete Eigentumsübertragung oder das Erbbaurecht aus demselben Vertrag" included]
  | .noDutyAfterReview => fact contractSource "Der Vertrag enthält eine Pflicht zur Grundstücksübertragung oder zum Erbbaurecht" .no
  | .unknown => gap contractSource "Grundstücksübertragung oder Pflicht zur Bestellung oder Übertragung eines Erbbaurechts"
  | .disputed => fact contractSource "Vertragliche Verpflichtung zur Grundstücksübertragung oder zum Erbbaurecht ist streitig" .disputed

def Case.qualifies (c : Case) : Guard := .all [c.workQualified,c.titleQualified]

def Case.constructionLaw (c : Case) (work : WorkRef) : Guard := .all [
  c.qualifies,
  .check "Geprüfte Verpflichtung zur Bauleistung gehört zum bezeichneten Bauträgervertrag" (work == c.review.ref)]

def Case.purchaseLaw (c : Case) (query : TitleClaim) : Guard := .all [
  c.qualifies,query.matched c,
  match c.title with
  | .duty claim _ => .check "Die Prüfung betrifft genau den aus diesem Vertrag geschuldeten Anspruch" (query == claim)
  | .noDutyAfterReview => .bottom
  | .unknown | .disputed => gap landSource "Anspruchsgegenstand ist rechtlich bestimmt"]

inductive WorkRule where
  | freeTermination | terminationForCause
  | variation | variationPrice | interimRelief | constructionMortgage
  | descriptionAsTerms | interpretationOfDescription | constructionSchedule
  | withdrawal | advanceCap | consumerPerformanceSecurity
  | progressSecurity | buildingDescription | constructionDocuments
  | other
  deriving DecidableEq, Repr

def WorkRule.exclusions : List WorkRule := [.freeTermination,.terminationForCause,.variation,.variationPrice,
  .interimRelief,.constructionMortgage,.descriptionAsTerms,.withdrawal,.advanceCap]

def WorkRule.excludedBySection650uTwo (rule : WorkRule) : Bool := WorkRule.exclusions.contains rule

def WorkRule.source : WorkRule → String
  | .freeTermination => "bgb.650u.2.1.excludes-free-termination"
  | .terminationForCause => "bgb.650u.2.1.excludes-termination-for-cause"
  | .variation => "bgb.650u.2.1.excludes-change-order"
  | .variationPrice => "bgb.650u.2.1.excludes-change-price"
  | .interimRelief => "bgb.650u.2.1.excludes-interim-relief"
  | .constructionMortgage => "bgb.650u.2.1.excludes-construction-mortgage"
  | .descriptionAsTerms => "bgb.650u.2.1.excludes-described-construction-terms"
  | .withdrawal => "bgb.650u.2.1.excludes-construction-withdrawal"
  | .advanceCap => "bgb.650u.2.1.excludes-advance-cap"
  | _ => exclusionsSource

def Case.workRuleExcluded (c : Case) (work : WorkRef) (rule : WorkRule) : Guard := .all [
  c.constructionLaw work,
  .check "Die bezeichnete Regel und ihr Teil stehen im Ausschlusskatalog des § 650u Absatz 2"
    rule.excludedBySection650uTwo]

def Case.exclusionsApply (c : Case) (work : WorkRef) : Guard :=
  .all (WorkRule.exclusions.map (c.workRuleExcluded work))

end GermanLegalLean.BGB.DevelopmentContracts
