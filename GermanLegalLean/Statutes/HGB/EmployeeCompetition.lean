import GermanLegalLean.Statutes.HGB.CommercialEmployeeTerms

namespace GermanLegalLean.HGB.EmployeeCompetition

abbrev operationSource := "hgb.60.1.1.competing-business"
abbrev dealingSource := "hgb.60.1.1.dealings-for-own-or-anothers-account"
abbrev presumedSource := "hgb.60.2.1.existing-business-known-on-hiring"

inductive Activity where
  | operatesCommercialBusiness | ownAccountDeal | thirdPartyDeal | competitiveEmployment
  | merePreparation | auxiliaryWithoutCompetition
  deriving BEq, Repr

structure Review where
  relationship : CommercialEmployeeTerms.Relationship
  activity : Activity
  sameTrade : Evidence
  competitiveDanger : Evidence
  priorConsentToAct : Evidence
  businessExistedAtHiring : Evidence
  principalKnewAtHiring : Evidence
  expresslyAgreedToClose : Evidence
  withinOriginalBusiness : Evidence
  deriving Repr

def Review.deemedConsent (r : Review) : Guard := .all [
  r.relationship.qualifies,
  .fact "Der Gehilfe betrieb das fragliche Gewerbe bei der Anstellung" r.businessExistedAtHiring [presumedSource],
  .fact "Der Prinzipal kannte diesen Betrieb bei der Anstellung" r.principalKnewAtHiring [presumedSource],
  .deny (.fact "Die Aufgabe dieses Betriebs wurde ausdrücklich vereinbart" r.expresslyAgreedToClose [presumedSource])]

def Review.consentCoversAct (r : Review) : Guard := .any [
  .fact "Der Prinzipal hat im Voraus in die konkrete Tätigkeit eingewilligt" r.priorConsentToAct [operationSource,dealingSource],
  .all [r.deemedConsent,
    .fact "Die Tätigkeit bleibt im Umfang des bei Einstellung bekannten Betriebs" r.withinOriginalBusiness [presumedSource]]]

def Review.prohibitedCompetition (r : Review) (source : String) : Guard := .all [
  r.relationship.qualifies,
  .fact "Die Tätigkeit betrifft den Handelszweig des Prinzipals" r.sameTrade [source],
  .fact "Die konkrete Tätigkeit gefährdet die Wettbewerbsinteressen des Prinzipals" r.competitiveDanger [source],
  .deny r.consentCoversAct]

def Review.prohibitedOperation (r : Review) : Guard := .all [
  .check "Der Gehilfe betreibt ein Handelsgewerbe" (r.activity == .operatesCommercialBusiness),
  r.prohibitedCompetition operationSource]

def Review.prohibitedDealings (r : Review) : Guard := .all [
  .check "Der Gehilfe macht eigene oder fremde Geschäfte oder übt eine wettbewerbsbezogene Tätigkeit für einen Konkurrenten aus"
    ([Activity.ownAccountDeal,.thirdPartyDeal,.competitiveEmployment].contains r.activity),
  r.prohibitedCompetition dealingSource]

def Review.breaches (r : Review) : Guard := .any [r.prohibitedOperation, r.prohibitedDealings]

end GermanLegalLean.HGB.EmployeeCompetition
