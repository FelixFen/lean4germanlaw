import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.Commission383

open BGB.AvoidanceGrounds (Observation)

abbrev definitionSource := "hgb.383.1.1.commercial-commission"
abbrev smallBusinessSource := "hgb.383.2.1.small-unregistered-commission-business"
abbrev generalRulesSource := "hgb.383.2.2.general-commercial-transaction-rules"

inductive Subject where
  | goods | securities | other | unresolved
  deriving Repr

inductive Direction where
  | purchase | sale | other | unresolved
  deriving Repr, BEq

structure Contract where
  assessment : CompanyRegister.Assessment
  id : String
  agent : String
  principal : String
  subjectId : String
  subjectKind : Subject
  direction : Direction
  undertaking : Observation
  commercialActivity : Evidence
  actsInOwnName : Evidence
  actsForPrincipalAccount : Evidence
  organisedCommerciallyRequired : Evidence
  registeredUnderSection2 : Evidence
  deriving Repr

def Contract.qualifies (c : Contract) : Guard := .all [
  c.assessment.scope definitionSource,
  .check "Kommissionsauftrag, Beteiligte und Geschäftsgegenstand sind bestimmt"
    (!c.id.isEmpty && !c.agent.isEmpty && !c.principal.isEmpty && c.agent != c.principal && !c.subjectId.isEmpty),
  c.undertaking.seen c.assessment.asOf "Der Kommissionär hat das Geschäft übernommen" [definitionSource],
  .fact "Die Übernahme erfolgt gewerbsmäßig" c.commercialActivity [definitionSource],
  .fact "Der Kommissionär handelt im eigenen Namen" c.actsInOwnName [definitionSource],
  .fact "Das Geschäft erfolgt für Rechnung des Kommittenten" c.actsForPrincipalAccount [definitionSource],
  match c.subjectKind with
  | .goods | .securities => .top
  | .other => .bottom
  | .unresolved => .fact "Ware oder Wertpapier als Geschäftsgegenstand sind ungeklärt" .unknown [definitionSource],
  match c.direction with
  | .purchase | .sale => .top
  | .other => .bottom
  | .unresolved => .fact "Kauf oder Verkauf sind ungeklärt" .unknown [definitionSource]]

def Contract.smallUnregistered (c : Contract) : Guard := .all [
  c.qualifies,
  .deny (.fact "Ein kaufmännisch eingerichteter Geschäftsbetrieb ist erforderlich"
    c.organisedCommerciallyRequired [smallBusinessSource]),
  .deny (.fact "Die Firma ist nach § 2 HGB eingetragen" c.registeredUnderSection2 [smallBusinessSource])]

def Contract.generalRulesApply (c : Contract) (provision : String) : Guard := .all [
  c.smallUnregistered,
  .check "Die Vorschrift steht im Ersten Abschnitt des Vierten Buches und ist nicht ausgenommen"
    (["343","344","345","346","347","352","353","354","354a","355","356","357","358","359",
      "360","361","362","363","364","365","365a","366","367","368","369","371","372"].contains provision)]

/-- For rules shared with the § 406 extension, a later caller can pass a separately
    established applicability Guard instead of treating the transaction as a § 383 commission. -/
def Contract.matchingTransaction (c : Contract) (contract goods : String) : Guard :=
  .check "Vorgang und Gegenstand sind demselben Kommissionsauftrag zugeordnet"
    (c.id == contract && c.subjectId == goods)

end GermanLegalLean.HGB.Commission383
