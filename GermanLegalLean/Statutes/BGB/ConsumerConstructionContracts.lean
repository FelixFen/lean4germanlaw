import GermanLegalLean.Statutes.BGB.ConstructionContractScope
import GermanLegalLean.Statutes.BGB.ConsumerContractScope
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.ConsumerConstructionContracts

open ConsumerContractScope (Contract)
open ConstructionContractScope (Site MainKind)
open WorkContracts (fact gap)

abbrev scopeSource := "bgb.650i.1.1.consumer-contract-for-new-building-or-substantial-conversion"
abbrev formSource := "bgb.650i.2.1.consumer-construction-contract-requires-text-form"
abbrev chapterSource := "bgb.650i.3.1.supplementary-provisions-for-consumer-construction-contracts"

inductive ProjectKind where
  | newBuilding (obligationCoversConstructionOfTheBuilding : Evidence)
  | conversion (substantialWorksOnExistingBuilding : Evidence)
  | other | unknown | disputed
  deriving Repr

inductive LandComponent where
  | workOnly
  | ownershipTransfer (dutyFormsPartOfSameContract : Evidence)
  | heritableBuildingRight (dutyFormsPartOfSameContract : Evidence)
  | unknown | disputed
  deriving Repr

def LandComponent.forDevelopment (component : LandComponent) (source : String) : Guard :=
  match component with
  | .workOnly => fact source "Mit der Bauleistung ist eine Grundstücksübertragung oder ein Erbbaurecht vertraglich verbunden" .no
  | .ownershipTransfer duty =>
    fact source "Die Pflicht zur Übertragung des Grundstückseigentums gehört zum selben Vertrag wie die Bauleistung" duty
  | .heritableBuildingRight duty =>
    fact source "Die Pflicht zur Bestellung oder Übertragung des Erbbaurechts gehört zum selben Vertrag wie die Bauleistung" duty
  | .unknown => gap source "Der Bauträgerbezug für die bezeichnete Bauleistung ist geprüft"
  | .disputed => fact source "Der Bauträgerbezug für die bezeichnete Bauleistung ist streitig" .disputed

structure Context where
  contract : Contract
  asOf : Tick
  project : Site
  committedWork : String
  workKind : ProjectKind
  belongsToThisContract : Evidence := .unknown
  landComponent : LandComponent := .unknown
  deriving Repr

def Context.roleReview (c : Context) : ConsumerContractScope.Facts :=
  {contract := c.contract,asOf := c.asOf}

def Context.proposalForBuilding (c : Context) : Guard := .all [
  c.roleReview.base,c.roleReview.roles,
  .check "Konkrete vertraglich übernommene oder angebotene Bauleistung ist bezeichnet" !c.committedWork.isEmpty,
  fact scopeSource "Unternehmer soll gerade die bezeichnete Bauleistung für den Verbraucher übernehmen"
    c.belongsToThisContract,
  c.project.mainKindGuard false scopeSource,
  match c.project.relation,c.workKind with
  | .main .buildingOrStructure,.newBuilding complete =>
    fact scopeSource "Der Auftrag umfasst den Bau eines konkreten neuen Gebäudes" complete
  | .main .buildingOrStructure,.conversion substantial =>
    fact scopeSource "Der Auftrag umfasst erhebliche Umbaumaßnahmen am bezeichneten bestehenden Gebäude" substantial
  | .part _ .buildingOrStructure _,.conversion substantial =>
    fact scopeSource "Der Auftrag umfasst erhebliche Umbaumaßnahmen am bezeichneten bestehenden Gebäude" substantial
  | .disputed,_ | _,.disputed => fact scopeSource "Gegenstand des Verbraucherbauvorhabens ist streitig" .disputed
  | .unknown,_ | _,.unknown => gap scopeSource "Neubau oder erheblicher Umbau des konkret bezeichneten Gebäudes"
  | _,_ => .bottom]

def Context.qualifies (c : Context) : Guard :=
  .all [c.proposalForBuilding,c.roleReview.closed]

def Context.textFormRequired (c : Context) : Guard :=
  c.qualifies

def Context.chapterApplies (c : Context) : Guard :=
  c.qualifies

def Context.otherwiseEffective (c : Context) (source : String) : Guard :=
  fact source "Der bezeichnete Verbraucherbauvertrag ist im Übrigen rechtlich wirksam" c.contract.otherwiseEffective

structure FormFile where
  contract : String
  builder : String
  consumer : String
  assessedAt : Tick
  madeByBuilder : Form.DeclarationFacts
  madeByConsumer : Form.DeclarationFacts
  sameContractDeclarations : Evidence := .unknown
  deriving Repr

def FormFile.matches (f : FormFile) (c : Context) : Guard := .all [
  .check "Nur die Erklärungen zu demselben bezeichneten Bauvertrag werden gemeinsam geprüft"
    (f.contract == c.contract.id && f.builder == c.contract.business && f.consumer == c.contract.customer &&
      f.assessedAt == c.asOf),
  fact formSource "Die beiden Erklärungen sind die konkreten Vertragserklärungen der beteiligten Vertragsseiten"
    f.sameContractDeclarations]

def FormFile.textFormMet (f : FormFile) (c : Context) : Guard := .all [
  c.textFormRequired,f.matches c,
  Form.textForm {declarations := .bilateral f.madeByBuilder f.madeByConsumer}]

def FormFile.needsConsequenceCheck (f : FormFile) (c : Context) : Guard := .all [
  c.textFormRequired,f.matches c,
  .deny (Form.textForm {declarations := .bilateral f.madeByBuilder f.madeByConsumer})]

end GermanLegalLean.BGB.ConsumerConstructionContracts
