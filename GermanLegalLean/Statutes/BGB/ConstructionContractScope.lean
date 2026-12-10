import GermanLegalLean.Statutes.BGB.WorkContracts

namespace GermanLegalLean.BGB.ConstructionContractScope

open WorkContracts (Review WorkRef fact gap)

abbrev constructionSource := "bgb.650a.1.1.construction-contract-for-creation-restoration-removal-or-conversion"
abbrev chapterSource := "bgb.650a.1.2.supplementary-rules-of-the-construction-contract-chapter"
abbrev maintenanceSource := "bgb.650a.2.1.important-maintenance-of-a-structure"

inductive MainKind where
  | buildingOrStructure | outdoorFacility | other | unknown | disputed
  deriving DecidableEq, Repr

inductive Relation where
  | main (kind : MainKind)
  | part (mainId : String) (kind : MainKind) (belongsToMain : Evidence)
  | unknown | disputed
  deriving Repr

structure Site where
  id : String
  relation : Relation := .unknown
  formsThisContractTarget : Evidence := .unknown
  deriving Repr

def Site.mainKindGuard (s : Site) (acceptsOutdoor : Bool) (source : String) : Guard :=
  let classify := fun kind => match kind with
    | MainKind.buildingOrStructure => Guard.top
    | .outdoorFacility => .check "Die bezeichnete Außenanlage ist von diesem Tatbestand erfasst" acceptsOutdoor
    | .other => .bottom
    | .unknown => gap source "Bauwerk oder rechtlich zugeordnete Anlage ist eingeordnet"
    | .disputed => fact source "Einordnung des Hauptgegenstands ist streitig" .disputed
  .all [.check "Gegenstand des Bauvorhabens ist bezeichnet" !s.id.isEmpty,
    fact source "Der räumlich bezeichnete Gegenstand gehört zu genau diesem Vertragsvorhaben"
      s.formsThisContractTarget,
    match s.relation with
    | .main kind => classify kind
    | .part parent kind linked => .all [
        .check "Eigenständige Kennungen für Teil und Hauptgegenstand" (!parent.isEmpty && parent != s.id),
        fact source "Der Teil ist rechtlich dem bezeichneten Hauptgegenstand zugeordnet" linked,
        classify kind]
    | .unknown => gap source "Hauptgegenstand und möglicher Teil sind zugeordnet"
    | .disputed => fact source "Räumliche Zuordnung des bezeichneten Vorhabens ist streitig" .disputed]

inductive WorkKind where
  | creation | restoration | removal | conversion | maintenance
  | other | unknown | disputed
  deriving DecidableEq, Repr

def WorkKind.direct (k : WorkKind) : Guard := match k with
  | .creation | .restoration | .removal | .conversion => .top
  | .maintenance | .other => .bottom
  | .unknown => gap constructionSource "Herstellung, Wiederherstellung, Beseitigung oder Umbau"
  | .disputed => fact constructionSource "Art der zugesagten Bauleistung ist streitig" .disputed

def WorkKind.upkeep (k : WorkKind) : Guard := match k with
  | .maintenance => .top
  | .unknown => gap maintenanceSource "Art der zugesagten Instandhaltung"
  | .disputed => fact maintenanceSource "Art der zugesagten Instandhaltung ist streitig" .disputed
  | _ => .bottom

structure WorkScope where
  contract : WorkRef
  target : Site
  kind : WorkKind
  owedWorkIsThisActivity : Evidence := .unknown
  deriving Repr

def WorkScope.qualified (w : WorkScope) (r : Review) (source : String) : Guard := .all [
  r.inCase w.contract source,
  fact source "Der vertraglich geschuldete Werkerfolg betrifft gerade die bezeichnete Tätigkeit"
    w.owedWorkIsThisActivity]

def WorkScope.directConstruction (w : WorkScope) (r : Review) : Guard := .all [
  w.qualified r constructionSource,w.kind.direct,w.target.mainKindGuard true constructionSource]

structure UpkeepImportance where
  contract : WorkRef
  targetId : String
  mainStructureId : String
  forConstruction : Evidence := .unknown
  forExistence : Evidence := .unknown
  forIntendedUse : Evidence := .unknown
  deriving Repr

def UpkeepImportance.material (i : UpkeepImportance) (w : WorkScope) : Guard := .all [
  .check "Bedeutung ist für die Instandhaltung genau dieses Bauwerks und Vertrags festgestellt"
    (i.contract == w.contract && i.targetId == w.target.id),
  (match w.target.relation with
  | .main _ =>
    .check "Die Wesentlichkeit wird für das betroffene Hauptbauwerk geprüft" (i.mainStructureId == w.target.id)
  | .part parent _ _ =>
    .check "Die Bedeutung des Teils ist für dasselbe Hauptbauwerk festgestellt" (i.mainStructureId == parent)
  | .unknown => gap maintenanceSource "Das Hauptbauwerk für die Wesentlichkeitsprüfung ist zugeordnet"
  | .disputed => fact maintenanceSource "Das Hauptbauwerk für die Wesentlichkeitsprüfung ist streitig" .disputed),
  .any [
    fact maintenanceSource "Das Werk ist für die Konstruktion wesentlich" i.forConstruction,
    fact maintenanceSource "Das Werk ist für den Bestand wesentlich" i.forExistence,
    fact maintenanceSource "Das Werk ist für den bestimmungsgemäßen Gebrauch wesentlich" i.forIntendedUse]]

def WorkScope.maintenanceConstruction (w : WorkScope) (r : Review) (i : UpkeepImportance) : Guard := .all [
  w.qualified r maintenanceSource,w.kind.upkeep,w.target.mainKindGuard false maintenanceSource,i.material w]

def WorkScope.chapterApplies (w : WorkScope) (r : Review) (i : UpkeepImportance) : Guard :=
  .any [w.directConstruction r,w.maintenanceConstruction r i]

end GermanLegalLean.BGB.ConstructionContractScope
