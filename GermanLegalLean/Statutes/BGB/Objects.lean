import GermanLegalLean.Statutes.BGB.ContractObligations

namespace GermanLegalLean.BGB.Objects

abbrev thingSource := "bgb.90.1.corporeality"
abbrev animalSource := "bgb.90a.1.animal-not-thing"
abbrev protectionSource := "bgb.90a.2.special-protection"
abbrev analogousSource := "bgb.90a.3.corresponding-application"
abbrev fungibleSource := "bgb.91.1.fungibility"
abbrev ordinaryConsumptionSource := "bgb.92.1.1.ordinary-consumption"
abbrev inventoryConsumptionSource := "bgb.92.2.1.inventory-consumption"
abbrev essentialPartSource := "bgb.93.1.essential-components"
abbrev landPartsSource := "bgb.94.1.1.land-components"
abbrev sowingSource := "bgb.94.1.2.sown-seed"
abbrev plantingSource := "bgb.94.1.2.planted-plant"
abbrev buildingPartsSource := "bgb.94.2.1.building-components"
abbrev temporaryConnectionSource := "bgb.95.1.1.temporary-land-connection"
abbrev restrictedConnectionSource := "bgb.95.1.2.exercise-of-right"
abbrev temporaryInstallationSource := "bgb.95.2.1.temporary-building-installation"
abbrev rightsSource := "bgb.96.1.attached-rights"
abbrev accessorySource := "bgb.97.1.1.accessory"
abbrev marketSource := "bgb.97.1.2.market-understanding"
abbrev temporaryUseSource := "bgb.97.2.1.temporary-use"
abbrev temporarySeparationSource := "bgb.97.2.2.temporary-separation"
abbrev businessPurposeSource := "bgb.98.1.business-inventory"
abbrev farmPurposeSource := "bgb.98.2.farm-inventory"
abbrev materialFruitsSource := "bgb.99.1.1.fruits-of-thing"
abbrev rightsFruitsSource := "bgb.99.2.1.fruits-of-right"
abbrev legalFruitsSource := "bgb.99.3.1.fruits-of-relationship"
abbrev benefitsSource := "bgb.100.1.benefits"

inductive Effect where
  | thing | notThing | animalSpecialProtection | applyThingRuleCorrespondingly
  | fungible | consumable | essentialComponent | noSpecialRightOnComponent
  | componentExcluded | rightAsComponent | accessory | accessoryExcluded
  | useAloneDoesNotMakeAccessory | retentionDespiteTemporarySeparation | economicPurpose
  | fruit | benefit
  deriving BEq, Repr

def Effect.text : Effect → String
  | .thing => "Der bezeichnete Gegenstand ist eine Sache im Sinne des BGB."
  | .notThing => "Der bezeichnete Gegenstand ist keine Sache im Sinne des BGB."
  | .animalSpecialProtection => "Auf das bezeichnete Tier sind die einschlägigen besonderen Schutzgesetze zu beziehen."
  | .applyThingRuleCorrespondingly => "Die bezeichnete Sachvorschrift ist auf dieses Tier entsprechend anzuwenden."
  | .fungible => "Die bezeichnete bewegliche Sache ist vertretbar."
  | .consumable => "Die bezeichnete bewegliche Sache ist verbrauchbar."
  | .essentialComponent => "Der Gegenstand gehört zu den wesentlichen Bestandteilen der bezeichneten Hauptsache."
  | .noSpecialRightOnComponent => "Der bezeichnete wesentliche Bestandteil kann im Ausschnitt des § 93 kein Gegenstand besonderer Rechte sein."
  | .componentExcluded => "Nach § 95 ist dieser Gegenstand vom Bestandteilsbegriff der bezeichneten Hauptsache ausgenommen."
  | .rightAsComponent => "Das bezeichnete Recht gilt als Bestandteil des Grundstücks."
  | .accessory => "Der bezeichnete Gegenstand ist Zubehör genau dieser Hauptsache."
  | .accessoryExcluded => "Das bezeichnete Verkehrshindernis schließt die Einordnung als Zubehör aus."
  | .useAloneDoesNotMakeAccessory => "Die vorübergehende Benutzung allein begründet die Zubehöreigenschaft nicht."
  | .retentionDespiteTemporarySeparation => "Die bezeichnete vorübergehende Trennung hebt die bestehende Zubehöreigenschaft für sich nicht auf."
  | .economicPurpose => "Der Gegenstand ist nach § 98 dem wirtschaftlichen Zweck der bezeichneten Hauptsache zu dienen bestimmt."
  | .fruit => "Der bezeichnete Ertrag ist eine Frucht."
  | .benefit => "Der bezeichnete Ertrag oder Gebrauchsvorteil ist eine Nutzung."

inductive Kind where
  | corporeal | animal | incorporeal | unknown | disputed
  deriving Repr

def Kind.corporealObject : Kind → Evidence
  | .corporeal => .yes | .animal | .incorporeal => .no
  | .unknown => .unknown | .disputed => .disputed

def Kind.isAnimal : Kind → Evidence
  | .animal => .yes | .corporeal | .incorporeal => .no
  | .unknown => .unknown | .disputed => .disputed

structure Classification where
  subject : String
  kind : Kind := .unknown
  excludedByAnotherClassificationRule : Evidence := .unknown
  movable : Evidence := .unknown
  usuallyDefinedByCountMeasureOrWeight : Evidence := .unknown
  ordinaryUseConsumes : Evidence := .unknown
  ordinaryUseSells : Evidence := .unknown
  partOfStockOrSimilarCollection : Evidence := .unknown
  stockUseIndividualSales : Evidence := .unknown
  correspondingThingRuleIdentified : Evidence := .unknown
  animalLawOtherRule : Evidence := .unknown
  deriving Repr

def classify (f : Classification) : List (Branch Effect) :=
  let subject := f.subject
  let scope := Guard.check "Gegenstand identifiziert" (!subject.isEmpty)
  let corporeal := Guard.fact "Der Gegenstand ist körperlich und nicht rechtlich als Tier eingeordnet"
    f.kind.corporealObject [thingSource, animalSource]
  let animal := Guard.fact "Der Gegenstand ist als Tier eingeordnet" f.kind.isAnimal [animalSource]
  let ordinaryThing := Guard.all [scope, corporeal,
    .deny (.fact "Eine andere Rechtsregel schließt diesen Gegenstand von der Einordnung als Sache aus"
      f.excludedByAnotherClassificationRule [thingSource])]
  let movableThing := Guard.all [ordinaryThing, .fact "Die Sache ist beweglich" f.movable [fungibleSource]]
  [⟨"corporeal-object-is-thing", [thingSource], subject, .thing, ordinaryThing, none⟩,
   ⟨"incorporeal-object-not-thing", [thingSource], subject, .notThing,
      .all [scope, .deny corporeal, .deny animal], none⟩,
   ⟨"animal-not-thing", [animalSource], subject, .notThing, .all [scope, animal], none⟩,
   ⟨"animal-protected-by-special-statutes", [protectionSource], subject, .animalSpecialProtection,
      .all [scope, animal], none⟩,
   ⟨"thing-rule-applied-to-animal-correspondingly", [analogousSource], subject, .applyThingRuleCorrespondingly,
      .all [scope, animal,
        .fact "Die konkret bezeichnete Sachvorschrift passt zur Rechtsfrage"
          f.correspondingThingRuleIdentified [analogousSource],
        .deny (.fact "Eine andere Bestimmung geht der entsprechenden Anwendung vor"
          f.animalLawOtherRule [analogousSource])], none⟩,
   ⟨"movable-fungible-by-trade", [fungibleSource], subject, .fungible,
      .all [movableThing, .fact "Nach Verkehrspraxis regelmäßig durch Zahl, Maß oder Gewicht bestimmt"
        f.usuallyDefinedByCountMeasureOrWeight [fungibleSource]], none⟩,
   ⟨"consumable-by-ordinary-use", [ordinaryConsumptionSource], subject, .consumable,
      .all [movableThing, .any [.fact "Bestimmungsgemäßer Gebrauch besteht im Verbrauch"
          f.ordinaryUseConsumes [ordinaryConsumptionSource],
        .fact "Bestimmungsgemäßer Gebrauch besteht in Veräußerung" f.ordinaryUseSells [ordinaryConsumptionSource]]], none⟩,
   ⟨"consumable-as-stock-item", [inventoryConsumptionSource], subject, .consumable,
      .all [movableThing,
        .fact "Gegenstand gehört zum bezeichneten Warenlager oder sonstigen Sachinbegriff"
          f.partOfStockOrSimilarCollection [inventoryConsumptionSource],
        .fact "Der Sachinbegriff ist bestimmungsgemäß zur Veräußerung der einzelnen Sachen da"
          f.stockUseIndividualSales [inventoryConsumptionSource]], none⟩]

inductive WholeKind where
  | thing | land | building
  deriving BEq, Repr

structure ComponentFacts where
  part : String
  main : String
  mainKind : WholeKind
  partIsItem : Evidence := .unknown
  actuallyPart : Evidence := .unknown
  necessarilyDestructiveOrAlteredBySeparation : Evidence := .unknown
  fixedToLand : Evidence := .unknown
  landProductAttached : Evidence := .unknown
  seedSown : Evidence := .unknown
  plantPlanted : Evidence := .unknown
  insertedForConstruction : Evidence := .unknown
  temporaryLandPurpose : Evidence := .unknown
  structureByEntitledHolderOfRightOnOthersLand : Evidence := .unknown
  temporaryBuildingPurpose : Evidence := .unknown
  isRightAttachedToLandOwnership : Evidence := .unknown
  deriving Repr

def ComponentFacts.subject (f : ComponentFacts) : String := s!"{f.part} in Bezug auf {f.main}"

def componentRules (f : ComponentFacts) : List (Branch Effect) :=
  let subject := f.subject
  let named := Guard.check "Bestandteil und Hauptsache sind bezeichnet und verschieden"
    (!f.part.isEmpty && !f.main.isEmpty && f.part != f.main)
  let item := Guard.all [named, .fact "Der Bestandteil ist ein körperlicher Sachgegenstand" f.partIsItem]
  let land := Guard.all [item, .check "Hauptsache ist ein Grundstück" (f.mainKind == .land)]
  let building := Guard.all [item, .check "Hauptsache ist ein Gebäude" (f.mainKind == .building)]
  let temporaryLand := Guard.all [land, .fact "Verbindung von Grund und Boden dient nur vorübergehendem Zweck"
    f.temporaryLandPurpose [temporaryConnectionSource]]
  let foreignRight := Guard.all [land,
    .fact "Berechtigter verbindet Gebäude oder anderes Werk in Ausübung seines Rechts mit fremdem Grundstück"
      f.structureByEntitledHolderOfRightOnOthersLand [restrictedConnectionSource]]
  let temporaryBuilding := Guard.all [building,
    .fact "Nur vorübergehender Zweck der Einfügung in das Gebäude" f.temporaryBuildingPurpose [temporaryInstallationSource]]
  let continuingLandPart := Guard.all [land, .deny temporaryLand, .deny foreignRight]
  let continuingBuildingPart := Guard.all [building, .deny temporaryBuilding]
  let special := Guard.any [temporaryLand, foreignRight, temporaryBuilding]
  let general := Guard.all [named, .deny special,
    .fact "Bezeichneter Gegenstand ist Bestandteil der Hauptsache" f.actuallyPart [essentialPartSource],
    .fact "Trennung unmöglich, ohne einen der Bestandteile zu zerstören oder in seinem Wesen zu verändern"
      f.necessarilyDestructiveOrAlteredBySeparation [essentialPartSource]]
  let fixed := Guard.any [.fact "Sache mit Grund und Boden fest verbunden" f.fixedToLand [landPartsSource],
    .fact "Erzeugnis des Grundstücks hängt noch mit dessen Boden zusammen" f.landProductAttached [landPartsSource]]
  let built := Guard.fact "Gegenstand zur Herstellung des Gebäudes eingefügt"
    f.insertedForConstruction [buildingPartsSource]
  let fixedPart := Guard.all [continuingLandPart, fixed]
  let sown := Guard.all [continuingLandPart, .fact "Samen ausgesät und Teil des Bodens geblieben" f.seedSown [sowingSource]]
  let planted := Guard.all [continuingLandPart, .fact "Pflanze eingepflanzt und noch verbunden" f.plantPlanted [plantingSource]]
  let buildingPart := Guard.all [continuingBuildingPart, built]
  let right := Guard.all [named, .check "Bezogen auf ein Grundstück" (f.mainKind == .land),
    .fact "Gerade dieses Recht ist mit dem Eigentum am Grundstück verbunden"
      f.isRightAttachedToLandOwnership [rightsSource]]
  [⟨"essential-through-inseparability", [essentialPartSource], subject, .essentialComponent, general, none⟩,
   ⟨"essential-component-excludes-special-right", [essentialPartSource], subject, .noSpecialRightOnComponent,
      .any [general, fixedPart, sown, planted, buildingPart], none⟩,
   ⟨"land-component-fixed-or-grown", [landPartsSource], subject, .essentialComponent, fixedPart, none⟩,
   ⟨"land-component-seed-sown", [sowingSource], subject, .essentialComponent, sown, none⟩,
   ⟨"land-component-plant-planted", [plantingSource], subject, .essentialComponent, planted, none⟩,
   ⟨"building-component-inserted", [buildingPartsSource], subject, .essentialComponent, buildingPart, none⟩,
   ⟨"temporary-land-connection-excludes-component", [temporaryConnectionSource], subject,
      .componentExcluded, temporaryLand, none⟩,
   ⟨"foreign-right-excludes-component", [restrictedConnectionSource], subject, .componentExcluded, foreignRight, none⟩,
   ⟨"temporary-building-installation-excludes-component", [temporaryInstallationSource], subject,
      .componentExcluded, temporaryBuilding, none⟩,
   ⟨"right-counts-as-land-component", [rightsSource], subject, .rightAsComponent, right, none⟩]

inductive FarmItem where
  | equipmentOrLivestock | outgoingCrops | localManure | other | unknown | disputed
  deriving Repr

structure AccessoryFacts where
  item : String
  main : String
  atTime : Tick := 0
  movableOrCorrespondingAnimal : Evidence := .unknown
  partOfMainThing : Evidence := .unknown
  independentEconomicDedication : Evidence := .unknown
  spatialRelationshipAdequate : Evidence := .unknown
  marketRejectsAccessory : Evidence := .unknown
  temporarilyUsed : Evidence := .unknown
  temporarySeparation : Evidence := .unknown
  alreadyAccessoryBeforeSeparation : Evidence := .unknown
  businessBuildingPermanentlyEquipped : Evidence := .unknown
  machinesOrToolsForOperation : Evidence := .unknown
  agriculturalEstate : Evidence := .unknown
  farmItem : FarmItem := .unknown
  necessaryUntilNewYield : Evidence := .unknown
  deriving Repr

def AccessoryFacts.identity (f : AccessoryFacts) : Guard :=
  .check "Gegenstand und Hauptsache sind bestimmt und verschieden"
    (!f.item.isEmpty && !f.main.isEmpty && f.item != f.main)

def AccessoryFacts.businessPurpose (f : AccessoryFacts) : Guard := .all [f.identity,
  .fact "Gebäude dauerhaft für den Gewerbebetrieb eingerichtet" f.businessBuildingPermanentlyEquipped [businessPurposeSource],
  .fact "Maschine oder Gerätschaft gerade für diesen Betrieb bestimmt"
    f.machinesOrToolsForOperation [businessPurposeSource]]

def AccessoryFacts.farmPurpose (f : AccessoryFacts) : Guard := .all [f.identity,
  .fact "Bezogen auf einen bestimmten landwirtschaftlichen Betrieb auf dem Landgut"
    f.agriculturalEstate [farmPurposeSource],
  match f.farmItem with
  | .equipmentOrLivestock => .check "Betriebsgemäß bestimmtes Gerät oder Vieh" true
  | .outgoingCrops => .fact "Erzeugnisse zur Fortführung bis zum voraussichtlichen nächsten gleichen oder ähnlichen Ertrag erforderlich"
      f.necessaryUntilNewYield [farmPurposeSource]
  | .localManure => .check "Vorhandener, auf demselben Landgut gewonnener Dünger" true
  | .other => .check "Erfasstes landwirtschaftliches Inventar" false
  | .unknown => .fact "Art und Zweck der bezeichneten landwirtschaftlichen Sache" .unknown [farmPurposeSource]
  | .disputed => .fact "Art und Zweck der bezeichneten landwirtschaftlichen Sache" .disputed [farmPurposeSource]]

def AccessoryFacts.purpose (f : AccessoryFacts) : Guard := .any [
  .fact "Eigenständige, über bloße vorübergehende Benutzung hinaus belegte wirtschaftliche Zweckbestimmung"
    f.independentEconomicDedication [accessorySource], f.businessPurpose, f.farmPurpose]

def AccessoryFacts.persistingRelation (f : AccessoryFacts) : Guard := .all [f.identity,
  .fact "Trennung von der Hauptsache ist vorübergehend" f.temporarySeparation [temporarySeparationSource],
  .fact "Die konkret bezeichnete Sache war vor der Trennung Zubehör derselben Hauptsache"
    f.alreadyAccessoryBeforeSeparation [temporarySeparationSource]]

def AccessoryFacts.accessory (f : AccessoryFacts) : Guard := .all [f.identity,
  .fact "Bewegliche Sache oder entsprechend beurteiltes Tier" f.movableOrCorrespondingAnimal [accessorySource],
  .deny (.fact "Gegenstand ist Bestandteil der Hauptsache" f.partOfMainThing [accessorySource]),
  f.purpose,
  .any [.fact "Räumliches Verhältnis entspricht der wirtschaftlichen Zweckbestimmung"
      f.spatialRelationshipAdequate [accessorySource], f.persistingRelation],
  .deny (.fact "Der Verkehr sieht den Gegenstand hier nicht als Zubehör an" f.marketRejectsAccessory [marketSource])]

def accessoryRules (f : AccessoryFacts) : List (Branch Effect) :=
  let subject := s!"{f.item} in Bezug auf {f.main}"
  [⟨"main-thing-accessory", [accessorySource, marketSource], subject, .accessory, f.accessory, none⟩,
   ⟨"accessory-excluded-by-traffic-understanding", [marketSource], subject, .accessoryExcluded,
     .all [f.identity, .fact "Verkehr sieht Sache nicht als Zubehör an" f.marketRejectsAccessory [marketSource]], none⟩,
   ⟨"temporary-use-alone-insufficient", [temporaryUseSource], subject, .useAloneDoesNotMakeAccessory,
     .all [f.identity, .fact "Nachgewiesene vorübergehende Nutzung für die Hauptsache" f.temporarilyUsed [temporaryUseSource]], none⟩,
   ⟨"accessory-not-lost-through-temporary-separation", [temporarySeparationSource], subject,
     .retentionDespiteTemporarySeparation, f.persistingRelation, none⟩,
   ⟨"business-inventory-purpose", [businessPurposeSource], subject, .economicPurpose, f.businessPurpose, none⟩,
   ⟨"farm-inventory-purpose", [farmPurposeSource], subject, .economicPurpose, f.farmPurpose, none⟩]

/-- § 311c verwendet den abgeleiteten § 97-Befund für das Paar beim Entstehen der Verpflichtung. -/
def obligationIncludesAccessory (duty : ContractObligations.AccessoryFacts) (accessory : AccessoryFacts) :
    Branch ContractObligations.Effect :=
  ContractObligations.accessoryRuleUsing duty (.all [
    .check "Zubehörprüfung betrifft dieselbe Hauptsache und denselben Gegenstand"
      (duty.mainThing == accessory.main && duty.allegedAccessory == accessory.item),
    .check "Zubehörbefund bezieht sich auf den Zeitpunkt der Entstehung der Verpflichtung"
      (accessory.atTime == duty.duty.atTime),
    accessory.accessory])

inductive YieldOrigin where
  | thing | right | unknown | disputed
  deriving Repr

structure YieldFacts where
  yieldItem : String
  origin : String
  originKind : YieldOrigin := .unknown
  naturalProductOfThing : Evidence := .unknown
  proceedsAsIntended : Evidence := .unknown
  extractedSoilUnderRight : Evidence := .unknown
  legalRelationshipProceeds : Evidence := .unknown
  benefitFromUse : Evidence := .unknown
  deriving Repr

def yieldRules (f : YieldFacts) : List (Branch Effect) :=
  let subject := s!"{f.yieldItem} aus {f.origin}"
  let named := Guard.check "Ertrag oder Vorteil und seine Grundlage sind bezeichnet"
    (!f.yieldItem.isEmpty && !f.origin.isEmpty)
  let originIs := fun (isThing : Bool) => Guard.fact (if isThing then "Grundlage ist eine Sache" else "Grundlage ist ein Recht")
    (match f.originKind with
    | .thing => if isThing then .yes else .no
    | .right => if isThing then .no else .yes
    | .unknown => .unknown | .disputed => .disputed)
  let thing := Guard.all [named, originIs true, .any [
    .fact "Natürliches oder bestimmungsgemäß hervorgebrachtes Erzeugnis der Sache"
      f.naturalProductOfThing [materialFruitsSource],
    .fact "Bestimmungsgemäß aus der Sache gewonnene sonstige Ausbeute" f.proceedsAsIntended [materialFruitsSource]]]
  let right := Guard.all [named, originIs false, .any [
    .fact "Bestimmungsgemäßer Ertrag des Rechts" f.proceedsAsIntended [rightsFruitsSource],
    .fact "Aufgrund des Rechts gewonnene Bodenbestandteile" f.extractedSoilUnderRight [rightsFruitsSource]]]
  let lease := Guard.all [named, .any [originIs true, originIs false],
    .fact "Ertrag aus Sache oder Recht kraft eines Rechtsverhältnisses"
      f.legalRelationshipProceeds [legalFruitsSource]]
  [⟨"material-fruit", [materialFruitsSource], subject, .fruit, thing, none⟩,
   ⟨"fruit-of-right", [rightsFruitsSource], subject, .fruit, right, none⟩,
   ⟨"fruit-of-legal-relationship", [legalFruitsSource], subject, .fruit, lease, none⟩,
   ⟨"fruit-is-benefit", [benefitsSource], subject, .benefit, .any [thing, right, lease], none⟩,
   ⟨"use-provides-benefit", [benefitsSource], subject, .benefit, .all [named, .any [originIs true, originIs false],
     .fact "Vorteil wird durch den Gebrauch der Sache oder des Rechts gewährt" f.benefitFromUse [benefitsSource]], none⟩]


def demoThing : Classification := {
  subject := "Ziegel aus einer normierten Lieferung", kind := .corporeal, excludedByAnotherClassificationRule := .no,
  movable := .yes, usuallyDefinedByCountMeasureOrWeight := .yes }

def demoAnimal : Classification := {
  subject := "Pferd A", kind := .animal, correspondingThingRuleIdentified := .yes, animalLawOtherRule := .no }

def demoStock : Classification := { demoThing with
  subject := "Zum Einzelerwerb angebotene Ware", ordinaryUseConsumes := .no, ordinaryUseSells := .no,
  partOfStockOrSimilarCollection := .yes, stockUseIndividualSales := .yes }

def demoPart : ComponentFacts := {
  part := "Bauteil P", main := "Hauptsache H", mainKind := .thing, partIsItem := .yes,
  actuallyPart := .yes, necessarilyDestructiveOrAlteredBySeparation := .yes }

def demoLand : ComponentFacts := { demoPart with
  main := "Flurstück L", mainKind := .land, fixedToLand := .yes, landProductAttached := .no,
  temporaryLandPurpose := .no, structureByEntitledHolderOfRightOnOthersLand := .no,
  actuallyPart := .no, seedSown := .no, plantPlanted := .no }

def demoBuilding : ComponentFacts := { demoPart with
  main := "Gebäude B", mainKind := .building, insertedForConstruction := .yes,
  temporaryBuildingPurpose := .no, necessarilyDestructiveOrAlteredBySeparation := .no }

def demoWorkshop : AccessoryFacts := {
  item := "gesondertes Werkzeug", main := "Werkstattmaschine", atTime := 20,
  movableOrCorrespondingAnimal := .yes, partOfMainThing := .no, independentEconomicDedication := .yes,
  spatialRelationshipAdequate := .yes, marketRejectsAccessory := .no, temporarilyUsed := .no,
  temporarySeparation := .no, alreadyAccessoryBeforeSeparation := .no,
  businessBuildingPermanentlyEquipped := .no, agriculturalEstate := .no }

def demoMachine : AccessoryFacts := { demoWorkshop with
  item := "Maschine für den dauerhaften Betrieb", main := "Fabrikgebäude", independentEconomicDedication := .no,
  businessBuildingPermanentlyEquipped := .yes, machinesOrToolsForOperation := .yes }

def demoFarm : AccessoryFacts := { demoWorkshop with
  item := "Vorrat für den Betrieb", main := "Landgut L", independentEconomicDedication := .no,
  agriculturalEstate := .yes, farmItem := .outgoingCrops, necessaryUntilNewYield := .yes }

def demoFruit : YieldFacts := {
  yieldItem := "Geerntete Äpfel", origin := "Apfelbäume", originKind := .thing, naturalProductOfThing := .yes }

def demoRightsFruit : YieldFacts := { demoFruit with
  yieldItem := "Gewonnene Bodenbestandteile", origin := "Gewinnungsrecht", originKind := .right,
  naturalProductOfThing := .no, extractedSoilUnderRight := .yes }

def demoLegalFruit : YieldFacts := { demoFruit with
  yieldItem := "Mietzins", origin := "Vermietete Sache", naturalProductOfThing := .no,
  legalRelationshipProceeds := .yes }

def demoUseBenefit : YieldFacts := { demoFruit with
  yieldItem := "Gebrauchsvorteil", naturalProductOfThing := .no, proceedsAsIntended := .no,
  legalRelationshipProceeds := .no, benefitFromUse := .yes }

def held (findings : List (Branch Effect)) (id : String) : Bool :=
  (supportedBranches findings).any (·.id == id)

def has (findings : List (Branch Effect)) (effect : Effect) : Bool :=
  (supportedBranches findings).any (·.outcome == effect)

theorem objectClassificationAndAnimalException :
    has (classify demoThing) .thing = true ∧
    has (classify { demoThing with kind := .incorporeal }) .notThing = true ∧
    has (classify { demoThing with kind := .unknown }) .notThing = false ∧
    has (classify demoAnimal) .thing = false ∧
    has (classify demoAnimal) .notThing = true ∧
    has (classify demoAnimal) .animalSpecialProtection = true ∧
    has (classify demoAnimal) .applyThingRuleCorrespondingly = true ∧
    has (classify { demoAnimal with animalLawOtherRule := .yes }) .applyThingRuleCorrespondingly = false ∧
    has (classify { demoAnimal with animalLawOtherRule := .unknown }) .applyThingRuleCorrespondingly = false := by decide

theorem fungibilityAndConsumptionUseSeparateConditions :
    has (classify demoThing) .fungible = true ∧
    has (classify { demoThing with movable := .no }) .fungible = false ∧
    held (classify { demoThing with ordinaryUseConsumes := .yes }) "consumable-by-ordinary-use" = true ∧
    held (classify { demoThing with ordinaryUseSells := .yes }) "consumable-by-ordinary-use" = true ∧
    held (classify demoStock) "consumable-by-ordinary-use" = false ∧
    held (classify demoStock) "consumable-as-stock-item" = true ∧
    held (classify { demoStock with stockUseIndividualSales := .no }) "consumable-as-stock-item" = false := by decide

theorem inseparabilityBarsSpecialRights :
    has (componentRules demoPart) .essentialComponent = true ∧
    has (componentRules demoPart) .noSpecialRightOnComponent = true ∧
    has (componentRules { demoPart with necessarilyDestructiveOrAlteredBySeparation := .no })
      .noSpecialRightOnComponent = false ∧
    has (componentRules demoLand) .noSpecialRightOnComponent = true := by decide

theorem landRootingAndBuildingInsertion :
    has (componentRules demoLand) .essentialComponent = true ∧
    has (componentRules { demoLand with fixedToLand := .no, landProductAttached := .yes }) .essentialComponent = true ∧
    held (componentRules { demoLand with fixedToLand := .no, seedSown := .yes }) "land-component-seed-sown" = true ∧
    held (componentRules { demoLand with fixedToLand := .no, plantPlanted := .yes }) "land-component-plant-planted" = true ∧
    has (componentRules { demoLand with fixedToLand := .no }) .essentialComponent = false ∧
    held (componentRules demoBuilding) "building-component-inserted" = true := by decide

theorem temporaryAndRestrictedConnectionsDisplaceComponents :
    has (componentRules { demoLand with temporaryLandPurpose := .yes }) .componentExcluded = true ∧
    has (componentRules { demoLand with temporaryLandPurpose := .yes }) .essentialComponent = false ∧
    has (componentRules { demoLand with structureByEntitledHolderOfRightOnOthersLand := .yes }) .componentExcluded = true ∧
    has (componentRules { demoLand with structureByEntitledHolderOfRightOnOthersLand := .yes }) .essentialComponent = false ∧
    has (componentRules { demoBuilding with temporaryBuildingPurpose := .yes }) .componentExcluded = true ∧
    has (componentRules { demoBuilding with temporaryBuildingPurpose := .yes }) .essentialComponent = false := by decide

theorem ownershipCanBindASeparateRightAsComponent :
    let right := { demoLand with partIsItem := .no, isRightAttachedToLandOwnership := .yes }
    has (componentRules right) .rightAsComponent = true ∧
    has (componentRules right) .essentialComponent = false ∧
    has (componentRules { demoLand with isRightAttachedToLandOwnership := .unknown }) .rightAsComponent = false := by decide

theorem accessoryRequiresSeparationFromPartAndMarket :
    has (accessoryRules demoWorkshop) .accessory = true ∧
    has (accessoryRules { demoWorkshop with partOfMainThing := .yes }) .accessory = false ∧
    has (accessoryRules { demoWorkshop with marketRejectsAccessory := .yes }) .accessory = false ∧
    has (accessoryRules { demoWorkshop with marketRejectsAccessory := .yes }) .accessoryExcluded = true ∧
    has (accessoryRules { demoWorkshop with marketRejectsAccessory := .unknown }) .accessory = false := by decide

theorem temporaryUseAndSeparationHaveDistinctEffects :
    let borrowed := { demoWorkshop with temporarilyUsed := .yes, independentEconomicDedication := .no }
    let separated := {
      demoWorkshop with
      spatialRelationshipAdequate := .no
      temporarySeparation := .yes
      alreadyAccessoryBeforeSeparation := .yes }
    has (accessoryRules borrowed) .useAloneDoesNotMakeAccessory = true ∧
    has (accessoryRules borrowed) .accessory = false ∧
    has (accessoryRules separated) .retentionDespiteTemporarySeparation = true ∧
    has (accessoryRules separated) .accessory = true ∧
    has (accessoryRules { separated with alreadyAccessoryBeforeSeparation := .unknown }) .accessory = false := by decide

theorem inventoryPurposeDoesNotReplaceFurtherConditions :
    held (accessoryRules demoMachine) "business-inventory-purpose" = true ∧
    has (accessoryRules demoMachine) .accessory = true ∧
    has (accessoryRules { demoMachine with spatialRelationshipAdequate := .no }) .economicPurpose = true ∧
    has (accessoryRules { demoMachine with spatialRelationshipAdequate := .no }) .accessory = false ∧
    held (accessoryRules demoFarm) "farm-inventory-purpose" = true ∧
    held (accessoryRules { demoFarm with necessaryUntilNewYield := .no }) "farm-inventory-purpose" = false ∧
    held (accessoryRules { demoFarm with farmItem := .equipmentOrLivestock }) "farm-inventory-purpose" = true ∧
    held (accessoryRules { demoFarm with farmItem := .localManure }) "farm-inventory-purpose" = true := by decide

theorem fruitsAndUseBenefits :
    held (yieldRules demoFruit) "material-fruit" = true ∧
    held (yieldRules demoRightsFruit) "fruit-of-right" = true ∧
    held (yieldRules demoLegalFruit) "fruit-of-legal-relationship" = true ∧
    held (yieldRules demoFruit) "fruit-is-benefit" = true ∧
    held (yieldRules demoUseBenefit) "use-provides-benefit" = true ∧
    has (yieldRules demoUseBenefit) .fruit = false := by decide

theorem obligationBridgeRequiresAccessoryInItsOwnContext :
    let duty := { ContractObligations.demoAccessory with accessoryUnderApplicableRules := .unknown }
    (obligationIncludesAccessory duty demoWorkshop).supported = true ∧
    (obligationIncludesAccessory duty { demoWorkshop with atTime := 21 }).supported = false ∧
    (obligationIncludesAccessory duty { demoWorkshop with item := "Anderer Gegenstand" }).supported = false ∧
    (obligationIncludesAccessory duty { demoWorkshop with independentEconomicDedication := .unknown }).supported = false ∧
    (obligationIncludesAccessory { duty with contraryInterpretation := .yes } demoWorkshop).supported = false := by decide

private def demoCase (id description : String) (findings : List (Branch Effect)) : PackageCase := {
  id := s!"obj-{id}", description, findings := findings.map (Branch.map Effect.text), asOf := some 20 }

private def bridgeCase (id description : String) (facts : AccessoryFacts) : PackageCase :=
  let duty := { ContractObligations.demoAccessory with accessoryUnderApplicableRules := .unknown }
  let bridge := obligationIncludesAccessory duty facts
  { id := s!"obj-{id}", description, asOf := some duty.asOf,
    findings := (accessoryRules facts).map (Branch.map Effect.text) ++ [bridge.map ContractObligations.Effect.text],
    issues := ["Der Befund nach §§ 97–98 fließt mit Identitäts- und Zeitprüfung in § 311c ein. Gegenstand ist allein der Umfang der Verpflichtung."] }

def package : Package := {
  id := "objects", title := "Sachen, Bestandteile, Zubehör, Früchte und Nutzungen",
  cases :=
    ([ ("thing", "Körperliche bewegliche Ziegel ohne besondere Ausschlussbestimmung. Der Verkehr bestimmt sie nach Stückzahl.", demoThing),
       ("incorporeal", "Die geprüfte Position ist ein unkörperliches Recht.", { demoThing with kind := .incorporeal }),
       ("animal", "Ein Tier und die konkret einschlägige Sachvorschrift sind festgestellt.", demoAnimal),
       ("animal-special", "Eine vorrangige besondere Regelung für das Tier ist belegt.", { demoAnimal with animalLawOtherRule := .yes }),
       ("animal-open", "Die einschlägige besondere Tierregelung ist ungeklärt.", { demoAnimal with animalLawOtherRule := .unknown }),
       ("ordinary-consumption", "Bestimmungsgemäßer Verbrauch der beweglichen Sache ist festgestellt.", { demoThing with ordinaryUseConsumes := .yes }),
       ("ordinary-sale", "Der bestimmungsgemäße Gebrauch der Sache besteht in der Veräußerung.", { demoThing with ordinaryUseSells := .yes }),
       ("stock", "Eine bewegliche Sache gehört zu einem Vorrat, dessen Einzelstücke zur Veräußerung bestimmt sind.", demoStock)]
      : List (String × String × Classification)).map (fun (id, description, f) => demoCase id description (classify f)) ++
    ([ ("essential", "Keine Trennung des Bauteils ohne Zerstörung oder Wesensänderung.", demoPart),
       ("separable", "Die Bestandteile lassen sich unverändert und ohne Zerstörung trennen.", { demoPart with necessarilyDestructiveOrAlteredBySeparation := .no }),
       ("fixed-land", "Sache ist ohne Sondergrund mit dem Grund und Boden fest verbunden.", demoLand),
       ("grown-land", "Grundstückserzeugnis hängt noch mit dem Boden zusammen.", { demoLand with fixedToLand := .no, landProductAttached := .yes }),
       ("seed", "Der Samen ist bereits ausgesät und mit dem Boden verbunden.", { demoLand with fixedToLand := .no, seedSown := .yes }),
       ("plant", "Die Pflanze ist bereits eingepflanzt und noch verbunden.", { demoLand with fixedToLand := .no, plantPlanted := .yes }),
       ("temporary-land", "Das Werk ist nur zu einem vorübergehenden Zweck fest mit dem Boden verbunden.", { demoLand with temporaryLandPurpose := .yes }),
       ("foreign-right", "Der Berechtigte verbindet das Werk in Ausübung seines Rechts mit fremdem Grund.", { demoLand with structureByEntitledHolderOfRightOnOthersLand := .yes }),
       ("building-part", "Der Gegenstand wurde zur Herstellung in das Gebäude eingefügt und dient keinem bloß vorübergehenden Zweck.", demoBuilding),
       ("temporary-building", "Die Einfügung in das Gebäude ist nur vorübergehend bezweckt.", { demoBuilding with temporaryBuildingPurpose := .yes }),
       ("right-bound-to-land", "Das bezeichnete Recht ist mit dem Grundstückseigentum verbunden.", { demoLand with partIsItem := .no, isRightAttachedToLandOwnership := .yes })]
      : List (String × String × ComponentFacts)).map (fun (id, description, f) => demoCase id description (componentRules f)) ++
    ([ ("accessory", "Bewegliches, räumlich und wirtschaftlich zugeordnetes Werkzeug. Bestandteilsstellung und abweichende Verkehrsanschauung sind verneint.", demoWorkshop),
       ("traffic-excludes", "Der Verkehr sieht das Werkzeug hier nicht als Zubehör an.", { demoWorkshop with marketRejectsAccessory := .yes }),
       ("traffic-open", "Die Verkehrsauffassung bleibt offen.", { demoWorkshop with marketRejectsAccessory := .unknown }),
       ("borrowed", "Vorübergehend ausgeliehener Gegenstand ohne dauerhafte Zweckbestimmung.", { demoWorkshop with temporarilyUsed := .yes, independentEconomicDedication := .no }),
       ("separated", "Zuvor Zubehör der Hauptsache, nun nur vorübergehend getrennt.", { demoWorkshop with spatialRelationshipAdequate := .no, temporarySeparation := .yes, alreadyAccessoryBeforeSeparation := .yes }),
       ("machine", "Die Maschine dient dem Betrieb in der dauerhaft dafür eingerichteten Fabrik.", demoMachine),
       ("machine-location", "Zweckbestimmung nach § 98 ist belegt. Ein räumlicher Bezug fehlt.", { demoMachine with spatialRelationshipAdequate := .no }),
       ("farm-crops", "Die Erzeugnisse sind nötig, um den Betrieb bis zur erwarteten nächsten gleichen Ernte fortzuführen.", demoFarm),
       ("farm-surplus", "Die Erzeugnisse werden für die Fortführung bis zur neuen Ernte nicht benötigt.", { demoFarm with necessaryUntilNewYield := .no }),
       ("farm-equipment", "Der Gegenstand ist zum Wirtschaftsbetrieb bestimmtes Gerät oder Vieh.", { demoFarm with farmItem := .equipmentOrLivestock }),
       ("farm-manure", "Der vorhandene Dünger wurde auf dem Landgut gewonnen.", { demoFarm with farmItem := .localManure })]
      : List (String × String × AccessoryFacts)).map (fun (id, description, f) => demoCase id description (accessoryRules f)) ++
    ([ ("fruit-thing", "Geerntete Äpfel als Erzeugnis der Sache.", demoFruit),
       ("fruit-right", "Aufgrund eines Gewinnungsrechts gewonnene Bodenbestandteile.", demoRightsFruit),
       ("fruit-relationship", "Mietzins aus einem Rechtsverhältnis.", demoLegalFruit),
       ("use-benefit", "Gebrauchsvorteil ohne Ertrag.", demoUseBenefit)]
      : List (String × String × YieldFacts)).map (fun (id, description, f) => demoCase id description (yieldRules f)) ++
    [bridgeCase "obligation" "Das Werkzeug ist zur Entstehung der Veräußerungspflicht Zubehör derselben Hauptsache." demoWorkshop,
     bridgeCase "obligation-late" "Der Zubehörbefund betrifft erst eine spätere Zeitmarke und trägt die ursprüngliche Reichweite nicht."
       { demoWorkshop with atTime := 21 },
     bridgeCase "obligation-object" "Der Zubehörbefund betrifft ein anderes Werkzeug." { demoWorkshop with item := "Werkzeug Q" }] }

end GermanLegalLean.BGB.Objects
