import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.LandOwnershipAndImmissions

open PerformanceBreach (Occurrence Record)

def useSource := "bgb.903.1.use-of-property"
def exclusionSource := "bgb.903.1.exclusion-of-interference"
def animalSource := "bgb.903.2.animal-protection"
def necessitySource := "bgb.904.1.necessity"
def necessityDamageSource := "bgb.904.2.compensation"
def spaceSource := "bgb.905.1.above-and-below"
def heightInterestSource := "bgb.905.2.exclusion-interest"
def slightImmissionSource := "bgb.906.1.1.slight-immission"
def legalValueSource := "bgb.906.1.2.statutory-values"
def administrativeValueSource := "bgb.906.1.3.administrative-values"
def substantialImmissionSource := "bgb.906.2.1.customary-unavoidable-immission"
def immissionCompensationSource := "bgb.906.2.2.money-compensation"
def conduitSource := "bgb.906.3.1.special-conduit"
def precariousInstallationSource := "bgb.907.1.1.preventive-claim"
def installationRemovalSource := "bgb.907.1.2.public-safeguards-limit"
def vegetationSource := "bgb.907.2.1.trees-and-shrubs"
def hazardPrecautionSource := "bgb.908.1.collapse-precaution"
def groundSupportSource := "bgb.909.1.loss-of-support"
def substituteSupportSource := "bgb.909.1.sufficient-underpinning"
def rootsSource := "bgb.910.1.1.encroaching-roots"
def branchesSource := "bgb.910.1.2.overhanging-branches"
def uninhibitedUseSource := "bgb.910.2.1.unimpaired-use"
def fruitSource := "bgb.911.1.fallen-fruit"
def publicUseSource := "bgb.911.2.public-use-exception"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def present (value : Option α) (label : String) (sources : List String)
    (guard : α → Guard) : Guard :=
  match value with | some known => guard known | none => .fact label .unknown sources

inductive OwnedKind where
  | corporealThing | animal | outsideScope | unknown | disputed
  deriving Repr

structure Ownership where
  id : String
  owner : String
  kind : OwnedKind
  legallyOwner : Evidence := .unknown
  deriving Repr

def Ownership.scope (f : Ownership) (source : String) : Guard := .all [
  .check "Eigentümer und konkreter Gegenstand sind bezeichnet" (!f.id.isEmpty && !f.owner.isEmpty),
  .fact "Die bezeichnete Person ist Eigentümerin des Gegenstands" f.legallyOwner [source]]

structure OwnershipPower where
  property : Ownership
  matter : String
  otherLawOpposes : Evidence := .unknown
  rightOfThirdPartyOpposes : Evidence := .unknown
  animalRulesPermitExercise : Evidence := .unknown
  asOf : Tick
  deriving Repr

def OwnershipPower.base (f : OwnershipPower) (source : String) : Guard := .all [f.property.scope source,
  .check "Die konkret geprüfte Ausübung der Eigentümerbefugnis ist bezeichnet" !f.matter.isEmpty,
  .deny (.fact "Eine anderweitige gesetzliche Schranke steht der bezeichneten Befugnis entgegen"
    f.otherLawOpposes [source]),
  .deny (.fact "Recht eines Dritten steht der bezeichneten Befugnis entgegen" f.rightOfThirdPartyOpposes [source]),
  (match f.property.kind with
  | .corporealThing => .top
  | .animal => .fact "Entsprechende Anwendung nach § 90a und Einhaltung einschlägiger Tierschutzvorschriften sind für diese Befugnis belegt"
      f.animalRulesPermitExercise [animalSource]
  | .outsideScope => .bottom
  | .unknown => .fact "Rechtliche Art des konkreten Gegenstands" .unknown [source]
  | .disputed => .fact "Rechtliche Art des konkreten Gegenstands" .disputed [source])]

def ownerUseRule (f : OwnershipPower) : Branch String :=
  finding "ownership-use" [useSource] f.property.id
    s!"{f.property.owner} darf im bezeichneten Umfang mit dem Eigentum verfahren."
    (f.base useSource)

def animalProtectionRule (f : OwnershipPower) : Branch String :=
  finding "ownership-special-animal-protection" [animalSource] f.property.id
    "Bei Ausübung seiner Befugnisse hat der Tiereigentümer die besonderen Tierschutzvorschriften zu beachten."
    (.all [f.property.scope animalSource,
      .fact "Der bezeichnete Gegenstand ist ein Tier" (match f.property.kind with
        | .animal => .yes | .corporealThing | .outsideScope => .no | .unknown => .unknown | .disputed => .disputed) [animalSource]])

structure NecessityCase where
  property : Ownership
  interference : String
  actor : String
  asOf : Tick
  currentDanger : Evidence := .unknown
  necessaryToAvertDanger : Evidence := .unknown
  threatenedDamageDisproportionatelyGreater : Evidence := .unknown
  animalAnalogyAndProtection : Evidence := .unknown
  deriving Repr

def NecessityCase.guard (f : NecessityCase) : Guard := .all [f.property.scope necessitySource,
  .check "Einwirkung auf die Sache durch eine andere bezeichnete Person liegt der Prüfung zugrunde"
    (!f.interference.isEmpty && !f.actor.isEmpty && f.actor != f.property.owner),
  (match f.property.kind with
    | .corporealThing => .top
    | .animal => .fact "§ 904 ist im konkreten Fall entsprechend anwendbar und der gesetzliche Tierschutz ist berücksichtigt"
        f.animalAnalogyAndProtection [animalSource]
    | .outsideScope => .bottom
    | .unknown => .fact "Gegenstand ist eine Sache im Tatbestand des § 904" .unknown [necessitySource]
    | .disputed => .fact "Gegenstand ist eine Sache im Tatbestand des § 904" .disputed [necessitySource]),
  .fact "Im maßgeblichen Zeitpunkt besteht eine gegenwärtige Gefahr" f.currentDanger [necessitySource],
  .fact "Einwirkung ist zur Abwendung der konkreten Gefahr notwendig" f.necessaryToAvertDanger [necessitySource],
  .fact "Drohender Schaden ist gegenüber dem durch die Einwirkung entstehenden Eigentümerschaden unverhältnismäßig groß"
    f.threatenedDamageDisproportionatelyGreater [necessitySource]]

def necessityRule (f : NecessityCase) : Branch String :=
  finding "ownership-necessity-limits-exclusion" [necessitySource] f.property.id
    "Die bezeichnete Einwirkung fällt im geprüften Notstand unter die Duldungswirkung des § 904 Satz 1."
    f.guard

structure NecessityLoss where
  necessity : NecessityCase
  loss : String
  interferencePerformed : Occurrence
  lossCausedToOwner : Evidence := .unknown
  deriving Repr

def necessityCompensationRule (f : NecessityLoss) : Branch String :=
  finding "ownership-necessity-compensation" [necessityDamageSource, necessitySource] f.loss
    s!"{f.necessity.property.owner} kann Ersatz des konkret durch die Notstandseinwirkung entstandenen Schadens verlangen."
    (.all [f.necessity.guard, .check "Konkreter Eigentümerschaden ist bezeichnet" !f.loss.isEmpty,
      f.interferencePerformed.observed f.necessity.asOf "Einwirkung tatsächlich erfolgt" [necessityDamageSource],
      .fact "Der bezeichnete Schaden ist dem Eigentümer durch genau diese Einwirkung entstanden"
        f.lossCausedToOwner [necessityDamageSource]])

structure Parcel where
  id : String
  owner : String
  legallyOwner : Evidence := .unknown
  deriving Repr

def Parcel.scope (p : Parcel) (source : String) : Guard := .all [
  .check "Grundstück und Eigentümer sind identifiziert" (!p.id.isEmpty && !p.owner.isEmpty),
  .fact "Die bezeichnete Person ist Eigentümer des Grundstücks" p.legallyOwner [source]]

inductive SpatialPosition where
  | above | below | surface | outside | unknown | disputed
  deriving Repr

def SpatialPosition.isVertical : SpatialPosition → Evidence
  | .above | .below => .yes | .surface | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure SpatialCase where
  parcel : Parcel
  interference : String
  position : SpatialPosition
  relatesToParcelColumn : Evidence := .unknown
  legalInterestInExclusion : Evidence := .unknown
  asOf : Tick
  deriving Repr

def SpatialCase.scope (f : SpatialCase) (source : String) : Guard := .all [f.parcel.scope source,
  .fact "Punkt liegt im Raum über der Oberfläche oder im Erdkörper unter der Oberfläche" f.position.isVertical [source],
  .fact "Bezeichneter Raum- oder Erdkörper gehört räumlich gerade zum Grundstück" f.relatesToParcelColumn [source]]

def spatialExtentRule (f : SpatialCase) : Branch String :=
  finding "ownership-vertical-scope" [spaceSource] f.parcel.id
    "Der bezeichnete Raum- oder Erdkörper ist vom räumlichen Eigentumsumfang dieses Grundstücks erfasst."
    (f.scope spaceSource)

def SpatialCase.noExclusion (f : SpatialCase) : Guard := .all [f.scope heightInterestSource,
  .check "Geprüfte Einwirkung in der konkreten Höhe oder Tiefe ist bezeichnet" !f.interference.isEmpty,
  .deny (.fact "Eigentümer hat an der Ausschließung genau dieser Einwirkung in dieser Höhe oder Tiefe ein rechtliches Interesse"
    f.legalInterestInExclusion [heightInterestSource])]

def heightInterestRule (f : SpatialCase) : Branch String :=
  finding "ownership-vertical-exclusion-limited" [heightInterestSource] f.parcel.id
    "Die bezeichnete Einwirkung in dieser Höhe oder Tiefe kann mangels Ausschließungsinteresses nicht nach § 905 verboten werden."
    f.noExclusion

structure NeighborContext where
  affected : Parcel
  otherParcel : String
  neighborInLaw : Evidence := .unknown
  asOf : Tick
  deriving Repr

def NeighborContext.plots (scope : NeighborContext) : Guard :=
  .check "Die Einwirkung ist einem anderen konkret bezeichneten Grundstück zugeordnet"
    (!scope.affected.id.isEmpty && !scope.otherParcel.isEmpty && scope.otherParcel != scope.affected.id)

def NeighborContext.separate (scope : NeighborContext) (source : String) : Guard := .all [scope.affected.scope source, scope.plots]

def NeighborContext.neighborPlots (scope : NeighborContext) (source : String) : Guard := .all [scope.plots,
  .fact "Das andere Grundstück ist im rechtlich maßgeblichen Sinn Nachbargrundstück"
    scope.neighborInLaw [source]]

def NeighborContext.neighbor (scope : NeighborContext) (source : String) : Guard :=
  .all [scope.affected.scope source, scope.neighborPlots source]

inductive ImmissionKind where
  | gas | vapor | odor | smoke | soot | heat | noise | vibration
  | analogous (legallyAnalogous : Evidence)
  | outsideScope | unknown | disputed
  deriving Repr

def ImmissionKind.qualifies : ImmissionKind → Evidence
  | .analogous evidence => evidence
  | .outsideScope => .no | .unknown => .unknown | .disputed => .disputed
  | _ => .yes

inductive Transmission where
  | ordinary | specialConduit | unknown | disputed
  deriving Repr

def Transmission.isSpecial : Transmission → Evidence
  | .ordinary => .no | .specialConduit => .yes | .unknown => .unknown | .disputed => .disputed

inductive Impairment where
  | none | slight | substantial | unknown | disputed
  deriving Repr

inductive ValueBasis where
  | statuteOrOrdinance
  | administration (issuedUnder48 reflectsStateOfTechnology : Evidence)
  | other | unknown | disputed
  deriving Repr

structure LimitAssessment where
  immission : String
  valueReference : String
  basis : ValueBasis
  applicableToImmission : Evidence := .unknown
  measuredAndEvaluatedUnderSource : Evidence := .unknown
  valueExceeded : Evidence := .unknown
  deriving Repr

structure Immission where
  context : NeighborContext
  id : String
  kind : ImmissionKind
  transmission : Transmission := .unknown
  impairment : Impairment := .unknown
  limits : List LimitAssessment := []
  relevantValuesCompletelyIdentified : Evidence := .unknown
  unusualCircumstancesRebutPresumption : Evidence := .unknown
  causedByIdentifiedUse : Evidence := .unknown
  sourceUseLocallyCustomary : Evidence := .unknown
  economicallyReasonablePreventionAvailable : Evidence := .unknown
  deriving Repr

def Immission.sourceScope (f : Immission) (source : String) : Guard := .all [f.context.plots,
  .check "Konkrete Einwirkung ist bezeichnet" !f.id.isEmpty,
  .fact "Einwirkung ist in § 906 genannt oder rechtlich vergleichbar" f.kind.qualifies [source]]

def Immission.scope (f : Immission) (source : String) : Guard :=
  .all [f.context.affected.scope source, f.sourceScope source]

def Immission.ordinary (f : Immission) (source : String) : Guard := .all [f.scope source,
  .deny (.fact "Zuführung erfolgt durch eine besondere Leitung" f.transmission.isSpecial [conduitSource])]

def LimitAssessment.guard (v : LimitAssessment) (f : Immission) (admin : Bool) : Guard :=
  let source := if admin then administrativeValueSource else legalValueSource
  let basis : Guard := match v.basis with
    | .statuteOrOrdinance => .check "Wert ist in einem Gesetz oder einer Rechtsverordnung festgelegt" (!admin)
    | .administration issued technical => .all [.check "Wert stammt aus allgemeiner Verwaltungsvorschrift" admin,
        .fact "Allgemeine Verwaltungsvorschrift wurde nach § 48 BImSchG erlassen" issued [source],
        .fact "Verwaltungsvorschrift gibt den Stand der Technik wieder" technical [source]]
    | .other => .bottom
    | .unknown => .fact "Rechtliche Grundlage des konkreten Werts" .unknown [source]
    | .disputed => .fact "Rechtliche Grundlage des konkreten Werts" .disputed [source]
  .all [.check "Konkreter Wert und diese Einwirkung sind einander zugeordnet"
      (!v.valueReference.isEmpty && v.immission == f.id), basis,
    .fact "Wert ist für diese Einwirkung im maßgeblichen Rechtsstand anwendbar" v.applicableToImmission [source],
    .fact "Einwirkung wurde entsprechend den maßgeblichen Vorschriften ermittelt und bewertet"
      v.measuredAndEvaluatedUnderSource [source],
    .deny (.fact "Maßgeblicher Grenz- oder Richtwert wird überschritten" v.valueExceeded [source])]

def Immission.qualifyingValues (f : Immission) (admin : Bool) : Guard := .any (f.limits.map (·.guard f admin))

def LimitAssessment.relevantSource (v : LimitAssessment) : Guard :=
  match v.basis with
  | .statuteOrOrdinance => .top
  | .administration issued technical => .all [
      .fact "Wert wurde nach § 48 BImSchG erlassen" issued [administrativeValueSource],
      .fact "Der Wert gibt den Stand der Technik wieder" technical [administrativeValueSource]]
  | .other => .bottom
  | .unknown => .fact "Einschlägige Herkunft des Werts" .unknown [slightImmissionSource]
  | .disputed => .fact "Einschlägige Herkunft des Werts" .disputed [slightImmissionSource]

def Immission.valuesPermitPresumption (f : Immission) : Guard := .all [
  .any [f.qualifyingValues false, f.qualifyingValues true],
  .fact "Alle für die konkrete Einwirkung einschlägigen Werte sind erhoben"
    f.relevantValuesCompletelyIdentified [slightImmissionSource],
  .all ((f.limits.filter (·.immission == f.id)).map fun v => .any [
    .deny v.relevantSource,
    .deny (.fact "Der bezeichnete Wert ist für dieselbe Einwirkung anwendbar" v.applicableToImmission [slightImmissionSource]),
    v.guard f false, v.guard f true])]

def limitPresumptionRule (f : Immission) (admin : Bool) : Branch String :=
  let source := if admin then administrativeValueSource else legalValueSource
  finding (if admin then "immission-administrative-value" else "immission-statutory-value") [source] f.id
    "Der eingehaltene, einschlägig ermittelte Wert stützt die gesetzliche Regelannahme der Unwesentlichkeit."
    (.all [f.scope source, f.qualifyingValues admin])

def Immission.isSlight (f : Immission) : Guard :=
  match f.impairment with
  | .none | .slight => .fact "Keine oder nur unwesentliche Beeinträchtigung der Grundstücksnutzung" .yes [slightImmissionSource]
  | .substantial => .fact "Keine oder nur unwesentliche Beeinträchtigung der Grundstücksnutzung" .no [slightImmissionSource]
  | .disputed => .fact "Rechtliche Wesentlichkeit der Beeinträchtigung der Grundstücksnutzung" .disputed [slightImmissionSource]
  | .unknown => .any [
      .fact "Aus anderen Umständen rechtlich festgestellte Unwesentlichkeit" .unknown [slightImmissionSource],
      .all [f.valuesPermitPresumption,
        .deny (.fact "Atypische Umstände stellen die Regelannahme der Unwesentlichkeit im konkreten Fall zurück"
          f.unusualCircumstancesRebutPresumption [slightImmissionSource])]]

def Immission.slightTolerance (f : Immission) : Guard := .all [f.ordinary slightImmissionSource, f.isSlight]

def slightImmissionRule (f : Immission) : Branch String :=
  finding "immission-slight-tolerance" [slightImmissionSource] f.id
    "Die Einwirkung ist nach § 906 Abs. 1 im bezeichneten Umfang zu dulden."
    f.slightTolerance

def Immission.substantialTolerance (f : Immission) : Guard := .all [f.ordinary substantialImmissionSource,
  .deny f.isSlight,
  .fact "Wesentliche Beeinträchtigung wird durch die konkret bezeichnete Nutzung verursacht"
    f.causedByIdentifiedUse [substantialImmissionSource],
  .fact "Die den Nachteil verursachende Benutzung des anderen Grundstücks ist ortsüblich"
    f.sourceUseLocallyCustomary [substantialImmissionSource],
  .deny (.fact "Verhinderung ist mit wirtschaftlich zumutbaren Maßnahmen für Nutzer dieser Art möglich"
    f.economicallyReasonablePreventionAvailable [substantialImmissionSource])]

def substantialImmissionRule (f : Immission) : Branch String :=
  finding "immission-substantial-tolerance" [substantialImmissionSource] f.id
    "Die wesentliche Einwirkung ist wegen ortsüblicher Nutzung und fehlender wirtschaftlich zumutbarer Verhinderung zu dulden."
    f.substantialTolerance

structure ImmissionCompensation where
  immission : Immission
  sourceUser : String
  sourceUserIdentifiedAsUser : Evidence := .unknown
  affectedUseLocallyCustomary : Evidence := .unknown
  customaryUseExcessivelyAffected : Evidence := .unknown
  yieldExcessivelyAffected : Evidence := .unknown
  deriving Repr

def immissionCompensationRule (f : ImmissionCompensation) : Branch String :=
  finding "immission-money-compensation" [immissionCompensationSource, substantialImmissionSource] f.immission.id
    s!"{f.immission.context.affected.owner} kann von {f.sourceUser} angemessenen Ausgleich in Geld verlangen."
    (.all [f.immission.substantialTolerance, .check "Der Nutzer des anderen Grundstücks ist bezeichnet" !f.sourceUser.isEmpty,
      .fact "Die in Anspruch genommene Person nutzt das andere Grundstück in der geprüften Weise"
        f.sourceUserIdentifiedAsUser [immissionCompensationSource],
      .any [.all [.fact "Betroffene Benutzung des eigenen Grundstücks ist ortsüblich"
          f.affectedUseLocallyCustomary [immissionCompensationSource],
        .fact "Die ortsübliche Benutzung wird über das zumutbare Maß hinaus beeinträchtigt"
          f.customaryUseExcessivelyAffected [immissionCompensationSource]],
        .fact "Der Ertrag des eigenen Grundstücks wird über das zumutbare Maß hinaus beeinträchtigt"
          f.yieldExcessivelyAffected [immissionCompensationSource]]])

def conduitProhibitionRule (f : Immission) : Branch String :=
  finding "immission-special-conduit-prohibited" [conduitSource] f.id
    "Die bezeichnete Zuführung durch eine besondere Leitung ist nach § 906 Abs. 3 unzulässig."
    (.all [f.sourceScope conduitSource, .fact "Zuführung erfolgt durch eine besondere Leitung" f.transmission.isSpecial [conduitSource]])

inductive InstallationKind where
  | installation | tree | shrub | other | unknown | disputed
  deriving Repr

def InstallationKind.isInstallation : InstallationKind → Evidence
  | .installation => .yes | .tree | .shrub | .other => .no
  | .unknown => .unknown | .disputed => .disputed

inductive InstallationStage where
  | intended | existing | unknown | disputed
  deriving BEq, Repr

def InstallationStage.isStage (actual expected : InstallationStage) : Evidence :=
  match actual with
  | .unknown => .unknown | .disputed => .disputed
  | _ => if actual == expected then .yes else .no

structure InstallationCase where
  context : NeighborContext
  id : String
  kind : InstallationKind
  stage : InstallationStage
  responsibleParty : String
  responsibility : Evidence := .unknown
  comesFromExistenceOrUse : Evidence := .unknown
  unlawfulImmission : Evidence := .unknown
  predictionCertain : Evidence := .unknown
  compliesWithApplicableStateSafeguards : Evidence := .unknown
  actualUnlawfulImmission : Evidence := .unknown
  deriving Repr

def InstallationCase.scope (f : InstallationCase) : Guard := .all [f.context.neighbor precariousInstallationSource,
  .check "Anlage und verantwortliche Person sind bezeichnet" (!f.id.isEmpty && !f.responsibleParty.isEmpty),
  .fact "Es handelt sich um eine Anlage im Sinne des § 907" f.kind.isInstallation [precariousInstallationSource],
  .fact "Anspruch richtet sich gegen den für Herstellung oder Halten Verantwortlichen"
    f.responsibility [precariousInstallationSource],
  .fact "Einwirkung folgt aus Bestand oder Benutzung der Anlage" f.comesFromExistenceOrUse [precariousInstallationSource],
  .fact "Die vorauszusehende Einwirkung wäre auf diesem Grundstück unzulässig"
    f.unlawfulImmission [precariousInstallationSource],
  .fact "Die unzulässige Einwirkung ist mit Sicherheit vorauszusehen" f.predictionCertain [precariousInstallationSource]]

def InstallationCase.stateSafeguards (f : InstallationCase) : Guard :=
  .fact "Anlage genügt den anwendbaren landesgesetzlichen Grenzabstands- oder Schutzvorschriften"
    f.compliesWithApplicableStateSafeguards [installationRemovalSource]

def InstallationCase.effectOccurred (f : InstallationCase) : Guard :=
  .fact "Genau die unzulässige Einwirkung ist bereits tatsächlich hervorgetreten"
    f.actualUnlawfulImmission [installationRemovalSource]

def preventInstallationRule (f : InstallationCase) : Branch String :=
  finding "ownership-prevent-installation" [precariousInstallationSource] f.id
    "Der Eigentümer kann vom Verantwortlichen verlangen, die bezeichnete Anlage auf dem Nachbargrundstück nicht herzustellen."
    (.all [f.scope, .fact "Zu prüfender Vorgang ist die Herstellung einer erst beabsichtigten Anlage"
      (f.stage.isStage .intended) [precariousInstallationSource]])

def removalOfInstallationRule (f : InstallationCase) : Branch String :=
  finding "ownership-removal-installation" [precariousInstallationSource, installationRemovalSource] f.id
    "Der Eigentümer kann die Beseitigung der gehaltenen Anlage unter den Voraussetzungen des § 907 verlangen."
    (.all [f.scope,
      .fact "Die bezeichnete Anlage wird bereits gehalten" (f.stage.isStage .existing) [precariousInstallationSource],
      .any [.deny f.stateSafeguards, f.effectOccurred]])

def removalDeferredRule (f : InstallationCase) : Branch String :=
  finding "ownership-removal-deferred" [installationRemovalSource] f.id
    "Bei Einhaltung der landesgesetzlichen Schutzvorschriften setzt die Beseitigung nach § 907 eine tatsächlich hervorgetretene unzulässige Einwirkung voraus."
    (.all [f.scope,
      .fact "Die bezeichnete Anlage wird bereits gehalten" (f.stage.isStage .existing) [installationRemovalSource],
      f.stateSafeguards, .deny f.effectOccurred])

def vegetationExcludedRule (f : InstallationCase) : Branch String :=
  finding "ownership-vegetation-excluded" [vegetationSource] f.id
    "Bäume und Sträucher fallen unter die gesetzliche Ausnahme vom Anlagenbegriff des § 907."
    (.all [f.context.neighborPlots vegetationSource, .check "Bezeichneter Gegenstand ist identifiziert" !f.id.isEmpty,
      .fact "Der Gegenstand ist ein Baum oder Strauch" (match f.kind with
        | .tree | .shrub => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no) [vegetationSource]])

inductive WorkKind where
  | building | otherWork | outsideScope | unknown | disputed
  deriving Repr

def WorkKind.qualifies : WorkKind → Evidence
  | .building | .otherWork => .yes | .outsideScope => .no | .unknown => .unknown | .disputed => .disputed

inductive HazardType where
  | collapse | fallingComponents | outsideScope | unknown | disputed
  deriving Repr

def HazardType.qualifies : HazardType → Evidence
  | .collapse | .fallingComponents => .yes | .outsideScope => .no | .unknown => .unknown | .disputed => .disputed

inductive ResponsibilityBasis where
  | landPossessor836 | buildingPossessor837 | maintenanceResponsible838 | outsideScope | unknown | disputed
  deriving Repr

def ResponsibilityBasis.qualifies : ResponsibilityBasis → Evidence
  | .landPossessor836 | .buildingPossessor837 | .maintenanceResponsible838 => .yes
  | .outsideScope => .no | .unknown => .unknown | .disputed => .disputed

structure HazardCase where
  context : NeighborContext
  work : String
  kind : WorkKind
  mode : HazardType
  connectedToNeighbor : Evidence := .unknown
  damageToParcelThreatening : Evidence := .unknown
  responsible : String
  responsibilityBasis : ResponsibilityBasis
  wouldBeLiableUnderChosenBasis : Evidence := .unknown
  precautionNecessary : Evidence := .unknown
  deriving Repr

def precautionRule (f : HazardCase) : Branch String :=
  finding "ownership-claim-for-safety-precaution" [hazardPrecautionSource] f.work
    s!"Der Eigentümer kann von {f.responsible} die zur Abwendung der bezeichneten Gefahr erforderliche Vorkehrung verlangen."
    (.all [f.context.neighbor hazardPrecautionSource,
      .check "Werk und in Anspruch genommene Person sind konkret bezeichnet" (!f.work.isEmpty && !f.responsible.isEmpty),
      .fact "Gegenstand ist ein Gebäude oder ein anderes Werk" f.kind.qualifies [hazardPrecautionSource],
      .fact "Das Werk ist mit dem konkreten Nachbargrundstück verbunden" f.connectedToNeighbor [hazardPrecautionSource],
      .fact "Gefahr beruht auf Einsturz oder Ablösung von Teilen" f.mode.qualifies [hazardPrecautionSource],
      .fact "Aus der konkreten Gefahr droht eine Beschädigung des Grundstücks" f.damageToParcelThreatening [hazardPrecautionSource],
      .fact "Geprüfter Haftungstatbestand bei Eintritt des Schadens ist § 836 Abs. 1, § 837 oder § 838"
        f.responsibilityBasis.qualifies [hazardPrecautionSource],
      .fact "Die bezeichnete Person wäre nach dem zutreffenden Haftungstatbestand für den eintretenden Schaden verantwortlich"
        f.wouldBeLiableUnderChosenBasis [hazardPrecautionSource],
      .fact "Bezeichnete Vorkehrung ist zur Gefahrabwendung rechtlich erforderlich" f.precautionNecessary [hazardPrecautionSource]])

structure ExcavationCase where
  context : NeighborContext
  id : String
  isDeepening : Evidence := .unknown
  wouldLoseNecessarySupport : Evidence := .unknown
  sufficientAlternativeSecured : Evidence := .unknown
  deriving Repr

def ExcavationCase.scope (f : ExcavationCase) : Guard := .all [f.context.neighborPlots groundSupportSource,
  .check "Geprüfter Vorgang ist konkret bezeichnet" !f.id.isEmpty,
  .fact "Vorgang vertieft das andere Grundstück" f.isDeepening [groundSupportSource],
  .fact "Der Boden des Nachbargrundstücks verliert durch die Vertiefung ohne andere Sicherung die erforderliche Stütze"
    f.wouldLoseNecessarySupport [groundSupportSource]]

def excavationProhibitionRule (f : ExcavationCase) : Branch String :=
  finding "ownership-excavation-prohibited" [groundSupportSource] f.id
    "Die Vertiefung ist nach § 909 wegen des ungesicherten Verlustes der erforderlichen Stütze unzulässig."
    (.all [f.scope, .deny (.fact "Eine genügende anderweitige Befestigung ist sichergestellt"
      f.sufficientAlternativeSecured [substituteSupportSource])])

def alternativeSupportRule (f : ExcavationCase) : Branch String :=
  finding "ownership-substitute-support" [substituteSupportSource] f.id
    "Die sichergestellte genügende anderweitige Befestigung erfüllt die Ausnahme des § 909."
    (.all [f.scope, .fact "Eine genügende anderweitige Befestigung ist sichergestellt"
      f.sufficientAlternativeSecured [substituteSupportSource]])

inductive PlantPart where
  | roots | branches | outsideScope | unknown | disputed
  deriving BEq, Repr

def PlantPart.isPart (actual expected : PlantPart) : Evidence :=
  match actual with
  | .unknown => .unknown | .disputed => .disputed
  | _ => if actual == expected then .yes else .no

structure RemovalPeriod where
  notice : Occurrence
  encroachment : String
  sender : String
  recipient : String
  recipientIsNeighborPossessor : Evidence := .unknown
  reasonablePeriodEffectivelySet : Evidence := .unknown
  firstExpiredAt : Option Tick := none
  deadlineLegallyDetermined : Evidence := .unknown
  removedWithinPeriod : Evidence := .unknown
  deriving Repr

structure Encroachment where
  context : NeighborContext
  id : String
  part : PlantPart
  fromTreeOrShrubOnOtherParcel : Evidence := .unknown
  crossingPresent : Evidence := .unknown
  impairsUse : Evidence := .unknown
  period : Record RemovalPeriod := {}
  deriving Repr

def Encroachment.scope (f : Encroachment) (source : String) : Guard := .all [f.context.neighbor source,
  .check "Geprüfter Überhang oder Wurzeleintritt ist bezeichnet" !f.id.isEmpty,
  .fact "Die Pflanzenteile stammen von einem Baum oder Strauch auf dem Nachbargrundstück"
    f.fromTreeOrShrubOnOtherParcel [source],
  .fact "Die Wurzeln sind eingedrungen oder die Zweige ragen in das Grundstück hinein" f.crossingPresent [source]]

def Encroachment.impairs (f : Encroachment) : Guard :=
  .fact "Die bezeichneten Pflanzenteile beeinträchtigen die Benutzung des betroffenen Grundstücks"
    f.impairsUse [uninhibitedUseSource]

def rootPowerRule (f : Encroachment) : Branch String :=
  finding "ownership-root-self-help" [rootsSource, uninhibitedUseSource] f.id
    "Für die beeinträchtigenden eingedrungenen Wurzeln ist die Selbsthilfebefugnis einschließlich des Behaltens nach § 910 belegt."
    (.all [f.scope rootsSource, .fact "Betroffen sind eingedrungene Wurzeln" (f.part.isPart .roots) [rootsSource], f.impairs])

def Encroachment.expiredRemovalPeriod (f : Encroachment) : Guard :=
  f.period.guard "Angemessene Frist zur Beseitigung der herüberragenden Zweige" [branchesSource] fun p => .all [
    p.notice.observed f.context.asOf "Wirksame Fristbestimmung" [branchesSource],
    .check "Fristbestimmung stammt vom Eigentümer und betrifft die bezeichneten Zweige und deren Beseitigung"
      (p.encroachment == f.id && p.sender == f.context.affected.owner && !p.recipient.isEmpty),
    .fact "Empfänger war beim maßgeblichen Vorgang Besitzer des Nachbargrundstücks"
      p.recipientIsNeighborPossessor [branchesSource],
    .fact "Eine angemessene Beseitigungsfrist wurde wirksam bestimmt"
      p.reasonablePeriodEffectivelySet [branchesSource],
    .fact "Das rechtlich maßgebliche Fristende ist bestimmt" p.deadlineLegallyDetermined [branchesSource],
    present p.firstExpiredAt "Erste Zeitmarke nach dem rechtlich bestimmten Fristende" [branchesSource] fun expired =>
      .check s!"Rechtlich bestimmter Ablauf bei t={expired} liegt nach der Bestimmung und spätestens am Bewertungszeitpunkt"
        (p.notice.atTime < expired && expired ≤ f.context.asOf),
    .deny (.fact "Die Zweige wurden fristgerecht beseitigt" p.removedWithinPeriod [branchesSource])]

def branchPowerRule (f : Encroachment) : Branch String :=
  finding "ownership-branch-self-help" [branchesSource, uninhibitedUseSource] f.id
    "Für die beeinträchtigenden herüberragenden Zweige ist nach erfolglosem Fristablauf die Selbsthilfebefugnis einschließlich des Behaltens belegt."
    (.all [f.scope branchesSource, .fact "Betroffen sind herüberragende Zweige" (f.part.isPart .branches) [branchesSource],
      f.impairs, f.expiredRemovalPeriod])

def unaffectedUseRule (f : Encroachment) : Branch String :=
  finding "ownership-encroachment-unimpaired" [uninhibitedUseSource] f.id
    "Der überhängende oder eingedrungene Pflanzenteil lässt die Benutzung unbeeinträchtigt. Die Selbsthilfebefugnis nach § 910 ist ausgeschlossen."
    (.all [f.scope uninhibitedUseSource,
      .any [.fact "Eingedrungene Wurzeln" (f.part.isPart .roots) [uninhibitedUseSource],
        .fact "Herüberragende Zweige" (f.part.isPart .branches) [uninhibitedUseSource]], .deny f.impairs])

inductive FruitMovement where
  | fallenOver | artificiallyDetached | stillOnPlant | outsideScope | unknown | disputed
  deriving Repr

def FruitMovement.fell : FruitMovement → Evidence
  | .fallenOver => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no

structure FruitCase where
  context : NeighborContext
  fruit : String
  movement : FruitMovement
  occurrence : Occurrence
  fromTreeOrShrubOnOtherParcel : Evidence := .unknown
  servesPublicUseWhenFalling : Evidence := .unknown
  deriving Repr

def FruitCase.scope (f : FruitCase) : Guard := .all [f.context.neighborPlots fruitSource,
  .check "Betroffene Früchte sind konkret bezeichnet" !f.fruit.isEmpty,
  f.occurrence.observed f.context.asOf "Hinüberfall der Früchte" [fruitSource],
  .fact "Früchte stammen von einem Baum oder Strauch auf dem bezeichneten Nachbargrundstück"
    f.fromTreeOrShrubOnOtherParcel [fruitSource],
  .fact "Früchte sind auf das andere Grundstück hinübergefallen" f.movement.fell [fruitSource]]

def FruitCase.publicUse (f : FruitCase) : Guard :=
  .fact "Das empfangende Grundstück diente beim Hinüberfallen dem öffentlichen Gebrauch"
    f.servesPublicUseWhenFalling [publicUseSource]

def fallenFruitRule (f : FruitCase) : Branch String :=
  finding "ownership-fallen-fruit-attribution" [fruitSource] f.fruit
    s!"Die hinübergefallenen Früchte gelten nach § 911 als Früchte von {f.context.affected.id}."
    (.all [f.scope, .deny f.publicUse]) (some f.occurrence.atTime)

def publicUseFruitExceptionRule (f : FruitCase) : Branch String :=
  finding "ownership-fallen-fruit-public-use" [publicUseSource, fruitSource] f.fruit
    "Für das Grundstück im öffentlichen Gebrauch gilt die gesetzliche Fruchtzuordnung des § 911 Satz 1 nicht."
    (.all [f.scope, f.publicUse]) (some f.occurrence.atTime)

inductive ExclusionLimit where
  | necessity (facts : NecessityCase)
  | vertical (facts : SpatialCase)
  | immission (facts : Immission)
  deriving Repr

def ExclusionLimit.applies (limit : ExclusionLimit) (power : OwnershipPower) : Guard :=
  let sameScope := fun property owner matter time => Guard.check
    "Ausnahme betrifft denselben Gegenstand, dieselbe Einwirkung, denselben Eigentümer und Bewertungszeitpunkt"
    (property == power.property.id && owner == power.property.owner && matter == power.matter && time == power.asOf)
  match limit with
  | .necessity f => .all [sameScope f.property.id f.property.owner f.interference f.asOf, f.guard]
  | .vertical f => .all [sameScope f.parcel.id f.parcel.owner f.interference f.asOf, f.noExclusion]
  | .immission f => .all [sameScope f.context.affected.id f.context.affected.owner f.id f.context.asOf,
      .any [f.slightTolerance, f.substantialTolerance]]

def ExclusionLimit.sources : ExclusionLimit → List String
  | .necessity _ => [necessitySource]
  | .vertical _ => [heightInterestSource]
  | .immission _ => [slightImmissionSource, substantialImmissionSource]

def ownerExclusionRule (f : OwnershipPower) (limits : List ExclusionLimit) : Branch String :=
  finding "ownership-exclusion" (exclusionSource :: limits.flatMap ExclusionLimit.sources) f.property.id
    s!"{f.property.owner} kann andere von der bezeichneten Einwirkung ausschließen."
    (.all [f.base exclusionSource, .deny (.any (limits.map (·.applies f)))])

private def asOf : Tick := 25

private def occurred (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩

private def closed (event : α) : Record α := ⟨some event, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

private def unresolved (b : Branch String) : Bool := !b.supported && !b.guard.established false

private def thing : Ownership := ⟨"Sache S", "O", .corporealThing, .yes⟩

private def animal : Ownership := ⟨"Tier T", "O", .animal, .yes⟩

private def ownerPower : OwnershipPower := ⟨thing, "Einwirkung E", .no, .no, .unknown, asOf⟩

private def animalPower : OwnershipPower := { ownerPower with property := animal, animalRulesPermitExercise := .yes }

private def emergency : NecessityCase := {
  property := thing
  interference := ownerPower.matter
  actor := "A"
  asOf
  currentDanger := .yes
  necessaryToAvertDanger := .yes
  threatenedDamageDisproportionatelyGreater := .yes
}

private def loss : NecessityLoss := ⟨emergency, "Schaden S1", occurred "Einwirkung" 19, .yes⟩

private def parcel : Parcel := ⟨"Grundstück P", "O", .yes⟩

private def context : NeighborContext := ⟨parcel, "Grundstück Q", .yes, asOf⟩

private def height : SpatialCase := ⟨parcel, "Einwirkung H", .above, .yes, .no, asOf⟩

private def minorImmission : Immission := {
  context
  id := "Geräusch I"
  kind := .noise
  transmission := .ordinary
  impairment := .slight
}

private def majorImmission : Immission := {
  minorImmission with
  impairment := .substantial
  causedByIdentifiedUse := .yes
  sourceUseLocallyCustomary := .yes
  economicallyReasonablePreventionAvailable := .no
}

private def legalValue : LimitAssessment :=
  ⟨minorImmission.id, "Einschlägiger gesetzlicher Wert nach der Fallakte", .statuteOrOrdinance, .yes, .yes, .no⟩

private def administrativeValue : LimitAssessment := {
  legalValue with
  valueReference := "Einschlägiger Verwaltungsrichtwert nach der Fallakte"
  basis := .administration .yes .yes
}

private def lawValueCase : Immission := {
  minorImmission with
  impairment := .unknown
  limits := [legalValue]
  relevantValuesCompletelyIdentified := .yes
  unusualCircumstancesRebutPresumption := .no
}

private def administrationValueCase : Immission := { lawValueCase with limits := [administrativeValue] }

private def multipleValues : Immission :=
  { lawValueCase with limits := [legalValue, { administrativeValue with valueExceeded := .yes }] }

private def compensation : ImmissionCompensation := ⟨majorImmission, "N", .yes, .yes, .yes, .no⟩

private def conduit : Immission := { minorImmission with transmission := .specialConduit, impairment := .none }

private def installation : InstallationCase := {
  context
  id := "Anlage A"
  kind := .installation
  stage := .intended
  responsibleParty := "N"
  responsibility := .yes
  comesFromExistenceOrUse := .yes
  unlawfulImmission := .yes
  predictionCertain := .yes
}

private def protectedInstallation : InstallationCase := {
  installation with
  stage := .existing
  compliesWithApplicableStateSafeguards := .yes
  actualUnlawfulImmission := .no
}

private def hazard : HazardCase := {
  context
  work := "Gebäude G"
  kind := .building
  mode := .collapse
  connectedToNeighbor := .yes
  damageToParcelThreatening := .yes
  responsible := "E"
  responsibilityBasis := .landPossessor836
  wouldBeLiableUnderChosenBasis := .yes
  precautionNecessary := .yes
}

private def excavation : ExcavationCase := ⟨context, "Vorhaben V", .yes, .yes, .no⟩

private def period : RemovalPeriod := {
  notice := occurred "Fristbestimmung" 12
  encroachment := "Zweigbüschel Z"
  sender := "O"
  recipient := "Besitzer B"
  recipientIsNeighborPossessor := .yes
  reasonablePeriodEffectivelySet := .yes
  firstExpiredAt := some 20
  deadlineLegallyDetermined := .yes
  removedWithinPeriod := .no
}

private def branches : Encroachment := ⟨context, period.encroachment, .branches, .yes, .yes, .yes, closed period⟩

private def roots : Encroachment := ⟨context, "Wurzeln W", .roots, .yes, .yes, .yes, absent⟩

private def fruit : FruitCase := ⟨context, "Früchte F", .fallenOver, occurred "Hinüberfall" 22, .yes, .no⟩

theorem ownershipAndAnimalCases :
    (ownerUseRule ownerPower).supported = true ∧
    (ownerExclusionRule ownerPower []).supported = true ∧
    (ownerUseRule { ownerPower with rightOfThirdPartyOpposes := .yes }).guard.established false = true ∧
    unresolved (ownerUseRule { ownerPower with otherLawOpposes := .unknown }) = true ∧
    (animalProtectionRule animalPower).supported = true ∧
    (ownerUseRule animalPower).supported = true ∧
    (ownerUseRule { animalPower with animalRulesPermitExercise := .no }).guard.established false = true ∧
    unresolved (ownerUseRule { animalPower with animalRulesPermitExercise := .unknown }) = true := by decide

theorem necessityCases :
    (necessityRule emergency).supported = true ∧
    (ownerExclusionRule ownerPower [.necessity emergency]).guard.established false = true ∧
    (ownerExclusionRule { ownerPower with matter := "Andere Einwirkung" } [.necessity emergency]).supported = true ∧
    (necessityRule { emergency with currentDanger := .no }).guard.established false = true ∧
    (necessityRule { emergency with necessaryToAvertDanger := .no }).guard.established false = true ∧
    unresolved (necessityRule { emergency with threatenedDamageDisproportionatelyGreater := .unknown }) = true ∧
    (necessityCompensationRule loss).supported = true ∧
    (necessityCompensationRule { loss with lossCausedToOwner := .no }).guard.established false = true := by decide

theorem spatialCases :
    (spatialExtentRule height).supported = true ∧
    (spatialExtentRule { height with position := .below }).supported = true ∧
    (heightInterestRule height).supported = true ∧
    (heightInterestRule { height with legalInterestInExclusion := .yes }).guard.established false = true ∧
    unresolved (heightInterestRule { height with legalInterestInExclusion := .unknown }) = true := by decide

theorem valueAndSlightImmissionCases :
    (slightImmissionRule minorImmission).supported = true ∧
    (slightImmissionRule { minorImmission with impairment := .none }).supported = true ∧
    (limitPresumptionRule lawValueCase false).supported = true ∧
    (slightImmissionRule lawValueCase).supported = true ∧
    (limitPresumptionRule administrationValueCase true).supported = true ∧
    (slightImmissionRule administrationValueCase).supported = true ∧
    unresolved (slightImmissionRule multipleValues) = true ∧
    unresolved (slightImmissionRule { lawValueCase with relevantValuesCompletelyIdentified := .unknown }) = true ∧
    (slightImmissionRule { lawValueCase with impairment := .substantial }).guard.established false = true ∧
    unresolved (slightImmissionRule { lawValueCase with limits := [{ legalValue with valueExceeded := .yes }] }) = true := by decide

theorem substantialImmissionAndMoneyCases :
    (substantialImmissionRule majorImmission).supported = true ∧
    (substantialImmissionRule { majorImmission with sourceUseLocallyCustomary := .no }).guard.established false = true ∧
    (substantialImmissionRule { majorImmission with economicallyReasonablePreventionAvailable := .yes }).guard.established false = true ∧
    unresolved (substantialImmissionRule { majorImmission with economicallyReasonablePreventionAvailable := .unknown }) = true ∧
    (immissionCompensationRule compensation).supported = true ∧
    (immissionCompensationRule { compensation with
      affectedUseLocallyCustomary := .no
      customaryUseExcessivelyAffected := .no
      yieldExcessivelyAffected := .yes }).supported = true ∧
    (immissionCompensationRule { compensation with immission := minorImmission }).guard.established false = true ∧
    (conduitProhibitionRule conduit).supported = true ∧
    (slightImmissionRule conduit).guard.established false = true := by decide

theorem installationCases :
    (preventInstallationRule installation).supported = true ∧
    unresolved (preventInstallationRule { installation with predictionCertain := .unknown }) = true ∧
    (removalDeferredRule protectedInstallation).supported = true ∧
    (removalOfInstallationRule protectedInstallation).guard.established false = true ∧
    (removalOfInstallationRule { protectedInstallation with actualUnlawfulImmission := .yes }).supported = true ∧
    (removalOfInstallationRule { protectedInstallation with compliesWithApplicableStateSafeguards := .no }).supported = true ∧
    unresolved (removalOfInstallationRule { protectedInstallation with compliesWithApplicableStateSafeguards := .unknown }) = true ∧
    (vegetationExcludedRule { installation with kind := .tree }).supported = true ∧
    (vegetationExcludedRule { installation with kind := .shrub }).supported = true ∧
    (preventInstallationRule { installation with kind := .tree }).guard.established false = true := by decide

theorem collapseAndExcavationCases :
    (precautionRule hazard).supported = true ∧
    (precautionRule { hazard with mode := .fallingComponents, responsibilityBasis := .buildingPossessor837 }).supported = true ∧
    (precautionRule { hazard with responsibilityBasis := .maintenanceResponsible838 }).supported = true ∧
    (precautionRule { hazard with wouldBeLiableUnderChosenBasis := .no }).guard.established false = true ∧
    unresolved (precautionRule { hazard with wouldBeLiableUnderChosenBasis := .unknown }) = true ∧
    (excavationProhibitionRule excavation).supported = true ∧
    (excavationProhibitionRule { excavation with sufficientAlternativeSecured := .yes }).guard.established false = true ∧
    (alternativeSupportRule { excavation with sufficientAlternativeSecured := .yes }).supported = true ∧
    unresolved (excavationProhibitionRule { excavation with sufficientAlternativeSecured := .unknown }) = true := by decide

theorem encroachmentCases :
    (rootPowerRule roots).supported = true ∧
    (branchPowerRule branches).supported = true ∧
    (branchPowerRule { branches with period := absent }).guard.established false = true ∧
    (branchPowerRule { branches with period := closed { period with recipientIsNeighborPossessor := .no } }).guard.established false = true ∧
    (branchPowerRule { branches with period := closed { period with firstExpiredAt := some 27 } }).guard.established false = true ∧
    (branchPowerRule { branches with period := closed { period with removedWithinPeriod := .yes } }).guard.established false = true ∧
    unresolved (branchPowerRule { branches with period := closed { period with removedWithinPeriod := .unknown } }) = true ∧
    (rootPowerRule { roots with impairsUse := .no }).guard.established false = true ∧
    (branchPowerRule { branches with impairsUse := .no }).guard.established false = true ∧
    (unaffectedUseRule { roots with impairsUse := .no }).supported = true := by decide

theorem fruitCases :
    (fallenFruitRule fruit).supported = true ∧
    (fallenFruitRule { fruit with movement := .stillOnPlant }).guard.established false = true ∧
    (fallenFruitRule { fruit with movement := .artificiallyDetached }).guard.established false = true ∧
    (publicUseFruitExceptionRule { fruit with servesPublicUseWhenFalling := .yes }).supported = true ∧
    (fallenFruitRule { fruit with servesPublicUseWhenFalling := .yes }).guard.established false = true ∧
    unresolved (fallenFruitRule { fruit with servesPublicUseWhenFalling := .unknown }) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id, description, findings, asOf := some asOf }

private def animalDemo (id description : String) (f : OwnershipPower) : PackageCase :=
  demo id description [animalProtectionRule f, ownerUseRule f]

private def spatialDemo (id description : String) (f : SpatialCase) : PackageCase :=
  demo id description [spatialExtentRule f, heightInterestRule f]

private def immissionDemo (id description : String) (f : Immission) : PackageCase :=
  demo id description [slightImmissionRule f, substantialImmissionRule f, conduitProhibitionRule f]

private def valueDemo (id description : String) (f : Immission) : PackageCase :=
  demo id description [limitPresumptionRule f false, limitPresumptionRule f true, slightImmissionRule f]

private def moneyDemo (id description : String) (f : ImmissionCompensation) : PackageCase :=
  demo id description [substantialImmissionRule f.immission, immissionCompensationRule f]

private def installationDemo (id description : String) (f : InstallationCase) : PackageCase :=
  demo id description [preventInstallationRule f, removalOfInstallationRule f, removalDeferredRule f, vegetationExcludedRule f]

private def excavationDemo (id description : String) (f : ExcavationCase) : PackageCase :=
  demo id description [excavationProhibitionRule f, alternativeSupportRule f]

private def encroachmentDemo (id description : String) (f : Encroachment) : PackageCase :=
  demo id description [rootPowerRule f, branchPowerRule f, unaffectedUseRule f]

private def fruitDemo (id description : String) (f : FruitCase) : PackageCase :=
  demo id description [fallenFruitRule f, publicUseFruitExceptionRule f]

private def powersCases : List PackageCase := [
  demo "LN-EIGENTUEMER-REGEL" "O ist Eigentümer der Sache S. Ein entgegenstehendes Gesetz und ein Recht Dritter sind für die bezeichnete Nutzung und Einwirkung ausdrücklich ausgeschlossen."
    [ownerUseRule ownerPower, ownerExclusionRule ownerPower []],
  demo "LN-EIGENTUEMER-DRITTRECHT" "Der bezeichneten Befugnis des Eigentümers steht im konkreten Fall ein festgestelltes Recht eines Dritten entgegen."
    [ownerUseRule { ownerPower with rightOfThirdPartyOpposes := .yes }],
  demo "LN-EIGENTUEMER-GESETZ-OFFEN" "O ist Eigentümer. Ob gesetzliche Bestimmungen gerade diese Befugnis beschränken, bleibt offen."
    [ownerUseRule { ownerPower with otherLawOpposes := .unknown }],
  animalDemo "LN-TIER-BEFUGNIS" "O ist Eigentümer des Tieres T. Die entsprechende Anwendung und die Beachtung des besonderen Tierschutzrechts sind für die bezeichnete Befugnis festgestellt."
    animalPower,
  animalDemo "LN-TIER-SCHUTZ-ENTGEGEN" "Der geplanten Ausübung der Befugnis steht nach der Fallprämisse eine einschlägige Tierschutzvorschrift entgegen."
    { animalPower with animalRulesPermitExercise := .no },
  animalDemo "LN-TIER-SCHUTZ-OFFEN" "O ist Eigentümer des Tieres T. Die Vereinbarkeit des Vorhabens mit den einschlägigen Tierschutzvorschriften bleibt offen."
    { animalPower with animalRulesPermitExercise := .unknown },
  demo "LN-NOTSTAND" "Die gegenwärtige Gefahr und die Notwendigkeit der konkret geprüften Einwirkung sind belegt. Der drohende Schaden ist gegenüber dem Eigentümerschaden unverhältnismäßig groß."
    [necessityRule emergency, ownerExclusionRule ownerPower [.necessity emergency]],
  demo "LN-NOTSTAND-NICHT-GEGENWAERTIG" "Die anderweitigen Voraussetzungen stehen fest. Die bezeichnete Gefahr ist ausdrücklich erst künftig und noch nicht gegenwärtig."
    [necessityRule { emergency with currentDanger := .no }],
  demo "LN-NOTSTAND-NICHT-NOTWENDIG" "Eine gegenwärtige Gefahr ist belegt. Die konkrete Einwirkung ist zur Abwendung der Gefahr nachweislich entbehrlich."
    [necessityRule { emergency with necessaryToAvertDanger := .no }],
  demo "LN-NOTSTAND-VERGLEICH-OFFEN" "Gegenwärtige Gefahr und Notwendigkeit sind festgestellt. Der rechtliche Schadensvergleich bleibt offen."
    [necessityRule { emergency with threatenedDamageDisproportionatelyGreater := .unknown }],
  demo "LN-NOTSTAND-SCHADEN" "Die zur Abwehr notwendige Einwirkung ist erfolgt. Gerade dadurch ist O ein konkret bezeichneter Schaden entstanden."
    [necessityRule emergency, necessityCompensationRule loss],
  demo "LN-NOTSTAND-KEIN-SCHADEN" "Die Voraussetzungen der Einwirkung stehen fest. Dem Eigentümer entstand nachweislich kein Schaden."
    [necessityRule emergency, necessityCompensationRule { loss with lossCausedToOwner := .no }],
  spatialDemo "LN-RAUM-HOEHE" "Der geprüfte Raumpunkt liegt über der Oberfläche des Grundstücks. O hat in dieser Höhe nach der Fallprämisse kein rechtliches Ausschließungsinteresse."
    height,
  spatialDemo "LN-RAUM-TIEFE" "Der geprüfte Erdkörper liegt unter der Oberfläche. Ein Interesse an der Ausschließung der konkreten Einwirkung ist festgestellt."
    { height with position := .below, legalInterestInExclusion := .yes },
  spatialDemo "LN-RAUM-INTERESSE-OFFEN" "Der Erdkörper ist dem Eigentumsbereich zugeordnet. Das rechtlich maßgebliche Ausschließungsinteresse bleibt offen."
    { height with position := .below, legalInterestInExclusion := .unknown }]

private def immissionsCases : List PackageCase := [
  immissionDemo "LN-IMMISSION-UNWESENTLICH" "Vom anderen Grundstück geht Geräusch aus. Die betroffene Grundstücksnutzung ist rechtlich nur unwesentlich beeinträchtigt."
    minorImmission,
  immissionDemo "LN-IMMISSION-OHNE-BEEINTRAECHTIGUNG" "Die Einwirkung vom anderen Grundstück beeinträchtigt die Nutzung des Grundstücks nachweislich überhaupt nicht."
    { minorImmission with impairment := .none },
  valueDemo "LN-GRENZWERT-GESETZ" "Die Fallakte belegt die Einhaltung des einschlägigen gesetzlichen Werts durch vorschriftsgemäße Ermittlung. Die einschlägigen Werte sind vollständig erfasst."
    lawValueCase,
  valueDemo "LN-GRENZWERT-VERWALTUNG" "Der Wert stammt nach der Fallprämisse aus einer einschlägigen Verwaltungsvorschrift nach § 48 BImSchG, die den Stand der Technik wiedergibt. Er ist vorschriftsgemäß eingehalten."
    administrationValueCase,
  valueDemo "LN-GRENZWERT-VERWALTUNG-TECHNIK-OFFEN" "Ein Verwaltungsvorschriftenwert ist eingehalten. Ob diese Vorschrift den Stand der Technik wiedergibt, bleibt offen."
    { administrationValueCase with limits := [{ administrativeValue with basis := .administration .yes .unknown }] },
  valueDemo "LN-GRENZWERT-UEBERSCHRITTEN" "Der einschlägige Wert wird überschritten. Ob die Grundstücksnutzung rechtlich wesentlich beeinträchtigt ist, bleibt offen."
    { lawValueCase with limits := [{ legalValue with valueExceeded := .yes }] },
  valueDemo "LN-GRENZWERT-MEHRERE-WERTE" "Der einschlägige gesetzliche Wert ist eingehalten, während ein ebenfalls einschlägiger Verwaltungsvorschriftenwert überschritten wird. Die rechtliche Gesamtbeeinträchtigung bleibt offen."
    multipleValues,
  valueDemo "LN-GRENZWERT-GEGENBEWEIS" "Der Wert ist eingehalten. Eine eigenständige rechtliche Prüfung stellt dennoch eine wesentliche Beeinträchtigung fest."
    { lawValueCase with impairment := .substantial },
  immissionDemo "LN-IMMISSION-WESENTLICH-ORTSUEBLICH" "Die ortsübliche Nutzung des anderen Grundstücks verursacht die wesentliche Beeinträchtigung. Wirtschaftlich zumutbare Verhinderung ist nach der Fallprämisse ausgeschlossen."
    majorImmission,
  immissionDemo "LN-IMMISSION-NICHT-ORTSUEBLICH" "Die Nutzung des anderen Grundstücks ist nachweislich nicht ortsüblich."
    { majorImmission with sourceUseLocallyCustomary := .no },
  immissionDemo "LN-IMMISSION-VERHINDERUNG-MOEGLICH" "Es steht eine wirtschaftlich zumutbare Maßnahme zur Verhinderung zur Verfügung."
    { majorImmission with economicallyReasonablePreventionAvailable := .yes },
  immissionDemo "LN-IMMISSION-VERHINDERUNG-OFFEN" "Ob eine wirtschaftlich zumutbare Verhinderung möglich ist, bleibt offen."
    { majorImmission with economicallyReasonablePreventionAvailable := .unknown },
  moneyDemo "LN-AUSGLEICH-NUTZUNG" "O hat die wesentliche Einwirkung zu dulden. Die ortsübliche Benutzung seines Grundstücks wird über das zumutbare Maß hinaus beeinträchtigt. N nutzt das andere Grundstück."
    compensation,
  moneyDemo "LN-AUSGLEICH-ERTRAG" "O hat die wesentliche Einwirkung zu dulden. Der Ertrag seines Grundstücks wird über das zumutbare Maß hinaus beeinträchtigt."
    { compensation with
      affectedUseLocallyCustomary := .no
      customaryUseExcessivelyAffected := .no
      yieldExcessivelyAffected := .yes },
  moneyDemo "LN-AUSGLEICH-NUR-UNWESENTLICH" "Die Einwirkung ist allein als unwesentliche Beeinträchtigung nach Absatz 1 zu dulden."
    { compensation with immission := minorImmission },
  immissionDemo "LN-SONDERLEITUNG" "Die Zuführung erfolgt durch eine rechtlich festgestellte besondere Leitung. Eine Beeinträchtigung der Benutzung ist ausdrücklich ausgeschlossen."
    conduit]

private def otherNeighborsCases : List PackageCase := [
  installationDemo "LN-ANLAGE-GEPLANT" "Die Anlage ist auf dem Nachbargrundstück geplant. Ihr Bestand oder ihre Nutzung wird nach der gesicherten Prognose zu einer unzulässigen Einwirkung auf das geprüfte Grundstück führen."
    installation,
  installationDemo "LN-ANLAGE-PROGNOSE-OFFEN" "Eine unzulässige Einwirkung wird befürchtet. Ob sie mit Sicherheit vorauszusehen ist, bleibt offen."
    { installation with predictionCertain := .unknown },
  installationDemo "LN-ANLAGE-LANDESRECHT-SCHUTZ" "Die vorhandene Anlage erfüllt die einschlägigen landesgesetzlichen Schutzvorschriften. Die unzulässige Einwirkung ist nachweislich noch nicht hervorgetreten."
    protectedInstallation,
  installationDemo "LN-ANLAGE-LANDESRECHT-TATSAECHLICH" "Die vorhandene Anlage erfüllt die einschlägigen landesgesetzlichen Schutzvorschriften. Die unzulässige Einwirkung ist bereits tatsächlich hervorgetreten."
    { protectedInstallation with actualUnlawfulImmission := .yes },
  installationDemo "LN-ANLAGE-LANDESRECHT-OFFEN" "Die tatsächliche unzulässige Einwirkung steht noch aus. Ob die einschlägigen landesrechtlichen Schutzvorschriften eingehalten werden, bleibt offen."
    { protectedInstallation with compliesWithApplicableStateSafeguards := .unknown },
  installationDemo "LN-ANLAGE-BAUM" "Als angebliche Anlage ist ein Baum auf dem Nachbargrundstück bezeichnet."
    { installation with kind := .tree },
  installationDemo "LN-ANLAGE-STRAUCH" "Als angebliche Anlage ist ein Strauch auf dem Nachbargrundstück bezeichnet."
    { installation with kind := .shrub },
  demo "LN-EINSTURZ-GRUNDBESITZER" "Ein mit dem Nachbargrundstück verbundenes Gebäude droht einzustürzen und P zu beschädigen. E wäre nach bestätigter Haftungsprüfung nach § 836 Abs. 1 verantwortlich."
    [precautionRule hazard],
  demo "LN-EINSTURZ-GEBAEUDEBESITZER" "Die Ablösung von Gebäudeteilen droht P zu beschädigen. Die Verantwortlichkeit des Besitzers des Gebäudes auf fremdem Grund ist nach § 837 festgestellt."
    [precautionRule { hazard with mode := .fallingComponents, responsibilityBasis := .buildingPossessor837 }],
  demo "LN-EINSTURZ-UNTERHALTUNG" "Eine Beschädigung von P durch Einsturz droht. E wäre als Unterhaltungspflichtiger nach der hypothetischen Haftungsprüfung gemäß § 838 verantwortlich."
    [precautionRule { hazard with responsibilityBasis := .maintenanceResponsible838 }],
  demo "LN-EINSTURZ-GEGNER-FALSCH" "Die konkrete Gefahr steht fest. E wäre nach den benannten Haftungsvorschriften für den eintretenden Schaden nachweislich nicht verantwortlich."
    [precautionRule { hazard with wouldBeLiableUnderChosenBasis := .no }],
  demo "LN-EINSTURZ-HAFTUNG-OFFEN" "Die konkrete Gefahr steht fest. Ob E bei Eintritt des Schadens verantwortlich wäre, bleibt offen."
    [precautionRule { hazard with wouldBeLiableUnderChosenBasis := .unknown }],
  excavationDemo "LN-VERTIEFUNG-STUETZVERLUST" "Die bezeichnete Vertiefung entzieht dem Nachbarboden die erforderliche Stütze. Eine genügende anderweitige Befestigung ist ausdrücklich ausgeschlossen."
    excavation,
  excavationDemo "LN-VERTIEFUNG-SICHERUNG" "Die Vertiefung würde die erforderliche Stütze entziehen. Eine rechtlich als genügend beurteilte anderweitige Befestigung ist sichergestellt."
    { excavation with sufficientAlternativeSecured := .yes },
  excavationDemo "LN-VERTIEFUNG-SICHERUNG-OFFEN" "Der Stützverlust ist belegt. Ob eine genügende anderweitige Befestigung tatsächlich sichergestellt ist, bleibt offen."
    { excavation with sufficientAlternativeSecured := .unknown },
  encroachmentDemo "LN-WURZEL-BEEINTRAECHTIGUNG" "Wurzeln eines Baumes auf dem Nachbargrundstück sind eingedrungen und beeinträchtigen die Benutzung des betroffenen Grundstücks."
    roots,
  encroachmentDemo "LN-ZWEIG-FRIST" "Die Zweige beeinträchtigen die Nutzung. O bestimmt dem Besitzer des Nachbargrundstücks wirksam eine angemessene Beseitigungsfrist. Diese ist erfolglos abgelaufen."
    branches,
  encroachmentDemo "LN-ZWEIG-KEINE-FRIST" "Die Zweige beeinträchtigen die Benutzung. O setzt nachweislich keine Beseitigungsfrist."
    { branches with period := absent },
  encroachmentDemo "LN-ZWEIG-FRIST-FALSCHER-EMPFAENGER" "O richtet die Fristbestimmung allein an den Nachbareigentümer. Nach der Fallprämisse ist eine andere Person Besitzer des Nachbargrundstücks."
    { branches with period := closed { period with recipient := "Nachbareigentümer D", recipientIsNeighborPossessor := .no } },
  encroachmentDemo "LN-ZWEIG-FRIST-LAEUFT" "Die wirksam gesetzte Frist läuft nach der rechtlich bestimmten Zeitmarke noch. Die beeinträchtigenden Zweige ragen weiter herüber."
    { branches with period := closed { period with firstExpiredAt := some 27 } },
  encroachmentDemo "LN-ZWEIG-FRISTGERECHT-ERLEDIGT" "Der fristbezogene Überhang wurde fristgerecht beseitigt. Die ursprüngliche Frist betrifft keine erneute Einwirkung."
    { branches with crossingPresent := .no, period := closed { period with removedWithinPeriod := .yes } },
  encroachmentDemo "LN-ZWEIG-BESEITIGUNG-OFFEN" "Es ist nicht festgestellt, ob der geprüfte Überhang innerhalb der Frist beseitigt wurde."
    { branches with period := closed { period with removedWithinPeriod := .unknown } },
  encroachmentDemo "LN-WURZEL-UNBEEINTRAECHTIGT" "Wurzeln sind eingedrungen. Die Grundstücksnutzung ist dadurch nachweislich nicht beeinträchtigt."
    { roots with impairsUse := .no },
  encroachmentDemo "LN-ZWEIG-UNBEEINTRAECHTIGT" "Auch nach dem erfolglosen Fristablauf ist die Nutzung durch diese Zweige nachweislich nicht beeinträchtigt."
    { branches with impairsUse := .no },
  fruitDemo "LN-FRUCHT-HINUEBERFALL" "Früchte eines Baums auf Q fallen auf P. P dient beim Hinüberfallen ausdrücklich nicht dem öffentlichen Gebrauch."
    fruit,
  fruitDemo "LN-FRUCHT-HAENGT-NOCH" "Die Früchte hängen weiterhin am Zweig, der über P ragt. Ein Hinüberfallen ist nachweislich nicht erfolgt."
    { fruit with movement := .stillOnPlant },
  fruitDemo "LN-FRUCHT-OEFFENTLICHER-GEBRAUCH" "Die Früchte fallen auf P. P dient im maßgeblichen Zeitpunkt nach der Fallprämisse dem öffentlichen Gebrauch."
    { fruit with servesPublicUseWhenFalling := .yes },
  fruitDemo "LN-FRUCHT-OEFFENTLICHER-GEBRAUCH-OFFEN" "Die Früchte sind auf P hinübergefallen. Ob P damals dem öffentlichen Gebrauch diente, bleibt offen."
    { fruit with servesPublicUseWhenFalling := .unknown }]

def package : Package := {
  id := "land-ownership-and-immissions"
  title := "Eigentümerbefugnisse, Immissionen und nachbarliche Einwirkungen (§§ 903–911 BGB)"
  cases := powersCases ++ immissionsCases ++ otherNeighborsCases
}

end GermanLegalLean.BGB.LandOwnershipAndImmissions
