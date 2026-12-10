import GermanLegalLean.Statutes.BGB.ConveyanceByAgreement
import GermanLegalLean.Statutes.BGB.MovablesTitle

namespace GermanLegalLean.BGB.UsufructEstablishmentAndDuties

open PerformanceBreach (Occurrence Record)
open AvoidanceGrounds (Moment Observation)

abbrev useSource := "bgb.1030.1.1.right-to-benefits"
abbrev excludedUseSource := "bgb.1030.2.1.exclusion-of-individual-benefits"
abbrev accessorySource := "bgb.1031.1.accessory-extension"
abbrev accessoryThirdEffectsSource := "bgb.1031.1.accessory-third-party-effects-open"
abbrev deliverySource := "bgb.1032.1.agreement-and-delivery"
abbrev equivalentSource := "bgb.1032.2.corresponding-movable-rules"
abbrev prioritySource := "bgb.1032.2.priority-over-third-right"
abbrev prescriptionSource := "bgb.1033.1.prescription-of-usufruct"
abbrev prescriptionReferenceSource := "bgb.1033.2.corresponding-prescription"
abbrev prescriptionThirdEffectsOpenSource := "bgb.1033.2.corresponding-third-effect-scope"
abbrev expertHolderSource := "bgb.1034.1.holder-expert-inspection"
abbrev expertOwnerSource := "bgb.1034.2.owner-expert-inspection"
abbrev inventorySource := "bgb.1035.1.inventory-cooperation"
abbrev inventoryFormalitiesSource := "bgb.1035.2.inventory-date-and-signatures"
abbrev signatureCertificationSource := "bgb.1035.2.certify-signatures"
abbrev officialInventorySource := "bgb.1035.3.official-inventory"
abbrev inventoryCostsSource := "bgb.1035.4.requester-costs-and-advance"
abbrev possessionSource := "bgb.1036.1.1.possession-right"
abbrev designationSource := "bgb.1036.2.1.preserve-economic-purpose"
abbrev ordinaryEconomySource := "bgb.1036.2.1.ordinary-economy"
abbrev alterationSource := "bgb.1037.1.1.no-material-alteration"
abbrev extractionSource := "bgb.1037.2.1.extraction-installation-exception"
abbrev economicPlanSource := "bgb.1038.1.1.economic-plan"
abbrev changePlanSource := "bgb.1038.1.2.change-plan"
abbrev planCostSource := "bgb.1038.1.3.plan-cost-halves"
abbrev miningSource := "bgb.1038.2.1.mine-and-other-installation"
abbrev irregularFruitSource := "bgb.1039.1.1.irregular-fruit-ownership"
abbrev necessitatedFruitSource := "bgb.1039.1.1.necessary-excess-fruit-ownership"
abbrev fruitValueSource := "bgb.1039.1.2.value-at-end-and-security"
abbrev restorationSource := "bgb.1039.1.3.restoration-use-of-replacement"
abbrev fruitReliefSource := "bgb.1039.2.1.limited-release"
abbrev treasureSource := "bgb.1040.1.owner-treasure-share"
abbrev maintenanceSource := "bgb.1041.1.economic-maintenance"
abbrev ordinaryRepairsSource := "bgb.1041.2.ordinary-repairs-and-renewal"
abbrev noticeSource := "bgb.1042.1.prompt-notice-of-thing-event"
abbrev pretendedRightSource := "bgb.1042.2.prompt-notice-of-third-party-right"
abbrev extraordinaryUseSource := "bgb.1043.1.component-use-own-repairs"
abbrev tolerateRepairSource := "bgb.1044.1.allow-owner-repairs"
abbrev tolerateComponentsSource := "bgb.1044.1.allow-owner-component-use"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨"usufruct-" ++ id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def observed (event : Occurrence) (time : Tick) (label : String) (sources : List String) : Guard :=
  .all [.check (label ++ " trägt eine konkrete Ereigniskennung") !event.name.isEmpty,
    event.observed time label sources]

inductive PartyRole where
  | owner | holder | outside | unknown | disputed
  deriving BEq, Repr

def PartyRole.asEvidence (supplied expected : PartyRole) : Evidence :=
  match supplied with
  | .unknown => .unknown | .disputed => .disputed
  | known => if known == expected then .yes else .no

structure RightEnd where
  occurrence : Occurrence
  right : String
  subject : String
  legallyEndsRight : Evidence := .unknown
  deriving Repr

structure Usufruct where
  right : String
  thing : Possession.Thing
  owner : String
  beneficiary : String
  asOf : Tick
  began : Occurrence
  legallyConstituted : Evidence := .unknown
  ends : Record RightEnd := {}
  deriving Repr

def Usufruct.earlierConstitution (f : Usufruct) (time : Tick) (source : String) : Guard := .all [
  f.thing.identified, .check "Nießbrauch, Eigentümer und Berechtigter sind konkret bezeichnet"
    (!f.right.isEmpty && !f.owner.isEmpty && !f.beneficiary.isEmpty),
  .check "Geprüfter Zeitpunkt liegt bis zum Bewertungszeitpunkt" (time ≤ f.asOf),
  observed f.began time "Begründung des bezeichneten Nießbrauchs" [source],
  .fact "Der Nießbrauch besteht seit Begründung als Recht an der konkret bezeichneten Sache"
    f.legallyConstituted [source]]

def RightEnd.matchesUsufruct (e : RightEnd) (f : Usufruct) (time : Tick)
    (source : String) : Guard := .all [observed e.occurrence time "Beendigung des Nießbrauchs" [source],
  .check "Beendigung betrifft genau diesen Nießbrauch und tritt nach seiner Begründung ein"
    (e.right == f.right && e.subject == f.thing.id && f.began.atTime < e.occurrence.atTime),
  .fact "Bezeichnetes Ereignis hat diesen Nießbrauch rechtlich beendet" e.legallyEndsRight [source]]

def Usufruct.activeAt (f : Usufruct) (time : Tick) (source : String) : Guard :=
  .all [f.earlierConstitution time source, .deny (f.ends.guard "Ende dieses Nießbrauchs" [source]
    (fun e => e.matchesUsufruct f time source))]

def Usufruct.participates (f : Usufruct) (person : String) (role : PartyRole) (source : String) : Guard :=
  match role with
  | .owner => .check "Ausübende Person ist der bezeichnete Eigentümer" (person == f.owner)
  | .holder => .check "Ausübende Person ist der bezeichnete Nießbraucher" (person == f.beneficiary)
  | .outside => .bottom
  | .unknown => .fact "Person ist Eigentümer oder Nießbraucher in der angegebenen Rolle" .unknown [source]
  | .disputed => .fact "Person ist Eigentümer oder Nießbraucher in der angegebenen Rolle" .disputed [source]

structure Benefit where
  id : String
  subject : String
  kindQualifiesUnder100 : Evidence := .unknown
  excludedByContentOfRight : Evidence := .unknown
  deriving Repr

def benefitRule (f : Usufruct) (b : Benefit) (excluded : Bool) : Branch String :=
  let limitation := Guard.fact "Diese einzelne Nutzung ist vom Inhalt des konkreten Nießbrauchs ausgeschlossen"
    b.excludedByContentOfRight [excludedUseSource]
  let refs := if excluded then [excludedUseSource] else [useSource]
  finding (if excluded then "benefit-excluded" else "benefit-authorized") refs b.id
    (if excluded then "Die bezeichnete einzelne Nutzung ist von diesem Nießbrauch ausgenommen."
      else s!"{f.beneficiary} darf die bezeichnete Nutzung dieser Sache ziehen.")
    (.all [f.activeAt f.asOf useSource,
      .check "Nutzung gehört gerade zu der bezeichneten Sache" (!b.id.isEmpty && b.subject == f.thing.id),
      .fact "Bezeichnete Frucht oder Gebrauchsvorteil ist eine Nutzung im Sinne der §§ 99–100"
        b.kindQualifiesUnder100 [useSource],
      if excluded then limitation else .deny limitation])

structure LandFoundation where
  facts : LandRegisterTransactions.AgreementFacts
  right : String
  agreementCreatesUsufruct : Evidence := .unknown
  deriving Repr

def LandFoundation.guard (f : LandFoundation) : Guard := .all [
  .check "Dingliche Einigung und Eintragung betreffen die Bestellung gerade dieses Grundstücksnießbrauchs"
    (!f.right.isEmpty && f.facts.operation == .burdenLand f.right),
  .fact "Inhaltlich ist die konkret bezeichnete Belastung mit einem Nießbrauch vereinbart und erfasst"
    f.agreementCreatesUsufruct [useSource],
  (LandRegisterTransactions.concurrenceRule f.facts).guard]

def LandFoundation.completion (f : LandFoundation) : Option Occurrence := do
  let declaration ← f.facts.agreement.selected
  let entry ← f.facts.registration.selected
  if declaration.observation.atTime ≤ entry.observation.atTime then pure entry.observation
  else pure declaration.observation

structure LandAccessory where
  foundation : LandFoundation
  identity : ConveyanceByAgreement.AccessoryScope
  inventory : ConveyanceByAgreement.AccessoryInventory
  deriving Repr

def LandAccessory.scope (a : LandAccessory) : Guard :=
  let m := a.foundation.facts.matter
  .all [a.foundation.guard, a.identity.matchesTransaction m, a.identity.included,
    observed a.inventory.reference m.asOf "Zubehör zur Entstehung des Grundstücksnießbrauchs" [accessorySource],
    match a.foundation.completion with
    | none => .fact "Der Grundstücksnießbrauch ist zu einem bestimmten Zeitpunkt entstanden" .unknown [accessorySource]
    | some e => .check "Zubehörbewertung betrifft gerade den Vollzugspunkt des Grundstücksnießbrauchs"
        (e.name == a.inventory.reference.name && e.atTime == a.inventory.reference.atTime),
    .fact "Sache ist zum Entstehungszeitpunkt Zubehör nach §§ 97–98"
      a.inventory.accessoryAtReference [accessorySource],
    .fact "Zubehörstück ist zum Entstehungszeitpunkt vorhanden" a.inventory.existsAtReference [accessorySource]]

def accessoryRule (a : LandAccessory) : Branch String :=
  finding "land-accessory-extension" [accessorySource, ConveyanceByAgreement.includedAccessorySource]
    a.identity.item "Der Grundstücksnießbrauch erstreckt sich mit seiner Entstehung auf dieses Zubehörstück."
    (.all [a.scope,
      .fact "Bestellender Grundstückseigentümer ist zugleich Eigentümer dieses Zubehörstücks"
        a.inventory.transferorOwnsAtReference [accessorySource]])
    (a.foundation.completion.map (·.atTime))

structure AccessoryThirdIssue where
  accessory : LandAccessory
  possession : Occurrence
  rightOrForeignTitle : String
  acquiredPossessionBecauseOfUsufruct : Evidence := .unknown
  nonOwnerOrThirdRight : Evidence := .unknown
  deriving Repr

def accessoryThirdIssueRule (f : AccessoryThirdIssue) : Branch String :=
  let a := f.accessory
  let source := accessoryThirdEffectsSource
  finding "land-accessory-third-effects-open" [source] a.identity.item
    "Der mögliche Zubehörnießbrauch bei Fremdeigentum oder Drittrecht und seine Drittwirkung bleiben in diesem Zweig offen."
    (.all [a.scope, observed f.possession a.foundation.facts.matter.asOf "Besitzerlangung gerade am Zubehörstück" [source],
      .check "Fremde Eigentums- oder Drittposition ist bezeichnet" !f.rightOrForeignTitle.isEmpty,
      .fact "Nießbraucher hat aufgrund der Bestellung Besitz an diesem Zubehörstück erlangt"
        f.acquiredPossessionBecauseOfUsufruct [source],
      .fact "Zubehörstück gehört einem Dritten oder ist mit dessen Recht belastet"
        f.nonOwnerOrThirdRight [source],
      .fact "Die entsprechende Rechtsfolge aus § 926 Abs. 2 und §§ 932–936 ist unter Berücksichtigung der konkreten Besitzzeit zu bestimmen"
        .unknown [source]])

structure UsufructAccessoryAcquisition where
  accessory : LandAccessory
  placement : ConveyanceByAgreement.AccessoryAcquisition
  relativeEffectCorrespondsTo1032 : Evidence := .unknown
  deriving Repr

def UsufructAccessoryAcquisition.scope (f : UsufructAccessoryAcquisition) : Guard :=
  let a := f.accessory
  let r := f.placement.receipt
  .all [a.scope,r.forMatter a.foundation.facts.matter,
    .check "Beide Zubehörakten betreffen das identische Stück dieses Grundstücksnießbrauchs"
      (a.identity.item == r.scope.item)]

inductive MovableGrantPath where
  | byDelivery (act : MovablesTitle.Act)
  | byExistingPossession
  | byConstitutum (facts : MovablesTitle.Constitutum)
  | byAssignment (facts : MovablesTitle.Assignment)
  deriving Repr

def MovableGrantPath.corresponding : MovableGrantPath → MovablesTitle.Path
  | .byDelivery act => .delivery act
  | .byExistingPossession => .existingPossession
  | .byConstitutum facts => .constitutum facts
  | .byAssignment facts => .assignment facts

structure MovableGrant where
  right : String
  basic : MovablesTitle.Basic
  route : MovableGrantPath
  createsThisUsufruct : Evidence := .unknown
  correspondingQualifications : Evidence := .unknown
  deriving Repr

def MovableGrant.scope (f : MovableGrant) : Guard := .all [
  .check "Zu bestellender Nießbrauch ist konkret bezeichnet" !f.right.isEmpty,
  .fact "Die dingliche Einigung betrifft gerade die Begründung dieses Nießbrauchs"
    f.createsThisUsufruct [deliverySource],
  .fact "Die für diese Variante erforderliche entsprechende Anwendung auf das konkrete Nutzungsrecht ist rechtlich erfasst"
    f.correspondingQualifications [equivalentSource]]

def MovableGrant.candidates (f : MovableGrant) : List (Branch MovablesTitle.Acquisition) :=
  MovablesTitle.acquisitions f.basic f.route.corresponding

def presentAsUsufruct : Guard → Guard
  | .atom p =>
    let label := p.label.replace "Übereignung" "Nießbrauchsbestellung"
    .atom { p with label := label.replace "Eigentumserwerb" "Nießbrauchserwerb" }
  | .constant b => .constant b
  | .neg condition => .neg (presentAsUsufruct condition)
  | .conj a b => .conj (presentAsUsufruct a) (presentAsUsufruct b)
  | .disj a b => .disj (presentAsUsufruct a) (presentAsUsufruct b)

theorem presentAsUsufruct_preserves_support (guard : Guard) (positive : Bool) :
    (presentAsUsufruct guard).established positive = guard.established positive := by
  induction guard generalizing positive with
  | atom p => rfl
  | constant value => rfl
  | neg q ih => exact ih (!positive)
  | conj a b iha ihb => cases positive <;> simp [presentAsUsufruct, Guard.established, iha, ihb]
  | disj a b iha ihb => cases positive <;> simp [presentAsUsufruct, Guard.established, iha, ihb]

def accessoryUsufructAcquisitionRules (f : UsufructAccessoryAcquisition) : List (Branch String) :=
  let a := f.accessory
  let p := f.placement
  (p.candidates f.scope).map fun title =>
    finding ("land-accessory-usufruct-" ++ title.id)
      (accessoryThirdEffectsSource :: ConveyanceByAgreement.accessoryConsequencesSource :: title.sources)
      s!"{a.foundation.right} an {a.identity.item}"
      s!"Der bezeichnete Nießbrauch erstreckt sich in diesem Erwerbszweig zugunsten von {title.outcome.buyer} auf dieses Zubehörstück."
      (presentAsUsufruct (.all [title.guard,p.effectGuard a.foundation.completion title.outcome.event]))
      (p.effectTime a.foundation.completion title.outcome.event)

def accessoryUsufructPriorityRules (f : UsufructAccessoryAcquisition) (right holder : String)
    (covered : Evidence) : List (Branch String) :=
  let a := f.accessory
  let p := f.placement
  let scope := Guard.all [f.scope,
    .fact "Die Rechtswirkung auf das bezeichnete Drittrecht wird entsprechend § 1032 Satz 2 als Rangwirkung beurteilt"
      f.relativeEffectCorrespondsTo1032 [accessoryThirdEffectsSource,prioritySource]]
  (p.rightEffects scope right holder covered).map fun effect =>
    let (status,message) := match effect.outcome.status with
      | .extinct => ("precedence",s!"Der Zubehörnießbrauch geht dem bezeichneten Recht {right} im geprüften Umfang vor. Das Drittrecht bleibt als Recht bestehen.")
      | .protectedByThirdPossession => ("third-possession",s!"Das Recht {right} des dritten Besitzers bleibt vom geprüften Vorrang unberührt.")
      | .protectedByKnowledge => ("known-right",s!"Kenntnis oder grobe Fahrlässigkeit sperrt den Vorrang vor {right}.")
      | .protectedByPriorPossessionOrigin => ("possession-origin",s!"Die Herkunft des Vorbesitzes sperrt den Vorrang vor {right}.")
      | .stillRequiresPossession => ("pending-possession",s!"Für die Rangwirkung gegenüber {right} bleibt entsprechender Besitzerwerb erforderlich.")
    finding ("land-accessory-priority-" ++ status ++ "-" ++ effect.id)
      (accessoryThirdEffectsSource :: prioritySource :: effect.sources)
      s!"{a.foundation.right} an {a.identity.item} gegenüber {right}" message
      (presentAsUsufruct (.all [effect.guard,p.effectGuard a.foundation.completion effect.outcome.event]))
      (p.effectTime a.foundation.completion effect.outcome.event)

def movableGrantRules (f : MovableGrant) : List (Branch String) :=
  f.candidates.map fun b =>
    let source := if b.outcome.route == .delivery && b.outcome.mode == .byOwner then deliverySource else equivalentSource
    finding ("movable-grant-" ++ b.id) (source :: b.sources) f.right
      s!"Der bezeichnete Nießbrauch an {b.outcome.object.thing} ist zugunsten von {b.outcome.buyer} im geprüften Bestellungszweig entstanden."
      (.all [f.scope, presentAsUsufruct b.guard]) b.eventAt

def movablePriorityRules (f : MovableGrant) (other : MovablesTitle.ThirdPartyRight) : List (Branch String) :=
  f.candidates.flatMap fun title =>
    (MovablesTitle.thirdPartyEffects f.basic.context other title).zipIdx.map fun (assessment, ordinal) =>
      let (status, outcome) := match assessment.outcome.status with
        | .extinct => ("precedence", s!"Der Nießbrauch hat im geprüften Umfang Vorrang vor {other.id}. § 1032 Satz 2 lässt das bezeichnete Drittrecht als solches bestehen.")
        | .protectedByThirdPossession => ("third-possession", s!"Gegenüber dem Recht {other.id} des dritten Besitzers entsteht aus § 1032 Satz 2 kein Nießbrauchsvorrang.")
        | .protectedByKnowledge => ("known-right", s!"Für den Vorrang gegenüber {other.id} fehlt der erforderliche gute Glaube.")
        | .protectedByPriorPossessionOrigin => ("possession-origin", s!"Für den Vorrang gegenüber {other.id} fehlt die erforderliche Herkunft des Besitzes vom Bestellenden.")
        | .stillRequiresPossession => ("pending-possession", s!"Für den Vorrang gegenüber {other.id} ist der einschlägige Besitzerwerb erforderlich.")
      finding s!"relative-priority-{title.id}-{status}-{ordinal}"
        (prioritySource :: assessment.sources) other.id outcome
        (.all [f.scope, presentAsUsufruct assessment.guard]) assessment.eventAt

structure UsufructPrescription where
  thing : Possession.Thing
  right : String
  claimant : String
  asOf : Tick
  began : Occurrence
  exercisedAsOwnUsufruct : Evidence := .unknown
  initialGoodFaithAboutUsufruct : Evidence := .unknown
  completion : Record Occurrence := {}
  correspondingCalendarAndContinuity : Evidence := .unknown
  laterKnowledgeOfLackOfUsufruct : Record Occurrence := {}
  deriving Repr

def UsufructPrescription.scope (p : UsufructPrescription) : Guard := .all [p.thing.identified,
  p.thing.isKind .movable prescriptionSource,
  .check "Der als eigen ausgeübte Nießbrauch und der Anspruchsteller sind bezeichnet"
    (!p.right.isEmpty && !p.claimant.isEmpty),
  observed p.began p.asOf "Beginn der maßgeblichen Ausübung als Nießbraucher" [prescriptionSource],
  .fact "Besitz und Ausübung des konkreten Nießbrauchs als eigenes Recht sind im Sinne der entsprechenden Regelung festgestellt"
    p.exercisedAsOwnUsufruct [prescriptionSource]]

def UsufructPrescription.reached (p : UsufructPrescription) : Guard :=
  p.completion.guard "Rechtlich bestimmte Vollendung der Ersitzungsfrist" [prescriptionReferenceSource] fun endPoint => .all [
    observed endPoint p.asOf "Zehnjährige Ersitzungsfrist erreicht" [prescriptionReferenceSource],
    .check "Vollendung der Zehnjahresfrist liegt nach dem zugerechneten Beginn"
      (p.began.atTime < endPoint.atTime),
    .fact "Kontinuität, Hemmung, Unterbrechung und Zurechnung sind entsprechend den §§ 937–944 zeitlich beurteilt"
      p.correspondingCalendarAndContinuity [prescriptionReferenceSource],
    .deny (p.laterKnowledgeOfLackOfUsufruct.guard "Kenntnis vom fehlenden Nießbrauch vor Fristvollendung"
      [prescriptionReferenceSource] (fun k => .all [observed k p.asOf "Kenntnis vom fehlenden eigenen Nießbrauch" [prescriptionReferenceSource],
        if p.began.atTime < k.atTime && k.atTime != endPoint.atTime then
          .check "Tatsächliche Kenntnis erlangt vor Vollendung der Ersitzungsfrist" (k.atTime < endPoint.atTime)
        else .fact "Erwerb und spätere Kenntnis sind rechtlich hinreichend geordnet" .unknown [prescriptionReferenceSource]]))]

def prescriptionRule (p : UsufructPrescription) : Branch String :=
  finding "movable-prescription" [prescriptionSource, prescriptionReferenceSource] p.right
    s!"{p.claimant} erwirbt den bezeichneten Nießbrauch durch Ersitzung."
    (.all [p.scope, p.reached,
      .fact "Berechtigter war beim Erwerb der maßgeblichen Ausübungsposition bezüglich des Nießbrauchs gutgläubig"
        p.initialGoodFaithAboutUsufruct [prescriptionReferenceSource]]) (p.completion.selected.map (·.atTime))

def prescriptionThirdIssueRule (p : UsufructPrescription) (right : String) (existingThirdPosition : Evidence) : Branch String :=
  let source := prescriptionThirdEffectsOpenSource
  finding "prescription-third-effects-open" [source] right
    "Die Wirkung des ersessenen Nießbrauchs gegenüber dem konkret bestehenden Drittrecht bleibt offen."
    (.all [(prescriptionRule p).guard, .check "Das berührte Recht eines Dritten ist konkret bezeichnet" !right.isEmpty,
      .fact "Das Recht des Dritten ist am Gegenstand tatsächlich festzustellen" existingThirdPosition [source],
      .fact "Entsprechende Zuordnung der Wirkungen des § 945 zu dieser Nießbrauchsersitzung" .unknown [source]])

structure ExpertInspection where
  usufruct : Usufruct
  requester : String
  role : PartyRole
  inspection : String
  concernsConditionOfThing : Evidence := .unknown
  expertSuitable : Evidence := .unknown
  deriving Repr

def expertInspectionRule (f : ExpertInspection) (owner : Bool) : Branch String :=
  let source := if owner then expertOwnerSource else expertHolderSource
  let role := if owner then PartyRole.owner else .holder
  finding (if owner then "owner-expert-inspection" else "holder-expert-inspection") [source] f.usufruct.thing.id
    s!"{f.requester} kann den Zustand der Sache durch Sachverständige auf eigene Kosten feststellen lassen."
    (.all [f.usufruct.activeAt f.usufruct.asOf source, f.usufruct.participates f.requester f.role source,
      .check "Untersuchung ist konkret bezeichnet" !f.inspection.isEmpty,
      .fact "Die bei der Untersuchung maßgebliche gesetzliche Rolle ist festgestellt" (f.role.asEvidence role) [source],
      .fact "Untersuchung betrifft den Zustand genau der mit Nießbrauch belasteten Sache"
        f.concernsConditionOfThing [source],
      .fact "Untersuchung soll durch dafür geeignete Sachverständige erfolgen" f.expertSuitable [source]])

structure InventoryContext where
  group : String
  inventory : String
  owner : String
  holder : String
  asOf : Tick
  groupUsufructInForce : Evidence := .unknown
  deriving Repr

def InventoryContext.scope (f : InventoryContext) : Guard := .all [
  .check "Inbegriff, Verzeichnis, Eigentümer und Nießbraucher sind konkret bezeichnet"
    (!f.group.isEmpty && !f.inventory.isEmpty && !f.owner.isEmpty && !f.holder.isEmpty),
  .fact "Für genau diesen Inbegriff von Sachen ist der Nießbrauchsfall rechtlich festgestellt"
    f.groupUsufructInForce [inventorySource]]

def inventoryCooperationRule (f : InventoryContext) : Branch String :=
  finding "inventory-cooperation" [inventorySource] f.inventory
    s!"{f.owner} und {f.holder} müssen einander bei der Aufnahme des Verzeichnisses der Sachen unterstützen."
    f.scope

def inventoryFormalitiesRule (f : InventoryContext) : Branch String :=
  finding "inventory-date-and-signatures" [inventoryFormalitiesSource] f.inventory
    "Das Verzeichnis ist mit dem Tag der Aufnahme zu versehen und von beiden Teilen zu unterzeichnen."
    f.scope

structure InventorySignature where
  arrival : Occurrence
  inventory : String
  signer : String
  validSignature : Evidence := .unknown
  deriving Repr

structure RecordedInventory where
  inventory : String
  made : Occurrence
  actualCalendarDay : String
  recordedCalendarDay : Option String := none
  ownerSignature : Record InventorySignature := {}
  holderSignature : Record InventorySignature := {}
  deriving Repr

def recordedInventoryRule (f : InventoryContext) (d : RecordedInventory) : Branch String :=
  let source := inventoryFormalitiesSource
  let signed := fun (record : Record InventorySignature) (person : String) =>
    record.guard "Unterzeichnung des konkret bezeichneten Verzeichnisses" [source] fun s => .all [
      observed s.arrival f.asOf "Unterschrift im Verzeichnis" [source],
      .check "Unterschrift betrifft dasselbe Verzeichnis und stammt von der richtigen Person"
        (s.inventory == f.inventory && s.signer == person && d.made.atTime ≤ s.arrival.atTime),
      .fact "Die konkrete Unterschrift ist wirksam" s.validSignature [source]]
  let calendar := match d.recordedCalendarDay with
    | none => Guard.fact "Im Verzeichnis angegebener Tag der Aufnahme ist festzustellen" .unknown [source]
    | some day => Guard.check "Das Verzeichnis ist mit dem tatsächlichen Tag der Aufnahme versehen"
        (!d.actualCalendarDay.isEmpty && day == d.actualCalendarDay)
  finding "inventory-formalities-observed" [source] f.inventory
    "Der Aufnahmetag und beide erforderlichen Unterschriften dieses Verzeichnisses sind belegt."
    (.all [f.scope, observed d.made f.asOf "Aufnahme des Verzeichnisses" [source],
      .check "Nachweis und Verzeichnis sind identisch" (d.inventory == f.inventory), calendar,
      signed d.ownerSignature f.owner, signed d.holderSignature f.holder])

inductive RecordingOffice where
  | authority | officer | notary
  deriving BEq, Repr

inductive InventoryRequestKind where
  | certifySignatures
  | officialRecording (kind : RecordingOffice) (office : String) (legallyCompetent : Evidence)
  deriving Repr

structure InventoryRequest where
  occurrence : Occurrence
  requestedBy : String
  inventory : String
  kind : InventoryRequestKind
  deriving Repr

def InventoryRequest.guard (r : InventoryRequest) (f : InventoryContext) (source : String) : Guard := .all [
  f.scope, observed r.occurrence f.asOf "Verlangen zur Aufnahme oder öffentlichen Beglaubigung" [source],
  .check "Verlangen bezieht sich auf dasselbe Verzeichnis und stammt von einem berechtigten Teil"
    (r.inventory == f.inventory && (r.requestedBy == f.owner || r.requestedBy == f.holder))]

def signatureCertificationRule (f : InventoryContext) (r : InventoryRequest) : Branch String :=
  finding "inventory-signature-certification" [signatureCertificationSource] f.inventory
    s!"{r.requestedBy} kann verlangen, dass die Unterzeichnung des Verzeichnisses öffentlich beglaubigt wird."
    (.all [r.guard f signatureCertificationSource,
      .check "Verlangen betrifft die öffentliche Beglaubigung der Unterschriften" (match r.kind with
        | .certifySignatures => true | .officialRecording _ _ _ => false)]) (some r.occurrence.atTime)

def officialInventoryRule (f : InventoryContext) (r : InventoryRequest) : Branch String :=
  let source := officialInventorySource
  let invoked := match r.kind with
    | .certifySignatures => Guard.bottom
    | .officialRecording _ office competent => .all [
        .check "Mit der Aufnahme ist eine bezeichnete Behörde, ein Beamter oder Notar befasst" !office.isEmpty,
        .fact "Für diese Aufnahme zuständige Stelle oder Amtsperson" competent [source]]
  finding "inventory-official-recording" [source] f.inventory
    s!"{r.requestedBy} kann die Aufnahme des Verzeichnisses durch die konkret zuständige Stelle verlangen."
    (.all [r.guard f source, invoked]) (some r.occurrence.atTime)

def inventoryCostsRule (f : InventoryContext) (r : InventoryRequest) : Branch String :=
  finding "inventory-costs-and-advance" [inventoryCostsSource] f.inventory
    s!"{r.requestedBy} hat die Kosten dieser verlangten Aufnahme oder Beglaubigung zu tragen und vorzuschießen."
    (.any [(signatureCertificationRule f r).guard, (officialInventoryRule f r).guard])
    (some r.occurrence.atTime)

def possessionRightRule (f : Usufruct) : Branch String :=
  finding "possession-right" [possessionSource] f.thing.id
    s!"{f.beneficiary} ist aufgrund des Nießbrauchs zum Besitz der Sache berechtigt."
    (f.activeAt f.asOf possessionSource)

structure UseActivity where
  usufruct : Usufruct
  observation : Occurrence
  item : String
  performer : String
  isExerciseOfThisRight : Evidence := .unknown
  priorEconomicPurpose : String
  deriving Repr

def UseActivity.scope (f : UseActivity) (source : String) : Guard := .all [
  f.usufruct.activeAt f.observation.atTime source,
  observed f.observation f.usufruct.asOf "Ausübung des Nutzungsrechts" [source],
  .check "Tätigkeit geht vom Nießbraucher aus und betrifft gerade die Sache"
    (f.item == f.usufruct.thing.id && f.performer == f.usufruct.beneficiary),
  .fact "Tätigkeit fällt in die geprüfte Ausübung genau dieses Nutzungsrechts"
    f.isExerciseOfThisRight [source]]

def preserveEconomicPurposeRule (f : UseActivity) : Branch String :=
  finding "keep-economic-purpose" [designationSource] f.item
    s!"Der Nießbraucher muss bei dieser Ausübung die bisherige wirtschaftliche Bestimmung ({f.priorEconomicPurpose}) aufrechterhalten."
    (.all [f.scope designationSource,
      .fact "Die bisherige wirtschaftliche Bestimmung ist rechtlich bestimmt"
        (if f.priorEconomicPurpose.isEmpty then .unknown else .yes) [designationSource]]) (some f.observation.atTime)

def ordinaryEconomyRule (f : UseActivity) : Branch String :=
  finding "ordinary-economy-duty" [ordinaryEconomySource] f.item
    "Die Ausübung des Nießbrauchs hat nach den Regeln einer ordnungsmäßigen Wirtschaft zu erfolgen."
    (f.scope ordinaryEconomySource) (some f.observation.atTime)

inductive ExtractionMaterial where
  | stone | gravel | sand | loam | clay | marl | peat | otherMineral (legalSoilPart : Evidence)
  | outside | unknown | disputed
  deriving Repr

def ExtractionMaterial.qualifies : ExtractionMaterial → Evidence
  | .stone | .gravel | .sand | .loam | .clay | .marl | .peat => .yes
  | .otherMineral e => e | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure AlterationProject where
  usufruct : Usufruct
  proposal : Occurrence
  thing : String
  fromHolder : Evidence := .unknown
  remodeling : Evidence := .unknown
  materiallyChangesThing : Evidence := .unknown
  newExtractionInstallation : Evidence := .unknown
  material : ExtractionMaterial := .unknown
  materiallyChangesEconomicPurpose : Evidence := .unknown
  deriving Repr

def AlterationProject.scope (f : AlterationProject) (source : String) : Guard := .all [
  f.usufruct.activeAt f.proposal.atTime source,
  observed f.proposal f.usufruct.asOf "Konkret bezeichnetes Änderungsvorhaben" [source],
  .check "Änderung betrifft genau die Sache unter diesem Nießbrauch" (f.thing == f.usufruct.thing.id),
  .fact "Vorhaben wird im maßgeblichen gesetzlichen Sinne vom Nießbraucher vorgenommen"
    f.fromHolder [source]]

def AlterationProject.exception (f : AlterationProject) : Guard := .all [f.scope extractionSource,
  f.usufruct.thing.isKind .land extractionSource,
  .fact "Vorhaben ist eine neue Anlage zur Gewinnung von Bodenbestandteilen"
    f.newExtractionInstallation [extractionSource],
  .fact "Bodenbestandteil gehört zu einer gesetzlich erfassten Kategorie" f.material.qualifies [extractionSource],
  .deny (.fact "Errichtung verändert die wirtschaftliche Bestimmung des Grundstücks wesentlich"
    f.materiallyChangesEconomicPurpose [extractionSource])]

def extractionInstallationRule (f : AlterationProject) : Branch String :=
  finding "land-extraction-installation" [extractionSource] f.thing
    "Der Nießbraucher ist nach § 1037 Abs. 2 zur bezeichneten Anlage befugt."
    f.exception (some f.proposal.atTime)

def alterationRule (f : AlterationProject) : Branch String :=
  finding "alteration-not-authorized" [alterationSource, extractionSource] f.thing
    "Für die bezeichnete Umgestaltung oder wesentliche Veränderung hat der Nießbraucher nach § 1037 keine Befugnis."
    (.all [f.scope alterationSource,
      .any [.fact "Vorhaben ist eine Umgestaltung der Sache" f.remodeling [alterationSource],
        .fact "Vorhaben verändert die Sache wesentlich" f.materiallyChangesThing [alterationSource]],
      .deny f.exception]) (some f.proposal.atTime)

inductive ResourceKind where
  | forest | mine | otherExtraction (legallyExtractionFacility : Evidence) | others | unknown | disputed
  deriving Repr

def ResourceKind.qualifies : ResourceKind → Evidence
  | .forest | .mine => .yes
  | .otherExtraction e => e
  | .others => .no | .unknown => .unknown | .disputed => .disputed

def ResourceKind.mineOrOther : ResourceKind → Evidence
  | .mine => .yes | .otherExtraction e => e | .forest | .others => .no | .unknown => .unknown | .disputed => .disputed

structure EconomicPlan where
  usufruct : Usufruct
  resource : ResourceKind
  classificationEstablished : Evidence := .unknown
  claimant : String
  role : PartyRole
  plan : String
  deriving Repr

def EconomicPlan.scope (f : EconomicPlan) (source : String) : Guard := .all [
  f.usufruct.activeAt f.usufruct.asOf source, f.usufruct.participates f.claimant f.role source,
  .check "Prüfungsgegenstand ist ein konkret bezeichneter Wirtschaftsplan" !f.plan.isEmpty,
  .fact "Ressource und Gegenstand des Nießbrauchs gehören zu derselben Nutzungseinheit"
    f.classificationEstablished [source],
  .fact "Gegenstand ist Wald, Bergwerk oder eine weitere Anlage zur Gewinnung von Bodenbestandteilen"
    f.resource.qualifies [source]]

def economicPlanRule (f : EconomicPlan) : Branch String :=
  finding "economic-plan-right" [economicPlanSource] f.plan
    s!"{f.claimant} kann einen Wirtschaftsplan verlangen, der Maß der Nutzung und Art der wirtschaftlichen Behandlung festlegt."
    (f.scope economicPlanSource)

def miningPlanRule (f : EconomicPlan) : Branch String :=
  finding "mining-analogous-plan" [miningSource] f.plan
    "Auf den Nießbrauch am bezeichneten Bergwerk oder an der Gewinnungsanlage sind die Vorschriften zum Wirtschaftsplan entsprechend anzuwenden."
    (.all [f.scope miningSource, .fact "Gegenstand ist ein Bergwerk oder eine entsprechende Gewinnungsanlage"
      f.resource.mineOrOther [miningSource]])

structure PlanRevision where
  existingPlan : Occurrence
  economicPlan : String
  change : Occurrence
  significantChange : Evidence := .unknown
  proportionalRevision : Evidence := .unknown
  deriving Repr

def revisePlanRule (f : EconomicPlan) (d : PlanRevision) : Branch String :=
  let source := changePlanSource
  finding "economic-plan-revision" [source] f.plan
    s!"{f.claimant} kann eine den erheblich geänderten Umständen entsprechende Änderung des Wirtschaftsplans verlangen."
    (.all [f.scope source, observed d.existingPlan f.usufruct.asOf "Bestehender Wirtschaftsplan" [source],
      observed d.change f.usufruct.asOf "Änderung der Umstände dieses Wirtschaftsplans" [source],
      .check "Umstände ändern sich nach dem bezeichneten bestehenden Wirtschaftsplan"
        (d.economicPlan == f.plan && d.existingPlan.atTime < d.change.atTime),
      .fact "Umstände haben sich erheblich geändert" d.significantChange [source],
      .fact "Verlangte Anpassung entspricht gerade dieser Änderung" d.proportionalRevision [source]])
    (some d.change.atTime)

def economicPlanCostsRule (f : EconomicPlan) (costItem : String) (legallyAllocatedToPlan : Evidence) : Branch String :=
  finding "economic-plan-half-costs" [planCostSource] f.plan
    s!"Eigentümer und Nießbraucher tragen die Kostenposition {costItem} des Wirtschaftsplans jeweils zur Hälfte."
    (.all [f.scope planCostSource, .check "Kostenposition des Wirtschaftsplans ist konkret bezeichnet" !costItem.isEmpty,
      .fact "Die Kostenposition ist gerade diesem Wirtschaftsplan zuzurechnen" legallyAllocatedToPlan [planCostSource]])

abbrev faultFruitSource := "bgb.1039.1.2.separate-fault-liability"

structure ExcessHarvest where
  usufruct : Usufruct
  observation : Occurrence
  fruit : String
  subject : String
  harvester : String
  legallyFruitOfThing : Evidence := .unknown
  contraryToOrdinaryEconomy : Evidence := .unknown
  specialEvent : Record Occurrence := {}
  overdrawnBecauseNecessaryByEvent : Evidence := .unknown
  deriving Repr

def ExcessHarvest.base (h : ExcessHarvest) (source : String) : Guard := .all [
  h.usufruct.activeAt h.observation.atTime source,
  observed h.observation h.usufruct.asOf "Früchte tatsächlich gezogen" [source],
  .check "Bestimmte Früchte stammen aus der betroffenen Sache und wurden vom Nießbraucher gezogen"
    (!h.fruit.isEmpty && h.subject == h.usufruct.thing.id && h.harvester == h.usufruct.beneficiary),
  .fact "Gezogene Erzeugnisse oder Erträge sind im maßgeblichen Sinne Früchte dieser Sache"
    h.legallyFruitOfThing [source]]

def ExcessHarvest.route (h : ExcessHarvest) (necessary : Bool) : Guard :=
  if necessary then .all [h.base necessitatedFruitSource,
    h.specialEvent.guard "Besonderes Ereignis zur konkreten Fruchtziehung" [necessitatedFruitSource]
      (·.observed h.observation.atTime "Besonderes Ereignis" [necessitatedFruitSource]),
    .fact "Das besondere Ereignis machte gerade diese übermäßige Fruchtziehung notwendig"
      h.overdrawnBecauseNecessaryByEvent [necessitatedFruitSource]]
  else .all [h.base irregularFruitSource,
    .fact "Die konkrete Fruchtziehung widerspricht den Regeln einer ordnungsmäßigen Wirtschaft"
      h.contraryToOrdinaryEconomy [irregularFruitSource]]

def fruitOwnershipRule (h : ExcessHarvest) (necessary : Bool) : Branch String :=
  let source := if necessary then necessitatedFruitSource else irregularFruitSource
  finding (if necessary then "fruit-ownership-necessary-excess" else "fruit-ownership-irregular") [source] h.fruit
    s!"{h.harvester} erwirbt das Eigentum an diesen tatsächlich gezogenen Früchten."
    (h.route necessary) (some h.observation.atTime)

def fruitSeparateFaultRule (h : ExcessHarvest) (faultConsequencesExamined : Evidence) : Branch String :=
  finding "fruit-separate-fault-question" [faultFruitSource] h.fruit
    "Die eigenständig beurteilte Verantwortlichkeit wegen Verschuldens bleibt neben der gesetzlichen Wertersatzregel bestehen."
    (.all [.any [h.route false, h.route true],
      .fact "Verschulden und die dafür maßgebliche Verantwortlichkeit sind in eigenständiger Prüfung festgestellt"
        faultConsequencesExamined [faultFruitSource]])

structure RestorationRequest where
  observation : Occurrence
  portion : String
  fruit : String
  requester : String
  role : PartyRole
  restorationWithinOrdinaryEconomy : Evidence := .unknown
  deriving Repr

structure FruitValuePortion where
  harvest : ExcessHarvest
  portion : String
  valueForTheseFruits : Evidence := .unknown
  impairsOwnDueBenefitsInThisPortion : Evidence := .unknown
  requests : Record RestorationRequest := {}
  noMoreRequestsRelevant : Evidence := .unknown
  deriving Repr

def FruitValuePortion.base (v : FruitValuePortion) : Guard := .all [
  .any [v.harvest.route false, v.harvest.route true],
  .check "Abgegrenzter Teil des Wertes der betreffenden Früchte ist bezeichnet" !v.portion.isEmpty,
  .fact "Teilwert ist genau diesen Früchten und dem abzugrenzenden Umfang zugeordnet"
    v.valueForTheseFruits [fruitValueSource]]

def FruitValuePortion.restoration (v : FruitValuePortion) : Guard :=
  let source := restorationSource
  let h := v.harvest
  v.requests.guard "Einschlägiges Verlangen zur Verwendung für die Wiederherstellung" [source] fun r => .all [
    observed r.observation h.usufruct.asOf "Verwendung des Ersatzbetrags zur Wiederherstellung verlangt" [source],
    h.usufruct.participates r.requester r.role source,
    .check "Verlangen betrifft denselben Wertanteil dieser Früchte nach der Entstehung der Ersatzlage"
      (r.portion == v.portion && r.fruit == h.fruit && h.observation.atTime ≤ r.observation.atTime),
    .fact "Die Wiederherstellung entspricht im bezeichneten Umfang den Regeln ordnungsmäßiger Wirtschaft"
      r.restorationWithinOrdinaryEconomy [source]]

def FruitValuePortion.released (v : FruitValuePortion) : Guard := .all [
  .deny v.restoration,
  .fact "Die Feststellungen zur maßgeblichen Ausübung des Wiederherstellungsverlangens für diesen Wertanteil sind abgeschlossen"
    v.noMoreRequestsRelevant [fruitReliefSource],
  .fact "In diesem abgrenzbaren Umfang beeinträchtigt die Fruchtziehung die dem Nießbraucher selbst gebührenden Nutzungen"
    v.impairsOwnDueBenefitsInThisPortion [fruitReliefSource]]

def restorationRule (v : FruitValuePortion) : Branch String :=
  finding "fruit-value-restoration" [restorationSource] v.portion
    "Der bezeichnete Ersatzbetrag ist auf das berechtigte Verlangen in diesem Umfang zur Wiederherstellung der Sache zu verwenden."
    (.all [v.base, v.restoration]) (v.requests.selected.map (·.observation.atTime))

def fruitValueReleaseRule (v : FruitValuePortion) : Branch String :=
  finding "fruit-value-released-portion" [fruitReliefSource] v.portion
    "Die Ersatzpflicht fällt in dem abgegrenzten Umfang der beeinträchtigten eigenen Nutzungen weg."
    (.all [v.base, v.released])

def fruitValueAndSecurityRule (v : FruitValuePortion) (paymentDue : Bool) : Branch String :=
  let h := v.harvest
  let source := fruitValueSource
  let remaining := Guard.all [v.base, .deny v.released]
  let atEnd := h.usufruct.ends.guard "Wirksame Beendigung dieses Nießbrauchs" [source] (fun e => .all [
    e.matchesUsufruct h.usufruct h.usufruct.asOf source,
    .check "Beendigung folgt der konkreten Fruchtziehung" (h.observation.atTime < e.occurrence.atTime)])
  finding (if paymentDue then "fruit-value-due-at-termination" else "fruit-value-security") [source]
    v.portion (if paymentDue then s!"{h.harvester} schuldet dem Eigentümer {h.usufruct.owner} den bezeichneten Wertanteil bei Beendigung des Nießbrauchs."
      else s!"{h.harvester} muss Sicherheit für die Erfüllung der bezeichneten Wertersatzpflicht leisten.")
    (if paymentDue then .all [remaining, atEnd] else remaining)
    (if paymentDue then h.usufruct.ends.selected.map (·.occurrence.atTime) else some h.observation.atTime)

structure TreasureShare where
  usufruct : Usufruct
  discovery : Occurrence
  hiddenIn : String
  ownerShare : String
  legallyTreasureUnder984 : Evidence := .unknown
  establishedShareOfOwner : Evidence := .unknown
  deriving Repr

def treasureRule (f : TreasureShare) : Branch String :=
  let source := treasureSource
  finding "owner-treasure-share-excluded" [source] f.ownerShare
    "Der Nießbrauch erstreckt sich nicht auf den festgestellten Eigentümeranteil an diesem Schatz."
    (.all [f.usufruct.activeAt f.discovery.atTime source,
      observed f.discovery f.usufruct.asOf "Schatzfund in der bezeichneten Sache" [source],
      .check "Schatz wurde gerade in der belasteten Sache gefunden und der Eigentümeranteil ist bezeichnet"
        (f.hiddenIn == f.usufruct.thing.id && !f.ownerShare.isEmpty),
      .fact "Fund ist ein Schatz im Sinne des § 984" f.legallyTreasureUnder984 [source],
      .fact "Der konkrete Anteil gebührt dem Eigentümer der Sache" f.establishedShareOfOwner [source]])
    (some f.discovery.atTime)

def maintenanceRule (f : Usufruct) : Branch String :=
  finding "maintain-economic-substance" [maintenanceSource] f.thing.id
    s!"{f.beneficiary} hat die Sache in ihrem wirtschaftlichen Bestand zu erhalten."
    (f.activeAt f.asOf maintenanceSource)

inductive WorkKind where
  | repair | renewal | outside | unknown | disputed
  deriving Repr

def WorkKind.qualifies : WorkKind → Evidence
  | .repair | .renewal => .yes | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure RepairWork where
  usufruct : Usufruct
  assessment : Occurrence
  subject : String
  operation : WorkKind
  necessaryNow : Evidence := .unknown
  withinOrdinaryMaintenance : Evidence := .unknown
  extraordinaryInLaw : Evidence := .unknown
  doneByUsufructuary : Evidence := .unknown
  deriving Repr

def RepairWork.scope (f : RepairWork) (source : String) : Guard := .all [
  f.usufruct.activeAt f.assessment.atTime source,
  observed f.assessment f.usufruct.asOf "Bezeichnete nötige Ausbesserung oder Erneuerung geprüft" [source],
  .check "Arbeit betrifft gerade die Sache im Nießbrauch" (f.subject == f.usufruct.thing.id),
  .fact "Arbeit ist Ausbesserung oder Erneuerung" f.operation.qualifies [source],
  .fact "Die bezeichnete Arbeit ist erforderlich geworden" f.necessaryNow [source]]

def repairDutyRule (f : RepairWork) (ordinary : Bool) : Branch String :=
  let source := ordinaryRepairsSource
  let maintenance := Guard.fact "Arbeit gehört im konkret abgegrenzten Umfang zur gewöhnlichen Unterhaltung der Sache"
    f.withinOrdinaryMaintenance [source]
  finding (if ordinary then "ordinary-repair-duty" else "repair-beyond-ordinary-duty") [source] f.subject
    (if ordinary then "Die bezeichnete Ausbesserung oder Erneuerung obliegt dem Nießbraucher als gewöhnliche Unterhaltung."
      else "Der bezeichnete Aufwand liegt außerhalb der Pflicht des Nießbrauchers zur gewöhnlichen Unterhaltung.")
    (.all [f.scope source, if ordinary then maintenance else .deny maintenance])

inductive NoticeTriggerKind where
  | destruction | damage | extraordinaryRepair | extraordinaryRenewal | unexpectedDangerMeasure | pretendedRight
  | outside | unknown | disputed
  deriving BEq, Repr

def NoticeTriggerKind.routes (kind : NoticeTriggerKind) (third : Bool) : Evidence :=
  match kind with
  | .unknown => .unknown | .disputed => .disputed | .outside => .no
  | .pretendedRight => if third then .yes else .no
  | _ => if third then .no else .yes

structure NoticeTrigger where
  usufruct : Usufruct
  subject : String
  observation : Occurrence
  kind : NoticeTriggerKind
  qualifiesInLaw : Evidence := .unknown
  thirdPerson : String := ""
  deriving Repr

def NoticeTrigger.terminatedBefore (f : NoticeTrigger) (source : String) : Guard :=
  f.usufruct.ends.guard "Ende vor Eintritt des Anzeigeanlasses" [source] fun e => .all [
    e.matchesUsufruct f.usufruct f.observation.atTime source,
    if e.occurrence.atTime < f.observation.atTime then .top
    else if f.kind == .destruction && e.occurrence.name == f.observation.name then .bottom
    else .fact "Zeitliche Reihenfolge von Ende und Anzeigeanlass an der gleichen Zeitmarke" .unknown [source]]

def NoticeTrigger.guard (f : NoticeTrigger) (third : Bool) (source : String) : Guard := .all [
  f.usufruct.earlierConstitution f.observation.atTime source, .deny (f.terminatedBefore source),
  observed f.observation f.usufruct.asOf "Anzeigepflicht auslösendes Ereignis" [source],
  .check "Ereignis betrifft genau die belastete Sache" (f.subject == f.usufruct.thing.id),
  .fact "Der festgestellte Anlass gehört zum bezeichneten gesetzlichen Zweig" (f.kind.routes third) [source],
  .fact "Zerstörung, Beschädigung, außergewöhnlicher Bedarf, unvorhergesehene Gefahr oder Anmaßung ist rechtlich festgestellt"
    f.qualifiesInLaw [source],
  if third then
    .fact "Die sich ein Recht anmaßende Person ist ein bestimmter Dritter"
      (if f.thirdPerson.isEmpty then .unknown else
        if f.thirdPerson != f.usufruct.owner && f.thirdPerson != f.usufruct.beneficiary then .yes else .no) [source]
  else .top]

def notificationDutyRule (f : NoticeTrigger) (third : Bool) : Branch String :=
  let source := if third then pretendedRightSource else noticeSource
  finding (if third then "notice-duty-pretended-right" else "notice-duty-thing-event") [source] f.subject
    s!"{f.usufruct.beneficiary} hat dem Eigentümer {f.usufruct.owner} diesen Umstand unverzüglich anzuzeigen."
    (f.guard third source) (some f.observation.atTime)

structure NoticeDelivery where
  arrival : Occurrence
  initiatingEvent : String
  subject : String
  sender : String
  recipient : String
  legallyPrompt : Evidence := .unknown
  deriving Repr

def noticeFulfilmentRule (f : NoticeTrigger) (n : Record NoticeDelivery) : Branch String :=
  let source := if f.kind == .pretendedRight then pretendedRightSource else noticeSource
  finding "notice-duty-fulfilled" [source] f.subject "Die konkret bezeichnete Anzeige ist unverzüglich erfolgt."
    (.all [f.guard (f.kind == .pretendedRight) source,
      n.guard "Anzeige gegenüber dem Eigentümer" [source] (fun e => .all [
        observed e.arrival f.usufruct.asOf "Anzeige erfolgt" [source],
        .check "Anzeige stammt vom Nießbraucher, erreicht den Eigentümer und betrifft dieselbe Sache und denselben Auslöser"
          (e.initiatingEvent == f.observation.name && e.subject == f.subject && e.sender == f.usufruct.beneficiary &&
            e.recipient == f.usufruct.owner && f.observation.atTime ≤ e.arrival.atTime),
        .fact "Der festgestellte zeitliche Ablauf genügt der rechtlichen Anforderung unverzüglich"
          e.legallyPrompt [source]])]) (n.selected.map (·.arrival.atTime))

structure UsedComponent where
  component : String
  parcel : String
  project : String
  isComponentOfLand : Evidence := .unknown
  dueFruitForUsufructuary : Evidence := .unknown
  withinOrdinaryEconomy : Evidence := .unknown
  deriving Repr

def UsedComponent.scope (c : UsedComponent) (f : RepairWork) (source : String) : Guard := .all [
  f.usufruct.thing.isKind .land source,
  .check "Bestandteil, Grundstück und beabsichtigte Arbeit sind genau zugeordnet"
    (!c.component.isEmpty && c.parcel == f.subject && c.project == f.assessment.name),
  .fact "Das Mittel ist Bestandteil dieses Grundstücks" c.isComponentOfLand [source],
  .deny (.fact "Bestandteil gehört zu den dem Nießbraucher gebührenden Früchten" c.dueFruitForUsufructuary [source]),
  .fact "Verwendung für diese Arbeit bleibt innerhalb ordnungsmäßiger Wirtschaft" c.withinOrdinaryEconomy [source]]

def holderComponentUseRule (f : RepairWork) (component : UsedComponent) : Branch String :=
  let source := extraordinaryUseSource
  finding "extraordinary-repair-by-holder-component-use" [source] component.component
    "Der Nießbraucher darf den bezeichneten Grundstücksbestandteil für seine außergewöhnliche Arbeit verwenden."
    (.all [f.scope source, component.scope f source,
      .fact "Erforderliche Arbeit ist eine außergewöhnliche Ausbesserung oder Erneuerung"
        f.extraordinaryInLaw [source],
      .fact "Nießbraucher nimmt die konkrete außergewöhnliche Arbeit selbst vor" f.doneByUsufructuary [source]])
    (some f.assessment.atTime)

def ownerWorkPermissionRule (f : RepairWork) : Branch String :=
  let source := tolerateRepairSource
  finding "owner-repairs-to-be-tolerated" [source] f.subject
    "Der Nießbraucher hat dem Eigentümer die Vornahme der konkret erforderlichen Arbeit zu gestatten."
    (.all [f.scope source,
      .deny (.fact "Der Nießbraucher nimmt die erforderliche Arbeit selbst vor" f.doneByUsufructuary [source])])
    (some f.assessment.atTime)

def ownerComponentPermissionRule (f : RepairWork) (component : UsedComponent) : Branch String :=
  let source := tolerateComponentsSource
  finding "owner-component-use-to-be-tolerated" [source] component.component
    "Der Nießbraucher hat dem Eigentümer die zweckgebundene Verwendung des bezeichneten Grundstücksbestandteils zu gestatten."
    (.all [(ownerWorkPermissionRule f).guard, component.scope f source]) (some f.assessment.atTime)

private def event (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
private def closed (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }
private def unresolved (b : Branch String) : Bool := !b.supported && !(b.guard.established false)
private def contains (rules : List (Branch String)) (id : String) (positive : Bool := true) : Bool :=
  rules.any fun b => b.id == ("usufruct-" ++ id) && b.guard.established positive

private def plot : Possession.Thing := ⟨"Grundstück P", .land⟩
private def machine : Possession.Thing := ⟨"bewegliche Maschine M", .movable⟩
private def landRight : Usufruct := ⟨"Nießbrauch N/P", plot, "V", "E", 60,
  event "Recht begründet" 3, .yes, absent⟩
private def endedRight : Usufruct := { landRight with
  ends := closed ⟨event "Beendigung N/P" 52, landRight.right, plot.id, .yes⟩ }
private def equipmentUse : Benefit := ⟨"Werkstattnutzung", plot.id, .yes, .no⟩
private def excludedUse : Benefit := ⟨"Bezeichnete Nutzungsart X", plot.id, .yes, .yes⟩

private def landMatter : LandRegisterTransactions.Matter := ⟨"Grundstücksbestellung P", plot.id, "V", "E", "G", .yes, 60⟩
private def landOperation : LandRegisterTransactions.Operation := .burdenLand landRight.right
private def landRegisterEntry : LandRegisterTransactions.RegisterRecord :=
  ⟨event "Nießbrauch eingetragen" 9, landMatter.id, landMatter.registry, .entry, .yes⟩
private def landAgreement : LandRegisterTransactions.AgreementFacts := {
  matter := landMatter
  operation := landOperation
  agreement := closed ⟨event "Bestellung erklärt" 7, landMatter.id, landOperation, "V", "E", .yes, .yes⟩
  registration := closed landRegisterEntry
  statuteOtherwiseProvides := .no
  agreementContinuingAtCompletion := .yes
}
private def landFoundation : LandFoundation := ⟨landAgreement, landRight.right, .yes⟩
private def accessory : LandAccessory := ⟨landFoundation,
  ⟨machine.id, plot.id, landMatter.id, .included⟩, ⟨landRegisterEntry.observation, .yes, .yes, .yes⟩⟩
private def thirdAccessory : AccessoryThirdIssue := ⟨{ accessory with inventory :=
    { accessory.inventory with transferorOwnsAtReference := .no } },
  event "Zubehörbesitz erlangt" 15, "Drittrecht Z", .yes, .yes⟩

private def stamp (second : Fin 86400) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 1970 1 1, second⟩
private def movable : MovablesTitle.Object := ⟨machine, none⟩
private def fact (second : Fin 86400) (pos : MovablesTitle.Position) (question : MovablesTitle.Question)
    (value : Evidence) : MovablesTitle.Fact := ⟨movable.key, stamp second, pos, question, value⟩
private def act (fromPerson toPerson : String) (second : Fin 86400) : MovablesTitle.Act :=
  ⟨movable.key, fromPerson, toPerson, .occurred (stamp second), .yes⟩

private def accessoryPossession := act "V" "E" 15
private def correspondingAccessory (defect : ConveyanceByAgreement.AccessoryDefect)
    (facts : List MovablesTitle.Fact) : UsufructAccessoryAcquisition :=
  let context : MovablesTitle.Context := ⟨landMatter.id,movable,"V","E",stamp 60,.yes,facts⟩
  let received : ConveyanceByAgreement.AccessoryReceipt :=
    ⟨accessory.identity,event "Belegter Besitz am Zubehör zur Bestellung" 15,.yes,.yes,
      context,.occurred (stamp 15),defect,⟨.ordinary,.none⟩⟩
  ⟨accessory,⟨received,act "V" "E" 7,.yes,.delivery accessoryPossession,accessoryPossession,.yes,.unknown⟩,.yes⟩

private def foreignAccessoryUsufruct : UsufructAccessoryAcquisition :=
  let f := correspondingAccessory .foreignOwnership [
    fact 15 .before (.ownership "V") .no,
    fact 9 .atTime (.titleDefectKnown "E" "V") .yes,
    fact 15 .atTime (.titleDefectKnown "E" "V") .no,
    fact 15 .atTime (.titleDefectGrossNegligence "E" "V") .no,
    fact 15 .before .lossFromOwner .no,fact 15 .before .ownerWasOnlyIndirectPossessor .no]
  {f with accessory.inventory.transferorOwnsAtReference := .no}

private def usufructReceiptAlias : UsufructAccessoryAcquisition :=
  let review := foreignAccessoryUsufruct
  let entry := {landRegisterEntry with observation := event review.placement.receipt.obtainsPossession.name 9}
  {review with
    accessory.foundation.facts.registration := closed entry
    accessory.inventory.reference := entry.observation}

private def burdenedAccessoryUsufruct (knows : Evidence := .no) : UsufructAccessoryAcquisition :=
  correspondingAccessory (.thirdPartyRight "Drittrecht Z" "D") [
    fact 15 .before (.ownership "V") .yes,
    fact 15 .before (.rightBurden "Drittrecht Z" "D") .yes,
    fact 9 .atTime (.rightKnown "E" "Drittrecht Z") .yes,
    fact 15 .atTime (.rightKnown "E" "Drittrecht Z") knows,
    fact 15 .atTime (.rightGrossNegligence "E" "Drittrecht Z") .no]

private def protectedThirdAccessoryUsufruct : UsufructAccessoryAcquisition :=
  let a := burdenedAccessoryUsufruct .no
  let third := act "D" "E" 15
  let assigned := act "V" "E" 12
  let facts := [fact 12 .before (.directPossession "D") .yes,
    fact 12 .before (.ownership "V") .yes,fact 12 .before (.indirectPossession "V") .no,
    fact 12 .before (.rightBurden "Drittrecht Z" "D") .yes]
  {a with
    placement.path := .assignment ⟨assigned,"D",some third⟩
    placement.possession := third
    placement.receipt.movable.facts := facts ++ a.placement.receipt.movable.facts}

private def accessoryFinding (branches : List (Branch String)) (rule : String) (t : Tick) : Bool :=
  branches.any fun b => b.id == "usufruct-" ++ rule && b.supported && b.eventAt == some t

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
theorem correspondingAccessoryUsufructUsesTheLandRightAndThePossessionTime :
    (accessoryRule foreignAccessoryUsufruct.accessory).guard.established false = true ∧
    accessoryFinding (accessoryUsufructAcquisitionRules foreignAccessoryUsufruct)
      "land-accessory-usufruct-932-delivery-good-faith" 15 = true ∧
    !(accessoryUsufructAcquisitionRules {foreignAccessoryUsufruct with
      placement.receipt.scope.item := "Fremde Maschine"}).any (·.supported) = true ∧
    !(accessoryUsufructAcquisitionRules {foreignAccessoryUsufruct with
      accessory.foundation.agreementCreatesUsufruct := .no}).any (·.supported) = true ∧
    !(accessoryUsufructAcquisitionRules {foreignAccessoryUsufruct with
      placement.receipt.momentOfReceipt := .occurred (stamp 9)}).any (·.supported) = true ∧
    (accessoryUsufructAcquisitionRules usufructReceiptAlias).any
      (fun branch => !branch.supported && branch.guard.gaps.any (·.evidence == .disputed)) = true := by decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
theorem correspondingAccessoryUsufructUsesPriorityAndRetainsTheThirdPossessorsRight :
    accessoryFinding (accessoryUsufructPriorityRules (burdenedAccessoryUsufruct .no) "Drittrecht Z" "D" .yes)
      "land-accessory-priority-precedence-929-delivery-owner-at-title-extinct" 15 = true ∧
    accessoryFinding (accessoryUsufructPriorityRules (burdenedAccessoryUsufruct .yes) "Drittrecht Z" "D" .yes)
      "land-accessory-priority-known-right-929-delivery-owner-at-title-known-right" 15 = true ∧
    !(accessoryUsufructPriorityRules (burdenedAccessoryUsufruct .no) "Unbeteiligtes Drittrecht" "D" .yes).any
      (·.supported) = true ∧
    accessoryFinding (accessoryUsufructPriorityRules protectedThirdAccessoryUsufruct "Drittrecht Z" "D" .yes)
      "land-accessory-priority-third-possession-931-assignment-owner-third-possessor-retains" 15 = true ∧
    accessoryFinding (accessoryUsufructPriorityRules protectedThirdAccessoryUsufruct "Drittrecht Z" "D" .yes)
      "land-accessory-priority-precedence-931-assignment-owner-after-possession-extinct" 15 = false := by decide +kernel

private def simpleGrant (facts : List MovablesTitle.Fact) (route : MovableGrantPath) : MovableGrant :=
  ⟨"Nießbrauch M", ⟨⟨"Bestellungsakte M", movable, "V", "E", stamp 40, .yes, facts⟩,
    act "V" "E" 10, .yes, ⟨.ordinary, .none⟩⟩, route, .yes, .yes⟩
private def byOwner : MovableGrant := simpleGrant [fact 20 .before (.ownership "V") .yes]
  (.byDelivery (act "V" "E" 20))
private def byOwnerAtExisting : MovableGrant := simpleGrant [fact 10 .before (.ownership "V") .yes,
  fact 10 .before (.directPossession "E") .yes] .byExistingPossession
private def byOwnerMediation : MovableGrant := simpleGrant [fact 20 .before (.ownership "V") .yes,
    fact 20 .before (.directPossession "V") .yes]
  (.byConstitutum ⟨act "V" "E" 20, .yes, none⟩)
private def byOwnerAssignment : MovableGrant := simpleGrant [fact 20 .before (.ownership "V") .yes,
    fact 20 .before (.directPossession "D") .yes]
  (.byAssignment ⟨act "V" "E" 20, "D", none⟩)
private def goodFaithMovable (knows loss : Evidence) : MovableGrant := simpleGrant
  [fact 20 .before (.ownership "V") .no, fact 20 .atTime (.titleDefectKnown "E" "V") knows,
    fact 20 .atTime (.titleDefectGrossNegligence "E" "V") .no, fact 20 .before .lossFromOwner loss,
    fact 20 .before .ownerWasOnlyIndirectPossessor .no] (.byDelivery (act "V" "E" 20))
private def thirdRight : MovablesTitle.ThirdPartyRight := ⟨"Recht des D", "D", movable.key, .yes, none⟩
private def withThirdRight (actualKnowledge : Evidence) : MovableGrant := simpleGrant
  [fact 20 .before (.ownership "V") .yes, fact 20 .before (.rightBurden thirdRight.id "D") .yes,
    fact 20 .atTime (.rightKnown "E" thirdRight.id) actualKnowledge,
    fact 20 .atTime (.rightGrossNegligence "E" thirdRight.id) .no] (.byDelivery (act "V" "E" 20))

private def prescription : UsufructPrescription := ⟨machine, "ersessener Nießbrauch M", "E", 60,
  event "Ausübung als eigenes Nießbrauchsrecht" 4, .yes, .yes, closed (event "Fristvollendung" 40), .yes, absent⟩

private def inspectHolder : ExpertInspection := ⟨landRight, "E", .holder, "Zustandsprüfung P", .yes, .yes⟩
private def inspectOwner : ExpertInspection := { inspectHolder with requester := "V", role := .owner }
private def inv : InventoryContext := ⟨"bezeichneter Inbegriff I", "Verzeichnis I", "V", "E", 60, .yes⟩
private def signedInventory : RecordedInventory := ⟨inv.inventory, event "Aufnahme I" 14, "9. Dezember", some "9. Dezember",
  closed ⟨event "Unterschrift V" 14, inv.inventory, "V", .yes⟩,
  closed ⟨event "Unterschrift E" 14, inv.inventory, "E", .yes⟩⟩
private def certified : InventoryRequest := ⟨event "Beglaubigung verlangt" 15, "V", inv.inventory, .certifySignatures⟩
private def official : InventoryRequest := ⟨event "Amtliche Aufnahme verlangt" 16, "E", inv.inventory,
  .officialRecording .notary "Notarin K" .yes⟩

private def activity : UseActivity := ⟨landRight, event "Nutzung P ausgeübt" 12, plot.id, "E", .yes, "Obstbau"⟩
private def alteration : AlterationProject := ⟨landRight, event "Bauliche Umgestaltung beantragt" 13,
  plot.id, .yes, .yes, .yes, .no, .outside, .yes⟩
private def extraction : AlterationProject := { alteration with
  newExtractionInstallation := .yes, material := .gravel, materiallyChangesEconomicPurpose := .no }
private def forest : EconomicPlan := ⟨landRight, .forest, .yes, "V", .owner, "Wirtschaftsplan P"⟩
private def planRevision : PlanRevision := ⟨event "Wirtschaftsplan aufgenommen" 11, forest.plan,
  event "Umstände ändern sich" 20, .yes, .yes⟩

private def harvest : ExcessHarvest := ⟨endedRight, event "Früchte vom Baum gezogen" 19, "Obsternte F", plot.id,
  "E", .yes, .yes, absent, .no⟩
private def necessaryHarvest : ExcessHarvest := { harvest with
  contraryToOrdinaryEconomy := .no, specialEvent := closed (event "besonderes Ereignis" 18),
  overdrawnBecauseNecessaryByEvent := .yes }
private def fruitValue : FruitValuePortion := ⟨harvest, "belegter Teilwert der Obsternte F", .yes, .no, absent, .yes⟩
private def diminishedUse : FruitValuePortion := { fruitValue with impairsOwnDueBenefitsInThisPortion := .yes }
private def ownerRestores : RestorationRequest := ⟨event "Wiederherstellung verlangt" 25, fruitValue.portion,
  harvest.fruit, "V", .owner, .yes⟩
private def holderRestores : RestorationRequest := { ownerRestores with requester := "E", role := .holder }
private def treasure : TreasureShare := ⟨landRight, event "Schatzfund P" 26, plot.id, "Eigentümeranteil am Fund", .yes, .yes⟩

private def work : RepairWork := ⟨landRight, event "notwendige Reparatur" 18, plot.id, .repair, .yes, .yes, .no, .no⟩
private def extraordinary : RepairWork := { work with
  withinOrdinaryMaintenance := .no, extraordinaryInLaw := .yes, doneByUsufructuary := .yes }
private def component : UsedComponent := ⟨"Bestandteil P", plot.id, work.assessment.name, .yes, .no, .yes⟩
private def damage : NoticeTrigger := ⟨landRight, plot.id, event "Beschädigung P" 19, .damage, .yes, ""⟩
private def adverseClaim : NoticeTrigger := { damage with
  observation := event "Rechtsanmaßung D/P" 20, kind := .pretendedRight, thirdPerson := "D" }
private def destruction : NoticeTrigger := { damage with
  usufruct := { landRight with ends := closed ⟨event "Zerstörung P" 19, landRight.right, plot.id, .yes⟩ },
  observation := event "Zerstörung P" 19, kind := .destruction }
private def noticeArrived : NoticeDelivery := ⟨event "Anzeige dem V zugegangen" 20, damage.observation.name,
  plot.id, "E", "V", .yes⟩

theorem benefitAndAccessoryCases :
    (benefitRule landRight equipmentUse false).supported = true ∧
    (benefitRule landRight excludedUse true).supported = true ∧
    (benefitRule landRight excludedUse false).guard.established false = true ∧
    unresolved (benefitRule landRight { equipmentUse with excludedByContentOfRight := .unknown } false) = true ∧
    (accessoryRule accessory).eventAt = some 9 ∧
    (accessoryRule { accessory with inventory := { accessory.inventory with existsAtReference := .no } }).guard.established false = true ∧
    (accessoryRule { accessory with identity := { accessory.identity with intent := .doubtAfterInterpretation } }).supported = true ∧
    (accessoryRule { accessory with inventory := { accessory.inventory with reference := event "anderer Zeitpunkt" 10 } }).guard.established false = true ∧
    unresolved (accessoryThirdIssueRule thirdAccessory) = true := by decide

theorem movableGrantCases :
    contains (movableGrantRules byOwner) "movable-grant-929-delivery-owner" = true ∧
    contains (movableGrantRules byOwnerAtExisting) "movable-grant-929-existing-owner" = true ∧
    contains (movableGrantRules byOwnerMediation) "movable-grant-930-constitutum-owner" = true ∧
    contains (movableGrantRules byOwnerAssignment) "movable-grant-931-assignment-owner" = true ∧
    contains (movableGrantRules (goodFaithMovable .no .no)) "movable-grant-932-delivery-good-faith" = true ∧
    contains (movableGrantRules (goodFaithMovable .yes .no)) "movable-grant-932-delivery-good-faith" false = true ∧
    contains (movableGrantRules (goodFaithMovable .no .yes)) "movable-grant-932-delivery-good-faith" false = true ∧
    contains (movablePriorityRules (withThirdRight .no) thirdRight) "relative-priority-929-delivery-owner-precedence-0" = true ∧
    contains (movablePriorityRules (withThirdRight .yes) thirdRight) "relative-priority-929-delivery-owner-precedence-0" false = true := by decide

theorem prescriptionCases :
    (prescriptionRule prescription).eventAt = some 40 ∧
    (prescriptionRule { prescription with asOf := 39 }).guard.established false = true ∧
    (prescriptionRule { prescription with initialGoodFaithAboutUsufruct := .no }).guard.established false = true ∧
    (prescriptionRule { prescription with laterKnowledgeOfLackOfUsufruct := closed (event "Kenntnis" 38) }).guard.established false = true ∧
    (prescriptionRule { prescription with laterKnowledgeOfLackOfUsufruct := closed (event "Kenntnis nach Vollendung" 42) }).eventAt = some 40 ∧
    unresolved (prescriptionRule { prescription with correspondingCalendarAndContinuity := .unknown }) = true ∧
    unresolved (prescriptionThirdIssueRule prescription thirdRight.id .yes) = true := by decide

theorem inspectionAndInventoryCases :
    (expertInspectionRule inspectHolder false).supported = true ∧
    (expertInspectionRule inspectOwner true).supported = true ∧
    (expertInspectionRule inspectOwner false).guard.established false = true ∧
    (inventoryCooperationRule inv).supported = true ∧ (inventoryFormalitiesRule inv).supported = true ∧
    (recordedInventoryRule inv signedInventory).supported = true ∧
    (recordedInventoryRule inv { signedInventory with holderSignature := absent }).guard.established false = true ∧
    (recordedInventoryRule inv { signedInventory with recordedCalendarDay := some "8. Dezember" }).guard.established false = true ∧
    (signatureCertificationRule inv certified).eventAt = some 15 ∧ (inventoryCostsRule inv certified).supported = true ∧
    (officialInventoryRule inv official).eventAt = some 16 ∧ (inventoryCostsRule inv official).supported = true := by decide

theorem exerciseAndPlanCases :
    (possessionRightRule landRight).supported = true ∧ (possessionRightRule endedRight).guard.established false = true ∧
    (ordinaryEconomyRule activity).supported = true ∧ (preserveEconomicPurposeRule activity).supported = true ∧
    (alterationRule alteration).supported = true ∧ (extractionInstallationRule extraction).supported = true ∧
    (alterationRule extraction).guard.established false = true ∧
    (alterationRule { extraction with materiallyChangesEconomicPurpose := .yes }).supported = true ∧
    unresolved (alterationRule { extraction with materiallyChangesEconomicPurpose := .unknown }) = true ∧
    (economicPlanRule forest).supported = true ∧ (miningPlanRule { forest with resource := .mine }).supported = true ∧
    (revisePlanRule forest planRevision).supported = true ∧
    (revisePlanRule forest { planRevision with significantChange := .no }).guard.established false = true ∧
    (economicPlanCostsRule forest "Planungskosten P" .yes).supported = true := by decide

theorem fruitAndTreasureCases :
    (fruitOwnershipRule harvest false).eventAt = some 19 ∧
    (fruitOwnershipRule necessaryHarvest true).eventAt = some 19 ∧
    (fruitValueAndSecurityRule fruitValue false).eventAt = some 19 ∧
    (fruitValueAndSecurityRule fruitValue true).eventAt = some 52 ∧
    (fruitValueReleaseRule diminishedUse).supported = true ∧
    (fruitValueAndSecurityRule diminishedUse true).guard.established false = true ∧
    (restorationRule { diminishedUse with requests := closed ownerRestores }).supported = true ∧
    (restorationRule { diminishedUse with requests := closed holderRestores }).supported = true ∧
    (fruitValueReleaseRule { diminishedUse with requests := closed ownerRestores }).guard.established false = true ∧
    unresolved (fruitValueReleaseRule { diminishedUse with noMoreRequestsRelevant := .unknown }) = true ∧
    (treasureRule treasure).eventAt = some 26 := by decide

theorem repairAndNoticeCases :
    (maintenanceRule landRight).supported = true ∧ (repairDutyRule work true).supported = true ∧
    (repairDutyRule extraordinary false).supported = true ∧
    (notificationDutyRule damage false).supported = true ∧ (notificationDutyRule destruction false).supported = true ∧
    (notificationDutyRule adverseClaim true).eventAt = some 20 ∧
    (noticeFulfilmentRule damage (closed noticeArrived)).eventAt = some 20 ∧
    (noticeFulfilmentRule damage (closed { noticeArrived with recipient := "D" })).guard.established false = true ∧
    (holderComponentUseRule extraordinary component).supported = true ∧
    (holderComponentUseRule extraordinary { component with parcel := "Grundstück Q" }).guard.established false = true ∧
    (ownerWorkPermissionRule extraordinary).guard.established false = true ∧
    (ownerWorkPermissionRule work).supported = true ∧ (ownerComponentPermissionRule work component).supported = true ∧
    unresolved (ownerWorkPermissionRule { work with doneByUsufructuary := .unknown }) = true := by decide

private def nonOwnerHistory (seconds : Fin 86400) (knows : Evidence) : List MovablesTitle.Fact := [
  fact seconds .atTime (.titleDefectKnown "E" "V") knows,
  fact seconds .atTime (.titleDefectGrossNegligence "E" "V") .no,
  fact seconds .before .lossFromOwner .no,
  fact seconds .before .ownerWasOnlyIndirectPossessor .no]

private def goodFaithMediation : MovableGrant := simpleGrant
  ([fact 20 .before (.ownership "V") .no, fact 20 .before (.directPossession "V") .yes] ++ nonOwnerHistory 30 .no)
  (.byConstitutum ⟨act "V" "E" 20, .yes, some (act "V" "E" 30)⟩)

private def goodFaithAssignment (indirect : Bool) : MovableGrant :=
  simpleGrant ([fact 20 .before (.ownership "V") .no, fact 20 .before (.directPossession "D") .yes,
      fact 20 .before (.indirectPossession "V") (if indirect then .yes else .no)] ++ nonOwnerHistory (if indirect then 20 else 30) .no)
    (.byAssignment ⟨act "V" "E" 20, "D", if indirect then none else some (act "D" "E" 30)⟩)

theorem deferredMovableRoutes :
    contains (movableGrantRules goodFaithMediation) "movable-grant-933-constitutum-good-faith" = true ∧
    contains (movableGrantRules (goodFaithAssignment true)) "movable-grant-934-assignment-indirect-good-faith" = true ∧
    contains (movableGrantRules (goodFaithAssignment false)) "movable-grant-934-assignment-third-good-faith" = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (asOf : Tick := 60) (issues : List String := []) : PackageCase :=
  ⟨"NB-" ++ id, description, findings, some asOf, [], issues⟩

private def landExamples : List PackageCase := [
  demo "NUTZUNG" "Der Nießbrauch an P ist entstanden und besteht fort. Die Werkstattnutzung ist als Gebrauchsvorteil eingeordnet und vom Recht erfasst."
    [benefitRule landRight equipmentUse false, possessionRightRule landRight],
  demo "NUTZUNGSAUSSCHLUSS" "Vom wirksamen Nießbrauch ist die einzeln bezeichnete Nutzungsart X ausgenommen. Die Werkstattnutzung ist weiterhin erfasst."
    [benefitRule landRight excludedUse true, benefitRule landRight excludedUse false, benefitRule landRight equipmentUse false],
  demo "NUTZUNGSUMFANG-OFFEN" "Ob die einzelne Werkstattnutzung vom Inhalt des Rechts ausgenommen ist, bleibt offen."
    [benefitRule landRight { equipmentUse with excludedByContentOfRight := .unknown } false],
  demo "ZUBEHOER-GRUNDSTUECK" "Einigung über den Nießbrauch an P zu t=7 und Eintragung zu t=9 sind belegt. M gehört V und ist als verfügbares Zubehör von der Bestellung erfasst."
    [accessoryRule accessory],
  demo "ZUBEHOER-ZWEIFEL" "Nach Auslegung bleibt ein festgestellter Zweifel über die Einbeziehung der zur Zeit des Vollzugs vorhandenen Zubehörsache des Bestellenden."
    [accessoryRule { accessory with identity := { accessory.identity with intent := .doubtAfterInterpretation } }],
  demo "ZUBEHOER-NOCH-NICHT-VORHANDEN" "Die Sache war beim Vollzug des Grundstücksnießbrauchs noch nicht vorhanden."
    [accessoryRule { accessory with inventory := { accessory.inventory with existsAtReference := .no } }],
  demo "ZUBEHOER-ANDERER-VOLLZUG" "Der Zubehörnachweis bezieht sich auf einen anderen Registervollzug."
    [accessoryRule { accessory with inventory := { accessory.inventory with reference := event "anderer Zeitpunkt" 10 } }],
  demo "ZUBEHOER-DRITTRECHT-OFFEN" "E erlangt Besitz an der Zubehörsache M. Für Fremdeigentum und ein Drittrecht wird die genaue Wirkung der Verweisungsregeln untersucht."
    [accessoryRule thirdAccessory.accessory, accessoryThirdIssueRule thirdAccessory],
  demo "ZUBEHOER-NIESSBRAUCH-VOM-NICHTEIGENTUEMER"
    "Schon bei Entstehung des Grundstücksnießbrauchs gehört das Zubehör einem anderen Eigentümer. Bei der späteren Besitzverschaffung ist der für das Zubehör maßgebende gute Glaube festgestellt."
    (accessoryRule foreignAccessoryUsufruct.accessory :: accessoryUsufructAcquisitionRules foreignAccessoryUsufruct),
  demo "ZUBEHOER-NIESSBRAUCH-FREMDER-BESITZBELEG"
    "Der als Besitzerwerb bezeichnete Beleg betrifft eine andere Maschine. Grundstücksnießbrauch und Zubehörakte stimmen für die untersuchte Sache nicht überein."
    (accessoryUsufructAcquisitionRules {foreignAccessoryUsufruct with placement.receipt.scope.item := "Fremde Maschine"}),
  demo "ZUBEHOER-NIESSBRAUCH-EINTRAGUNG-UND-BESITZ-GLEICHE-KENNUNG"
    "Der bestätigte Grundbuchvollzug und die spätere Zubehörbesitzerlangung weisen dieselbe tatsächliche Vorgangskennung mit zwei verschiedenen Zeiten auf."
    (accessoryUsufructAcquisitionRules usufructReceiptAlias),
  demo "ZUBEHOER-NIESSBRAUCH-RANG-FUER-UNBEKANNTES-DRITTRECHT"
    "Bei der zugeordneten Besitzerlangung fehlt Kenntnis des konkreten Drittrechts. Die entsprechende Rangwirkung nach § 1032 Satz 2 ist rechtlich zugeordnet."
    (accessoryUsufructPriorityRules (burdenedAccessoryUsufruct .no) "Drittrecht Z" "D" .yes),
  demo "ZUBEHOER-NIESSBRAUCH-DRITTRECHT-KENNTNIS"
    "Die berechtigte Person kennt das konkret bezeichnete Drittrecht bei der Besitzerlangung."
    (accessoryUsufructPriorityRules (burdenedAccessoryUsufruct .yes) "Drittrecht Z" "D" .yes),
  demo "ZUBEHOER-NIESSBRAUCH-DRITTRECHT-DRITTBESITZER"
    "Die Abtretung ist demselben Zubehör zugeordnet. Der Dritte, der die Sache besaß, ist selbst Inhaber des bezeichneten Rechts."
    (accessoryUsufructPriorityRules protectedThirdAccessoryUsufruct "Drittrecht Z" "D" .yes),
  demo "ZUBEHOER-NIESSBRAUCH-RANG-RECHTLICHE-ZUORDNUNG-OFFEN"
    "Zur entsprechenden Wirkung des § 1032 Satz 2 auf dieses Drittrecht wurde eine gesonderte Prüfung begonnen. Das Ergebnis liegt noch nicht vor."
    (accessoryUsufructPriorityRules {burdenedAccessoryUsufruct .no with relativeEffectCorrespondsTo1032 := .unknown}
      "Drittrecht Z" "D" .yes)]

private def movableDemo (id description : String) (f : MovableGrant) (other : Option MovablesTitle.ThirdPartyRight := none) : PackageCase :=
  demo id description (movableGrantRules f ++ other.toList.flatMap (movablePriorityRules f))
    (f.basic.context.asOf.tick?.getD 40)
    ["Die in § 1032 bezeichneten Wege verwenden die jeweils entsprechenden Tatbestände des beweglichen Sachrechts. Erwerbsgegenstand ist der Nießbrauch. Die Drittwirkung beschränkt sich in den Fällen des § 936 auf dessen Vorrang."]

private def movableExamples : List PackageCase := [
  movableDemo "BEWEGLICHE-BESTELLUNG" "V und E einigen sich über den Nießbrauch an M. V ist Eigentümer und übergibt die Sache zur Bestellung zu t=20." byOwner,
  movableDemo "BEWEGLICHE-UEBERGABE-FEHLT" "V und E erklären die Bestellung, die geplante Übergabe ist nachweislich noch nicht bewirkt."
    { byOwner with route := .byDelivery { (act "V" "E" 20) with event := .absent } },
  movableDemo "BEWEGLICHE-ERWERBER-HAT-BESITZ" "E besitzt M bereits, als V und E die Einigung über die Bestellung erklären." byOwnerAtExisting,
  movableDemo "BEWEGLICHE-BESITZMITTLUNG" "V bleibt unmittelbarer Besitzer. E erhält rechtlich qualifizierten mittelbaren Besitz aufgrund des konkreten Besitzmittlungsverhältnisses." byOwnerMediation,
  movableDemo "BEWEGLICHE-ABTRETUNG" "D ist unmittelbarer Besitzer. V tritt E den einschlägigen Herausgabeanspruch für die Bestellung ab." byOwnerAssignment,
  movableDemo "BEWEGLICHE-GUTER-GLAUBE" "V ist nicht Eigentümer. Übergabe, guter Glaube E und fehlendes Abhandenkommen sind für den Erwerb zu t=20 belegt." (goodFaithMovable .no .no),
  movableDemo "BEWEGLICHE-KENNTNIS" "E kennt bei Übergabe den Eigentumsmangel des bestellenden V." (goodFaithMovable .yes .no),
  movableDemo "BEWEGLICHE-ABHANDEN" "V ist nicht Eigentümer und die Sache ist dem Eigentümer abhandengekommen. Die gesetzlich bezeichnete Ausnahme liegt nicht vor." (goodFaithMovable .no .yes),
  movableDemo "BEWEGLICHE-933-SPAETERE-UEBERGABE" "Der bestellende Nichtberechtigte vereinbart Besitzmittlung, übergibt M später zu t=30, und E ist zu diesem Zeitpunkt gutgläubig." goodFaithMediation,
  movableDemo "BEWEGLICHE-934-MITTELBAR" "Beim gutgläubigen Erwerb ist V bereits mittelbarer Besitzer und tritt den Herausgabeanspruch zu t=20 ab." (goodFaithAssignment true),
  movableDemo "BEWEGLICHE-934-DRITTER" "V ist kein mittelbarer Besitzer. E erlangt aufgrund der Abtretung Besitz von D zu t=30 und ist dabei gutgläubig." (goodFaithAssignment false),
  movableDemo "BEWEGLICHE-936-VORRANG" "Der Nießbrauch entsteht durch Einigung und Übergabe. Das konkrete Drittrecht ist E bei der Erwerbslage weder bekannt noch grob fahrlässig unbekannt." (withThirdRight .no) (some thirdRight),
  movableDemo "BEWEGLICHE-936-DRITTRECHT-BEKANNT" "E kennt bei der Übergabe das konkrete Drittrecht. Die Bestellung selbst wurde vom Eigentümer vorgenommen." (withThirdRight .yes) (some thirdRight),
  movableDemo "BEWEGLICHE-936-ANDERES-OBJEKT" "Die für den Vorrang vorgelegte Bezeichnung des Drittrechts gehört zu einer anderen Sache."
    (withThirdRight .no) (some { thirdRight with object := ⟨"andere Sache", none⟩ })]

private def prescriptionExamples : List PackageCase := [
  demo "ERSITZUNG" "Die qualifizierte Ausübung als eigenes Nießbrauchsrecht und der gute Glaube bei Beginn sind belegt. Die entsprechend berechnete Frist ist zu t=40 vollendet."
    [prescriptionRule prescription, prescriptionThirdIssueRule prescription thirdRight.id .yes],
  demo "ERSITZUNG-FRIST-NOCH-NICHT-ABGELAUFEN" "Die entsprechend bestimmte Frist ist erst zu t=40 vollendet. Bewertet wird die Lage zu t=39."
    [prescriptionRule { prescription with asOf := 39 }] 39,
  demo "ERSITZUNG-ANFAENGLICH-BOESGLAEUBIG" "Die E wusste bei Beginn, dass ihr der Nießbrauch nicht zusteht."
    [prescriptionRule { prescription with initialGoodFaithAboutUsufruct := .no }],
  demo "ERSITZUNG-KENNTNIS-VOR-ENDE" "E erfährt vor der Fristvollendung, dass ihr der Nießbrauch nicht zusteht."
    [prescriptionRule { prescription with laterKnowledgeOfLackOfUsufruct := closed (event "Kenntnis" 38) }],
  demo "ERSITZUNG-KENNTNIS-NACH-ENDE" "Der Besitzende erfährt erst nach der belegten Vollendung der Ersitzungsfrist vom früheren Fehlen des Rechts."
    [prescriptionRule { prescription with laterKnowledgeOfLackOfUsufruct := closed (event "Kenntnis" 42) }],
  demo "ERSITZUNG-FRIST-OFFEN" "Ob und wie eine Unterbrechung für die Zehnjahresfrist zu berücksichtigen ist, bleibt ungeklärt."
    [prescriptionRule { prescription with correspondingCalendarAndContinuity := .unknown }]]

private def inventoryDemo (id description : String) (doc : RecordedInventory) (request : InventoryRequest) : PackageCase :=
  demo id description [inventoryCooperationRule inv, inventoryFormalitiesRule inv, recordedInventoryRule inv doc,
    signatureCertificationRule inv request, officialInventoryRule inv request, inventoryCostsRule inv request]

private def inventoryExamples : List PackageCase := [
  demo "SACHVERSTAENDIGE" "Sowohl E als auch V will den Zustand der belasteten Sache durch einen dafür geeigneten Sachverständigen feststellen lassen."
    [expertInspectionRule inspectHolder false, expertInspectionRule inspectOwner true],
  demo "SACHVERSTAENDIGE-EIGNUNG-OFFEN" "V möchte den Zustand der Sache feststellen lassen. Die Eignung des konkret vorgesehenen Prüfers ist ungeklärt."
    [expertInspectionRule { inspectOwner with expertSuitable := .unknown } true],
  inventoryDemo "VERZEICHNIS-UNTERSCHRIFT-BEGLAUBIGUNG" "Das Verzeichnis über I wurde mit Aufnahmedatum und beiden Unterschriften erstellt. V verlangt die öffentliche Beglaubigung der Unterschriften."
    signedInventory certified,
  inventoryDemo "VERZEICHNIS-FEHLEINTRAG-DATUM" "Das Verzeichnis nennt einen anderen Tag als den belegten Aufnahmetag."
    { signedInventory with recordedCalendarDay := some "8. Dezember" } certified,
  inventoryDemo "VERZEICHNIS-UNTERSCHRIFT-FEHLT" "Die Unterschrift E fehlt in der ansonsten vorliegenden Aufnahme."
    { signedInventory with holderSignature := absent } certified,
  inventoryDemo "VERZEICHNIS-NOTARIN" "E verlangt die Aufnahme bei der für dieses Verzeichnis zuständigen Notarin."
    signedInventory official,
  inventoryDemo "VERZEICHNIS-BEHOERDE" "E wählt für die Aufnahme die zuständige Behörde."
    signedInventory { official with kind := .officialRecording .authority "Behörde A" .yes },
  inventoryDemo "VERZEICHNIS-BEAMTER" "Die ausgewählte Amtsperson ist für diese Aufnahme zuständig."
    signedInventory { official with kind := .officialRecording .officer "Beamter B" .yes },
  inventoryDemo "VERZEICHNIS-DRITTPERSON" "D ist weder Eigentümer noch Nießbraucher und fordert die öffentliche Beglaubigung."
    signedInventory { certified with requestedBy := "D" }]

private def planDemo (id description : String) (plan : EconomicPlan) (revision : PlanRevision := planRevision) : PackageCase :=
  demo id description [economicPlanRule plan, miningPlanRule plan, revisePlanRule plan revision,
    economicPlanCostsRule plan "Planungskosten P" .yes]

private def exerciseExamples : List PackageCase := [
  demo "BESITZRECHT" "E hat einen wirksamen Nießbrauch. Die Beurteilung fragt nach dem Besitzrecht und den Pflichten bei der bezeichneten Ausübung."
    [possessionRightRule landRight, preserveEconomicPurposeRule activity, ordinaryEconomyRule activity],
  demo "BESITZRECHT-NACH-ENDE" "Der Nießbrauch ist vor dem Bewertungszeitpunkt erloschen."
    [possessionRightRule endedRight],
  demo "UMGESTALTUNG" "Die beabsichtigte Umgestaltung geht über die Nutzung hinaus. Eine einschlägige Anlage zur Gewinnung von Bodenbestandteilen wird nachweislich nicht errichtet."
    [alterationRule alteration, extractionInstallationRule alteration],
  demo "GEWINNUNGSANLAGE" "Bei diesem Grundstücksnießbrauch ist eine neue Anlage für Kies vorgesehen. Die bisherige wirtschaftliche Bestimmung wird dadurch nicht wesentlich verändert."
    [alterationRule extraction, extractionInstallationRule extraction],
  demo "GEWINNUNGSANLAGE-WIRTSCHAFTSWECHSEL" "Die neu geplante Anlage würde die wirtschaftliche Bestimmung des Grundstücks wesentlich ändern."
    [alterationRule { extraction with materiallyChangesEconomicPurpose := .yes },
      extractionInstallationRule { extraction with materiallyChangesEconomicPurpose := .yes }],
  demo "GEWINNUNGSANLAGE-EINORDNUNG-OFFEN" "Die konkrete Anlage ist bestimmt. Ob sich die wirtschaftliche Bestimmung des Grundstücks wesentlich ändert, ist ungeklärt."
    [alterationRule { extraction with materiallyChangesEconomicPurpose := .unknown },
      extractionInstallationRule { extraction with materiallyChangesEconomicPurpose := .unknown }],
  planDemo "WIRTSCHAFTSPLAN-WALD" "V verlangt als Eigentümer eines Waldes einen Wirtschaftsplan. Für den bezeichneten früheren Plan sind außerdem eine spätere erhebliche Änderung und aufgegliederte Planungskosten festgestellt."
    forest,
  planDemo "WIRTSCHAFTSPLAN-WALD-NIESSBRAUCHER" "E verlangt als Nießbraucher des Waldes die entsprechende Änderung des Plans aufgrund der belegten wesentlichen Veränderung."
    { forest with claimant := "E", role := .holder },
  planDemo "WIRTSCHAFTSPLAN-UNERHEBLICHE-AENDERUNG" "Die Umstände haben sich geändert. Die Veränderung ist rechtlich nicht erheblich."
    forest { planRevision with significantChange := .no },
  planDemo "WIRTSCHAFTSPLAN-BERGWERK" "Das bezeichnete Bergwerk ist Gegenstand des Nießbrauchs."
    { forest with resource := .mine },
  planDemo "WIRTSCHAFTSPLAN-SONSTIGE-ANLAGE" "Die sonstige Anlage zur Gewinnung von Bodenbestandteilen ist rechtlich als solche und als Gegenstand des Nießbrauchs festgestellt."
    { forest with resource := .otherExtraction .yes }]

private def fruitDemo (id description : String) (v : FruitValuePortion) (fault : Evidence := .unknown) : PackageCase :=
  demo id description [fruitOwnershipRule v.harvest false, fruitOwnershipRule v.harvest true, fruitSeparateFaultRule v.harvest fault,
    fruitValueAndSecurityRule v false, fruitValueAndSecurityRule v true, restorationRule v, fruitValueReleaseRule v]
    v.harvest.usufruct.asOf
    ["Fruchteigentum, Sicherung und Wertersatz zum Ende betreffen verschiedene Rechtsfragen. Wiederherstellung und anteiliger Wegfall werden für einen genau abgrenzbaren Wertanteil geprüft."]

private def fruitExamples : List PackageCase := [
  fruitDemo "FRUECHTE-ORDNUNGSWIDRIG" "E zieht die bezeichneten Früchte bei t=19 entgegen den Regeln ordnungsmäßiger Wirtschaft. Der Wertersatz wird bei Ende des Nießbrauchs zu t=52 geprüft. Eine eigenständige Verschuldensprüfung ist belegt."
    fruitValue .yes,
  fruitDemo "FRUECHTE-NOTWENDIGER-UEBERBEZUG" "Ein besonderes Ereignis machte den festgestellten übermäßigen Bezug notwendig. Die Fruchtziehung war deswegen rechtlich von einer ordnungswidrigen Entnahme zu unterscheiden."
    { fruitValue with harvest := necessaryHarvest },
  fruitDemo "FRUECHTE-ERSATZ-NOCH-NICHT-FAELLIG" "Übermäßige Fruchtziehung ist nachgewiesen. Der Nießbrauch besteht bis zum Bewertungszeitpunkt fort. Geprüft werden Sicherheit und der noch nicht fällige Wertersatz getrennt."
    { fruitValue with harvest := { harvest with usufruct := landRight } },
  fruitDemo "FRUECHTE-ANTEILIGER-WEGFALL" "Der begrenzte Wertanteil betrifft beeinträchtigte eigene Nutzungen des E. Ein Wiederherstellungsverlangen fehlt nach abgeschlossener Prüfung."
    diminishedUse,
  fruitDemo "FRUECHTE-WIEDERHERSTELLUNG-EIGENTUEMER" "V verlangt für diesen Wertanteil zweckgebundene Wiederherstellung, die ordnungsmäßiger Wirtschaft entspricht."
    { diminishedUse with requests := closed ownerRestores },
  fruitDemo "FRUECHTE-WIEDERHERSTELLUNG-NIESSBRAUCHER" "E verlangt dieselbe zweckgebundene Wiederherstellung als Nießbraucher."
    { diminishedUse with requests := closed holderRestores },
  fruitDemo "FRUECHTE-WIEDERHERSTELLUNG-OFFEN" "Der abgegrenzte Wertanteil beeinträchtigt eigene Nutzungen des E. Ob Wiederherstellung im maßgeblichen Sinne verlangt wird, bleibt offen."
    { diminishedUse with requests := {}, noMoreRequestsRelevant := .unknown },
  demo "SCHATZ" "In der belasteten Sache ist ein Schatz gefunden worden. Die Feststellungen betreffen gezielt den Anteil, der dem Eigentümer V zusteht."
    [treasureRule treasure],
  demo "SCHATZ-ANTEIL-OFFEN" "Ob der bezeichnete Anteil dem Eigentümer der belasteten Sache im Sinne des § 984 zusteht, ist offen."
    [treasureRule { treasure with establishedShareOfOwner := .unknown }]]

private def noticeDemo (id description : String) (trigger : NoticeTrigger) (n : Record NoticeDelivery := {}) : PackageCase :=
  demo id description [notificationDutyRule trigger false, notificationDutyRule trigger true, noticeFulfilmentRule trigger n]

private def repairExamples : List PackageCase := [
  demo "GEWOEHNLICHE-UNTERHALTUNG" "Die notwendige Reparatur gehört zur gewöhnlichen Unterhaltung der belasteten Sache."
    [maintenanceRule landRight, repairDutyRule work true, repairDutyRule work false],
  demo "AUSSERGEWOEHNLICHE-ARBEIT" "Die erforderliche Arbeit ist außergewöhnlich. Sie liegt außerhalb der Pflicht zur gewöhnlichen Unterhaltung. E nimmt sie gleichwohl selbst vor."
    [repairDutyRule extraordinary true, repairDutyRule extraordinary false, holderComponentUseRule extraordinary component],
  demo "AUSSERGEWOEHNLICHE-ANDERER-TEIL" "Der für die Arbeit bezeichnete Bestandteil stammt tatsächlich von einem anderen Grundstück."
    [holderComponentUseRule extraordinary { component with parcel := "Grundstück Q" }],
  demo "AUSSERGEWOEHNLICHE-WIRTSCHAFT-OFFEN" "Die Arbeit ist erforderlich und E nimmt sie selbst vor. Ob er den Bestandteil innerhalb ordnungsgemäßer Wirtschaft verwenden kann, ist offen."
    [holderComponentUseRule extraordinary { component with withinOrdinaryEconomy := .unknown }],
  noticeDemo "ANZEIGE-BESCHAEDIGUNG" "Die Sache ist beschädigt. Die Anzeige an V nach dem belegten Schadenseintritt erfüllt die rechtliche Anforderung der Unverzüglichkeit."
    damage (closed noticeArrived),
  noticeDemo "ANZEIGE-ZERSTOERUNG" "Die Zerstörung der Sache und das dadurch ausgelöste Ende des Rechts sind als derselbe Auslöser zugeordnet."
    destruction,
  noticeDemo "ANZEIGE-REPARATUR" "Eine außergewöhnliche Ausbesserung ist erforderlich geworden."
    { damage with kind := .extraordinaryRepair, observation := event "Ausbesserung erforderlich" 19 },
  noticeDemo "ANZEIGE-ERNEUERUNG" "Eine außergewöhnliche Erneuerung ist erforderlich geworden."
    { damage with kind := .extraordinaryRenewal, observation := event "Erneuerung erforderlich" 19 },
  noticeDemo "ANZEIGE-GEFAHR" "Eine Vorkehrung zum Schutz der Sache gegen eine unvorhergesehene Gefahr ist erforderlich geworden."
    { damage with kind := .unexpectedDangerMeasure, observation := event "Schutzvorkehrung erforderlich" 19 },
  noticeDemo "ANZEIGE-DRITTRECHT" "D maßt sich ein Recht an genau der belasteten Sache an."
    adverseClaim,
  noticeDemo "ANZEIGE-FALSCHER-EMPFAENGER" "Die Nachricht über die Beschädigung ging dem D zu. V ist Eigentümer."
    damage (closed { noticeArrived with recipient := "D" }),
  noticeDemo "ANZEIGE-UNVERZUEGLICHKEIT-OFFEN" "Die Nachricht ging dem Eigentümer zu. Die rechtliche Unverzüglichkeit ist ungeklärt."
    damage (closed { noticeArrived with legallyPrompt := .unknown }),
  demo "EIGENTUEMER-ARBEIT-GESTATTEN" "E nimmt die erforderliche Arbeit nachweislich nicht selbst vor. Für das Grundstück sind Art und Umfang der zweckgebundenen Teileverwendung belegt."
    [ownerWorkPermissionRule work, ownerComponentPermissionRule work component],
  demo "EIGENTUEMER-ARBEIT-NIESSBRAUCHER-HANDELT" "E nimmt die erforderliche außergewöhnliche Arbeit selbst vor. Der konkrete Bestandteil erfüllt die gesetzlichen Anforderungen."
    [holderComponentUseRule extraordinary component, ownerWorkPermissionRule extraordinary, ownerComponentPermissionRule extraordinary component],
  demo "EIGENTUEMER-ARBEIT-HANDELNDER-OFFEN" "Es ist nicht bekannt, ob E die erforderliche Arbeit selbst vornimmt."
    [ownerWorkPermissionRule { work with doneByUsufructuary := .unknown }]]

def package : Package := {
  id := "usufruct-establishment-and-duties"
  title := "Bestellung, Inhalt und erste Pflichten beim Nießbrauch (§§ 1030–1044 BGB)"
  cases := landExamples ++ movableExamples ++ prescriptionExamples ++ inventoryExamples ++ exerciseExamples ++ fruitExamples ++ repairExamples
}

end GermanLegalLean.BGB.UsufructEstablishmentAndDuties
