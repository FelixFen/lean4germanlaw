import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.ReciprocalDefences

namespace GermanLegalLean.BGB.RescissionEffects

open PerformanceBreach (Occurrence Record)

abbrev returnSource := "bgb.346.1.1.return-received-performance"
abbrev drawnSource := "bgb.346.1.1.surrender-actual-uses"
abbrev natureSource := "bgb.346.2.1.1.in-kind-naturally-excluded"
abbrev dispositionSource := "bgb.346.2.1.2.consumption-disposition-processing"
abbrev lossSource := "bgb.346.2.1.3.deterioration-or-loss"
abbrev intendedUseSource := "bgb.346.2.1.3.intended-use-excluded"
abbrev considerationSource := "bgb.346.2.2.agreed-consideration-basis"
abbrev loanSource := "bgb.346.2.2.proved-lower-loan-use"
abbrev hiddenDefectSource := "bgb.346.3.1.1.defect-first-apparent-during-alteration"
abbrev creditorLossSource := "bgb.346.3.1.2.creditor-responsibility-or-same-loss"
abbrev ownCareSource := "bgb.346.3.1.3.statutory-holder-own-care"
abbrev enrichmentSource := "bgb.346.3.2.remaining-enrichment"
abbrev breachSource := "bgb.346.4.1.damages-for-restitution-breach"
abbrev omittedUseSource := "bgb.347.1.1.omitted-realizable-uses"
abbrev privilegedUseSource := "bgb.347.1.2.own-care-for-statutory-holder"
abbrev necessaryExpenseSource := "bgb.347.2.1.necessary-expenses"
abbrev otherExpenseSource := "bgb.347.2.2.other-enriching-expenditure"
abbrev concurrentSource := "bgb.348.1.concurrent-return"
abbrev concurrentAnalogy := "bgb.348.2.corresponding-320-322"
abbrev grossNegligenceSource := "bgb.277.1.gross-negligence"

private def premise (label : String) (value : Evidence) (source : String) : Guard := .fact label value [source]
private def finding (id : String) (sources : List String) (target outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := ⟨id, sources, target, outcome, guard, eventAt⟩

structure AgreementKey where
  contract : String
  scope : String
  withdrawingParty : String
  otherParty : String
  deriving BEq, Repr

def AgreementKey.named (k : AgreementKey) : Guard := .check
  "Vertrag, Rücktrittsumfang und beide voneinander verschiedenen Parteien sind konkret bezeichnet"
  (!k.contract.isEmpty && !k.scope.isEmpty && !k.withdrawingParty.isEmpty &&
    !k.otherParty.isEmpty && k.withdrawingParty != k.otherParty)

inductive Basis where
  | contractual | statutory | unknown | disputed
  deriving BEq, Repr

def Basis.statutoryRight : Basis → Evidence
  | .statutory => .yes | .contractual => .no | .unknown => .unknown | .disputed => .disputed

def Basis.qualifies : Basis → Evidence
  | .statutory | .contractual => .yes | .unknown => .unknown | .disputed => .disputed

/-- Die Ausübung wird als identifizierter Wirksamkeitsbefund übernommen. § 349 und
    die Erlöschenstatbestände haben eine eigene Schnittstelle für diesen Befund. -/
structure Activation where
  key : AgreementKey
  event : Occurrence
  rightBasis : Basis
  rightExisted : Evidence := .unknown
  exerciseLegallyEffective : Evidence := .unknown
  applicableText : Evidence := .unknown
  deriving Repr

def Activation.guard (activation : Activation) (through : Tick) (source : String) : Guard := .all [
  activation.key.named,
  premise "Gepinnte BGB-Fassung ist anwendbar" activation.applicableText source,
  premise "Vertragliches oder gesetzliches Rücktrittsrecht in dem bezeichneten Umfang"
    activation.rightBasis.qualifies source,
  premise "Das in diesem Fall bezeichnete Rücktrittsrecht bestand bei seiner Ausübung" activation.rightExisted source,
  .check "Wirksamkeitsereignis des Rücktritts ist konkret bezeichnet" !activation.event.name.isEmpty,
  activation.event.observed through "Rücktritt" [source],
  premise "Wirksamer Rücktritt gerade aus bezeichnetem Rechtsgrund und in diesem Umfang"
    activation.exerciseLegallyEffective source]

structure SliceKey where
  agreement : AgreementKey
  debt : String
  item : String
  extent : String
  debtor : String
  creditor : String
  deriving BEq, Repr

def SliceKey.named (s : SliceKey) : Guard := .check "Rückgewährpflicht, Gegenstand, Teilumfang und Richtung sind konkret bezeichnet"
  (!s.debt.isEmpty && !s.item.isEmpty && !s.extent.isEmpty &&
    ((s.debtor == s.agreement.withdrawingParty && s.creditor == s.agreement.otherParty) ||
      (s.creditor == s.agreement.withdrawingParty && s.debtor == s.agreement.otherParty)))

structure LinkedEvent where
  key : SliceKey
  occurrence : Occurrence
  legallyRelevant : Evidence := .unknown
  deriving Repr

def LinkedEvent.bound (e : LinkedEvent) (key : SliceKey) (through : Tick) (label source : String) : Guard := .all [
  .check s!"{label} betrifft genau diese Verpflichtung, beteiligte Personen und den bezeichneten Teil"
    (e.key == key && !e.occurrence.name.isEmpty),
  e.occurrence.observed through label [source],
  premise s!"{label} ist für diesen Rechtsausschnitt rechtlich festgestellt" e.legallyRelevant source]

inductive ReceiptKind where
  | originalPerformance | actualUse
  deriving BEq, Repr

structure Slice where
  activation : Activation
  key : SliceKey
  asOf : Tick
  received : LinkedEvent
  kind : ReceiptKind
  objectWasReceived : Evidence := .unknown
  deriving Repr

def Slice.scope (s : Slice) (source : String) : Guard := .all [s.activation.guard s.asOf source, s.key.named,
  .check "Rücktritt und Leistung betreffen genau denselben Vertrags- und Rücktrittsumfang" (s.key.agreement == s.activation.key)]

def Slice.receipt (s : Slice) (source : String) : Guard := .all [s.scope source,
  s.received.bound s.key s.asOf (if s.kind == .originalPerformance then "Tatsächlich empfangene Vertragsleistung"
    else "Tatsächlich gezogene Nutzung") source,
  premise "Diese Leistung ist tatsächlich zugewandt oder die bezeichnete Nutzung tatsächlich gezogen"
    s.objectWasReceived source,
  if s.kind == .originalPerformance then
    .check "Die hier untersuchte Vertragsleistung wurde bis zum wirksamen Rücktritt empfangen"
      (s.received.occurrence.atTime ≤ s.activation.event.atTime)
  else .top]

def Slice.statutoryHolder (s : Slice) (source : String) : Guard := .all [
  .check "Rückgewährschuldner ist der Rücktrittsberechtigte" (s.key.debtor == s.activation.key.withdrawingParty),
  premise "Sein ausgeübtes Rücktrittsrecht ist gesetzlicher Art" s.activation.rightBasis.statutoryRight source]

structure OwnCare where
  appliedUsualCare : Evidence := .unknown
  grosslyNegligent : Evidence := .unknown
  deriving Repr

def OwnCare.met (c : OwnCare) (source : String) : Guard := .all [
  premise "Die Person beobachtete diejenige Sorgfalt, welche sie in eigenen Angelegenheiten anwendet"
    c.appliedUsualCare source,
  .deny (premise "Grobe Fahrlässigkeit im konkret bezeichneten Vorgang" c.grosslyNegligent grossNegligenceSource)]

inductive ChangeKind where
  | consumption | disposal | encumbrance | processing | alteration | deterioration | loss
  deriving BEq, Repr

def ChangeKind.id : ChangeKind → String
  | .consumption => "consumption" | .disposal => "disposal" | .encumbrance => "encumbrance"
  | .processing => "processing" | .alteration => "alteration" | .deterioration => "deterioration" | .loss => "loss"

def ChangeKind.label : ChangeKind → String
  | .consumption => "Verbrauch" | .disposal => "Veräußerung" | .encumbrance => "Belastung"
  | .processing => "Verarbeitung" | .alteration => "Umgestaltung" | .deterioration => "Verschlechterung" | .loss => "Untergang"

def ChangeKind.isLoss (kind : ChangeKind) : Bool := kind == .deterioration || kind == .loss

def ChangeKind.source (kind : ChangeKind) : String := if kind.isLoss then lossSource else dispositionSource

def ChangeKind.canRevealDefect (kind : ChangeKind) : Bool := kind == .processing || kind == .alteration

structure ProcessingDefect where
  observation : LinkedEvent
  beforeChangeEnded : Tick
  afterChangeBegan : Tick
  givesThisRightOfRescission : Evidence := .unknown
  firstAppearedDuringThisChange : Evidence := .unknown
  deriving Repr

structure Change where
  event : LinkedEvent
  kind : ChangeKind
  fromIntendedInitialUse : Evidence := .unknown
  defect : Record ProcessingDefect := {}
  creditorResponsible : Evidence := .unknown
  lossWouldOccurWithCreditor : Evidence := .unknown
  withEntitledDebtor : Evidence := .unknown
  ownCare : OwnCare := {}
  remainderReturnable : Evidence := .unknown
  deriving Repr

def Change.scope (change : Change) (s : Slice) : Guard := .all [
  s.receipt change.kind.source,
  .check "Gegenständliche Veränderung betrifft die empfangene konkrete Sache"
    (s.kind == .originalPerformance && s.received.occurrence.atTime ≤ change.event.occurrence.atTime),
  change.event.bound s.key s.asOf change.kind.label change.kind.source]

def Change.base (change : Change) (s : Slice) : Guard := .all [change.scope s,
  if change.kind == .deterioration then
    .deny (premise "Verschlechterung im bezeichneten Teil entstand durch bestimmungsgemäße Ingebrauchnahme"
      change.fromIntendedInitialUse intendedUseSource) else .top]

def Change.blocksReturn (change : Change) (s : Slice) : Guard :=
  match change.kind with
  | .consumption | .loss => change.base s
  | _ => .all [change.base s,
      .deny (premise "Verbleibender Gegenstand kann in diesem Teil rechtlich und tatsächlich zurückgegeben werden"
        change.remainderReturnable returnSource)]

def Change.exception1 (change : Change) (s : Slice) : Guard :=
  if change.kind.canRevealDefect then
    change.defect.guard "Zum Rücktritt berechtigender erstmals während des Vorgangs gezeigter Mangel"
      [hiddenDefectSource] (fun d => .all [
        d.observation.bound s.key s.asOf "Feststellung des konkreten Mangels" hiddenDefectSource,
        .check "Erstes Erscheinen des Mangels liegt in der Zeit dieser Verarbeitung oder Umgestaltung"
          (s.received.occurrence.atTime ≤ d.afterChangeBegan && d.afterChangeBegan ≤ d.observation.occurrence.atTime &&
            d.observation.occurrence.atTime ≤ d.beforeChangeEnded && d.beforeChangeEnded == change.event.occurrence.atTime),
        premise "Dieser Mangel berechtigt zum selben Rücktritt" d.givesThisRightOfRescission hiddenDefectSource,
        premise "Mangel hat sich tatsächlich erst während dieses Vorgangs gezeigt"
          d.firstAppearedDuringThisChange hiddenDefectSource])
  else .bottom

def Change.exception2 (change : Change) : Guard :=
  if change.kind.isLoss then .any [
    premise "Gläubiger hat gerade diese Verschlechterung oder diesen Untergang zu vertreten"
      change.creditorResponsible creditorLossSource,
    premise "Derselbe Schaden wäre auch beim Gläubiger eingetreten" change.lossWouldOccurWithCreditor creditorLossSource]
  else .bottom

def Change.exception3 (change : Change) (s : Slice) : Guard :=
  if change.kind.isLoss then .all [s.statutoryHolder ownCareSource,
    premise "Verschlechterung oder Untergang trat gerade beim Rücktrittsberechtigten ein"
      change.withEntitledDebtor ownCareSource,
    change.ownCare.met ownCareSource]
  else .bottom

def Change.allExceptions (change : Change) (s : Slice) : Guard :=
  .any [change.exception1 s, change.exception2, change.exception3 s]

structure Valuation where
  considerationAppliesToThisPortion : Evidence := .unknown
  allocatedCents : Option Nat := none
  loanUse : Evidence := .unknown
  lowerValueProved : Evidence := .unknown
  lowerCents : Option Nat := none
  deriving Repr

structure Enrichment where
  forThisRelease : Evidence := .unknown
  remains : Evidence := .unknown
  extent : String
  obligation : String
  deriving Repr

structure Settlement where
  returned : Record LinkedEvent := {}
  replacementPaid : Record LinkedEvent := {}
  deriving Repr

private def Settlement.checked (events : Record LinkedEvent) (s : Slice) (label source : String) : Guard :=
  events.guard label [source] (fun e => .all [e.bound s.key s.asOf label source,
    .check "Erfüllung folgt auf die Entstehung der Rückgewährpflicht"
      (max s.received.occurrence.atTime s.activation.event.atTime ≤ e.occurrence.atTime)])

def Settlement.actualReturn (f : Settlement) (s : Slice) (source : String) : Guard :=
  Settlement.checked f.returned s "Tatsächliche vollständige Rückgabe des bezeichneten Teils" source

def Settlement.actualPayment (f : Settlement) (s : Slice) (source : String) : Guard :=
  Settlement.checked f.replacementPaid s "Tatsächliche vollständige Wertersatzleistung für den Teil" source

def Settlement.actual (f : Settlement) (s : Slice) (source : String) : Guard :=
  .any [f.actualReturn s source, f.actualPayment s source]

structure ReturnCase where
  slice : Slice
  excludedByNature : Evidence := .unknown
  changes : List Change := []
  changesComplete : Evidence := .unknown
  valuation : Valuation := {}
  enrichment : Option Enrichment := none
  settlement : Settlement := {}
  deriving Repr

def ReturnCase.nature (f : ReturnCase) : Guard := .all [f.slice.receipt natureSource,
  premise "Rückgewähr oder Herausgabe im bezeichneten Umfang nach der Natur des Erlangten ausgeschlossen"
    f.excludedByNature natureSource]

def ReturnCase.otherChange (f : ReturnCase) : Guard :=
  premise "Weitere Wertersatzgründe aus der Sachgeschichte im bezeichneten Teilumfang"
    (absentEvidence f.changesComplete) dispositionSource

def ReturnCase.barriers (f : ReturnCase) : Guard :=
  .any (f.nature :: f.otherChange :: f.changes.map (·.blocksReturn f.slice))

def ReturnCase.inKind (f : ReturnCase) : Guard :=
  .all [f.slice.receipt (if f.slice.kind == .originalPerformance then returnSource else drawnSource), .deny f.barriers]

def ReturnCase.effectiveValue (f : ReturnCase) : Guard :=
  .any (f.nature :: f.otherChange :: f.changes.map (fun change =>
    .all [change.base f.slice, .deny (change.allExceptions f.slice)]))

def ReturnCase.exception12 (f : ReturnCase) : Guard :=
  .any (f.otherChange :: f.changes.map (fun change =>
    .all [change.base f.slice, .any [change.exception1 f.slice, change.exception2]]))

def ReturnCase.exceptionAny (f : ReturnCase) : Guard :=
  .any (f.otherChange :: f.changes.map (fun change => .all [change.base f.slice, change.allExceptions f.slice]))

def ReturnCase.baseRules (f : ReturnCase) : List (Branch String) :=
  let s := f.slice
  let (source, id, result) := if s.kind == .originalPerformance then
    (returnSource, "return-actually-received-performance", "Die tatsächlich empfangene Vertragsleistung ist im geprüften Teil zurückzugewähren.")
    else (drawnSource, "surrender-concretely-drawn-use", "Die tatsächlich gezogene Nutzung ist im geprüften Teil herauszugeben.")
  [finding id [source] s.key.debt result f.inKind,
   finding "return-physically-and-legally-available-remainder" [source, lossSource, dispositionSource] s.key.debt
    "Der trotz der belegten Zustandsänderung rechtlich und tatsächlich rückgabefähige Gegenstand bleibt zurückzugewähren. Eine ersatzfähige Wertminderung wird gesondert geprüft."
    (.all [f.inKind, .any (f.changes.map (fun change => .all [change.base s,
      premise "Verbleibender Gegenstand kann in diesem Teil rechtlich und tatsächlich zurückgegeben werden"
        change.remainderReturnable returnSource]))]),
   finding "value-compensation-instead-of-in-kind-performance" [natureSource, dispositionSource, lossSource] s.key.debt
    "Im ersatzfähigen Teilumfang ist Wertersatz geschuldet. Die Rückgabe eines verbleibenden Gegenstands wird gesondert beurteilt."
    (.all [s.receipt source, f.effectiveValue]),
   finding "value-based-on-nature-of-benefit" [natureSource] s.key.debt
    "Die Natur der empfangenen Leistung oder Nutzung schließt Herausgabe in Natur in diesem Teil aus."
    f.nature] ++
  f.changes.zipIdx.flatMap fun (change, index) =>
    let tag := s!"{change.kind.id}-{index}"
    let circumstances := change.base s
    let time := some change.event.occurrence.atTime
    let scope := s.key.debt
    [finding ("value-candidate-" ++ tag) [change.kind.source] scope
        s!"{change.kind.label} eröffnet den Wertersatz im bezeichneten Teilumfang. Die Ausnahmen sind gesondert prüfbar."
        circumstances time,
     finding ("value-ground-operative-" ++ tag) [change.kind.source, hiddenDefectSource, creditorLossSource, ownCareSource] scope
        s!"Der Wertersatzgrund {change.kind.label} wirkt für den bezeichneten Teilumfang."
        (.all [circumstances, .deny (change.allExceptions s)]) time] ++
    (if change.kind.canRevealDefect then [
      finding ("value-excepted-late-defect-" ++ tag) [hiddenDefectSource] scope
        "Der erstmals während dieser Verarbeitung oder Umgestaltung gezeigte Grundmangel verdrängt den Wertersatz in diesem Teil."
        (.all [circumstances, change.exception1 s]) time] else []) ++
    (if change.kind.isLoss then [
      finding ("value-excepted-creditor-loss-" ++ tag) [creditorLossSource] scope
        "Verantwortlichkeit des Gläubigers oder derselbe Schaden beim Gläubiger schließen Wertersatz insoweit aus."
        (.all [circumstances, change.exception2]) time,
      finding ("value-excepted-statutory-holder-care-" ++ tag) [ownCareSource, grossNegligenceSource] scope
        "Der Verlust beim gesetzlich Rücktrittsberechtigten trotz beachteter eigener Sorgfalt schließt den Wertersatz insoweit aus."
        (.all [circumstances, change.exception3 s]) time] else []) ++
    (if change.kind == .deterioration then [
      finding ("value-wear-from-intended-initial-use-" ++ tag) [intendedUseSource] scope
        "Durch bestimmungsgemäße Ingebrauchnahme entstandene Verschlechterung bleibt bei der Wertersatzpflicht außer Betracht."
        (.all [change.scope s, premise "Genau diese Verschlechterung beruht auf bestimmungsgemäßer Ingebrauchnahme"
          change.fromIntendedInitialUse intendedUseSource]) time] else [])

def ReturnCase.enrichmentDue (f : ReturnCase) : Guard := .all [f.slice.receipt enrichmentSource,
  f.exceptionAny, .deny f.effectiveValue,
  match f.enrichment with
  | none => premise "Verbleibende Bereicherung nach festgestellter Ausnahme" .unknown enrichmentSource
  | some e => .all [
      .check "Herauszugebender Vorteil und Pflicht sind im maßgeblichen Umfang bezeichnet"
        (!e.extent.isEmpty && !e.obligation.isEmpty && e.obligation != f.slice.key.debt),
      premise "Vorteil betrifft gerade den von der Wertersatzpflicht befreiten Teil" e.forThisRelease enrichmentSource,
      premise "Bereicherung verbleibt tatsächlich im bezeichneten Umfang" e.remains enrichmentSource]]

def ReturnCase.valuationRules (f : ReturnCase) : List (Branch String) :=
  let c := f.slice
  let v := f.valuation
  let applies := Guard.all [c.receipt considerationSource, f.effectiveValue,
    premise "Die Vertragsgegenleistung ist für die Berechnung dieses Teils vereinbart und zugeordnet"
      v.considerationAppliesToThisPortion considerationSource]
  let lowerTest := Guard.all [
    .check "Gebrauchsvorteil des Darlehens betrifft eine tatsächlich gezogene Nutzung" (c.kind == .actualUse),
    premise "Bewertete Nutzung ist der Gebrauchsvorteil gerade eines Darlehens" v.loanUse loanSource,
    premise "Der niedrigere Gebrauchsvorteil ist sachlich und rechtlich nachgewiesen" v.lowerValueProved loanSource,
    match v.allocatedCents, v.lowerCents with
    | some agreed, some lower => .check "Nachgewiesener Gebrauchsvorteil ist niedriger als der zugerechnete Betrag" (lower < agreed)
    | _, _ => premise "Beträge der Vertragsgegenleistung und des niedrigeren Gebrauchsvorteils" .unknown loanSource]
  let value := match v.allocatedCents with
    | some amount => s!"Vereinbarte und für diesen Teil zugeordnete Berechnungsgrundlage ist {amount} Cent."
    | none => "Vereinbarte Gegenleistung für diesen Teil ist als Berechnungsgrundlage maßgeblich."
  let lower := match v.lowerCents with
    | some amount => s!"Nachgewiesener niedrigerer Darlehensgebrauchsvorteil von {amount} Cent ist maßgeblich."
    | none => "Nachgewiesener niedrigerer Darlehensgebrauchsvorteil ist maßgeblich."
  let enrichment := match f.enrichment with
    | none => "Verbleibende Bereicherung im einschlägigen Teilumfang ist herauszugeben."
    | some e => s!"Verbleibende Bereicherung {e.extent} in diesem Teil ist herauszugeben."
  [finding "contractual-consideration-basis" [considerationSource] c.key.debt value (.all [applies, .deny lowerTest]),
   finding "proved-lower-loan-use-sets-value" [loanSource] c.key.debt lower (.all [applies, lowerTest]),
   finding "surrender-remaining-enrichment" [enrichmentSource] (f.enrichment.map (·.obligation) |>.getD c.key.debt) enrichment
      f.enrichmentDue]

def ReturnCase.rules (f : ReturnCase) : List (Branch String) := f.baseRules ++ f.valuationRules

structure ReturnBreach where
  key : SliceKey
  snapshot : PerformanceBreach.Facts
  isBreachOfThisInKindDuty : Evidence := .unknown
  deriving Repr

def returnBreachRules (s : Slice) (b : ReturnBreach) : List (Branch String) :=
  let f := b.snapshot
  let bound := Guard.all [s.receipt breachSource,
    .check "§§ 280 bis 283-Akte betrifft dieselbe Pflicht aus § 346 Abs. 1 und dieselben Parteien"
      (b.key == s.key && f.obligation == s.key.debt && f.debtor == s.key.debtor && f.creditor == s.key.creditor &&
        f.aroseAt == s.activation.event.atTime && f.asOf == s.asOf),
    premise "Gerade diese Pflicht aus § 346 Abs. 1 bestand im geprüften Umfang beim behaupteten Verstoß"
      b.isBreachOfThisInKindDuty breachSource,
    match f.breachAt with
    | none => premise "Zeitpunkt der Verletzung dieser Rückgewähr- oder Herausgabepflicht" .unknown breachSource
    | some t => .check "Pflichtverletzung liegt ab wirksamem Rücktritt und Erwerb des betroffenen Vorteils bis zur Bewertung"
        (s.activation.event.atTime ≤ t && s.received.occurrence.atTime ≤ t && t ≤ s.asOf)]
  (f.damageRules.filter fun branch => match branch.outcome with
    | .alongside | .delayDamage | .inLieu _ _ => true
    | _ => false).map fun branch =>
    finding ("restitution-breach-" ++ branch.id) (breachSource :: branch.sources) s.key.debt
      branch.outcome.render (.all [bound, branch.guard]) f.breachAt

structure UnusedBenefit where
  key : SliceKey
  compensationDuty : String
  identifiedUse : String
  periodEnds : Tick
  useWasDrawn : Evidence := .unknown
  obtainable : Evidence := .unknown
  ordinarilyRequired : Evidence := .unknown
  diligence : OwnCare := {}
  deriving Repr

structure OmittedUseCase where
  subject : Slice
  use : UnusedBenefit
  deriving Repr

def OmittedUseCase.settings (f : OmittedUseCase) : Guard := .all [f.subject.receipt omittedUseSource,
  .check "Geprüfte Gebrauchsmöglichkeit gehört zum bezeichneten Gegenstand und Nutzungszeitraum"
    (!f.use.identifiedUse.isEmpty && !f.use.compensationDuty.isEmpty && f.use.key == f.subject.key && f.subject.kind == .originalPerformance &&
      f.subject.received.occurrence.atTime ≤ f.use.periodEnds && f.use.periodEnds ≤ f.subject.asOf),
  .deny (premise "Gerade die bezeichnete Nutzung wurde gezogen" f.use.useWasDrawn omittedUseSource),
  premise "Nutzung hätte aus diesem Gegenstand im bezeichneten Zeitraum gezogen werden können" f.use.obtainable omittedUseSource,
  premise "Ordnungsmäßige Wirtschaft hätte diese Nutzung erfordert" f.use.ordinarilyRequired omittedUseSource]

def OmittedUseCase.liability (f : OmittedUseCase) : Guard :=
  let privileged := f.subject.statutoryHolder privilegedUseSource
  .all [f.settings, .any [.deny privileged, .all [privileged, .deny (f.use.diligence.met privilegedUseSource)]]]

def OmittedUseCase.rules (f : OmittedUseCase) : List (Branch String) :=
  let duty := f.use.compensationDuty
  let privileged := f.subject.statutoryHolder privilegedUseSource
  [finding "value-for-obtainable-but-undrawn-use" [omittedUseSource, privilegedUseSource, grossNegligenceSource] duty
      s!"Wertersatz für die nach dem einschlägigen Maßstab rechtswidrig nicht gezogene Nutzung {f.use.identifiedUse} ist geschuldet."
      f.liability (some f.use.periodEnds),
   finding "own-care-bars-omitted-use-compensation" [privilegedUseSource, grossNegligenceSource] duty
      "Die Sorgfalt in eigenen Angelegenheiten schließt im bezeichneten Teil den Wertersatz für nicht gezogene Nutzungen aus."
      (.all [f.settings, privileged, f.use.diligence.met privilegedUseSource]) (some f.use.periodEnds)]


structure Expense where
  occurrence : LinkedEvent
  reimbursementDuty : String
  necessaryUseOnObject : Evidence := .unknown
  reachedCreditorEnrichment : Evidence := .unknown
  expenditureCents : Option Nat := none
  creditorEnrichmentCents : Option Nat := none
  amountsLegallyVerified : Evidence := .unknown
  deriving Repr

structure ExpenseCase where
  restitution : ReturnCase
  settlement : Settlement := {}
  expense : Expense
  deriving Repr

def ExpenseCase.qualifies (f : ExpenseCase) (source : String) : Guard :=
  let r := f.restitution
  let s := r.slice
  .all [s.receipt source,
    .check "Aufwendungsanspruch ist bezeichnet und auf die tatsächlich empfangene Sache bezogen"
      (!f.expense.reimbursementDuty.isEmpty && s.kind == .originalPerformance),
    f.expense.occurrence.bound s.key s.asOf "Aufwendung oder Verwendung auf den betreffenden Gegenstand" source,
    .check "Aufwendung liegt frühestens beim Erwerb dieses Gegenstands"
      (s.received.occurrence.atTime ≤ f.expense.occurrence.occurrence.atTime),
    .any [f.settlement.actual s source, .all [r.exception12, .deny r.effectiveValue]]]

def ExpenseCase.necessary (f : ExpenseCase) : Guard := .all [f.qualifies necessaryExpenseSource,
  premise "Aufwendung ist eine notwendige Verwendung auf genau diesen Gegenstand" f.expense.necessaryUseOnObject necessaryExpenseSource]

def ExpenseCase.other (f : ExpenseCase) : Guard := .all [f.qualifies otherExpenseSource,
  .deny (premise "Aufwendung ist als eine notwendige Verwendung eingeordnet" f.expense.necessaryUseOnObject otherExpenseSource),
  premise "Gerade diese Aufwendung bereichert den Rückgewährgläubiger im bezeichneten Umfang"
    f.expense.reachedCreditorEnrichment otherExpenseSource]

def cappedExpense (spent benefit : Nat) : Nat := min spent benefit

theorem cappedExpenseWithinBothAmounts (spent benefit : Nat) :
    cappedExpense spent benefit ≤ spent ∧ cappedExpense spent benefit ≤ benefit :=
  ⟨Nat.min_le_left spent benefit, Nat.min_le_right spent benefit⟩

def ExpenseCase.rules (f : ExpenseCase) : List (Branch String) :=
  let duty := f.expense.reimbursementDuty
  let quantification : String × Guard := match f.expense.expenditureCents, f.expense.creditorEnrichmentCents with
    | some spent, some benefit =>
      (s!"Der nachträglich belegte Ersatz für andere Aufwendungen beträgt {cappedExpense spent benefit} Cent.",
        .all [premise "Ausgabe und Bereicherung sind für diese Aufwendung rechtlich beziffert"
          f.expense.amountsLegallyVerified otherExpenseSource,
          .check "Die bezeugten Aufwendungen und Bereicherung sind positiv" (0 < spent && 0 < benefit)])
    | _, _ => ("Der konkrete Ersatzbetrag richtet sich nach dem Umfang der Bereicherung.",
      premise "Belegte Beträge für Ausgabe und Bereicherung" .unknown otherExpenseSource)
  [finding "reimburse-necessary-expenditure" [necessaryExpenseSource] duty
      "Der Rückgewährgläubiger hat die notwendigen Verwendungen zu ersetzen."
      f.necessary,
   finding "reimburse-other-enriching-expenditure" [otherExpenseSource] duty
      "Andere Aufwendungen sind insoweit zu ersetzen, als sie den Rückgewährgläubiger bereichern."
      f.other,
   finding "quantified-enriching-expenditure" [otherExpenseSource] duty quantification.1
      (.all [f.other, quantification.2])]

inductive ReturnDuty where
  | returnOrSubstitute (f : ReturnCase)
  | omittedUse (f : OmittedUseCase)
  | remainingEnrichment (f : ReturnCase)
  | expenseReimbursement (f : ExpenseCase)
  deriving Repr

def ReturnDuty.slice : ReturnDuty → Slice
  | .returnOrSubstitute f => f.slice
  | .omittedUse f => f.subject
  | .remainingEnrichment f => f.slice
  | .expenseReimbursement f => f.restitution.slice

/-- Bei § 347 Abs. 2 liegt die Schuld der Aufwendungsersatzleistung auf der
    Gegenseite der ursprünglichen Rückgewähr- oder Wertersatzpflicht. -/
def ReturnDuty.direction (d : ReturnDuty) : String × String :=
  let key := d.slice.key
  match d with
  | .expenseReimbursement _ => (key.creditor, key.debtor)
  | _ => (key.debtor, key.creditor)

def ReturnDuty.owed : ReturnDuty → Guard
  | .returnOrSubstitute f => .all [f.slice.receipt concurrentSource, .any [f.inKind, f.effectiveValue]]
  | .omittedUse f => f.liability
  | .remainingEnrichment f => f.enrichmentDue
  | .expenseReimbursement f => .any [f.necessary, f.other]

def ReturnDuty.id : ReturnDuty → String
  | .returnOrSubstitute f => f.slice.key.debt
  | .omittedUse f => f.use.compensationDuty
  | .remainingEnrichment f => f.enrichment.map (·.obligation) |>.getD ""
  | .expenseReimbursement f => f.expense.reimbursementDuty

structure ReciprocalPair where
  left : ReturnDuty
  right : ReturnDuty
  reciprocityInThisPart : Evidence := .unknown
  leftStillOutstanding : Evidence := .unknown
  rightStillOutstanding : Evidence := .unknown
  correspondingReview : Option ReciprocalDefences.Facts := none
  deriving Repr

private def ReturnDuty.settlementRecords : ReturnDuty → List (Slice × Settlement)
  | .returnOrSubstitute f | .remainingEnrichment f => [(f.slice, f.settlement)]
  | .expenseReimbursement f => [(f.restitution.slice, f.settlement), (f.restitution.slice, f.restitution.settlement)]
  | .omittedUse _ => []

def ReciprocalPair.discharged (f : ReciprocalPair) (duty : ReturnDuty) : Guard :=
  match duty with
  | .returnOrSubstitute r =>
    let records := (f.left.settlementRecords ++ f.right.settlementRecords).filterMap (fun (s, settlement) =>
      if s.key == r.slice.key && s.asOf == r.slice.asOf then some settlement else none)
    let returned := Guard.any (records.map (fun entry => entry.actualReturn r.slice concurrentSource))
    let paid := Guard.any (records.map (fun entry => entry.actualPayment r.slice concurrentSource))
    .all [duty.owed, .any [.deny r.inKind, returned], .any [.deny r.effectiveValue, paid]]
  | _ => premise "Eigenständiger Tilgungsbeleg für die sonstige Rücktrittspflicht"
      .unknown concurrentSource

def ReciprocalPair.outstanding (f : ReciprocalPair) (duty : ReturnDuty) (claimed : Evidence) : Guard :=
  let discharged := f.discharged duty
  if discharged.established then
    if claimed == .yes || claimed == .disputed then
      premise s!"Behaupteter Fortbestand von {duty.id} widerspricht der vollständig bezeugten Erfüllung"
        .disputed concurrentSource
    else Guard.deny discharged
  else premise s!"Die Pflicht {duty.id} ist im bezeichneten Umfang noch zu erfüllen" claimed concurrentSource

def ReciprocalPair.concurrency (f : ReciprocalPair) : Guard :=
  let left := f.left.slice
  let right := f.right.slice
  .all [f.left.owed, f.right.owed,
    .check "Gegensätzliche Leistungsrichtungen aus demselben Rücktritt bei gleicher Bewertung"
      (left.key.agreement == right.key.agreement && left.activation.event.atTime == right.activation.event.atTime &&
        left.activation.event.name == right.activation.event.name && left.activation.rightBasis == right.activation.rightBasis && left.asOf == right.asOf && f.left.direction.1 == f.right.direction.2 && f.left.direction.2 == f.right.direction.1),
    .check "Rechte und Pflichten der beiden Seiten sind einzeln bezeichnet"
      (!f.left.id.isEmpty && !f.right.id.isEmpty && f.left.id != f.right.id),
    premise "Gerade diese Pflichten sind im rechtlich bestimmten Teil Zug um Zug aufeinander bezogen"
      f.reciprocityInThisPart concurrentSource,
    f.outstanding f.left f.leftStillOutstanding,
    f.outstanding f.right f.rightStillOutstanding]

def ReciprocalPair.correspondingRules (f : ReciprocalPair) : List (Branch String) :=
  let left := f.left.slice
  match f.correspondingReview with
  | none => []
  | some review =>
    let c := review.context
    let tied := Guard.all [f.concurrency,
      .check "Anschlussakte bezeichnet dieselben wechselseitigen Pflichten, Parteien und Zeitpunkte des Rückgewährverhältnisses"
        (c.contract == left.key.agreement.contract && c.debtor == f.left.direction.1 && c.other == f.left.direction.2 &&
          c.own == f.left.id && c.counterperformance == f.right.id && c.asOf == left.asOf &&
          c.formed.atTime == left.activation.event.atTime)]
    (review.refusalRules ++ review.procedureRules).map (fun b =>
      finding ("rescission-corresponding-" ++ b.id) (concurrentAnalogy :: b.sources)
        b.subject (ReciprocalDefences.Effect.render b.outcome) (.all [tied, b.guard]) b.eventAt)

def ReciprocalPair.rules (f : ReciprocalPair) : List (Branch String) :=
  [finding "return-duties-performed-concurrently" [concurrentSource] f.left.slice.key.agreement.contract
    "Die beiden nachgewiesenen Rückgewährpflichten sind Zug um Zug zu erfüllen."
    f.concurrency,
   finding "sections-320-and-322-apply-correspondingly" [concurrentAnalogy] f.left.slice.key.agreement.contract
    "§§ 320 und 322 sind für dieses Rückgewährverhältnis entsprechend anzuwenden."
    f.concurrency] ++ f.correspondingRules


namespace Examples

open PerformanceBreach.Examples (absentRecord recorded occurred)

def agreement : AgreementKey := ⟨"Vertrag K", "Rücktritt im bezeichneten Gesamtumfang", "Käufer A", "Verkäufer B"⟩

def withdrawal : Activation := ⟨agreement, occurred "Wirksam ausgeübter Rücktritt" 30, .statutory, .yes, .yes, .yes⟩

def itemKey : SliceKey := ⟨agreement, "Rückgabe der Maschine", "Maschine M", "Gegenstand ganz", agreement.withdrawingParty, agreement.otherParty⟩

def priceKey : SliceKey := ⟨agreement, "Erstattung des Kaufpreises", "Geldsumme", "Kaufpreis K insgesamt", agreement.otherParty, agreement.withdrawingParty⟩

private def dated (key : SliceKey) (label : String) (time : Tick) : LinkedEvent :=
  ⟨key, occurred label time, .yes⟩

def itemAt (name : String) (time : Tick) : LinkedEvent := dated itemKey name time

def item : Slice := ⟨withdrawal, itemKey, 60, itemAt "Maschine vom Käufer tatsächlich empfangen" 10, .originalPerformance, .yes⟩

def price : Slice := ⟨withdrawal, priceKey, 60, dated priceKey "Preis vom Verkäufer tatsächlich empfangen" 11, .originalPerformance, .yes⟩

def returnItem : ReturnCase := { slice := item, excludedByNature := .no, changesComplete := .yes }

def returnPrice : ReturnCase := { returnItem with slice := price }

def usageKey : SliceKey := { itemKey with debt := "Herausgabe des Mietertrags", extent := "Gezogener Mietertrag bei t20" }

def actuallyDrawn : ReturnCase := { returnItem with
  slice := ⟨withdrawal, usageKey, 60, dated usageKey "Nutzung tatsächlich gezogen" 20, .actualUse, .yes⟩ }

def loanUse : ReturnCase :=
  let agreement : AgreementKey := ⟨"Darlehen D", "Rücktritt im geprüften Umfang", "Darlehensnehmer N", "Darlehensgeber G"⟩
  let key : SliceKey := ⟨agreement, "Ausgleich des Darlehensgebrauchs", "Ausgezahltes Darlehen", "Gebrauch bis t25",
    agreement.withdrawingParty, agreement.otherParty⟩
  let activation := { withdrawal with key := agreement, rightBasis := .contractual }
  { actuallyDrawn with
    slice := ⟨activation, key, 60, dated key "Gebrauchsvorteil des ausgezahlten Darlehens tatsächlich gezogen" 25, .actualUse, .yes⟩
    excludedByNature := .yes
    valuation := ⟨.yes, some 9000, .yes, .yes, some 6500⟩ }

def changeAt (kind : ChangeKind) (time : Tick) : Change := {
  event := itemAt kind.label time
  kind
  fromIntendedInitialUse := .no
  defect := absentRecord
  creditorResponsible := .no
  lossWouldOccurWithCreditor := .no
  withEntitledDebtor := .no
  ownCare := ⟨.no, .no⟩ }

def causedWear : Change := { changeAt .deterioration 21 with fromIntendedInitialUse := .yes }

def hiddenDuringProcessing : ProcessingDefect := ⟨itemAt "Mangel zeigt sich erstmals" 22, 25, 16, .yes, .yes⟩

def processed : Change := { changeAt .processing 25 with defect := recorded hiddenDuringProcessing }

def damageAtHolder : Change := { changeAt .loss 26 with withEntitledDebtor := .yes, ownCare := ⟨.yes, .no⟩ }

def compensableLoss : ReturnCase := {
  returnItem with
  changes := [changeAt .deterioration 25]
  valuation := ⟨.yes, some 40000, .no, .no, none⟩ }

def forChange (change : Change) : ReturnCase := { returnItem with changes := [change] }

def remainder : Enrichment := ⟨.yes, .yes, "tatsächlich verbliebener Schrottwert im bezeichneten Anteil",
  "Herausgabe des im Teil verbliebenen Vorteils"⟩

def protectedLoss : ReturnCase := { forChange damageAtHolder with enrichment := some remainder }

def returnViolation : ReturnBreach := {
  key := itemKey
  snapshot := { PerformanceBreach.Examples.standard with
    obligation := itemKey.debt
    creditor := itemKey.creditor
    debtor := itemKey.debtor
    aroseAt := 30
    asOf := 60
    breachAt := some 35
    due := ⟨some 30, .yes, .yes⟩
    loss := { PerformanceBreach.Examples.loss .alongside with observedAt := some 40 } }
  isBreachOfThisInKindDuty := .yes }

def omitted : OmittedUseCase := ⟨item, ⟨itemKey, "Wertersatz nicht gezogener Nutzung U", "Nicht erzielter Nutzungsbetrag U", 24,
  .no, .yes, .yes, ⟨.no, .no⟩⟩⟩

def necessary : Expense := ⟨itemAt "Notwendige Reparatur der empfangenen Maschine" 18, "Ersatzanspruch wegen Reparatur R",
  .yes, .unknown, some 6000, none, .unknown⟩

def enriching : Expense := ⟨itemAt "Andere tatsächlich werterhöhende Aufwendung" 20, "Ersatzanspruch wegen anderer Aufwendung O",
  .no, .yes, some 8500, some 6200, .yes⟩

def withReturn : Settlement := ⟨recorded (itemAt "Maschine tatsächlich zurückgegeben" 47), absentRecord⟩

def paidValue : Settlement := ⟨absentRecord, recorded (itemAt "Wertersatz tatsächlich gezahlt" 49)⟩

def unsettled : Settlement := ⟨absentRecord, absentRecord⟩

def repairs : ExpenseCase := ⟨returnItem, withReturn, necessary⟩

def partlyEnriching : ExpenseCase := ⟨returnItem, withReturn, enriching⟩

def exchange : ReciprocalPair := ⟨.returnOrSubstitute returnItem, .returnOrSubstitute returnPrice, .yes, .yes, .yes, none⟩

def corresponding : ReciprocalDefences.Facts := {
  ReciprocalDefences.Examples.base with
  context := ⟨agreement.contract, itemKey.debtor, itemKey.creditor, itemKey.debt, priceKey.debt,
    withdrawal.event, item.asOf, .yes, .yes, .yes, .yes, .together⟩
  refusal := ⟨itemKey.extent, itemKey.creditor, [itemKey.creditor], .yes, .yes, .yes, .no⟩
  lawsuit := recorded ⟨"Klage Z", agreement.contract, itemKey.creditor, itemKey.debtor, itemKey.debt,
    occurred "Klage auf Rückgewähr erhoben" 50, .yes, .yes, .yes, .no⟩
  invocation := recorded ⟨occurred "Einrede hinsichtlich Kaufpreisrückzahlung erhoben" 52,
    "Klage Z", itemKey.debtor, priceKey.debt, itemKey.extent, .yes⟩ }

def linkedExchange : ReciprocalPair := { exchange with correspondingReview := some corresponding }

def status (rules : List (Branch String)) (id : String) : Option Evidence :=
  (rules.find? (·.id == id)).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

set_option maxHeartbeats 3200000

theorem actualReceiptAndEffectiveWithdrawalAreIndependent :
    status returnItem.rules "return-actually-received-performance" = some .yes ∧
    status ({ returnItem with slice := { item with objectWasReceived := .no } } : ReturnCase).rules
      "return-actually-received-performance" = some .no ∧
    status ({ returnItem with slice := { item with activation := { withdrawal with exerciseLegallyEffective := .unknown } } } : ReturnCase).rules
      "return-actually-received-performance" = some .unknown ∧
    status actuallyDrawn.rules "surrender-concretely-drawn-use" = some .yes ∧
    status loanUse.rules "value-based-on-nature-of-benefit" = some .yes := by decide

theorem intendedUseDoesNotBecomeAValueGround :
    status (forChange causedWear).rules "value-wear-from-intended-initial-use-deterioration-0" = some .yes ∧
    status (forChange causedWear).rules "value-compensation-instead-of-in-kind-performance" = some .no ∧
    status (forChange causedWear).rules "return-actually-received-performance" = some .yes ∧
    status ({ compensableLoss with changes := [changeAt .deterioration 25] } : ReturnCase).rules
      "value-compensation-instead-of-in-kind-performance" = some .yes ∧
    status (forChange (changeAt .consumption 28)).rules "value-ground-operative-consumption-0" = some .yes ∧
    status (forChange (changeAt .disposal 28)).rules "value-ground-operative-disposal-0" = some .yes ∧
    status (forChange (changeAt .encumbrance 28)).rules "value-ground-operative-encumbrance-0" = some .yes ∧
    status (forChange (changeAt .alteration 28)).rules "value-ground-operative-alteration-0" = some .yes := by decide

theorem eachValueExceptionKeepsItsOwnScope :
    status (forChange processed).rules "value-excepted-late-defect-processing-0" = some .yes ∧
    status ({ returnItem with changes := [processed, changeAt .encumbrance 29] } : ReturnCase).rules
      "value-compensation-instead-of-in-kind-performance" = some .yes ∧
    status (forChange { processed with defect := recorded { hiddenDuringProcessing with
      observation := itemAt "Mangel vor dieser Verarbeitung" 14 } }).rules "value-excepted-late-defect-processing-0" = some .no ∧
    status (forChange { changeAt .loss 25 with creditorResponsible := .yes }).rules "value-excepted-creditor-loss-loss-0" = some .yes ∧
    status (forChange { changeAt .loss 25 with lossWouldOccurWithCreditor := .yes }).rules "value-excepted-creditor-loss-loss-0" = some .yes ∧
    status protectedLoss.rules "value-excepted-statutory-holder-care-loss-0" = some .yes ∧
    status ({ protectedLoss with slice := { item with activation := { withdrawal with rightBasis := .contractual } } } : ReturnCase).rules
      "value-compensation-instead-of-in-kind-performance" = some .yes ∧
    status (forChange { damageAtHolder with ownCare := ⟨.yes, .yes⟩ }).rules
      "value-compensation-instead-of-in-kind-performance" = some .yes ∧
    status protectedLoss.rules "surrender-remaining-enrichment" = some .yes := by decide

def damagedAndReturnable : ReturnCase :=
  { compensableLoss with changes := [{ changeAt .deterioration 25 with remainderReturnable := .yes }] }

def damagedButCreditorResponsible : ReturnCase :=
  { damagedAndReturnable with changes := [{ changeAt .deterioration 25 with
    remainderReturnable := .yes, creditorResponsible := .yes }] }

theorem returnedRemainderAndValueLossAreDifferent :
    status damagedAndReturnable.rules "return-physically-and-legally-available-remainder" = some .yes ∧
    status damagedAndReturnable.rules "value-compensation-instead-of-in-kind-performance" = some .yes ∧
    status damagedButCreditorResponsible.rules "return-actually-received-performance" = some .yes ∧
    status damagedButCreditorResponsible.rules "value-compensation-instead-of-in-kind-performance" = some .no ∧
    status compensableLoss.rules "return-actually-received-performance" = some .unknown := by decide

theorem considerationAndProvedLowerLoanValueAreDistinct :
    status compensableLoss.rules "contractual-consideration-basis" = some .yes ∧
    status loanUse.rules "contractual-consideration-basis" = some .no ∧
    status loanUse.rules "proved-lower-loan-use-sets-value" = some .yes ∧
    status ({ loanUse with valuation := { loanUse.valuation with lowerValueProved := .unknown } } : ReturnCase).rules
      "proved-lower-loan-use-sets-value" = some .unknown ∧
    status ({ loanUse with valuation := { loanUse.valuation with lowerCents := some 9100 } } : ReturnCase).rules
      "contractual-consideration-basis" = some .yes := by decide

theorem damageLinkRequiresBreachOfTheActualPostWithdrawalDuty :
    status (returnBreachRules item returnViolation) "restitution-breach-damage-alongside" = some .yes ∧
    status (returnBreachRules item { returnViolation with snapshot := { returnViolation.snapshot with breachAt := some 28 } })
      "restitution-breach-damage-alongside" = some .no ∧
    status (returnBreachRules item { returnViolation with snapshot := { returnViolation.snapshot with obligation := "Fremde Rückgabepflicht" } })
      "restitution-breach-damage-alongside" = some .no ∧
    status (returnBreachRules item { returnViolation with isBreachOfThisInKindDuty := .unknown })
      "restitution-breach-damage-alongside" = some .unknown := by decide

theorem omittedYieldUsesPossibilityAndTheSpecificStandardOfCare :
    status omitted.rules "value-for-obtainable-but-undrawn-use" = some .yes ∧
    status ({ omitted with use := { omitted.use with useWasDrawn := .yes } } : OmittedUseCase).rules
      "value-for-obtainable-but-undrawn-use" = some .no ∧
    status ({ omitted with use := { omitted.use with obtainable := .unknown } } : OmittedUseCase).rules
      "value-for-obtainable-but-undrawn-use" = some .unknown ∧
    status ({ omitted with use := { omitted.use with diligence := ⟨.yes, .no⟩ } } : OmittedUseCase).rules
      "own-care-bars-omitted-use-compensation" = some .yes ∧
    status ({ omitted with use := { omitted.use with diligence := ⟨.yes, .yes⟩ } } : OmittedUseCase).rules
      "value-for-obtainable-but-undrawn-use" = some .yes ∧
    status ({ omitted with
      subject := { item with activation := { withdrawal with rightBasis := .contractual } }
      use := { omitted.use with diligence := ⟨.yes, .no⟩ } } : OmittedUseCase).rules
      "value-for-obtainable-but-undrawn-use" = some .yes := by decide

theorem expensesNeedActualSettlementOrOneOfTwoListedExceptions :
    status repairs.rules "reimburse-necessary-expenditure" = some .yes ∧
    status ({ repairs with settlement := unsettled } : ExpenseCase).rules "reimburse-necessary-expenditure" = some .no ∧
    status ({ repairs with settlement := paidValue, restitution := compensableLoss } : ExpenseCase).rules
      "reimburse-necessary-expenditure" = some .yes ∧
    status ({ repairs with settlement := unsettled, restitution := forChange processed } : ExpenseCase).rules
      "reimburse-necessary-expenditure" = some .yes ∧
    status ({ repairs with settlement := unsettled, restitution := forChange { changeAt .loss 25 with creditorResponsible := .yes } } : ExpenseCase).rules
      "reimburse-necessary-expenditure" = some .yes ∧
    status ({ repairs with settlement := unsettled, restitution := protectedLoss } : ExpenseCase).rules
      "reimburse-necessary-expenditure" = some .no ∧
    status partlyEnriching.rules "quantified-enriching-expenditure" = some .yes ∧
    cappedExpense 8500 6200 = 6200 := by decide

theorem concurrentDutiesDoNotCreateEnforcementOrSubstituteForeignObligations :
    status exchange.rules "return-duties-performed-concurrently" = some .yes ∧
    status linkedExchange.rules "rescission-corresponding-withhold-under-320" = some .yes ∧
    status linkedExchange.rules "rescission-corresponding-concurrent-judgment" = some .yes ∧
    status linkedExchange.rules "rescission-corresponding-enforcement-procedures-proven" = some .no ∧
    status ({ linkedExchange with correspondingReview := some { corresponding with
      context := { corresponding.context with counterperformance := "Fremde Gegenleistung" } } } : ReciprocalPair).rules
      "rescission-corresponding-withhold-under-320" = some .no ∧
    status ({ exchange with right := .returnOrSubstitute { returnPrice with slice := { price with objectWasReceived := .no } } } : ReciprocalPair).rules
      "return-duties-performed-concurrently" = some .no := by decide

def provenReturnAndClaimedOutstanding : ReciprocalPair := { exchange with right := .expenseReimbursement repairs }

def returnedRemnantAndRemainingValue : ReciprocalPair := {
  exchange with
  left := .returnOrSubstitute damagedAndReturnable
  right := .expenseReimbursement { repairs with restitution := damagedAndReturnable } }

theorem matchedCompleteSettlementBarsTheClaimedConcurrentDuty :
    status provenReturnAndClaimedOutstanding.rules "return-duties-performed-concurrently" = some .unknown ∧
    status ({ provenReturnAndClaimedOutstanding with leftStillOutstanding := .no } : ReciprocalPair).rules
      "return-duties-performed-concurrently" = some .no ∧
    status returnedRemnantAndRemainingValue.rules "return-duties-performed-concurrently" = some .yes ∧
    status ({ exchange with left := .remainingEnrichment protectedLoss } : ReciprocalPair).rules
      "return-duties-performed-concurrently" = some .yes := by decide

private def demo (id description : String) (time : Tick) (rules : List (Branch String))
    (issues : List String := []) : PackageCase := ⟨"rse-" ++ id, description, rules, some time, [], issues⟩

private def returnDemo (id description : String) (f : ReturnCase) : PackageCase :=
  demo id description f.slice.asOf f.rules

private def useDemo (id description : String) (f : OmittedUseCase) : PackageCase :=
  demo id description f.subject.asOf f.rules

private def expenseDemo (id description : String) (f : ExpenseCase) : PackageCase :=
  demo id description f.restitution.slice.asOf (f.restitution.rules ++ f.rules)

private def pairDemo (id description : String) (f : ReciprocalPair) : PackageCase :=
  demo id description f.left.slice.asOf f.rules

private def breachDemo (id description : String) (f : ReturnBreach) : PackageCase :=
  demo id description item.asOf (returnBreachRules item f)

def cases : List PackageCase := [
  returnDemo "receipt-and-return" "Der Käufer hat die konkret bezeichnete Maschine im beendeten Vertragsteil tatsächlich erhalten. Die vollständige Akte belegt keinen Wertersatzgrund." returnItem,
  returnDemo "receipt-absent" "Die behauptete Vertragsleistung wurde der Partei ausdrücklich nicht zugewandt."
    { returnItem with slice := { item with objectWasReceived := .no } },
  returnDemo "withdrawal-effect-open" "Die Maschine wurde empfangen. Die Wirksamkeit des Rücktritts ist noch ungeklärt."
    { returnItem with slice := { item with activation := { withdrawal with exerciseLegallyEffective := .unknown } } },
  returnDemo "actual-use" "Der Käufer zieht einen bezeugten Mietertrag aus der Maschine. Der Nutzen ist im geprüften Umfang herausgabefähig." actuallyDrawn,
  returnDemo "naturally-nonreturnable" "Tatsächlich gezogener Gebrauch eines ausgezahlten Darlehens kann seiner Natur nach nicht herausgegeben werden." loanUse,
  returnDemo "consumption" "Der Gegenstand ist in dem bezeichneten Teil verbraucht." (forChange (changeAt .consumption 28)),
  returnDemo "sale" "Der Schuldner hat den Zugewinn im bezeichneten Teil wirksam veräußert." (forChange (changeAt .disposal 28)),
  returnDemo "charge" "Der Schuldner hat den empfangenen Gegenstand in dem bezeichneten Umfang belastet." (forChange (changeAt .encumbrance 28)),
  returnDemo "process" "Verarbeitung ist belegt. Ein zum Rücktritt berechtigender erstmals dadurch gezeigter Mangel fehlt nach vollständiger Akte."
    (forChange (changeAt .processing 25)),
  returnDemo "remodel" "Die bezeugte Umgestaltung trägt im geprüften Teil Wertersatz." (forChange (changeAt .alteration 28)),
  returnDemo "deterioration" "Verschlechterung außerhalb bestimmungsgemäßer Ingebrauchnahme. Maßgebliche vereinbarte Gegenleistung für diesen Teil ist bezeugt." compensableLoss,
  returnDemo "deterioration-returnable" "Die beschädigte Maschine ist weiterhin rückgabefähig. Die Wertminderung ist eine gesondert ersatzfähige Beeinträchtigung."
    damagedAndReturnable,
  returnDemo "deterioration-returnable-creditor-caused" "Die beschädigte Maschine ist weiterhin rückgabefähig. Für den vom Rückgewährgläubiger verursachten Verlust greift § 346 Abs. 3 Nr. 2."
    damagedButCreditorResponsible,
  returnDemo "destroyed" "Der empfangene Gegenstand ist untergegangen. Die rechtlich erhobenen Ausnahmen greifen im Modell nicht." (forChange (changeAt .loss 26)),
  returnDemo "intended-first-use" "Die Verschlechterung entstand allein durch die bestimmungsgemäße Ingebrauchnahme."
    (forChange causedWear),
  returnDemo "late-defect" "Der zum Rücktritt berechtigende Mangel wird erstmals bei t22 während der bezeichneten Verarbeitung sichtbar."
    (forChange processed),
  returnDemo "defect-before-processing" "Der Mangel war vor Beginn der Verarbeitung erstmals sichtbar."
    (forChange { processed with defect := recorded { hiddenDuringProcessing with observation := itemAt "Mangel vor dieser Verarbeitung" 14 } }),
  returnDemo "defect-with-independent-charge" "Der erstmals bei der Verarbeitung gezeigte Grundmangel und eine eigenständige Belastung betreffen denselben Teil. Die Ausnahme verdrängt die Verarbeitung als Wertersatzgrund."
    { returnItem with changes := [processed, changeAt .encumbrance 29] },
  returnDemo "creditor-responsibility" "Der Rückgewährgläubiger hat gerade den konkreten Untergang zu vertreten."
    (forChange { changeAt .loss 25 with creditorResponsible := .yes }),
  returnDemo "identical-loss-with-creditor" "Der gleiche konkrete Untergang wäre auch beim Rückgewährgläubiger eingetreten."
    (forChange { changeAt .loss 25 with lossWouldOccurWithCreditor := .yes }),
  returnDemo "statutory-own-care" "Der gesetzlich Rücktrittsberechtigte beachtet vor dem Untergang seine übliche Sorgfalt. Grobe Fahrlässigkeit ist ausdrücklich verneint. Der konkrete Schrottwert bleibt." protectedLoss,
  returnDemo "contractual-own-care" "Der Gegenstand ging beim Berechtigten trotz eigener Sorgfalt unter. Das ausgeübte Rücktrittsrecht ist vertraglicher Art."
    { protectedLoss with slice := { item with activation := { withdrawal with rightBasis := .contractual } } },
  returnDemo "statutory-gross-negligence" "Der gesetzlich Rücktrittsberechtigte missachtet die erforderliche Sorgfalt grob, auch wenn dieses Verhalten seiner eigenen Übung entspricht."
    (forChange { damageAtHolder with ownCare := ⟨.yes, .yes⟩ }),
  returnDemo "remaining-enrichment-open" "Der Anspruch auf Wertersatz entfällt wegen eigener Sorgfalt des Berechtigten. Die bezeugte Akte lässt eine verbleibende Bereicherung offen."
    { protectedLoss with enrichment := none },
  returnDemo "lower-loan-value" "Die Gegenleistung für den Gebrauchsvorteil des Darlehens beträgt 9000 Cent. Der niedrigere Gebrauchsvorteil von 6500 Cent ist nachgewiesen." loanUse,
  returnDemo "lower-loan-value-open" "Die Partei behauptet einen niedrigeren Darlehensgebrauchsvorteil. Der erforderliche Nachweis bleibt offen."
    { loanUse with valuation := { loanUse.valuation with lowerValueProved := .unknown } },
  returnDemo "loan-counteramount" "Der nachgewiesene Gebrauchswert liegt über der feststehenden Vertragsgegenleistung."
    { loanUse with valuation := { loanUse.valuation with lowerCents := some 9100 } },
  breachDemo "return-duty-breach" "Der Rücktritt ist bei t30 wirksam. Die konkret begründete Rückgewährpflicht wird bei t35 verletzt und verursacht bei t40 einen gesonderten Schaden." returnViolation,
  breachDemo "prewithdrawal-event" "Das behauptete schädigende Ereignis bei t28 liegt vor Entstehung der Pflicht aus § 346 Abs. 1."
    { returnViolation with snapshot := { returnViolation.snapshot with breachAt := some 28 } },
  breachDemo "foreign-breach-duty" "Die Schadenersatzakte ist einem anderen Schuldverhältnis zugeordnet."
    { returnViolation with snapshot := { returnViolation.snapshot with obligation := "Fremde Rückgabepflicht" } },
  useDemo "omitted-realizable-use" "Die Nutzung wurde unter Verstoß gegen ordnungsmäßige Wirtschaft nicht gezogen. Erzielbarkeit und Verletzung des einschlägigen eigenen Sorgfaltsmaßstabs sind belegt." omitted,
  useDemo "omitted-not-proved-obtainable" "Die geltend gemachte Nutzung wurde nicht gezogen. Ihre Erzielbarkeit ist ungeklärt."
    { omitted with use := { omitted.use with obtainable := .unknown } },
  useDemo "omitted-own-care" "Der gesetzlich Rücktrittsberechtigte beachtet seine übliche Sorgfalt. Grobe Fahrlässigkeit fehlt ausdrücklich."
    { omitted with use := { omitted.use with diligence := ⟨.yes, .no⟩ } },
  useDemo "omitted-own-care-gross" "Der gesetzlich Rücktrittsberechtigte beachtet gewöhnlich einen grob fahrlässigen Maßstab und handelt im konkreten Fall danach."
    { omitted with use := { omitted.use with diligence := ⟨.yes, .yes⟩ } },
  useDemo "omitted-contractual-own-care" "Der Vertrag räumt ein Rücktrittsrecht ein. Der Schuldner beachtet seine übliche Sorgfalt, unterschreitet jedoch die Regeln ordnungsmäßiger Wirtschaft."
    { omitted with
      subject := { item with activation := { withdrawal with rightBasis := .contractual } }
      use := { omitted.use with diligence := ⟨.yes, .no⟩ } },
  expenseDemo "essential-after-return" "Der Käufer hatte die Maschine vor dem Rücktritt repariert. Ihre Rückgabe ist bei t47 tatsächlich erfolgt." repairs,
  expenseDemo "essential-after-value-paid" "Der Käufer hat für die verschlechterte Maschine Wertersatz tatsächlich gezahlt. Die notwendigen Verwendungen werden gesondert beurteilt."
    { repairs with settlement := paidValue, restitution := compensableLoss },
  expenseDemo "essential-because-late-defect" "Der Wertersatz entfällt nach § 346 Abs. 3 Nr. 1. Eine sonstige tatsächliche Leistung ist ausdrücklich nicht erfolgt."
    { repairs with settlement := unsettled, restitution := forChange processed },
  expenseDemo "essential-because-creditor" "Der Wertersatz entfällt nach § 346 Abs. 3 Nr. 2 wegen zu vertretenden Untergangs beim Gläubiger."
    { repairs with settlement := unsettled, restitution := forChange { changeAt .loss 25 with creditorResponsible := .yes } },
  expenseDemo "essential-no-settlement-or-exception" "Der Empfänger schuldet die Rückgewähr. Er hat die Sache noch nicht zurückgegeben und weder Wertersatz geleistet noch eine bezeichnete Ausnahme belegt."
    { repairs with settlement := unsettled },
  expenseDemo "essential-no-third-exception" "Die Pflicht zum Wertersatz entfällt allein nach § 346 Abs. 3 Nr. 3. Weder Gegenstand noch Wertersatz wurde tatsächlich geleistet."
    { repairs with settlement := unsettled, restitution := protectedLoss },
  expenseDemo "other-expenditure-quantified" "Andere Aufwendungen von 8500 Cent haben den Gläubiger im nachgewiesenen Umfang von 6200 Cent bereichert. Die Sache wurde zurückgegeben." partlyEnriching,
  expenseDemo "other-expenditure-no-enrichment" "Der Rückgewährgläubiger ist ausdrücklich nicht durch diese andere Aufwendung bereichert."
    { partlyEnriching with expense := { enriching with reachedCreditorEnrichment := .no } },
  pairDemo "reciprocal" "Kaufpreis und Maschine sind tatsächlich empfangen und im untersuchten Umfang zurückzugewähren. Beide bezeichneten Pflichten sind noch zu erfüllen." exchange,
  pairDemo "procedural-defense" "Für die Klage auf Rückgabe der Maschine erhebt der Käufer die entsprechende Gegenleistungseinrede. Ein vollstreckbares Urteil und sein Vollzug sind noch nicht belegt." linkedExchange,
  pairDemo "foreign-counterclaim" "Die Einredeakte betrifft eine andere Gegenleistung als die Rückgewähr des gekoppelten Kaufpreises."
    { linkedExchange with correspondingReview := some { corresponding with
      context := { corresponding.context with counterperformance := "Fremde Gegenleistung" } } },
  pairDemo "only-one-received" "Der Käufer hat die Maschine empfangen. Eine Kaufpreiszahlung ist ausdrücklich nicht erfolgt."
    { exchange with right := .returnOrSubstitute { returnPrice with slice := { price with objectWasReceived := .no } } },
  pairDemo "already-returned-same-duty" "Bei der Aufwendungsersatzprüfung ist die Rückgabe des Gegenstands vollständig bezeugt. Dieselbe Rückgabepflicht wird für § 348 als offen vorgegeben."
    provenReturnAndClaimedOutstanding,
  pairDemo "returned-remainder-still-value" "Die beschädigte Sache wurde zurückgegeben. Der ungetilgte Wertersatzanspruch für die Wertminderung bleibt als mögliche Gegenleistung bestehen."
    returnedRemnantAndRemainingValue,
  pairDemo "remaining-enrichment-paired" "Die tatsächlich noch verbleibende Bereicherung und die Kaufpreiserstattung sind im bezeichneten Teil miteinander verknüpft."
    { exchange with left := .remainingEnrichment protectedLoss }]

end Examples

def package : Package :=
  ⟨"rescission-effects", "Rückgewähr, Wertersatz und Nutzungen nach §§ 346–348 BGB", Examples.cases⟩

end GermanLegalLean.BGB.RescissionEffects
