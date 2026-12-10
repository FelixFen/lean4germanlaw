import GermanLegalLean.Statutes.BGB.PachtAppraisedInventory

namespace GermanLegalLean.BGB.LandPachtUseChanges

open AvoidanceGrounds (Moment Observation)
open PachtContracts (PachtRef Review LandReview fact gap relate sameMoment branch)
open PachtInventory (Inventory InventoryRef)

abbrev purposeSource := "bgb.590.1.1.prior-permission-for-agricultural-purpose-change"
abbrev typeSource := "bgb.590.2.1.use-change-affecting-type-beyond-pacht"
abbrev buildingSource := "bgb.590.2.2.prior-permission-for-building"
abbrev replacementSource := "bgb.590.2.3.court-may-replace-refused-permission"
abbrev vetoSource := "bgb.590.2.4.notice-or-less-than-three-years-excludes-replacement"
abbrev conditionsSource := "bgb.590.2.5.conditions-and-security-with-court-replacement"
abbrev releaseSource := "bgb.590.2.6.security-release-on-application-and-zpo109"
abbrev inventorySource := "bgb.590.3.1.interim-inventory-cash-adjustment"
abbrev recycledProceedsSource := "bgb.590.3.1.proportionate-improvement-with-proceeds-exception"
abbrev injunctionSource := "bgb.590a.1.1.injunction-after-warning-and-continued-breach"

structure MatterRef where
  pacht : PachtRef
  subject : String
  deriving BEq, Repr

def MatterRef.scoped (key : MatterRef) (r : Review) (src : String) : Guard :=
  if key.pacht == r.ref && !key.subject.isEmpty then r.formed src
  else gap src "Die Beurteilung ist durch einen konkreten Gegenstand diesem Pachtverhältnis zugeordnet"

def before (first second : Observation) (src label : String) : Guard :=
  match first,second with
  | .occurred a,.occurred b =>
    if sameMoment a b then gap src (label ++ " · Reihenfolge bei gleicher Zeitmarke")
    else .check label (a.noLaterThan b)
  | _,_ => relate first second Moment.noLaterThan src label

structure LandMatter where
  lease : Review
  land : LandReview
  matter : MatterRef
  deriving Repr

def LandMatter.scope (f : LandMatter) (src : String) : Guard :=
  .all [f.land.land f.lease,f.matter.scoped f.lease src]

def LandMatter.during (f : LandMatter) (src : String) : Guard :=
  .all [f.scope src,f.lease.interval.includes f.lease.asOf src]

structure RelatedAct where
  key : MatterRef
  actor : String
  recipient : String
  event : Observation
  legalMatch : Evidence := .unknown
  deriving Repr

def RelatedAct.applies (a : RelatedAct) (f : LandMatter) (actor recipient src label : String) : Guard :=
  if a.key != f.matter then gap src (label ++ " · Zuordnung zum selben Gegenstand")
  else .all [.check (label ++ " · Beteiligte") (a.actor == actor && a.recipient == recipient),
    a.event.seen f.lease.asOf label [src],
    fact src (label ++ " · rechtlich für diesen Vorgang maßgeblich") a.legalMatch]

inductive EndHorizon where
  | fixed (endAt : Moment) (threeYearBoundary : Moment) (legallyMeasuredFromDecisionReview : Evidence)
  | noEarlierEnd (establishedForThisPacht : Evidence)
  | unknown | disputed
  deriving Repr

def EndHorizon.lessThanThreeYears (h : EndHorizon) (f : LandMatter) (src : String) : Guard :=
  match h with
  | .fixed endAt threshold measured =>
    if threshold.noLaterThan f.lease.asOf || endAt.noLaterThan f.lease.asOf then
      gap src "Pachtende und Dreijahresmarke sind für den maßgeblichen Prüfzeitpunkt widerspruchsfrei bestimmt"
    else .all [fact src "Pachtende und Dreijahresmarke sind für den maßgeblichen Prüfzeitpunkt bestimmt" measured,
      .check s!"Ende {endAt.display} liegt vor Dreijahresmarke {threshold.display}" (!threshold.noLaterThan endAt)]
  | .noEarlierEnd .yes => fact src "Das Pachtverhältnis endet in weniger als drei Jahren" .no
  | .noEarlierEnd .disputed | .disputed => fact src "Rechtlich einschlägiges Pachtende oder Horizont ist streitig" .disputed
  | _ => gap src "Rechtliches Pachtende im Verhältnis zum maßgeblichen Dreijahreshorizont"

structure JudicialRequest where
  court : String
  refusal : RelatedAct
  application : RelatedAct
  suitableToMaintainProfitability : Evidence := .unknown
  suitableToImproveLongTermProfitability : Evidence := .unknown
  reasonablyAcceptableConsideringLandlordsInterests : Evidence := .unknown
  terminationNoticeOperative : Evidence := .unknown
  horizon : EndHorizon := .unknown
  deriving Repr

def JudicialRequest.excluded (q : JudicialRequest) (f : LandMatter) (src : String) : Guard :=
  .any [fact src "Der Pachtvertrag ist gekündigt" q.terminationNoticeOperative,q.horizon.lessThanThreeYears f src]

def JudicialRequest.considered (q : JudicialRequest) (f : LandMatter) (src : String) : Guard := .all [
  f.during src,.check "Das Landwirtschaftsgericht ist bezeichnet" !q.court.isEmpty,
  q.refusal.applies f f.lease.ref.landlord f.lease.ref.tenant src "Verweigerung durch den Verpächter",
  q.application.applies f f.lease.ref.tenant q.court src "Antrag des Pächters beim Landwirtschaftsgericht",
  .any [fact src "Geeignet zur Erhaltung der Rentabilität des Betriebs" q.suitableToMaintainProfitability,
    fact src "Geeignet zur nachhaltigen Verbesserung der Rentabilität des Betriebs" q.suitableToImproveLongTermProfitability],
  fact src "Nach Berücksichtigung der berechtigten Interessen des Verpächters zumutbar"
    q.reasonablyAcceptableConsideringLandlordsInterests]

structure Change where
  link : LandMatter
  actionAt : Observation
  changesAgriculturalPurpose : Evidence := .unknown
  changesExistingUse : Evidence := .unknown
  affectsTypeBeyondPacht : Evidence := .unknown
  constructsBuilding : Evidence := .unknown
  deriving Repr

def Change.purposePermission (c : Change) : Guard := .all [c.link.during purposeSource,
  fact purposeSource "Gegenstand ist eine Änderung der landwirtschaftlichen Bestimmung" c.changesAgriculturalPurpose]

def Change.usePermission (c : Change) : Guard := .all [c.link.during typeSource,
  fact typeSource "Bislang ausgeübte Nutzung wird geändert" c.changesExistingUse,
  fact typeSource "Die Änderung beeinflusst die Art der Nutzung über die Pachtzeit hinaus" c.affectsTypeBeyondPacht]

def Change.buildingPermission (c : Change) : Guard := .all [c.link.during buildingSource,
  fact buildingSource "Der Pächter errichtet ein Gebäude" c.constructsBuilding]

def Change.priorLandlordPermission (c : Change) (permission : RelatedAct) : Guard :=
  let f := c.link
  .all [f.during purposeSource,
    permission.applies f f.lease.ref.landlord f.lease.ref.tenant purposeSource "Erlaubnis des Verpächters zur bezeichneten Maßnahme",
    before permission.event c.actionAt purposeSource "Erlaubnis liegt vor der Änderung oder Errichtung"]

def Change.courtBasis (c : Change) (q : JudicialRequest) (agriculturalPurposeCovered : Evidence) : Guard :=
  .all [.any [c.usePermission,c.buildingPermission,.all [c.purposePermission,
      fact replacementSource "Der gerichtliche Ersetzungsweg erfasst die konkrete Änderung der landwirtschaftlichen Bestimmung" agriculturalPurposeCovered]],
    q.considered c.link replacementSource]

def Change.courtMayReplace (c : Change) (q : JudicialRequest) (agriculturalPurposeCovered : Evidence) : Guard :=
  .all [c.courtBasis q agriculturalPurposeCovered,.deny (q.excluded c.link vetoSource)]

structure SecurityOrder where
  key : MatterRef
  identifier : String
  court : String
  decision : Observation
  replacementOrderedForThisMeasure : Evidence := .unknown
  isOperative : Evidence := .unknown
  securityOrdered : Evidence := .unknown
  typeAndExtentFixed : Evidence := .unknown
  deriving Repr

def SecurityOrder.decisionLinked (o : SecurityOrder) (c : Change) (q : JudicialRequest) : Guard :=
  let f := c.link
  if o.key != f.matter || o.court != q.court || o.identifier.isEmpty then
    gap conditionsSource "Ersetzungsbeschluss und Sicherheit sind derselben Maßnahme und dem Landwirtschaftsgericht zugeordnet"
  else .all [f.scope conditionsSource,
    o.decision.seen f.lease.asOf "Gerichtliche Ersetzung für diese Maßnahme ist entschieden" [conditionsSource],
    q.application.applies f f.lease.ref.tenant o.court conditionsSource "Der Antrag betrifft genau die Maßnahme und dieses Gericht",
    relate f.lease.conclusion q.application.event Moment.noLaterThan conditionsSource "Ersetzungsantrag betrifft den geschlossenen Pachtvertrag",
    relate q.application.event o.decision Moment.noLaterThan conditionsSource "Ersetzungsentscheidung liegt seit dem Antrag vor"]

def SecurityOrder.authorizedAtDecision (o : SecurityOrder) (c : Change) (q : JudicialRequest)
    (agriculturalPurposeCovered : Evidence) : Guard :=
  match o.decision with
  | .occurred time =>
    if sameMoment time c.link.lease.asOf then
      .all [o.decisionLinked c q,c.courtMayReplace q agriculturalPurposeCovered]
    else gap conditionsSource "Kündigungsstatus und Laufzeithorizont sind für den ursprünglichen Beschlusszeitpunkt zu bestimmen"
  | unresolved => unresolved.seen c.link.lease.asOf "Beschluss zum maßgeblichen Entscheidungszeitpunkt" [conditionsSource]

def SecurityOrder.imposed (o : SecurityOrder) (c : Change) (q : JudicialRequest) : Guard :=
  .all [o.decisionLinked c q,
    fact conditionsSource "Der Beschluss ersetzt die Erlaubnis für genau diese Maßnahme" o.replacementOrderedForThisMeasure,
    fact conditionsSource "Der konkrete Beschluss über die Sicherheit ist im geprüften Zeitpunkt weiterhin wirksam" o.isOperative,
    fact conditionsSource "Das Gericht ordnet für die Ersetzung Sicherheitsleistung an" o.securityOrdered,
    fact conditionsSource "Art und Umfang dieser Sicherheit sind gerichtlich bestimmt" o.typeAndExtentFixed]

structure ReleaseRequest where
  key : MatterRef
  orderId : String
  application : RelatedAct
  securityWasProvided : Evidence := .unknown
  originalReasonCeased : Evidence := .unknown
  procedureUnderZpo109Completed : Evidence := .unknown
  releaseDecisionFinal : Evidence := .unknown
  deriving Repr

def ReleaseRequest.mayBeDecided (s : ReleaseRequest) (o : SecurityOrder) (c : Change) : Guard :=
  let f := c.link
  if s.key != o.key || s.orderId != o.identifier || s.key != f.matter || o.identifier.isEmpty then
    gap releaseSource "Rückgabeantrag ist genau der angeordneten und geleisteten Sicherheit zugeordnet"
  else .all [f.scope releaseSource,
    .check "Gericht und Antragsteller sind für das Verfahren bezeichnet" (!o.court.isEmpty && !s.application.actor.isEmpty),
    o.decision.seen f.lease.asOf "Beschluss zur Sicherheitsleistung ist belegt" [conditionsSource],
    fact conditionsSource "Wirksame Anordnung erfasst die konkret geleistete Sicherheit für diese Ersetzung"
      o.isOperative,
    fact conditionsSource "Sicherheitsleistung wurde durch den bezeichneten Beschluss angeordnet" o.securityOrdered,
    fact releaseSource "Die konkrete Sicherheitsleistung wurde erbracht" s.securityWasProvided,
    fact releaseSource "Die Veranlassung für diese Sicherheitsleistung ist weggefallen" s.originalReasonCeased,
    s.application.applies f s.application.actor o.court releaseSource "Rechtlich einschlägiger Antrag auf Entscheidung über Rückgabe der Sicherheit",
    relate o.decision s.application.event Moment.noLaterThan releaseSource "Antrag betrifft die bereits angeordnete Sicherheit"]

def ReleaseRequest.returnAuthorized (s : ReleaseRequest) (o : SecurityOrder) (c : Change) : Guard := .all [
  s.mayBeDecided o c,
  fact releaseSource "Verfahren und einschlägige Rückgabe- oder Bürgschaftsvoraussetzungen nach § 109 ZPO sind geprüft"
    s.procedureUnderZpo109Completed,
  fact releaseSource "Der Beschluss zur Rückgabe beziehungsweise zum Erlöschen der Bürgschaft ist rechtskräftig" s.releaseDecisionFinal]

structure Reinvestment where
  change : MatterRef
  inventory : InventoryRef
  expenditure : MatterRef
  proceedsUsedAt : Observation
  saleProceedsActuallyApplied : Evidence := .unknown
  proportionate : Evidence := .unknown
  improvementUnder591 : Evidence := .unknown
  deriving Repr

inductive ReinvestmentFile where
  | found (record : Reinvestment)
  | noneEstablished (completedInquiry : Evidence)
  | unknown | disputed
  deriving Repr

structure InventoryReduction where
  key : MatterRef
  inventory : InventoryRef
  reductionAt : Observation
  relatedToUseChange : Evidence := .unknown
  materialReduction : Evidence := .unknown
  reinvestment : ReinvestmentFile := .unknown
  comparableAggregateValuesForInterimSettlement : Evidence := .unknown
  initialValueCents : Nat := 0
  remainingValueCents : Nat := 0
  deriving Repr

def InventoryReduction.exception (d : InventoryReduction) (c : Change) : Guard :=
  let f := c.link
  match d.reinvestment with
  | .found w =>
    if w.change != f.matter || w.inventory != d.inventory || w.expenditure.pacht != f.lease.ref || w.expenditure.subject.isEmpty then
      gap recycledProceedsSource "Erlös und wertverbessernde Verwendung gehören zum selben Inventar und Pachtgegenstand"
    else .all [w.proceedsUsedAt.seen f.lease.asOf "Verwendung des Inventarerlöses" [recycledProceedsSource],
      relate d.reductionAt w.proceedsUsedAt Moment.noLaterThan recycledProceedsSource "Verwendung liegt seit der inventarmindernden Veräußerung vor",
      fact recycledProceedsSource "Der Erlös gerade der veräußerten Inventarstücke wurde tatsächlich verwendet" w.saleProceedsActuallyApplied,
      fact recycledProceedsSource "Verbesserung steht in angemessenem Verhältnis zur Erlöshöhe" w.proportionate,
      fact recycledProceedsSource "Die konkrete wertverbessernde Verwendung fällt unter § 591" w.improvementUnder591]
  | .noneEstablished .yes => .bottom
  | .noneEstablished .disputed | .disputed => fact recycledProceedsSource "Einschlägige Verwendung des Erlöses ist streitig" .disputed
  | _ => gap recycledProceedsSource "Zweck und Verhältnismäßigkeit einer Verwendung dieses Erlöses"

def InventoryReduction.basis (d : InventoryReduction) (c : Change) (i : Inventory) : Guard :=
  let f := c.link
  if d.key != f.matter || d.inventory != i.ref then gap inventorySource "Minderung betrifft genau das übernommene Inventar und die bezeichnete Nutzungsänderung"
  else .all [f.during inventorySource,i.appraised f.lease inventorySource,
    c.actionAt.seen f.lease.asOf "Die Änderung der Nutzung ist erfolgt" [inventorySource],
    fact inventorySource "Die bisherige Nutzung der Pachtsache wurde konkret geändert" c.changesExistingUse,
    d.reductionAt.seen f.lease.asOf "Der Inventarbestand wurde vermindert" [inventorySource],
    relate f.lease.interval.begins d.reductionAt Moment.noLaterThan inventorySource "Inventarminderung fand während der Pacht statt",
    relate (PachtAppraisedInventory.Inventory.takeover i) d.reductionAt Moment.noLaterThan inventorySource "Inventarminderung liegt seit Übernahme vor",
    fact inventorySource "Die Inventarminderung steht im Zusammenhang mit der Nutzungsänderung" d.relatedToUseChange,
    fact inventorySource "Die Verminderung ist wesentlich" d.materialReduction]

def InventoryReduction.interimCash (d : InventoryReduction) (c : Change) (i : Inventory) : Guard := .all [
  d.basis c i,.deny (d.exception c),
  fact inventorySource "Vergleichbare Gesamtschätzwerte nach entsprechender Anwendung des § 582a Absatz 3 sind festgestellt"
    d.comparableAggregateValuesForInterimSettlement,
  .check s!"Der zwischenzeitliche Geldausgleich beträgt {d.initialValueCents - d.remainingValueCents} Cent"
    (d.remainingValueCents < d.initialValueCents)]

structure ContinuedMisuse where
  link : LandMatter
  firstUse : Observation
  warning : RelatedAct
  continuedUse : Observation
  breachesContract : Evidence := .unknown
  continuesSameMisuse : Evidence := .unknown
  deriving Repr

def ContinuedMisuse.canSeekInjunction (p : ContinuedMisuse) : Guard :=
  let f := p.link
  .all [f.during injunctionSource,p.firstUse.seen f.lease.asOf "Erster vertragswidriger Gebrauch" [injunctionSource],
    relate f.lease.interval.begins p.firstUse Moment.noLaterThan injunctionSource "Gebrauch erfolgte während der Pacht",
    fact injunctionSource "Der bezeichnete Gebrauch durch den Pächter ist vertragswidrig" p.breachesContract,
    p.warning.applies f f.lease.ref.landlord f.lease.ref.tenant injunctionSource "Abmahnung des konkreten Gebrauchs durch den Verpächter",
    relate p.firstUse p.warning.event Moment.noLaterThan injunctionSource "Abmahnung liegt seit Beginn des vertragswidrigen Gebrauchs vor",
    p.continuedUse.seen f.lease.asOf "Fortsetzung des Gebrauchs" [injunctionSource],
    before p.warning.event p.continuedUse injunctionSource "Fortsetzung geschieht nach der Abmahnung",
    fact injunctionSource "Der fortgesetzte Gebrauch ist der abgemahnte, weiter vertragswidrige Gebrauch" p.continuesSameMisuse]

def changeFindings (c : Change) (permission : RelatedAct) (q : JudicialRequest)
    (agriculturalPurposeCovered : Evidence) : List (Branch String) :=
  let r := c.link.lease
  let emit := fun id text sources g => branch "land-use-change" id text r sources g
  let replace := c.courtMayReplace q agriculturalPurposeCovered
  [emit "purpose-permission" "Die Änderung der landwirtschaftlichen Bestimmung setzt eine vorherige Erlaubnis voraus." [purposeSource] c.purposePermission,
   emit "use-permission" "Die Nutzungsart wird über die Pachtzeit hinaus beeinflusst. Eine vorherige Erlaubnis ist erforderlich." [typeSource] c.usePermission,
   emit "building-permission" "Für die Errichtung eines Gebäudes ist eine vorherige Erlaubnis erforderlich." [buildingSource] c.buildingPermission,
   emit "permission-given" "Der Verpächter hat die konkret erforderliche Erlaubnis vor der Maßnahme erteilt." [purposeSource,typeSource,buildingSource]
     (.all [.any [c.purposePermission,c.usePermission,c.buildingPermission],c.priorLandlordPermission permission]),
   emit "replacement-excluded" "Kündigung oder Ende in weniger als drei Jahren schließt gerichtliche Ersetzung aus." [vetoSource]
     (.all [c.courtBasis q agriculturalPurposeCovered,q.excluded c.link vetoSource]),
   emit "court-may-replace" "Das Landwirtschaftsgericht kann die verweigerte Erlaubnis für diese Maßnahme ersetzen." [replacementSource,vetoSource] replace,
   emit "court-may-impose-conditions-and-security" "Das Gericht kann die Ersetzung bedingen, mit Auflagen versehen und Art und Umfang einer Sicherheit bestimmen." [conditionsSource] replace]

def securityDecisionRule (o : SecurityOrder) (c : Change) (q : JudicialRequest)
    (agriculturalPurposeCovered : Evidence) : Branch String :=
  branch "land-use-change" "security-power-at-decision" "Die Voraussetzungen der Ersetzung lagen bei gerichtlicher Anordnung der Sicherheit vor."
    c.link.lease [conditionsSource,vetoSource] (o.authorizedAtDecision c q agriculturalPurposeCovered) (o.decision.when?.bind (·.tick?))

def securityFindings (c : Change) (q : JudicialRequest) (o : SecurityOrder) (s : ReleaseRequest) : List (Branch String) :=
  let r := c.link.lease
  [branch "land-use-change" "security-ordered" "Eine wirksame gerichtliche Entscheidung ordnet die näher bestimmte Sicherheit an."
    r [conditionsSource] (o.imposed c q) (o.decision.when?.bind (·.tick?)),
   branch "land-use-change" "release-petition" "Nach Wegfall der Veranlassung entscheidet das Landwirtschaftsgericht auf Antrag über die Sicherheit."
    r [releaseSource] (s.mayBeDecided o c),
   branch "land-use-change" "return-security" "Für die Sicherheit liegt eine verbindliche Rückgabeentscheidung oder ein Erlöschen der Bürgschaft vor."
    r [releaseSource] (s.returnAuthorized o c)]

def inventoryFindings (c : Change) (d : InventoryReduction) (i : Inventory) : List (Branch String) :=
  let r := c.link.lease
  [branch "land-use-change" "inventory-exception" "Der angemessen verwendete Veräußerungserlös schließt den vorzeitigen Geldausgleich aus."
    r [recycledProceedsSource] (.all [d.basis c i,d.exception c]),
   branch "land-use-change" "interim-inventory-cash" "Der Verpächter kann innerhalb der laufenden Pacht Geldausgleich für das verminderte Schätzwertinventar verlangen."
    r [inventorySource,recycledProceedsSource] (d.interimCash c i)]

def injunctionRule (u : ContinuedMisuse) : Branch String :=
  branch "land-use-change" "injunction" "Der Verpächter kann wegen des nach Abmahnung fortgesetzten vertragswidrigen Gebrauchs auf Unterlassung klagen."
    u.link.lease [injunctionSource] u.canSeekInjunction (u.continuedUse.when?.bind (·.tick?))

namespace Examples
open PachtContracts.Examples (day parcel review farmland)

def link (subject : String) (r : Review := review) : LandMatter := ⟨r,{farmland with examinedAt := r.asOf},⟨parcel,subject⟩⟩
def landlordAct (f : LandMatter) (e : Observation) (proper : Evidence := .yes) : RelatedAct :=
  ⟨f.matter,parcel.landlord,parcel.tenant,e,proper⟩
def petition (f : LandMatter) (t : Observation) : RelatedAct :=
  ⟨f.matter,parcel.tenant,"Landwirtschaftsgericht West",t,.yes⟩
def request (f : LandMatter) : JudicialRequest :=
  ⟨"Landwirtschaftsgericht West",landlordAct f (.occurred (day 8)),petition f (.occurred (day 10)),.no,.yes,.yes,.no,
    .noEarlierEnd .yes⟩

private def farmChange : Change := ⟨link "Umstellung Anlage M7",.occurred (day 20),.yes,.yes,.yes,.no⟩
private def temporaryUse := {farmChange with changesAgriculturalPurpose := .no,affectsTypeBeyondPacht := .no}
private def construction := {temporaryUse with constructsBuilding := .yes}
private def approval := landlordAct farmChange.link (.occurred (day 14))
private def refused := request farmChange.link
private def threshold : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2029 12 19,0⟩
private def beforeThreshold : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2029 12 18,0⟩
private def security : SecurityOrder := ⟨farmChange.link.matter,"Sicherheit W15",refused.court,.occurred (day 12),.yes,.yes,.yes,.yes⟩
private def atSecurityDecision : Change := {farmChange with
  link := link "Umstellung Anlage M7" {review with asOf := day 12}}
private def laterNotice : JudicialRequest := {refused with terminationNoticeOperative := .yes}
private def release : ReleaseRequest := ⟨farmChange.link.matter,security.identifier,petition farmChange.link (.occurred (day 18)),.yes,.yes,.yes,.yes⟩
private def inventoryKey : InventoryRef := ⟨parcel,"Übernahmeverzeichnis U2"⟩
private def inventory : Inventory := ⟨inventoryKey,review.asOf,.yes,.appraised ⟨inventoryKey,.occurred (day 4),.yes,.yes⟩⟩
private def performed := {farmChange with actionAt := .occurred (day 12)}
private def reduction : InventoryReduction := ⟨performed.link.matter,inventoryKey,.occurred (day 13),.yes,.yes,.noneEstablished .yes,.yes,800000,550000⟩
private def renewal : Reinvestment := ⟨performed.link.matter,inventoryKey,⟨parcel,"Drainage D67"⟩,.occurred (day 16),.yes,.yes,.yes⟩
private def misuse : ContinuedMisuse := ⟨link "Ablagerung auf Schlag B2",.occurred (day 7),
  landlordAct (link "Ablagerung auf Schlag B2") (.occurred (day 10)),.occurred (day 14),.yes,.yes⟩

def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem permissionDependsOnTheDistinctChangeAndPrecedesIt :
    farmChange.purposePermission.established = true ∧ farmChange.usePermission.established = true ∧
    temporaryUse.usePermission.established false = true ∧ construction.buildingPermission.established = true ∧
    (farmChange.priorLandlordPermission approval).established = true ∧
    (farmChange.priorLandlordPermission {approval with event := .occurred (day 21)}).established false = true ∧
    openBy {farmChange with affectsTypeBeyondPacht := .unknown}.usePermission = true := by decide

theorem actualRefusalProfitabilityAndStatutoryCutoffConstrainReplacement :
    (farmChange.courtMayReplace refused .unknown).established = true ∧
    (farmChange.courtMayReplace {refused with horizon := .fixed threshold threshold .yes} .unknown).established = true ∧
    (farmChange.courtMayReplace {refused with horizon := .fixed beforeThreshold threshold .yes} .unknown).established false = true ∧
    (farmChange.courtMayReplace {refused with terminationNoticeOperative := .yes} .unknown).established false = true ∧
    openBy (farmChange.courtMayReplace {refused with reasonablyAcceptableConsideringLandlordsInterests := .unknown} .unknown) = true := by decide

theorem securityReturnHasItsOwnCauseProcedureAndIdentity :
    (security.imposed farmChange refused).established = true ∧
    (release.returnAuthorized security farmChange).established = true ∧
    ({release with originalReasonCeased := .no}.mayBeDecided security farmChange).established false = true ∧
    openBy ({release with procedureUnderZpo109Completed := .unknown}.returnAuthorized security farmChange) = true ∧
    openBy ({release with orderId := "Andere Sicherheit"}.returnAuthorized security farmChange) = true := by decide

theorem laterNoticeOnlyBlocksNewReplacementAndRequiresAnIndependentOrderStatus :
    (security.authorizedAtDecision atSecurityDecision refused .unknown).established = true ∧
    (security.authorizedAtDecision atSecurityDecision laterNotice .unknown).established false = true ∧
    (farmChange.courtMayReplace laterNotice .unknown).established false = true ∧
    openBy (security.authorizedAtDecision farmChange laterNotice .unknown) = true ∧
    (security.imposed farmChange laterNotice).established = true ∧
    ({security with isOperative := .no}.imposed farmChange laterNotice).established false = true := by decide

theorem interimInventoryBalanceExcludesOnlyProportionateReinvestmentOfSameProceeds :
    (reduction.interimCash performed inventory).established = true ∧
    ({reduction with reinvestment := .found renewal}.interimCash performed inventory).established false = true ∧
    ({reduction with reinvestment := .found {renewal with proportionate := .no}}.interimCash performed inventory).established = true ∧
    openBy ({reduction with reinvestment := .found {renewal with inventory := {inventoryKey with listId := "Fremde Liste"}}}.interimCash performed inventory) = true := by decide

theorem injunctionRequiresContinuedSameMisuseAfterLessorWarning :
    misuse.canSeekInjunction.established = true ∧
    {misuse with continuedUse := .absent}.canSeekInjunction.established false = true ∧
    {misuse with continuedUse := .occurred (day 9)}.canSeekInjunction.established false = true ∧
    openBy {misuse with warning := {misuse.warning with key := (link "Anderer Schlag").matter}}.canSeekInjunction = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"LNU-" ++ id,description,findings,review.asOf.tick?,[],
    ["Einordnung, Rentabilität, Verhältnismäßigkeit und einschlägige Beschlüsse stammen aus den bezeichneten Fallbelegen."]⟩

def cases : List PackageCase := [
  demo "DAUERHAFTE-AENDERUNG" "Vor der dauerhaft wirkenden Umstellung der landwirtschaftlichen Bestimmung liegt die Erlaubnis des Verpächters vor."
    (changeFindings farmChange approval {refused with refusal := {refused.refusal with event := .absent}} .unknown),
  demo "VORUEBERGEHENDE-NUTZUNG" "Nutzungsänderung ohne Auswirkung über die Pachtzeit hinaus und ohne Änderung der landwirtschaftlichen Bestimmung."
    (changeFindings temporaryUse {approval with event := .absent} refused .unknown),
  demo "GEBAEUDE" "Eine Gebäudeerrichtung kommt hinzu. Vorzeitige Erlaubnis fehlt ausdrücklich."
    (changeFindings construction {approval with event := .absent} refused .unknown),
  demo "EXAKT-DREI-JAHRE" "Erlaubnis verweigert, Antrag und Zumutbarkeit festgestellt, Ende exakt an der rechtlich bestimmten Dreijahresgrenze."
    (changeFindings farmChange {approval with event := .absent} {refused with horizon := .fixed threshold threshold .yes} .unknown),
  demo "UNTER-DREI-JAHRE" "Die Pacht endet einen Tag vor der rechtlich bestimmten Dreijahresgrenze."
    (changeFindings farmChange {approval with event := .absent} {refused with horizon := .fixed beforeThreshold threshold .yes} .unknown),
  demo "ZUMUTBARKEIT-OFFEN" "Betriebswirtschaftlicher Vorteil belegt, Zumutbarkeit für den Verpächter ungeklärt."
    (changeFindings farmChange {approval with event := .absent} {refused with reasonablyAcceptableConsideringLandlordsInterests := .unknown} .unknown),
  demo "SICHERHEIT-FREIGABE" "Gerichtliche Sicherheit angeordnet und geleistet. Grund entfallen und rechtskräftige Rückgabe belegt."
    (securityFindings farmChange refused security release),
  demo "SICHERHEIT-VERFAHREN-OFFEN" "Wegfall des Grunds und Rückgabeantrag sind belegt. Der einschlägige Verfahrensabschluss bleibt offen."
    (securityFindings farmChange refused security {release with procedureUnderZpo109Completed := .unknown}),
  demo "SICHERHEIT-SPAETERE-KUENDIGUNG" "Die Sicherheit wurde vor der Kündigung wirksam angeordnet. Die Kündigung sperrt jetzt eine neue Ersetzung."
    (securityDecisionRule security atSecurityDecision refused .unknown ::
      (changeFindings farmChange {approval with event := .absent} laterNotice .unknown ++
        securityFindings farmChange laterNotice security release)),
  demo "SICHERHEIT-AUFGEHOBEN" "Die Sicherheit wurde wirksam angeordnet. Für die Beurteilung liegt ein gesonderter Befund zur Aufhebung des Beschlusses vor."
    (securityFindings farmChange laterNotice {security with isOperative := .no} release),
  demo "INVENTAR-AUSGLEICH" "Wesentliche Minderung des Schätzwertinventars, belegter Differenzbetrag und festgestellte Nichterfüllung der Erlösausnahme."
    (inventoryFindings performed reduction inventory),
  demo "INVENTAR-ERLOES-INVESTIERT" "Aus Erlös derselben Inventarstücke wurde eine angemessene wertverbessernde Verwendung finanziert."
    (inventoryFindings performed {reduction with reinvestment := .found renewal} inventory),
  demo "INVENTAR-FREMDER-ERLOES" "Nachweis der Erlösverwendung betrifft das falsche Inventar."
    (inventoryFindings performed {reduction with reinvestment := .found {renewal with inventory := {inventoryKey with listId := "Andere Übersicht"}}} inventory),
  demo "FORTGESETZTE-VERTRAGSVERLETZUNG" "Die gleiche vertragswidrige Ablagerung wird trotz einschlägiger Abmahnung fortgesetzt." [injunctionRule misuse],
  demo "GEBRAUCH-EINGESTELLT" "Der Gebrauch wird nach der Abmahnung nicht fortgesetzt." [injunctionRule {misuse with continuedUse := .absent}],
  demo "ABMAHNUNG-FREMDER-GEBRAUCH" "Die Abmahnung betrifft eine Ablagerung auf einem anderen Schlag." [injunctionRule
    {misuse with warning := {misuse.warning with key := (link "Anderer Schlag").matter}}]]

end Examples

def package : Package := ⟨"land-pacht-use-changes","Nutzungsänderung und vertragswidriger Gebrauch in der Landpacht nach §§ 590 und 590a BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtUseChanges
