import GermanLegalLean.Statutes.BGB.ConsumerConstructionContracts

namespace GermanLegalLean.BGB.ConsumerConstructionDocuments

open Obligations (Datum)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)

abbrev ConstructionContext := ConsumerConstructionContracts.Context
abbrev plannedSource := "bgb.650n.1.1.planning-documents-before-performance"
abbrev exemptionSource := "bgb.650n.1.2.exception-for-consumer-provided-essential-planning"
abbrev completionSource := "bgb.650n.2.1.execution-documents-by-completion"
abbrev thirdSource := "bgb.650n.3.1.corresponding-documentation-for-third-party-requirements"

structure Part where
  contract : String
  work : String
  performance : String
  document : String
  portion : String
  deriving Repr, BEq

def Part.bound (d : Part) (c : ConstructionContext) (source : String) : Guard := .all [
  .check "Unterlagen betreffen diesen Vertrag und genau dieses Vorhaben"
    (d.contract == c.contract.id && d.work == c.project.id),
  fact source "Geschuldete Leistung und gerade hierfür benötigter Dokumentteil sind identifiziert"
    (if d.performance.isEmpty || d.document.isEmpty || d.portion.isEmpty then .unknown else .yes)]

inductive Phase where
  | preparation | completion
  deriving Repr, BEq

def Phase.source : Phase → String
  | .preparation => plannedSource
  | .completion => completionSource

inductive PlanningAuthor where
  | consumer (name : String)
  | commissioned (name : String) (commissionFromConsumer : Evidence)
  | outsideConsumerSphere | unknown | disputed
  deriving Repr

def PlanningAuthor.qualifies (a : PlanningAuthor) (c : ConstructionContext) : Guard :=
  match a with
  | .consumer name => .check "Die wesentlichen Planungsvorgaben stammen von diesem Verbraucher"
      (name == c.contract.customer)
  | .commissioned name authority => .all [
      fact exemptionSource "Der Planungsbeauftragte ist identifiziert" (if name.isEmpty then .unknown else .yes),
      fact exemptionSource "Dieser Planer ist für die betreffenden Planungsvorgaben vom Verbraucher beauftragt" authority]
  | .outsideConsumerSphere => fact exemptionSource "Die Planungsvorgaben stammen vom Verbraucher oder seinem Beauftragten" .no
  | .unknown => gap exemptionSource "Urheber der berücksichtigten wesentlichen Planungsvorgaben"
  | .disputed => fact exemptionSource "Urheberschaft der Planungsvorgaben ist streitig" .disputed

inductive PlanningAllocation where
  | submitted (part : Part) (created : Occurrence) (author : PlanningAuthor)
      (essentialPlanningCriteriaActuallyCreated : Evidence) (coversThisDocumentPortion : Evidence)
      (otherPlanningForThisPortionCheckedAndExcluded : Evidence)
  | notCovered (absenceEstablishedForThisPortion : Evidence)
  | unknown | disputed
  deriving Repr

def PlanningAllocation.exempts (p : PlanningAllocation) (d : Part) (c : ConstructionContext)
    (latest : Datum Tick) : Guard :=
  match p with
  | .submitted forPart created author essential covers otherExcluded =>
    if forPart != d then gap exemptionSource "Der vorgelegte Planungsbefund ist diesem Dokumentteil zugeordnet"
    else .any [
      .all [
        fact exemptionSource "Die Planungsvorgaben sind bezeichnet" (if created.name.isEmpty then .unknown else .yes),
        created.observed c.asOf "Wesentliche Planungsvorgaben sind tatsächlich erstellt" [exemptionSource],
        latest.checked "Rechtlich bestimmte Grenze für rechtzeitig vorliegende Planungsvorgaben" [exemptionSource] fun deadline =>
          .check "Vorgaben des Verbrauchers lagen rechtzeitig für die zu prüfende Phase vor" (created.atTime ≤ deadline),
        author.qualifies c,
        fact exemptionSource "Gerade diese Vorgaben sind für die betreffende Planung wesentlich" essential,
        fact exemptionSource "Die Vorgaben decken den genau bezeichneten Teil der benötigten Unterlagen ab" covers],
      fact exemptionSource "Weitere einschlägige Planungsvorgaben für genau diesen Teil sind vorhanden"
        (absentEvidence otherExcluded)]
  | .notCovered checked =>
    fact exemptionSource "Für genau diesen benötigten Dokumentteil bestehen einschlägige Planungsvorgaben des Verbrauchers"
      (absentEvidence checked)
  | .unknown => gap exemptionSource "Vom Verbraucher erstellte wesentliche Planungsvorgaben für genau diesen Dokumentteil"
  | .disputed => fact exemptionSource "Planungsvorgaben und ihre Zuordnung zu diesem Teil sind streitig" .disputed

structure AuthorityNeeds where
  part : Part
  phase : Phase
  authority : String
  legalRequirement : String
  requiredForProof : Evidence := .unknown
  deriving Repr

def AuthorityNeeds.qualifies (a : AuthorityNeeds) (d : Part) (p : Phase) : Guard := .all [
  .check "Behördennachweis ist demselben Dokumentteil und derselben Bauphase zugeordnet"
    (a.part == d && a.phase == p && !a.authority.isEmpty && !a.legalRequirement.isEmpty),
  fact p.source (match p with
    | .preparation => "Dieser Anteil wird für den behördlichen Nachweis der künftig rechtmäßigen Ausführung benötigt"
    | .completion => "Dieser Anteil wird für den behördlichen Nachweis der vorschriftsgemäßen tatsächlichen Ausführung benötigt")
    a.requiredForProof]

structure ThirdPartyNeeds where
  part : Part
  phase : Phase
  thirdParty : String
  condition : String
  demand : Occurrence
  expectation : Occurrence
  demandedProofOfThisCondition : Evidence := .unknown
  neededPortionProvesThisCondition : Evidence := .unknown
  contractorArousedLegitimateExpectationForThisCondition : Evidence := .unknown
  deriving Repr

def ThirdPartyNeeds.qualifies (t : ThirdPartyNeeds) (d : Part) (p : Phase) (c : ConstructionContext) : Guard := .all [
  .check "Dritter und die für diesen Dokumentteil einschlägige Bedingung sind bezeichnet"
    (t.part == d && t.phase == p && !t.thirdParty.isEmpty && !t.condition.isEmpty &&
      t.thirdParty != c.contract.customer && t.thirdParty != c.contract.business),
  .check "Nachweisverlangen und das Wecken der Erwartung sind bezeichnet"
    (!t.demand.name.isEmpty && !t.expectation.name.isEmpty),
  (if t.demand.name == t.expectation.name && t.demand.atTime != t.expectation.atTime then
    fact thirdSource "Dieselbe Kennung bezeichnet das Verlangen und das Wecken der Erwartung zu verschiedenen Zeitpunkten" .disputed
  else .top),
  t.demand.observed c.asOf "Nachweisverlangen des Dritten" [thirdSource],
  t.expectation.observed c.asOf "Verhalten des Unternehmers, das die Erwartung geweckt hat" [thirdSource],
  fact thirdSource "Der Dritte verlangt einen Nachweis für genau diese Bedingung" t.demandedProofOfThisCondition,
  fact thirdSource "Der bezeichnete Anteil wird für den Nachweis genau dieser Bedingung benötigt"
    t.neededPortionProvesThisCondition,
  fact thirdSource "Der Unternehmer hat beim Verbraucher die berechtigte Erwartung gerade für diese Bedingung geweckt"
    t.contractorArousedLegitimateExpectationForThisCondition]

inductive Reason where
  | authority (need : AuthorityNeeds)
  | thirdParty (need : ThirdPartyNeeds)
  deriving Repr

def Reason.qualifies (r : Reason) (d : Part) (p : Phase) (c : ConstructionContext) : Guard :=
  match r with
  | .authority n => n.qualifies d p
  | .thirdParty n => n.qualifies d p c

structure Duty where
  part : Part
  phase : Phase
  reason : Reason
  planning : PlanningAllocation
  contractuallyOwedPerformance : Evidence := .unknown
  latestTimelyMomentForPlanningCriteria : Datum Tick := .unknown
  deriving Repr

def Duty.inScope (d : Duty) (c : ConstructionContext) : Guard := .all [
  c.chapterApplies,d.part.bound c d.phase.source,
  fact d.phase.source "Gegenstand des Nachweises ist eine geschuldete Bauleistung dieses Vertrags" d.contractuallyOwedPerformance,
  d.reason.qualifies d.part d.phase c]

def Duty.exempted (d : Duty) (c : ConstructionContext) : Guard :=
  .all [d.inScope c, .check "Die Ausnahme erfasst die Unterlagen vor Ausführungsbeginn" (d.phase == .preparation),
    d.planning.exempts d.part c d.latestTimelyMomentForPlanningCriteria]

def Duty.owed (d : Duty) (c : ConstructionContext) : Guard :=
  .all [d.inScope c, match d.phase with
    | .preparation => .deny (d.planning.exempts d.part c d.latestTimelyMomentForPlanningCriteria)
    | .completion => .top]

/-- A legally assessed advance deadline uses the first execution of the identified performance,
    whereas the final-document deadline uses completion of the entire work. -/
inductive Timing where
  | beforeExecution (part : Part) (executionStarts : Datum Tick) (lastTimelyMoment : Datum Tick)
      (legalTimelinessEstablished : Evidence)
  | atCompletion (contract : String) (work : String) (finished : Occurrence) (isCompletionOfTheWholeWork : Evidence)
  | unknown | disputed
  deriving Repr

def Timing.established (t : Timing) (d : Duty) (c : ConstructionContext) : Guard :=
  match d.phase,t with
  | .preparation,.beforeExecution part start deadline legal => .all [
    .check "Ausführungsbeginn betrifft dieselbe geschuldete Leistung und denselben Dokumentteil" (part == d.part),
    fact plannedSource "Zeit für rechtzeitige vorherige Erstellung und Übergabe ist rechtlich beurteilt" legal,
    start.checked "Beginn der Ausführung dieser Leistung" [plannedSource] fun begins =>
      deadline.checked "Letzter rechtzeitiger Zeitpunkt vor Beginn der Ausführung" [plannedSource] fun latest =>
        .check "Letzter rechtzeitiger Zeitpunkt liegt vor Beginn der Ausführung derselben Leistung" (latest < begins)]
  | .completion,.atCompletion contract work finished applies => .all [
    .check "Fertigstellung ist demselben Vertrag und Werk zugeordnet"
      (contract == d.part.contract && work == d.part.work && !finished.name.isEmpty),
    finished.observed c.asOf "Fertigstellung des Werks" [completionSource],
    .check "Fertigstellung liegt beim oder nach dem Vertragsschluss" (c.contract.atTime ≤ finished.atTime),
    fact completionSource "Das gesamte bezeichnete Werk ist fertiggestellt" applies]
  | _,.unknown => gap d.phase.source "Für diese Unterlagen ist die zeitliche Grenze festgestellt"
  | _,.disputed => fact d.phase.source "Zeitliche Grenze für diese Unterlagen ist streitig" .disputed
  | _,_ => gap d.phase.source "Die zeitliche Grenze ist für die zu prüfende Bauphase festgestellt"

def Timing.latest (t : Timing) (d : Duty) (c : ConstructionContext) : Option Tick :=
  if !(t.established d c).established then none else
    match t with
    | .beforeExecution _ _ last _ => last.value?
    | .atCompletion _ _ finished _ => some finished.atTime
    | _ => none

structure Fulfilment where
  part : Part
  creator : String
  recipient : String
  created : Occurrence
  received : Occurrence
  relevantCompletedProofAvailable : Evidence := .unknown
  deriving Repr

def Fulfilment.delivered (f : Fulfilment) (d : Duty) (c : ConstructionContext) : Guard := .all [
  .check "Erstellungs- und Herausgabebeleg betreffen den konkreten Dokumentteil, Unternehmer und Verbraucher"
    (f.part == d.part && f.creator == c.contract.business && f.recipient == c.contract.customer &&
      !f.created.name.isEmpty && !f.received.name.isEmpty),
  (if f.created.name == f.received.name && f.created.atTime != f.received.atTime then
    fact d.phase.source "Dieselbe Ereigniskennung bezeichnet Erstellung und Herausgabe mit verschiedenen Zeitpunkten" .disputed
  else .top),
  f.created.observed c.asOf "Erstellung der Unterlagen" [d.phase.source],
  f.received.observed c.asOf "Herausgabe und Erhalt der Unterlagen" [d.phase.source],
  fact d.phase.source "Das fertig herausgegebene Dokument enthält den konkret benötigten Nachweis"
    f.relevantCompletedProofAvailable,
  .check "Die Unterlagen sind spätestens bei der Herausgabe erstellt" (f.created.atTime ≤ f.received.atTime)]

def Fulfilment.onTime (f : Fulfilment) (d : Duty) (t : Timing) (c : ConstructionContext) : Guard := .all [
  d.owed c,f.delivered d c,t.established d c,
  (match d.phase,d.latestTimelyMomentForPlanningCriteria,t.latest d c with
   | .preparation,.found start,some supplied =>
     if start == supplied then .top
     else fact plannedSource "Erforderliche Rechtzeitigkeit ist für Planungsausnahme und Herausgabe widersprüchlich datiert" .disputed
   | .preparation,.disputed,_ => fact plannedSource "Zeitgrenze der Planungsausnahme ist streitig" .disputed
   | _,_,_ => .top),
  match t.latest d c with
  | some endAt => .check s!"Die Unterlagen sind spätestens am zugeordneten Zeitpunkt t={endAt} bereitgestellt"
      (f.received.atTime ≤ endAt)
  | none => gap d.phase.source "Zeitgrenze für die rechtzeitige Fertigstellung und Herausgabe"]

end GermanLegalLean.BGB.ConsumerConstructionDocuments
