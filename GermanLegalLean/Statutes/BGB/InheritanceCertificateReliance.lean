import GermanLegalLean.Statutes.BGB.InheritanceCertificates
import GermanLegalLean.Statutes.BGB.EstateCommunity

namespace GermanLegalLean.BGB.InheritanceCertificateReliance

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open InheritanceCertificates (Estate DocumentKey Certificate LifeOfCertificate Restriction)

abbrev entitlementSource := "bgb.2365.1.presumption-that-the-named-heir-has-the-claimed-inheritance-right"
abbrev restrictionsSource := "bgb.2365.1.presumption-against-other-restricting-orders"
abbrev acquireSource := "bgb.2366.1.public-reliance-on-the-certificate-for-the-specified-acquisitions"
abbrev defectSource := "bgb.2366.1.acquirer-knows-the-relevant-inaccuracy"
abbrev recallKnowledgeSource := "bgb.2366.1.acquirer-knows-the-probate-court-demanded-return-for-inaccuracy"
abbrev performanceSource := "bgb.2367.1.corresponding-reliance-for-rendered-performance-on-an-estate-right"
abbrev dispositionSource := "bgb.2367.1.corresponding-reliance-for-another-disposition-of-an-estate-right"

inductive TargetKind where
  | thing | rightInThing | estateClaim
  deriving BEq, Repr

structure Target where
  caseId : String
  estate : String
  id : String
  kind : TargetKind
  underlyingThing : String := ""
  isInGermanyUnderTheApplicableRules : Evidence := .unknown
  deriving BEq, Repr

def Target.bound (x : Target) (e : Estate) : Bool :=
  x.caseId == e.caseId && x.estate == e.estate && !x.id.isEmpty &&
    (x.kind != .rightInThing || (!x.underlyingThing.isEmpty && x.underlyingThing != x.id))

def Target.within (x : Target) (c : Certificate) (source : String) : Guard := .all [
  .check "Gegenstand, Forderung oder Recht sind dem geprüften Nachlass eindeutig zugeordnet" (x.bound c.estate),
  match c.scope with
  | .estate => .top
  | .domesticOnly => fact source "Für den gegenständlich beschränkten Erbschein ist dieser Gegenstand rechtlich im Inland belegen"
      x.isInGermanyUnderTheApplicableRules]

structure Presumption where
  certificate : Certificate
  life : LifeOfCertificate
  named : String
  asOf : Tick
  subjectMatter : Option Target := none

def Presumption.identifiedHeir (p : Presumption) (source : String) : Guard := .all [
  p.life.available p.certificate p.asOf source,p.certificate.decoded source,
  .check "Die bezeichnete Person ist in der konkret geltenden Fassung als Erbe ausgewiesen"
    (p.certificate.namedHeir p.named).isSome,
  p.subjectMatter.elim .top (·.within p.certificate source)]

def Presumption.namedPosition (p : Presumption) : Guard := p.identifiedHeir entitlementSource

def Presumption.noAdditionalRestrictions (p : Presumption) : Guard :=
  p.identifiedHeir restrictionsSource

def Presumption.findings (p : Presumption) : List (Branch String) :=
  let c := p.certificate
  let breadth := match c.scope with | .estate => "im ausgewiesenen Nachlass" | .domesticOnly => "im ausgewiesenen Inlandsumfang"
  let subject := c.version ++ " · " ++ p.named ++ p.subjectMatter.elim "" (fun x => " · " ++ x.id)
  let quota := match (c.namedHeir p.named).bind (·.share.statedFraction) with
    | some q => s!", Angabe zum Erbteil {q}"
    | none => ""
  let orders := if c.orders.isEmpty then "keine Anordnung im Erbschein angegeben"
    else String.intercalate ", " (c.orders.map (fun r => r.clause ++ " · " ++ r.extent))
  [emit "2365-the-identified-estate-position-is-presumed" subject
    s!"Das angegebene Erbrecht wird {breadth} widerlegbar vermutet{quota}."
    entitlementSource p.namedPosition (some p.asOf),
   emit "2365-presumed-free-of-other-restrictions-within-the-certified-scope" subject
    s!"Im konkret bescheinigten Umfang wird vermutet, dass keine weiteren Beschränkungen aus Anordnungen bestehen. Ausgewiesene Anordnungen: {orders}."
    restrictionsSource p.noAdditionalRestrictions (some p.asOf)]

inductive Acquisition where
  | thing | rightInThing | releaseFromEstateClaim
  deriving BEq, Repr

def Acquisition.target : Acquisition → TargetKind
  | .thing => .thing
  | .rightInThing => .rightInThing
  | .releaseFromEstateClaim => .estateClaim

def Acquisition.label : Acquisition → String
  | .thing => "Erwerb eines Erbschaftsgegenstands"
  | .rightInThing => "Erwerb eines Rechts an einem Erbschaftsgegenstand"
  | .releaseFromEstateClaim => "Erwerb der Befreiung von einem zur Erbschaft gehörenden Recht"

inductive PerformanceExtent where
  | money (minorUnits : Nat) (currency allocatedTo : String)
  | nonMonetary (specificPerformance allocatedTo : String)
  deriving BEq, Repr

def PerformanceExtent.supplied : PerformanceExtent → Bool
  | .money n currency allocation => 0 < n && !currency.isEmpty && !allocation.isEmpty
  | .nonMonetary performance allocation => !performance.isEmpty && !allocation.isEmpty

def PerformanceExtent.label : PerformanceExtent → String
  | .money n currency allocation => s!"{n} kleinste Währungseinheiten {currency} · {allocation}"
  | .nonMonetary performance allocation => performance ++ " · " ++ allocation

inductive Direction where
  | acquiring (mode : Acquisition) (legalAcquisitionStepsApartFromThisPreciselyDisputedAuthorityAreSettled : Evidence)
  | paying (renderedToApparentRightHolder : Evidence) (matchedExtentOfThisEstateRight : PerformanceExtent)
  | otherwiseDisposing (designatedDisposition : String) (containsAnEffectiveDispositionExceptForThePreciselyDisputedAuthority : Evidence)
      (legallyFallsOutsideAllThreeModesOf2366 : Evidence)
  | merelyPromised | unknown | disputed
  deriving Repr

def Direction.description : Direction → String
  | .acquiring kind _ => kind.label
  | .paying _ scope => "Bewirkte Leistung im Umfang " ++ scope.label
  | .otherwiseDisposing designation .. => "Verfügung über das Erbschaftsrecht " ++ designation
  | _ => "noch zu bestimmender rechtlicher Vorgang"

inductive EffectKey where
  | acquisition (acquired : Acquisition)
  | performance (extent : PerformanceExtent)
  | disposition (designation : String)
  | promise | unknown | disputed
  deriving BEq, Repr

def Direction.effectKey : Direction → EffectKey
  | .acquiring mode _ => .acquisition mode
  | .paying _ extent => .performance extent
  | .otherwiseDisposing effect .. => .disposition effect
  | .merelyPromised => .promise
  | .unknown => .unknown
  | .disputed => .disputed

structure TrafficKey where
  caseId : String
  estate : String
  decedent : String
  apparent : String
  other : String
  subject : String
  subjectKind : TargetKind
  parentThing : String
  occurrence : String
  atTime : Tick
  effect : EffectKey
  deriving BEq, Repr

structure AssumedDeathRef where
  caseId : String
  estate : String
  person : String
  decisionId : String
  court : String
  ordered : String
  orderedAt : Tick
  effective : String
  effectiveAt : Tick
  assumedDeathAt : Tick
  basis : String
  deriving BEq, Repr

inductive AssetContext where
  | actualEstate (belongsInThisScope : Evidence)
  | onAssumedDeath (deathDecision : AssumedDeathRef) (bearsOnTheEstateAtTheStipulatedDate : Evidence)
  | unknown | disputed
  deriving Repr

def AssetContext.matches (a : AssetContext) (decision : Option AssumedDeathRef) (source : String) : Guard :=
  match a,decision with
  | .actualEstate e,none => fact source "Der konkret geprüfte Gegenstand beziehungsweise das Recht gehört tatsächlich zur Erbschaft" e
  | .onAssumedDeath decisionId e,some d => .all [
    .check "Gegenstandsbezug betrifft genau den aus der bezeichneten VerschG-Entscheidung abgeleiteten hypothetischen Erbfall"
      (!decisionId.decisionId.isEmpty && decisionId == d),
    fact source "Der bezeichnete Gegenstand oder das Recht wäre im bei dieser Todeszeit aufzubauenden Nachlass enthalten" e]
  | .unknown,_ => gap source "Nachlasszugehörigkeit des genau bezeichneten Gegenstands oder Rechts ist für diesen Weg festgestellt"
  | .disputed,_ => fact source "Zugehörigkeit des konkreten Gegenstands oder Rechts zum erfassten Nachlass ist streitig" .disputed
  | _,_ => gap source "Der Nachlassbezug wurde für den konkret ausgewerteten Rechtsgrund festgestellt"

structure TrafficAct where
  estate : Estate
  apparent : String
  other : String
  transaction : Occurrence
  target : Target
  objectBasis : AssetContext
  direction : Direction
  actualInteractionBetweenBothIdentifiedPeopleInTheseRoles : Evidence := .unknown
  implementationApartFromTheSingleApparentAuthorityQuestion : Evidence := .unknown
  deriving Repr

def TrafficAct.key (a : TrafficAct) : TrafficKey := ⟨a.estate.caseId,a.estate.estate,a.estate.decedent,
  a.apparent,a.other,a.target.id,a.target.kind,a.target.underlyingThing,a.transaction.name,a.transaction.atTime,a.direction.effectKey⟩

def TrafficAct.bound (a : TrafficAct) (source : String) (hypotheticalDeath : Option AssumedDeathRef := none) : Guard := .all [
  a.estate.identified source,
  .check "Der konkrete Vorgang bestimmt beide Beteiligten in ihren Rollen und den Nachlassgegenstand"
    (!a.apparent.isEmpty && !a.other.isEmpty && a.apparent != a.other && a.apparent != a.estate.decedent &&
      !a.transaction.name.isEmpty && a.target.bound a.estate),
  a.transaction.observed a.estate.asOf "Berücksichtigter dinglicher oder tatsächlich ausgeführter Vorgang" [source],
  a.objectBasis.matches hypotheticalDeath source,
  fact source "Beide konkret bezeichneten Personen haben in den erfassten Rollen an genau diesem Vorgang teilgenommen"
    a.actualInteractionBetweenBothIdentifiedPeopleInTheseRoles,
  fact source "Die übrigen Voraussetzungen dieses konkret bezeichneten Geschäfts oder dieser Leistung sind unabhängig vom Legitimationsnachweis geklärt"
    a.implementationApartFromTheSingleApparentAuthorityQuestion]

def TrafficAct.acquires (a : TrafficAct) (hypotheticalDeath : Option AssumedDeathRef := none) : Guard := .all [
  a.bound acquireSource hypotheticalDeath,
  match a.direction with
  | .acquiring mode legal => .all [
    .check "Die zum Erwerb geltend gemachte gesetzliche Fallgruppe entspricht dem konkreten Gegenstand" (mode.target == a.target.kind),
    fact acquireSource "Die konkreten rechtsgeschäftlichen Erwerbsschritte liegen vor. Die Legitimationsfrage ist gesondert."
      legal]
  | .unknown => gap acquireSource "Welcher tatsächlich geprüfte Erwerb nach § 2366 vorliegt, ist rechtlich eingeordnet"
  | .disputed => fact acquireSource "Die den Erwerb tragende Handlung ist streitig" .disputed
  | _ => .bottom]

def TrafficAct.renders (a : TrafficAct) (hypotheticalDeath : Option AssumedDeathRef := none) : Guard := .all [
  a.bound performanceSource hypotheticalDeath,
  match a.direction with
  | .paying actual extent => .all [
    .check "Die bewirkte Leistung bezieht sich auf genau eine im Nachlass erfasste, bezeichnete Forderung und einen ausdrücklich bezeichneten Umfang"
      (a.target.kind == .estateClaim && extent.supplied),
    fact performanceSource "Die Leistung wurde an den konkret als Rechtsinhaber auftretenden Empfänger für dieses Recht tatsächlich bewirkt" actual]
  | .unknown => gap performanceSource "Bewirkte Leistung und Nachlassrecht sind für die konkrete Gegenpartei festgestellt"
  | .disputed => fact performanceSource "Die konkret behauptete Leistung ist für das bestimmte Recht streitig" .disputed
  | _ => .bottom]

def TrafficAct.disposes (a : TrafficAct) (hypotheticalDeath : Option AssumedDeathRef := none) : Guard := .all [
  a.bound dispositionSource hypotheticalDeath,
  match a.direction with
  | .otherwiseDisposing term concrete outside => .all [
    .check "Die konkrete von § 2367 erfasste Verfügung über ein Nachlassrecht ist bezeichnet"
      (a.target.kind == .estateClaim && !term.isEmpty),
    fact dispositionSource "Das genau bezeichnete Rechtsgeschäft enthält eine Verfügung über dieses Recht" concrete,
    fact dispositionSource "Die rechtlich eingeordnete Verfügung erfüllt keine der drei Erwerbsalternativen des § 2366" outside]
  | .unknown => gap dispositionSource "Konkrete Verfügung über die Nachlassforderung außerhalb des § 2366 ist bestimmt"
  | .disputed => fact dispositionSource "Die rechtliche Einordnung als von § 2367 erfasste Verfügung ist streitig" .disputed
  | _ => .bottom]

def TrafficAct.covered (a : TrafficAct) (hypotheticalDeath : Option AssumedDeathRef := none) : Guard :=
  .any [a.acquires hypotheticalDeath,a.renders hypotheticalDeath,a.disposes hypotheticalDeath]

structure OrderEffect where
  order : Restriction
  limitsThisParticularOperation : Evidence := .unknown
  deriving Repr

structure OrderReview where
  document : DocumentKey
  transaction : TrafficKey
  addressed : List OrderEffect := []
  deriving Repr

def OrderReview.compatible (r : OrderReview) (c : Certificate) (a : TrafficAct) (source : String) : Guard :=
  if r.document != c.key || r.transaction != a.key then gap source
    "Gelesene Anordnungen werden für genau diese Zeugnisfassung und genau diesen Vorgang ausgelegt"
  else
    let records := r.addressed.map (·.order)
    if records.eraseDups.length != records.length || !c.orders.all records.contains || !records.all c.orders.contains then
      gap source "Auswirkungen sämtlicher in der konkret zugeordneten Urkunde angegebener Beschränkungen sind für diesen Vorgang beurteilt"
    else .all (r.addressed.map fun x =>
      .deny (fact source s!"Die angegebene Anordnung {x.order.clause} im Umfang {x.order.extent} beschränkt diesen konkreten Vorgang"
        x.limitsThisParticularOperation))

structure JudicialReturnDemand where
  document : DocumentKey
  court : String
  sent : Occurrence
  becauseOfErroneousContent : Evidence := .unknown
  factuallyAndLegallyDirectedToReturnThisVersion : Evidence := .unknown
  deriving Repr

def JudicialReturnDemand.establishedAt (d : JudicialReturnDemand) (c : Certificate) (a : TrafficAct) : Guard := .all [
  .check "Die konkret bekannte Rückgabeforderung stammt vom Nachlassgericht und betrifft dieselbe Erbscheinfassung"
    (d.document == c.key && d.court == c.estate.probateCourt && !d.sent.name.isEmpty),
  d.sent.observed a.transaction.atTime "Rückgabeverlangen des Nachlassgerichts zu dieser Fassung" [recallKnowledgeSource],
  strictlyBefore c.issued d.sent recallKnowledgeSource "Rückgabeverlangen betrifft den bereits tatsächlich erteilten Erbschein",
  strictlyBefore d.sent a.transaction recallKnowledgeSource "Die nachgewiesene gerichtliche Forderung ging dem konkreten Vorgang zeitlich voraus",
  fact recallKnowledgeSource "Das Nachlassgericht verlangt die Rückgabe wegen Unrichtigkeit dieses Erbscheins" d.becauseOfErroneousContent,
  fact recallKnowledgeSource "Gericht und Empfänger beziehen sich im Rückgabeverlangen wirksam auf diese Ausfertigung"
    d.factuallyAndLegallyDirectedToReturnThisVersion]

def JudicialReturnDemand.contradictsKnowledgeOfAnEarlierDemand (d : JudicialReturnDemand) (c : Certificate) (a : TrafficAct) : Bool :=
  d.document == c.key && d.court == c.estate.probateCourt && !d.sent.name.isEmpty && d.sent.established == .yes &&
    d.becauseOfErroneousContent == .yes && d.factuallyAndLegallyDirectedToReturnThisVersion == .yes &&
    a.transaction.atTime < d.sent.atTime && d.sent.atTime ≤ a.estate.asOf

inductive DemandKnowledge where
  | noneKnownAfterExamination (knowledgeOfAnyRelevantJudicialDemandExcluded : Evidence)
  | withSpecifiedDemand (demand : JudicialReturnDemand) (knownAtTransaction : Evidence)
  | unknown | disputed
  deriving Repr

def DemandKnowledge.admits (p : DemandKnowledge) (c : Certificate) (a : TrafficAct) : Guard := match p with
  | .noneKnownAfterExamination e => fact recallKnowledgeSource "Kenntnis eines wirksamen gerichtlichen Rückgabeverlangens wegen dieser Unrichtigkeit ist für diesen Zeitpunkt ausgeschlossen" e
  | .withSpecifiedDemand d e =>
    let exact := d.establishedAt c a
    if exact.established then .deny (fact recallKnowledgeSource
      "Die betroffene Person kannte das konkrete Rückgabeverlangen des Nachlassgerichts schon beim Vorgang" e)
    else if (e == .yes && d.contradictsKnowledgeOfAnEarlierDemand c a) || exact.gaps.any (·.evidence == .disputed) then fact recallKnowledgeSource
      "Identität oder zeitliche Geltung des als bekannt beschriebenen gerichtlichen Rückgabeverlangens ist streitig" .disputed
    else gap recallKnowledgeSource "Ob ein für diesen Vorgang erhebliches gerichtliches Rückgabeverlangen bekannt war, bleibt gesondert zu klären"
  | .unknown => gap recallKnowledgeSource "Kenntnis eines Rückgabeverlangens wegen Unrichtigkeit ist am Vorgangszeitpunkt geklärt"
  | .disputed => fact recallKnowledgeSource "Kenntnis des zugeordneten Rückgabeverlangens ist streitig" .disputed

structure Knowledge where
  document : DocumentKey
  transaction : TrafficKey
  knowsRelevantDefectAtTheTransaction : Evidence := .unknown
  judicialRecall : DemandKnowledge := .unknown
  deriving Repr

def Knowledge.admits (k : Knowledge) (c : Certificate) (a : TrafficAct) : Guard :=
  if k.document != c.key || k.transaction != a.key then gap defectSource "Die maßgebliche Kenntnisakte betrifft beide konkreten Kennungen"
  else .all [
    .deny (fact defectSource "Der Dritte kannte die für dieses Rechtsgeschäft erhebliche Unrichtigkeit des Erbscheins bei seiner Vornahme"
      k.knowsRelevantDefectAtTheTransaction),k.judicialRecall.admits c a]

inductive SharedAuthorityBasis where
  | collectiveDisposition (assessment : EstateCommunity.CollectiveActs.Facts) (eventId : String)
      (actualDispositionInThatFileIsExactlyThisAct : Evidence)
  | actingTogether (otherHeirs : List String) (allRequiredParticipantsJoinedInTheSpecificAct : Evidence)
  | representedCommunity (legalAuthority : String) (powerToActForTheRequiredCoheirs : Evidence)
  | separatelyAuthorized (legalBasis : String) (thatBasisAllowsExactlyThisModeAndExtent : Evidence)
  | unknown | disputed
  deriving Repr

structure SharedAuthority where
  document : DocumentKey
  transaction : TrafficKey
  role : SharedAuthorityBasis
  deriving Repr

def SharedAuthority.supported (f : SharedAuthority) (c : Certificate) (a : TrafficAct) (source : String) : Guard :=
  if f.document != c.key || f.transaction != a.key then gap source
    "Mitwirkung oder eigene Befugnis ist zur konkreten Urkunde und zur genau geprüften Verfügung oder Leistung festgestellt"
  else match f.role with
  | .collectiveDisposition review event identity =>
    let scope := review.community.context
    .all [.check "Die bereits geprüfte gemeinschaftliche Verfügung ist mit genau diesem Nachlass, Vorgang und Gegenstand verknüpft"
      (scope.id == a.estate.caseId && scope.estate == a.estate.estate && scope.decedent == a.estate.decedent &&
        scope.asOf == a.estate.asOf && event == a.transaction.name && a.target.kind == .thing && review.item.id == a.target.id),
      fact source "Der tatsächliche Verfügungsvorgang der Gemeinschaft betrifft diese nachgewiesene Erklärung und die bezeichnete Erwerbsseite" identity,
      review.disposition.elim (gap source "Die konkrete gemeinschaftliche Verfügung wurde im § 2040-Ausschnitt geprüft") (fun d => .all [
        .check "Der bereits beurteilte gemeinschaftliche Vorgang hat genau diesen Einzelumfang und Beteiligten"
          (d.purportedTransfer.time == some a.transaction.atTime && d.representedAsCollective.contains a.apparent),
        (review.findings.find? (·.id == "joint-disposition-over-estate-item-observed")).elim
          (gap source "Befund zur gerichtsfest zugeordneten gemeinschaftlichen Verfügung ist ermittelt") (·.guard)])]
  | .actingTogether others confirmed => .all [
    .check "Die weiteren Miterben sind als verschiedene Personen bei diesem rechtlich gemeinsamen Vorgang bezeichnet"
      (!others.isEmpty && others.eraseDups.length == others.length && others.all (fun p => !p.isEmpty && p != a.apparent) &&
        c.contents.holders.all (fun person => person == a.apparent || others.contains person)),
    fact source "Alle für diesen konkret bestimmten Gegenstand und Vorgang erforderlichen Miterben haben tatsächlich mitgewirkt" confirmed]
  | .representedCommunity authorization e => .all [
    .check "Die genaue Vertretungsgrundlage für die Erbengemeinschaft ist bezeichnet" !authorization.isEmpty,
    fact source "Die Vertretungsmacht deckt die rechtlich erforderlichen Miterben und den genauen ausgewerteten Vorgang" e]
  | .separatelyAuthorized basis e => .all [.check "Eine konkret geltende eigene Befugnis trotz der Miterbenstellung ist bezeichnet" !basis.isEmpty,
    fact source "Die belegte eigene Befugnis erfasst gerade diese Erwerbsart oder Leistung im beurteilten Umfang" e]
  | .unknown => gap source "Mitwirkung, Vertretung oder eigene Befugnis beim konkret geprüften Miterbenvorgang ist festgestellt"
  | .disputed => fact source "Erforderliche Mitwirkung oder Befugnis für genau diesen Miterbenvorgang ist streitig" .disputed

structure Reliance where
  document : Certificate
  life : LifeOfCertificate
  act : TrafficAct
  lawfulnessOfOrders : OrderReview
  knowledge : Knowledge
  sharedAuthority : Option SharedAuthority := none
  deriving Repr

def Reliance.scope (r : Reliance) (source : String) : Guard :=
  let c := r.document
  let a := r.act
  .all [.check "Bewertung, Zeugnis und Vorgang betreffen denselben Nachlass und Erblasser"
      (a.estate.caseId == c.estate.caseId && a.estate.estate == c.estate.estate && a.estate.decedent == c.estate.decedent &&
        a.estate.asOf == c.estate.asOf),
    (Presumption.mk c r.life a.apparent a.transaction.atTime (some a.target)).identifiedHeir source,
    strictlyBefore c.issued a.transaction source "Der tatsächlich erteilte Erbschein lag bei diesem rechtlich getrennten Vorgang bereits vor",
    r.lawfulnessOfOrders.compatible c a source,
    (match c.namedHeir a.apparent with
     | some ⟨_,.sole⟩ => .top
     | _ => r.sharedAuthority.elim (gap source "Aus einer Miterbenstellung allein folgt keine Befugnis am konkreten Nachlassgegenstand oder Recht")
         (·.supported c a source))]

def Reliance.acquisition (r : Reliance) : Guard :=
  .all [r.scope acquireSource,r.act.acquires,r.knowledge.admits r.document r.act]

def Reliance.performance (r : Reliance) : Guard :=
  .all [r.scope performanceSource,r.act.renders,r.knowledge.admits r.document r.act]

def Reliance.disposition (r : Reliance) : Guard :=
  .all [r.scope dispositionSource,r.act.disposes,r.knowledge.admits r.document r.act]

def Reliance.findings (r : Reliance) : List (Branch String) :=
  let a := r.act
  let c := r.document
  let subject := c.version ++ " · " ++ a.other ++ " · " ++ a.apparent ++ " · " ++ a.target.id ++ " · " ++ a.direction.description
  let time := some a.transaction.atTime
  [emit "2366-public-reliance-benefits-the-acquirer-for-the-particular-acquisition" subject
    "Für den bezeichneten Erwerb gilt zugunsten des Dritten der Erbscheininhalt im Umfang der gesetzlichen Vermutung als richtig."
    acquireSource r.acquisition time,
   emit "2366-established-knowledge-of-the-defect-excludes-reliance" subject
    "Die konkrete bei Erwerb vorhandene Kenntnis der erheblichen Unrichtigkeit schließt den Schutz aus § 2366 aus."
    defectSource (.all [r.scope acquireSource,a.acquires,
      .check "Die Kenntnis ist genau dem Erwerb zugeordnet" (r.knowledge.document == c.key && r.knowledge.transaction == a.key),
      fact defectSource "Die konkrete Unrichtigkeit war dem Erwerber bekannt" r.knowledge.knowsRelevantDefectAtTheTransaction]) time,
   emit "2366-established-knowledge-of-the-probate-court-demand-excludes-reliance" subject
    "Die Kenntnis des für dieselbe Fassung wegen Unrichtigkeit erklärten Rückgabeverlangens des Nachlassgerichts schließt den Schutz aus § 2366 aus."
    recallKnowledgeSource (.all [r.scope acquireSource,a.acquires,
      .check "Die Kenntnis ist genau dem Erwerb zugeordnet" (r.knowledge.document == c.key && r.knowledge.transaction == a.key),
      match r.knowledge.judicialRecall with
      | .withSpecifiedDemand d e => .all [d.establishedAt c a,fact recallKnowledgeSource "Der konkret geprüfte Dritte kannte dieses Rückgabeverlangen" e]
      | .unknown => gap recallKnowledgeSource "Kenntnis des konkret begründeten Rückgabeverlangens ist festgestellt"
      | .disputed => fact recallKnowledgeSource "Kenntnis des konkret begründeten Rückgabeverlangens ist streitig" .disputed
      | .noneKnownAfterExamination e => .deny (fact recallKnowledgeSource "Kenntnis eines maßgeblichen Rückgabeverlangens ist ausgeschlossen" e)]) time,
   emit "2367-public-reliance-for-an-actually-rendered-performance" subject
    "Für die tatsächlich bewirkte Leistung auf das bezeichnete Recht gilt zugunsten des Leistenden die im Erbschein ausgewiesene Stellung des Empfängers in entsprechender Anwendung des § 2366."
    performanceSource r.performance time,
   emit "2367-public-reliance-for-the-designated-other-disposition" subject
    "Für die konkret bezeichnete andere Verfügung über das Erbschaftsrecht gilt die Erbscheinlegitimation zugunsten des Dritten in entsprechender Anwendung des § 2366."
    dispositionSource r.disposition time]

namespace Examples

open InheritanceCertificates.Examples (estate certificate courtEvent)
open Std.Internal (mkRat)

def object : Target := ⟨estate.caseId,estate.estate,"Inventarisierte goldene Taschenuhr",.thing,"",.yes⟩
def estateRight : Target := ⟨estate.caseId,estate.estate,"Anspruch aus Darlehen 3314",.estateClaim,"",.yes⟩
def act : TrafficAct := ⟨estate,certificate.issuedTo,"Clemens Kern",courtEvent "Vollzogene Verfügung A88" 480,
  object,.actualEstate .yes,.acquiring .thing .yes,.yes,.yes⟩

def forTransaction (c : Certificate) (a : TrafficAct) : Reliance :=
  ⟨c,.noInvalidationFoundThroughout c.key c.estate.asOf .yes,a,⟨c.key,a.key,[]⟩,
    ⟨c.key,a.key,.no,.noneKnownAfterExamination .yes⟩,none⟩

private def first : Reliance := forTransaction certificate act
private def acquisitionOfRight : Reliance := forTransaction certificate {act with
  direction := .acquiring .rightInThing .yes,target := ⟨estate.caseId,estate.estate,"Bestimmtes Recht an der Taschenuhr",.rightInThing,object.id,.yes⟩}
private def release : Reliance := forTransaction certificate {act with direction := .acquiring .releaseFromEstateClaim .yes,target := estateRight}
private def merePromise : Reliance := forTransaction certificate {act with direction := .merelyPromised}
private def actualGoodsUnknown : Reliance := forTransaction certificate {act with objectBasis := .unknown}
private def controversy : Reliance := {first with knowledge.knowsRelevantDefectAtTheTransaction := .yes}
private def unknownKnowledge : Reliance := {first with knowledge.knowsRelevantDefectAtTheTransaction := .unknown}
private def demand : JudicialReturnDemand := ⟨certificate.key,estate.probateCourt,
  courtEvent "Aufforderung zur Rückgabe wegen Unrichtigkeit" 416,.yes,.yes⟩
private def knownDemand : Reliance := {first with knowledge.judicialRecall := .withSpecifiedDemand demand .yes}
private def futureDemand : Reliance := {first with knowledge.judicialRecall := .withSpecifiedDemand {demand with sent.atTime := 535} .yes}
private def reusedIssueName : Reliance := forTransaction certificate {act with transaction.name := certificate.issued.name}
private def halfNamed : Certificate := {certificate with contents := .inheritance [⟨act.apparent,.fractional (mkRat 1 2)⟩]}
private def incompleteCommonAction : Reliance := forTransaction halfNamed act
private def completeCommonAction : Reliance :=
  let proof : SharedAuthority := ⟨halfNamed.key,act.key,.actingTogether ["Johanna Meldau als weitere Miterbin"] .yes⟩
  {incompleteCommonAction with sharedAuthority := some proof}

private def ordinaryPayment : TrafficAct := {act with direction := .paying .yes (.money 3000 "EUR" "Erste Rate"),target := estateRight}
private def paying : Reliance := forTransaction certificate ordinaryPayment
private def zero : Reliance := forTransaction certificate {ordinaryPayment with direction := .paying .yes (.money 0 "EUR" "Erste Rate")}
private def sameButAnotherAllocation : Reliance := {paying with act.direction := .paying .yes (.money 30000 "EUR" "Vollständige Restschuld")}
private def varying : Reliance := forTransaction certificate {act with
  direction := .otherwiseDisposing "Bezeichnete Stundungsvereinbarung D97 über Anspruch 3314" .yes .yes,target := estateRight}
private def foreignObject : Reliance := forTransaction {certificate with scope := .domesticOnly}
  {act with target.isInGermanyUnderTheApplicableRules := .no}
private def limited : Restriction := ⟨.subsequentSuccession,"Erhältliche Anordnung NR62",estate.decedent,"Beschränkung am geprüften Gegenstand"⟩
private def withOrder : Reliance :=
  let proof := forTransaction {certificate with orders := [limited]} act
  {proof with lawfulnessOfOrders.addressed := [⟨limited,.yes⟩]}

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem public_reliance_uses_actual_acquisitions_in_the_three_statutory_modes :
    first.acquisition.established && acquisitionOfRight.acquisition.established && release.acquisition.established &&
    release.disposition.established false && merePromise.acquisition.established false &&
    !actualGoodsUnknown.acquisition.established && foreignObject.acquisition.established false := by decide +kernel

theorem presumed_miterbenstellung_has_no_sole_disposal_power :
    (Presumption.mk halfNamed incompleteCommonAction.life act.apparent act.transaction.atTime (some act.target)).namedPosition.established &&
    !incompleteCommonAction.acquisition.established && completeCommonAction.acquisition.established &&
    withOrder.acquisition.established false := by decide +kernel

theorem two_knowledge_exceptions_apply_to_the_bound_prior_events :
    controversy.acquisition.established false && knownDemand.acquisition.established false &&
    !unknownKnowledge.acquisition.established && !unknownKnowledge.acquisition.established false &&
    futureDemand.acquisition.gaps.any (·.evidence == .disputed) && reusedIssueName.acquisition.gaps.any (·.evidence == .disputed) := by decide +kernel

theorem performance_and_other_disposition_preserve_their_exact_extent_and_statutory_path :
    paying.performance.established && paying.acquisition.established false &&
    zero.performance.established false && !sameButAnotherAllocation.performance.established &&
    varying.disposition.established && varying.acquisition.established false := by decide +kernel

private def row (code description : String) (r : Reliance) : PackageCase :=
  let a := r.act
  let p : Presumption := ⟨r.document,r.life,a.apparent,a.transaction.atTime,some a.target⟩
  ⟨"ICRE-" ++ code,description,p.findings ++ r.findings,some a.estate.asOf,[],
    ["Die Auskunft über den Erbschein, die konkrete Legitimationswirkung für den Dritten und die wirkliche Erbenstellung werden getrennt beurteilt. Die übrigen tatsächlichen und rechtlichen Voraussetzungen des Vorgangs sind zugeordnet."]⟩

def cases : List PackageCase := [
  row "OBJECT-ACQUISITION-TRUST-DESPITE-ERROR" "Im nachweislich materiell unrichtigen Erbschein bezeichnete Person überträgt eine bestimmte Uhr. Der Erwerber kannte die maßgebliche Unrichtigkeit und ein gerichtliches Rückgabeverlangen beim Vorgang ausdrücklich nicht." first,
  row "RIGHT-IN-ONE-ESTATE-OBJECT" "Der ausgeführte Erwerb betrifft ein konkret bezeichnetes Recht an der zum Nachlass gehörenden Uhr." acquisitionOfRight,
  row "ACQUISITION-OF-RELEASE-FROM-ESTATE-RIGHT" "Der Schuldner erwirbt eine konkret wirksame Befreiung von dem bezeichneten Nachlassrecht unter den hierfür geprüften Voraussetzungen." release,
  row "MERE-PROMISE-IS-NOT-PERFORMANCE" "Die Parteien haben den Verkauf lediglich versprochen. Es fehlt der vollzogene Erwerbsvorgang." merePromise,
  row "INDETERMINATE-ESTATE-MEMBERSHIP" "Die bezeichnete Uhr wurde durch den Erbscheinserben veräußert. Ihre Zugehörigkeit zum Nachlass ist unbekannt." actualGoodsUnknown,
  row "POSITIVE-KNOWLEDGE-OF-INACCURACY" "Der Erwerber kennt den konkret bezeichneten und für die Uhr erheblichen Fehler des Erbscheins beim Erwerb." controversy,
  row "EXPLICIT-KNOWLEDGE-OF-PRIOR-COURT-DEMAND" "Der Erwerber kennt beim Erwerb die frühere konkrete Rückgabeforderung des Nachlassgerichts wegen Unrichtigkeit." knownDemand,
  row "KNOWN-DEMAND-ISSUED-ONLY-AFTER-THE-TRANSACTION" "Die Akte behauptet Kenntnis beim Erwerb, obwohl das genau bezeichnete Rückgabeverlangen nachweislich erst danach gestellt wird." futureDemand,
  row "ERRONEOUS-INHERITANCE-CERTIFICATE-KNOWLEDGE-OPEN" "Die Unrichtigkeit ist belegt. Die Kenntnis des konkret Erwerbenden bleibt unerhoben." unknownKnowledge,
  row "ISSUE-AND-SALE-SHARE-EVENT-ID" "Erteilung und spätere Verfügung verwenden widersprüchlich dieselbe Ereigniskennung." reusedIssueName,
  row "ONE-COHEIR-ACTS-WITHOUT-LINKED-AUTHORITY" "Der Erbschein weist einen hälftigen Anteil aus. Zur alleinigen Übereignung der zum Nachlass gehörenden Uhr ist keine zusätzliche Befugnis belegt." incompleteCommonAction,
  row "ALL-REQUIRED-COHEIRS-JOIN-THE-NAMED-ACT" "Im selben nachgewiesenen Erwerbsvorgang stimmen alle hierfür erforderlichen Miterben zu und wirken rechtlich mit." completeCommonAction,
  row "CERTIFIED-ORDER-RESTRICTS-THE-EXACT-ACQUISITION" "Der Erbschein gibt eine auf den geprüften Vorgang eindeutig anwendbare Beschränkung an." withOrder,
  row "DOMESTIC-CERTIFICATE-FOREIGN-OBJECT" "Die Ausfertigung ist auf inländische Gegenstände beschränkt. Die im konkreten Fall beurteilte Uhr befindet sich nach rechtlicher Ausgangsfeststellung außerhalb." foreignObject,
  row "PARTIAL-PAYMENT-ACTUALLY-RENDERED" "Die Leistung auf die konkrete Forderung ist für die erste Rate im ausgewiesenen Betrag an den bezeichneten Empfänger bewirkt." paying,
  row "ZERO-PAYMENT-DOES-NOT-QUALIFY" "Die Zahlung ist als bewirkt bezeichnet, der tatsächliche eingetragene Betrag ist aber null." zero,
  row "UNRELATED-PAYMENT-AMOUNT-AND-EXTENT" "Die Kenntnis- und Anordnungsakten betreffen nur die erste Rate. Eine andere Behauptung über die Erfüllung der ganzen Forderung erhält daraus keine Legitimation." sameButAnotherAllocation,
  row "SPECIFIC-OTHER-DISPOSITION-OF-ESTATE-CLAIM" "Das präzise identifizierte Geschäft enthält eine rechtlich eingeordnete andere Verfügung über die Nachlassforderung." varying]

end Examples

def package : Package := ⟨"inheritance-certificate-reliance","Erbscheinsvermutung, Publikumsschutz und Leistung an den Erbscheinserben",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceCertificateReliance
