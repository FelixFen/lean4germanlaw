import GermanLegalLean.Statutes.BGB.ConstructionContractScope
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.ConstructionChanges

open AvoidanceGrounds (Moment Observation)
open WorkContracts (Review WorkRef fact gap)
open ConstructionContractScope (WorkScope UpkeepImportance)
open LeaseNoticeEvidence (Access)
open PerformanceBreach (Occurrence)

abbrev negotiationSource := "bgb.650b.1.1.seeking-agreement-on-change-and-compensation"
abbrev goalChangeSource := "bgb.650b.1.1.1.change-to-agreed-result"
abbrev necessarySource := "bgb.650b.1.1.2.change-needed-for-agreed-result"
abbrev offerSource := "bgb.650b.1.2.offer-on-the-compensation-adjustment"
abbrev internalBurdenSource := "bgb.650b.1.3.contractor-proves-internal-circumstances"
abbrev planningSource := "bgb.650b.1.4.customer-must-provide-required-planning"
abbrev changeOnlySource := "bgb.650b.1.5.negotiation-on-change-only-and-no-price-offer"
abbrev orderSource := "bgb.650b.2.1.text-form-order-after-thirty-days-without-agreement"
abbrev performanceSource := "bgb.650b.2.2.contractor-must-follow-the-lawful-order"
abbrev carryBurdenSource := "bgb.650b.2.3.corresponding-burden-for-internal-circumstances"
abbrev contractorPlanningSource := "bgb.650c.1.2.no-increase-for-necessary-change-with-contractor-planning"

structure Project where
  contract : Review
  construction : WorkScope
  importance : UpkeepImportance
  developerContract : Evidence := .unknown
  deriving Repr

def Project.checked (p : Project) (source : String) : Guard := .all [
  p.construction.chapterApplies p.contract p.importance,
  .deny (fact source "Der bezeichnete Vertrag ist ein Bauträgervertrag, für den § 650u Absatz 2 gilt"
    p.developerContract)]

structure Communication where
  contract : WorkRef
  id : String
  sender : String
  recipient : String
  made : Observation
  access : Option Access := none
  deriving Repr

def Communication.receipt (c : Communication) (p : Project) (byCustomer : Bool)
    (source : String) : Guard × Option Tick :=
  let r := p.contract
  let parties := if byCustomer then (r.ref.customer,r.ref.contractor) else (r.ref.contractor,r.ref.customer)
  let applies := Guard.all [
    p.checked source,
    .check "Erklärung betrifft das konkret bezeichnete Bauvorhaben und beide Vertragsparteien"
      (c.contract == r.ref && !c.id.isEmpty && c.sender == parties.1 && c.recipient == parties.2),
    c.made.seen r.asOf "Die bezeichnete Erklärung ist abgegeben" [source],
    r.onOrAfterConclusion c.made source]
  match r.asOf.tick?,c.made.when?.bind Moment.tick? with
  | some current,some madeAt =>
    let (reached,when) := Access.recorded c.access c.id c.recipient current source
    let assignment := match c.access with
      | some (.assessed a) => if a.stamp.madeAt == madeAt then .top
        else fact source "Abgabezeit in Erklärung und Zugangsbeleg widerspricht sich" .disputed
      | some (.fromReceipt file) =>
        match file.toStamp? c.id c.recipient with
        | some stamp => if stamp.madeAt == madeAt then .top
          else fact source "Abgabezeit in Erklärung und Zugangsprüfung widerspricht sich" .disputed
        | none => gap source "Rechtlich zugeordneter Zugangsbeleg der bezeichneten Erklärung"
      | none => gap source "Rechtlich zugeordneter Zugangsbeleg der bezeichneten Erklärung"
    let total := Guard.all [applies,reached,assignment]
    (total,if total.established then when else none)
  | _,_ => (.all [applies,gap source "Abgabe und Zugang sind zeitlich eingeordnet"],none)

inductive ChangeKind where
  | alterAgreedResult (established : Evidence)
  | necessaryForAgreedResult (established : Evidence)
  | other | unknown | disputed
  deriving Repr

def ChangeKind.supported (k : ChangeKind) (necessary : Bool) : Guard :=
  match k with
  | .alterAgreedResult carries =>
    if necessary then .bottom else fact goalChangeSource "Das Verlangen ändert den konkret vereinbarten Werkerfolg" carries
  | .necessaryForAgreedResult required =>
    if necessary then fact necessarySource "Die bezeichnete Änderung ist für den vereinbarten Erfolg notwendig" required else .bottom
  | .other => .bottom
  | .unknown => gap negotiationSource "Zuordnung des Verlangens zur Änderung des Werkerfolgs oder zur notwendigen Anpassung"
  | .disputed => fact negotiationSource "Rechtliche Einordnung des Änderungsverlangens ist streitig" .disputed

structure Request where
  contact : Communication
  modifiedWork : String
  kind : ChangeKind
  requestLegallyLinkedToAgreedWork : Evidence := .unknown
  affectedWorkStillOwedOnReceipt : Evidence := .unknown
  deriving Repr

def Request.current (q : Request) (p : Project) (source : String) : Guard := .all [
  (q.contact.receipt p true source).1,
  .check "Das Änderungsziel ist konkret bezeichnet" !q.modifiedWork.isEmpty,
  fact source "Das Verlangen ist dem vertraglich vereinbarten Werk rechtlich zugeordnet"
    q.requestLegallyLinkedToAgreedWork,
  fact source "Bei Zugang des Änderungsverlangens wird die bezeichnete Werkleistung aus diesem Vertrag noch geschuldet"
    q.affectedWorkStillOwedOnReceipt,
  .any [q.kind.supported false,q.kind.supported true]]

structure Planning where
  contract : WorkRef
  requestId : String
  customerResponsible : Evidence := .unknown
  contractorOwesPlanning : Evidence := .unknown
  deriving Repr

def Planning.matches (planning : Planning) (q : Request) : Guard :=
  if planning.contract == q.contact.contract && planning.requestId == q.contact.id then .top
  else gap planningSource "Planungsverantwortung ist gerade diesem Änderungsverlangen zugeordnet"

def Planning.noIncreasedCompensation (planning : Planning) (q : Request) (p : Project) : Guard := .all [
  q.current p contractorPlanningSource,planning.matches q,q.kind.supported true,
  fact contractorPlanningSource "Die Leistungspflicht des Unternehmers umfasst die Planung für das betroffene Bauwerk oder die Außenanlage"
    planning.contractorOwesPlanning]

def Request.aimAtAgreement (q : Request) (p : Project) : Guard :=
  q.current p negotiationSource

def Request.includePrice (q : Request) (p : Project) (planning : Planning) : Guard := .all [
  q.aimAtAgreement p,.deny (planning.noIncreasedCompensation q p)]

structure Feasibility where
  contract : WorkRef
  requestId : String
  reasonablyExecutableByContractor : Evidence := .unknown
  deriving Repr

def Feasibility.permits (f : Feasibility) (q : Request) (source : String) : Guard := .any [
  q.kind.supported true,
  .all [q.kind.supported false,
    if f.contract == q.contact.contract && f.requestId == q.contact.id then
      fact source "Die Ausführung der bezeichneten Änderung des vereinbarten Werkerfolgs ist diesem Unternehmer zumutbar"
        f.reasonablyExecutableByContractor
    else gap source "Zumutbarkeitsbefund gehört genau zu dieser Änderung"]]

structure Drawing where
  notice : Communication
  requestId : String
  planId : String
  containsRequiredCompletedPlanning : Evidence := .unknown
  deriving Repr

def Drawing.provided (d : Drawing) (q : Request) (p : Project) : Guard :=
  let (received,planTime) := d.notice.receipt p true planningSource
  let sameSubmission :=
    if d.notice.id != q.contact.id then Guard.top
    else
      let (requestReceived,requestTime) := q.contact.receipt p true planningSource
      .all [requestReceived,
        match d.notice.made.when?.bind Moment.tick?,q.contact.made.when?.bind Moment.tick?,planTime,requestTime with
        | some planMade,some requestMade,some planAt,some requestAt =>
          if planMade == requestMade && planAt == requestAt then .top
          else fact planningSource "Zeitangaben derselben Mitteilung widersprechen sich" .disputed
        | _,_,_,_ => gap planningSource "Zeitangaben der Mitteilung mit Änderungsbegehren und Planung sind geklärt"]
  .all [received,sameSubmission,
    .check "Planung ist der betreffenden Änderung zugeordnet"
      (d.requestId == q.contact.id && !d.planId.isEmpty),
    fact planningSource "Der Besteller stellte die für gerade diese Änderung ausgeführte erforderliche Planung bereit"
      d.containsRequiredCompletedPlanning]

inductive DrawingFile where
  | filed (plan : Drawing)
  | noneAfterReview
  | unknown | disputed
  deriving Repr

def DrawingFile.provided (file : DrawingFile) (q : Request) (p : Project) : Guard :=
  match file with
  | .filed plan => plan.provided q p
  | .noneAfterReview => fact planningSource "Die erforderliche Planung ist im geprüften Zeitraum ausdrücklich nicht bereitgestellt" .no
  | .unknown => gap planningSource "Bereitstellung der erforderlichen Planung für diese Änderung"
  | .disputed => fact planningSource "Bereitstellung der erforderlichen Planung ist streitig" .disputed

def Planning.priceOfferCondition (planning : Planning) (q : Request) (p : Project) (plans : DrawingFile) : Guard :=
  .any [.all [planning.matches q,.deny (fact planningSource "Der Besteller trägt die einschlägige Planungsverantwortung"
    planning.customerResponsible)],plans.provided q p]

def Request.mustMakeOffer (q : Request) (p : Project) (planning : Planning)
    (f : Feasibility) (plans : DrawingFile) : Guard := .all [
  q.includePrice p planning,f.permits q offerSource,planning.priceOfferCondition q p plans]

structure InternalObjection where
  contract : WorkRef
  request : String
  order : Option String := none
  madeBy : String
  reasonId : String
  raised : Observation
  invokesInternalProcessForImpossibility : Evidence := .unknown
  deriving Repr

def InternalObjection.burden (b : InternalObjection) (q : Request) (p : Project) (order : Option String)
    (source : String) : Guard := .all [
  q.current p source,q.kind.supported false,
  .check "Einwendung betrifft genau die fragliche Änderung, den Unternehmer und den geprüften Abschnitt"
    (b.contract == q.contact.contract && b.request == q.contact.id && b.order == order &&
     b.madeBy == p.contract.ref.contractor && !b.reasonId.isEmpty),
  b.raised.seen p.contract.asOf "Die betriebsinterne Einwendung wurde für diese Änderung geltend gemacht" [source],
  (match (q.contact.receipt p true source).2,b.raised.when?.bind Moment.tick? with
  | some requested,some raised => .check "Einwendung wurde beim oder nach Zugang des Änderungsverlangens erhoben" (requested ≤ raised)
  | _,_ => gap source "Einwendung und Änderungsverlangen sind zeitlich zugeordnet"),
  fact source "Der Unternehmer beruft sich wegen der Unzumutbarkeit gerade auf bezeichnete betriebsinterne Vorgänge"
    b.invokesInternalProcessForImpossibility]

inductive PeriodRule where
  | statutoryDays (confirmedForCase : Evidence)
  | adjusted (firstAfter : Tick) (adjustmentLegallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure NegotiationWindow where
  requestId : String
  received : Moment
  rule : PeriodRule := .unknown
  deriving Repr

def NegotiationWindow.ordinaryLastDay (n : NegotiationWindow) : Option Deadlines.Date :=
  ((Deadlines.periodEnd n.received.day .event (.days 30)).toOption.map (·.lastDay))

def NegotiationWindow.ends (n : NegotiationWindow) (q : Request) (p : Project) : Guard × Option Tick :=
  let boundary := n.ordinaryLastDay.bind (fun day => (⟨day.addDays 1,0⟩ : Moment).tick?)
  let receiptAt := (q.contact.receipt p true orderSource).2
  let matched := Guard.all [
    .check "Fristakte gehört zu diesem Änderungsverlangen" (n.requestId == q.contact.id),
    match receiptAt,n.received.tick? with
    | some actual,some assigned =>
      if actual == assigned then .top
      else fact orderSource "Kalenderangabe und Zugangsbeleg haben widersprüchliche Zeitpunkte" .disputed
    | _,_ => gap orderSource "Fristbeginn ist dem tatsächlichen Zugang zugeordnet"]
  let (legal,endpoint) := match n.rule,boundary with
    | .statutoryDays proof,some atTime =>
      (fact orderSource "Für diese gesetzliche Verhandlungsfrist ist die gewöhnliche Tagesberechnung geprüft" proof,some atTime)
    | .adjusted atTime proof,some ordinary =>
      (.all [.check "Geprüftes Ende wahrt wenigstens den gewöhnlichen Zeitraum" (ordinary ≤ atTime),
        fact orderSource "Abweichender Fristablauf folgt für genau diesen Zugang aus einer belegten rechtlichen Beurteilung" proof],
       some atTime)
    | .disputed,_ => (fact orderSource "Rechtliche Bestimmung des Fristendes ist streitig" .disputed,none)
    | _,_ => (gap orderSource "Rechtlich maßgebliche Berechnung der dreißig Tage ist geprüft",none)
  let supported := Guard.all [matched,legal]
  (supported,if supported.established then endpoint else none)

structure Settlement where
  contract : WorkRef
  requestId : String
  reached : Occurrence
  agreementOnChange : Evidence := .unknown
  agreementOnCompensation : Evidence := .unknown
  deriving Repr

def Settlement.completedBy (s : Settlement) (q : Request) (p : Project)
    (planning : Planning) (cutoff : Tick) : Guard := .all [
  .check "Einigung betrifft dieselbe Änderung und liegt vor dem betrachteten Grenzzeitpunkt"
    (s.contract == q.contact.contract && s.requestId == q.contact.id &&
     !s.reached.name.isEmpty && s.reached.atTime < cutoff),
  (if s.reached.name == q.contact.id then
    fact orderSource "Änderungsverlangen und späterer Einigungsvorgang verwenden dieselbe Ereigniskennung" .disputed
   else .top),
  match p.contract.asOf.tick?,(q.contact.receipt p true orderSource).2 with
  | some current,some requested => .all [
      s.reached.observed current "Einigung auf diese Änderung" [orderSource],
      .check "Einigung behandelt das bereits zugegangene Änderungsverlangen" (requested ≤ s.reached.atTime)]
  | _,_ => gap orderSource "Tatsächlicher Zugang und Stand der Einigung sind bestimmt",
  fact orderSource "Parteien haben die konkret bezeichnete Änderung vereinbart" s.agreementOnChange,
  .any [planning.noIncreasedCompensation q p,
    fact orderSource "Parteien haben die einschlägige Mehr- oder Mindervergütung vereinbart" s.agreementOnCompensation]]

structure NegotiationFile where
  contract : WorkRef
  requestId : String
  recorded : List Settlement
  confirmedThrough : Option Tick
  completeThroughGivenTime : Evidence := .unknown
  deriving Repr

private def incompatibleEvidence (a b : Evidence) : Bool :=
  a != b && a != .unknown && b != .unknown

private def Settlement.contradictedBy (s t : Settlement) (priceRequired : Bool) : Bool :=
  s.contract == t.contract && s.requestId == t.requestId && s.reached.name == t.reached.name &&
  (s.reached.atTime != t.reached.atTime ||
    incompatibleEvidence s.reached.established t.reached.established ||
    incompatibleEvidence s.agreementOnChange t.agreementOnChange ||
    (priceRequired && incompatibleEvidence s.agreementOnCompensation t.agreementOnCompensation))

def NegotiationFile.withoutSettlementBefore (h : NegotiationFile) (q : Request) (p : Project)
    (planning : Planning) (cutoff : Tick) (order : Option String := none) (sameMarkOpen : Bool := false) : Guard :=
  if h.contract != q.contact.contract || h.requestId != q.contact.id then
    gap orderSource "Vollständige Einigungsakte für das konkret bezeichnete Änderungsverlangen"
  else
    let other := match h.confirmedThrough,p.contract.asOf.tick? with
      | some bound,some now =>
        if cutoff ≤ bound + 1 && bound ≤ now then
          match h.completeThroughGivenTime with
          | .yes => fact orderSource "Eine weitere einschlägige Einigung ist bis zum Grenzzeitpunkt ausdrücklich ausgeschlossen" .no
          | .disputed => fact orderSource "Vollständigkeit der Akte über eine weitere Einigung ist streitig" .disputed
          | _ => gap orderSource "Weitere Einigung bis zum Grenzzeitpunkt ist geprüft"
        else gap orderSource "Bestätigte Vollständigkeit der Einigungsakte deckt den Grenzzeitpunkt ab"
      | _,_ => gap orderSource "Zeitlich bestimmte vollständige Einigungsakte"
    let priceRequired := !(planning.noIncreasedCompensation q p).established
    let qualifying (s : Settlement) : Guard :=
      let finding := s.completedBy q p planning cutoff
      let inScope := s.contract == h.contract && s.requestId == h.requestId && s.reached.atTime < cutoff
      if inScope && (order == some s.reached.name || h.recorded.any (fun candidate => s.contradictedBy candidate priceRequired)) then
        fact orderSource "Einigungsakte verwendet dieselbe Kennung für widersprüchliche Angaben oder eine andere Erklärung" .disputed
      else if sameMarkOpen && s.reached.atTime + 1 == cutoff && finding.established then
        gap orderSource "Reihenfolge von Einigung und Anordnung ist bei gleicher Zeitmarke zu klären"
      else finding
    .deny (.any (other :: h.recorded.map qualifying))

structure Order where
  notice : Communication
  requestId : String
  modifiedWork : String
  changesExactlyRequestedWork : Evidence := .unknown
  declaration : Form.DeclarationFacts
  otherwiseLegallyQualified : Evidence := .unknown
  affectedWorkStillOwedOnReceipt : Evidence := .unknown
  deriving Repr

def Order.effective (o : Order) (q : Request) (p : Project) (planning : Planning)
    (window : NegotiationWindow) (file : NegotiationFile) : Guard :=
  let received := o.notice.receipt p true orderSource
  let ending := window.ends q p
  .all [q.current p orderSource,received.1,ending.1,
    .check "Anordnung ist eine eigene, genau diesem Änderungsverlangen zugeordnete Erklärung"
      (o.requestId == q.contact.id && o.notice.id != q.contact.id && o.modifiedWork == q.modifiedWork),
    fact orderSource "Die Anordnung erfasst die unverändert offene konkret verlangte Änderung" o.changesExactlyRequestedWork,
    Form.textForm {declarations := .single o.declaration},
    fact orderSource "Die konkrete Anordnung erfüllt die sonst einschlägigen Voraussetzungen der Erklärung und Vertretung"
      o.otherwiseLegallyQualified,
    fact orderSource "Bei Zugang der Anordnung wird die bezeichnete Werkleistung aus diesem Vertrag noch geschuldet"
      o.affectedWorkStillOwedOnReceipt,
    match ending.2,received.2 with
    | some fromTime,some ordered =>
      .all [.check "Anordnung ist erst nach dem Ablauf der Verhandlungsfrist zugegangen" (fromTime ≤ ordered),
        file.withoutSettlementBefore q p planning fromTime (some o.notice.id),
        file.withoutSettlementBefore q p planning (ordered + 1) (some o.notice.id) true]
    | _,_ => gap orderSource "Rechtlicher Fristablauf und Zugang der Anordnung sind zeitlich bestimmt"]

def Order.mustPerform (o : Order) (q : Request) (p : Project) (planning : Planning)
    (window : NegotiationWindow) (file : NegotiationFile) (f : Feasibility) : Guard := .all [
  o.effective q p planning window file,f.permits q performanceSource]

def Order.internalBurden (o : Order) (q : Request) (p : Project) (planning : Planning)
    (window : NegotiationWindow) (file : NegotiationFile) (b : InternalObjection) : Guard := .all [
  o.effective q p planning window file,b.burden q p (some o.notice.id) carryBurdenSource,
  match (o.notice.receipt p true carryBurdenSource).2,b.raised.when?.bind Moment.tick? with
  | some ordered,some raised => .check "Einwendung ist beim oder nach Zugang dieser konkreten Anordnung geltend gemacht" (ordered ≤ raised)
  | _,_ => gap carryBurdenSource "Einwendung und Anordnung sind zeitlich zugeordnet"]

end GermanLegalLean.BGB.ConstructionChanges
