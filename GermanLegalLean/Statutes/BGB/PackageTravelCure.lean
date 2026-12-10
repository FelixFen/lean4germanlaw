import GermanLegalLean.Statutes.BGB.PackageTravelDefects

namespace GermanLegalLean.BGB.PackageTravelCure

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking Declaration)
open PackageTravelDefects (Assessment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev cureSource := "bgb.651k.1.1.organiser-must-cure-the-defect-on-traveller-request"
abbrev restrictedRefusalSource := "bgb.651k.1.2.organiser-can-refuse-only-for-two-reasons"
abbrev impossibleSource := "bgb.651k.1.2.1.cure-is-impossible"
abbrev disproportionateSource := "bgb.651k.1.2.2.cost-disproportionate-to-severity-and-value"
abbrev selfCureSource := "bgb.651k.2.1.self-remedy-and-necessary-expense-after-reasonable-period"
abbrev noPeriodSource := "bgb.651k.2.2.no-set-period-for-refusal-or-immediate-necessity"

structure DefectCase where
  id : String
  assessment : Assessment
  deriving Repr

def DefectCase.established (c : DefectCase) (b : Booking) (t : Trip) : Guard := .all [
  .check "Der konkrete Reisemangel ist bezeichnet" !c.id.isEmpty,
  c.assessment.isDefective b t]

structure TravellerCommunication where
  act : Declaration
  receiptByMediatorEstablishedUnder651vFour : Evidence := .unknown
  deriving Repr

def TravellerCommunication.received (x : TravellerCommunication) (b : Booking) (t : Trip) (source : String) :
    Guard × Option Tick :=
  let role :=
    if x.act.recipient == b.organiser then .top
    else fact source "Der bezeichnete Empfänger ist für genau diesen Vertrag als Vermittler zur Entgegennahme der leistungsspezifischen Erklärung befugt"
      x.receiptByMediatorEstablishedUnder651vFour
  let (delivery,when) := x.act.delivered b t t.traveller x.act.recipient source
  let checked := Guard.all [role,delivery]
  (checked,if checked.established then when else none)

def TravellerCommunication.withReceipt (x : TravellerCommunication) (b : Booking) (t : Trip) (source : String)
    (f : Tick → Guard) : Guard :=
  let (received,when) := x.received b t source
  .all [received,match when with
    | some reached => f reached
    | none => gap source "Der rechtlich wirksame Zugang ist zeitlich bestimmt"]

structure CureRequest where
  notice : TravellerCommunication
  defect : String
  seeksRemedyForThisConcreteIssue : Evidence := .unknown
  deriving Repr

def CureRequest.deliveredFor (r : CureRequest) (c : DefectCase) (b : Booking) (t : Trip) : Guard := .all [
  .check "Verlangen identifiziert genau diesen Reisemangel" (r.defect == c.id),
  fact cureSource "Erklärung verlangt die Beseitigung des konkret bezeichneten Reisemangels" r.seeksRemedyForThisConcreteIssue,
  r.notice.withReceipt b t cureSource (fun when => c.established b {t with asOf := when})]

structure RefusalGrounds where
  contract : String
  defect : String
  proofAppliesFrom : Datum Tick
  proofAppliesThrough : Datum Tick
  scopeCoversAllLegallyAdequateWaysOfCure : Evidence := .unknown
  cureImpossible : Evidence := .unknown
  assessedDisproportionateCost : Evidence := .unknown
  assessmentConsidersSeverityOfDefect : Evidence := .unknown
  assessmentConsidersValueOfTheAffectedService : Evidence := .unknown
  deriving Repr

def RefusalGrounds.effective (g : RefusalGrounds) (c : DefectCase) (b : Booking) (t : Trip) (when : Tick) : Guard :=
  let coverage := Guard.all [
  (if g.contract == b.contractId && g.defect == c.id && !g.defect.isEmpty then .top
   else gap restrictedRefusalSource "Befund zu Hindernis und Aufwand für genau den geprüften Vertrag und Reisemangel"),
  .check "Maßgeblicher Zeitpunkt für die Einrede liegt bis zum Bewertungszeitpunkt" (when ≤ t.asOf),
  (g.proofAppliesFrom.checked "Zeitlicher Beginn der Prüfung der Verweigerungsgründe" [restrictedRefusalSource] fun first =>
    g.proofAppliesThrough.checked "Letzter Zeitpunkt, den der Befund rechtlich abdeckt" [restrictedRefusalSource] fun last =>
      if last < first then fact restrictedRefusalSource "Zeitfenster der rechtlichen Prüfung ist widersprüchlich" .disputed
      else if first ≤ when && when ≤ last then .top
      else gap restrictedRefusalSource "Befund zu Unmöglichkeit oder Kosten im maßgeblichen Zeitpunkt"),
  fact restrictedRefusalSource "Der geprüfte Umfang deckt alle rechtlich ausreichenden Möglichkeiten der Abhilfe ab"
    (if g.scopeCoversAllLegallyAdequateWaysOfCure == .no then .unknown else g.scopeCoversAllLegallyAdequateWaysOfCure)]
  if !coverage.established then coverage
  else
    let costReview := Guard.all [
      fact disproportionateSource "Würdigung berücksichtigt das Ausmaß des Reisemangels" g.assessmentConsidersSeverityOfDefect,
      fact disproportionateSource "Würdigung berücksichtigt den Wert der betroffenen Reiseleistung"
        g.assessmentConsidersValueOfTheAffectedService]
    let costs := if costReview.established then .all [
        costReview,
        fact disproportionateSource "Abhilfe wäre für den Veranstalter nach rechtlicher Würdigung unverhältnismäßig teuer"
          g.assessedDisproportionateCost]
      else if costReview.established false then gap disproportionateSource
        "Unverhältnismäßigkeit ist unter Ausmaß des Mangels und Wert der Leistung vollständig beurteilt"
      else costReview
    .all [coverage,.any [
      fact impossibleSource "Die Beseitigung des konkreten Reisemangels ist rechtlich unmöglich" g.cureImpossible,costs]]

def CureRequest.cureOwed (r : CureRequest) (c : DefectCase) (g : RefusalGrounds) (b : Booking) (t : Trip) : Guard :=
  .all [r.deliveredFor c b t,.deny (g.effective c b t t.asOf)]

def CureRequest.mayRefuse (r : CureRequest) (c : DefectCase) (g : RefusalGrounds) (b : Booking) (t : Trip) : Guard :=
  .all [r.deliveredFor c b t,g.effective c b t t.asOf]

structure CureDeadline where
  contract : String
  assignedForDefect : String
  communication : TravellerCommunication
  adequatelySetForThisRequestedCure : Evidence := .unknown
  lastTime : Datum Tick
  boundaryLegallyDetermined : Evidence := .unknown
  deriving Repr

def CureDeadline.passed (d : CureDeadline) (r : CureRequest) (c : DefectCase) (b : Booking) (t : Trip)
    (when : Tick) : Guard := .all [
  r.deliveredFor c b t,
  .check "Fristsetzung ist der Beseitigung desselben Mangels zugeordnet"
    (d.contract == b.contractId && d.assignedForDefect == c.id),
  fact selfCureSource "Der Reisende bestimmt eine für diesen Mangel und seine Beseitigung angemessene Frist"
    d.adequatelySetForThisRequestedCure,
  fact selfCureSource "Letzter zulässiger Zeitpunkt ist für diese Erklärung rechtlich festgestellt" d.boundaryLegallyDetermined,
  d.communication.withReceipt b t selfCureSource fun determinedAt =>
    r.notice.withReceipt b t selfCureSource fun requestedAt =>
      d.lastTime.checked "Rechtliches Ende der vom Reisenden bestimmten Frist" [selfCureSource] fun endAt =>
        .all [
          (if d.communication.act.issued.name == r.notice.act.issued.name &&
              (determinedAt != requestedAt || d.communication.act.issued.atTime != r.notice.act.issued.atTime) then
             fact selfCureSource "Dieselbe Aufforderung zu Abhilfe und Fristsetzung trägt unterschiedliche Zeitpunkte" .disputed
           else .top),
          .check "Die zugeordnete angemessene Frist läuft nach Zugang von Abhilfeverlangen und Fristsetzung ab"
            (determinedAt < endAt && requestedAt < endAt),
          .check "Bei Ausübung der Selbstabhilfe war die bestimmte Frist bereits abgelaufen" (endAt < when)]]

structure RefusalNotice where
  decline : Declaration
  defect : String
  refusesToCureThisDefect : Evidence := .unknown
  deriving Repr

def RefusalNotice.legallyRelevant (o : RefusalNotice) (c : DefectCase) (b : Booking) (t : Trip)
    (requestAt when : Tick) : Guard := .all [
  .check "Verweigerte Abhilfe ist demselben konkreten Mangel zugeordnet" (o.defect == c.id),
  fact noPeriodSource "Veranstalter lehnt die Beseitigung dieses konkreten Reisemangels ab" o.refusesToCureThisDefect,
  o.decline.withReceipt b t b.organiser t.traveller noPeriodSource fun received =>
    .check "Verweigerung folgt auf die Aufforderung und liegt spätestens bei der Selbstabhilfe vor"
      (requestAt ≤ received && received ≤ when)]

inductive SelfCureRoute where
  | expired (request : CureRequest) (deadline : CureDeadline)
  | refused (request : CureRequest) (notice : RefusalNotice)
  | immediate (request : Datum CureRequest) (needForImmediateRemedyAtTheSelectedTime : Evidence)
  | unknown | disputed
  deriving Repr

def SelfCureRoute.qualifies (r : SelfCureRoute) (c : DefectCase) (b : Booking) (t : Trip) (when : Tick) : Guard :=
  match r with
  | .expired request deadline => deadline.passed request c b t when
  | .refused request notice => .all [
      request.deliveredFor c b t,
      .check "Abhilfeverlangen und Verweigerung sind als zwei eigenständige Handlungen bezeichnet"
        (notice.decline.issued.name != request.notice.act.issued.name),
      request.notice.withReceipt b t noPeriodSource fun requested => notice.legallyRelevant c b t requested when]
  | .immediate request necessary => .all [
      fact noPeriodSource "Für den konkreten Mangel ist bei der Ausübung sofortige Abhilfe notwendig" necessary,
      request.checked "Abhilfeverlangen für die sofort notwendige Maßnahme ist gesondert belegt" [cureSource] fun asked => .all [
        asked.deliveredFor c b t,
        asked.notice.withReceipt b t noPeriodSource fun requested =>
          .check "Abhilfeverlangen lag bei der sofortigen Selbstabhilfe bereits vor" (requested ≤ when)]]
  | .unknown => gap selfCureSource "Abgelaufene Frist oder Unentbehrlichkeit sofortiger Abhilfe beziehungsweise Verweigerung"
  | .disputed => fact selfCureSource "Eröffnung der Selbstabhilfe ist streitig" .disputed

structure RemainingDefect where
  contract : String
  defect : String
  observedAt : Tick
  notCuredByTheOrganiserThroughThatTime : Evidence := .unknown
  deriving Repr

def RemainingDefect.atTime (p : RemainingDefect) (c : DefectCase) (b : Booking) (when : Tick) : Guard := .all [
  .check "Unterbliebene Beseitigung ist für genau diesen Mangel und Ausübungszeitpunkt geprüft"
    (p.contract == b.contractId && p.defect == c.id && p.observedAt == when),
  fact selfCureSource "Veranstalter hat den Mangel bis zum maßgeblichen Zeitpunkt nicht wirksam beseitigt"
    p.notCuredByTheOrganiserThroughThatTime]

structure SelfCure where
  id : String
  route : SelfCureRoute
  unresolved : RemainingDefect
  happens : Datum Occurrence
  assessedActionNeededForThisDefect : Evidence := .unknown
  deriving Repr

def SelfCure.availableAt (s : SelfCure) (c : DefectCase) (g : RefusalGrounds) (b : Booking) (t : Trip) (when : Tick) : Guard := .all [
  .check "Ausübungszeitpunkt liegt spätestens bei der Bewertung" (when ≤ t.asOf),
  c.established b {t with asOf := when},
  s.route.qualifies c b t when,s.unresolved.atTime c b when,
  .deny (g.effective c b t when)]

def SelfCure.lawfullyCarriedOut (s : SelfCure) (c : DefectCase) (g : RefusalGrounds) (b : Booking) (t : Trip) : Guard :=
  s.happens.checked "Vorgenommene Selbstabhilfe des Reisenden" [selfCureSource] fun action => .all [
    .check "Die tatsächliche Maßnahme ist als allein geprüfter Selbstabhilfevorgang identifiziert"
      (!s.id.isEmpty && action.name == s.id),
    action.observed t.asOf "Reisender hat die konkrete Selbstabhilfe vorgenommen" [selfCureSource],
    fact selfCureSource "Maßnahme dient rechtlich der Beseitigung dieses Mangels"
      s.assessedActionNeededForThisDefect,
    s.availableAt c g b t action.atTime]

structure Expense where
  contract : String
  defect : String
  fromAction : String
  item : String
  actualCents : Datum Nat
  necessaryCents : Datum Nat
  incurredForThatAction : Evidence := .unknown
  deriving Repr

def Expense.recoverable (e : Expense) (s : SelfCure) (c : DefectCase) (g : RefusalGrounds) (b : Booking)
    (t : Trip) : Guard := .all [
  s.lawfullyCarriedOut c g b t,
  .check "Aufwand gehört genau zu dieser Maßnahme und diesem Mangel"
    (e.contract == b.contractId && e.defect == c.id && !e.item.isEmpty && e.fromAction == s.id),
  fact selfCureSource "Aufwand für diese Maßnahme ist dem Reisenden tatsächlich entstanden" e.incurredForThatAction,
  e.actualCents.checked "Tatsächlicher Aufwand in Cent" [selfCureSource] fun actual =>
    e.necessaryCents.checked "Rechtlich erforderlicher Umfang der Position in Cent" [selfCureSource] fun necessary =>
      .check "Es gibt einen positiven notwendigen und tatsächlich entstandenen Betrag" (0 < min actual necessary)]

def Expense.maximumCents (e : Expense) (s : SelfCure) (c : DefectCase) (g : RefusalGrounds) (b : Booking)
    (t : Trip) : Option Nat := do
  if !(e.recoverable s c g b t).established then none else
    let actual ← e.actualCents.value?
    let necessary ← e.necessaryCents.value?
    return min actual necessary

end GermanLegalLean.BGB.PackageTravelCure
