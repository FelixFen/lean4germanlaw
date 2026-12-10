import GermanLegalLean.Statutes.BGB.WorkContracts
import GermanLegalLean.Statutes.BGB.ServiceContractDuration
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.WorkAcceptance

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open ServiceContractDuration (dates earlier fact gap)
open WorkContracts (WorkRef Review)

abbrev acceptanceDutySource := "bgb.640.1.1.accept-contractually-produced-work"
abbrev minorDefectSource := "bgb.640.1.2.minor-defect-not-ground-for-refusal"
abbrev deemedSource := "bgb.640.2.1.acceptance-deemed-after-deadline"
abbrev consumerWarningSource := "bgb.640.2.2.hint-to-consumer-together-with-demand"
abbrev warningFormSource := "bgb.640.2.2.consumer-hint-in-text-form"
abbrev retainedDefectRightsSource := "bgb.640.3.1.defect-rights-reserved-on-knowing-acceptance"

inductive Part where
  | whole
  | identified (partId : String)
  deriving Repr, BEq

structure Key where
  contract : WorkRef
  part : Part
  deriving Repr, BEq

structure Scope where
  context : Review
  part : Part := .whole
  separatelySubjectToAcceptance : Evidence := .unknown
  deriving Repr

def Scope.key (s : Scope) : Key := ⟨s.context.ref,s.part⟩

def Scope.bound (s : Scope) (key : Key) (source : String) : Guard := .all [
    s.context.inCase key.contract source,
    .check "Der Befund betrifft dieses Werk oder genau den bezeichneten Werkteil" (s.part == key.part),
    match s.part with
    | .whole => .top
    | .identified name => .all [
      .check "Der einbezogene Teil des Werks ist eindeutig bezeichnet" !name.isEmpty,
      fact source "Der Werkteil unterliegt im konkreten Vertrag einer eigenständigen Abnahme"
        s.separatelySubjectToAcceptance]]

def Scope.subject (s : Scope) : String :=
  match s.part with
  | .whole => s.context.ref.subject
  | .identified id => s.context.ref.subject ++ " · " ++ id

structure Completion where
  key : Key
  occurred : Observation
  workActuallyFinished : Evidence := .unknown
  deriving Repr

def Completion.established (c : Completion) (s : Scope) (source : String) : Guard := .all [
  s.bound c.key source,
  c.occurred.seen s.context.asOf "Das bezeichnete Werk ist fertiggestellt" [source],
  dates s.context.concluded c.occurred Moment.noLaterThan source "Herstellung betrifft den bezeichneten Werkvertrag",
  fact source "Das bezeichnete Werk oder der konkret abnahmefähige Teil wurde tatsächlich fertiggestellt"
    c.workActuallyFinished]

structure DutyReview where
  completion : Completion
  conformsWithoutDefects : Evidence := .unknown
  onlyMinorDefects : Evidence := .unknown
  excludedByNatureOfWork : Evidence := .unknown
  deriving Repr

def DutyReview.eligible (d : DutyReview) (s : Scope) (source : String) : Guard := .all [
  d.completion.established s source,
  .deny (fact source "Die Beschaffenheit dieses Werks schließt eine Abnahme aus" d.excludedByNatureOfWork)]

def DutyReview.owed (d : DutyReview) (s : Scope) : Guard := .all [
  d.eligible s acceptanceDutySource,
  .any [fact acceptanceDutySource "Das bezeichnete Werk wurde bei Fertigstellung vertragsgemäß hergestellt" d.conformsWithoutDefects,
    fact minorDefectSource "Die festgestellten Abweichungen sind ausschließlich unwesentliche Mängel" d.onlyMinorDefects]]

def DutyReview.refusalOnMinorDefectBarred (d : DutyReview) (s : Scope) : Guard := .all [
  d.eligible s minorDefectSource,
  fact minorDefectSource "Eine Verweigerung wäre hier ausschließlich auf unwesentliche Mängel gestützt" d.onlyMinorDefects]

structure ActualAcceptance where
  key : Key
  id : String
  acceptedBy : String
  received : Observation
  legallyEffectiveAcceptance : Evidence := .unknown
  deriving Repr

def ActualAcceptance.qualified (a : ActualAcceptance) (s : Scope) (source : String) : Guard := .all [
  s.bound a.key source,
  .check "Die zugeordnete Abnahme erfolgt durch den Besteller oder wird ihm rechtlich zugerechnet"
    (!a.id.isEmpty && a.acceptedBy == s.context.ref.customer),
  a.received.seen s.context.asOf "Der zugeordnete tatsächliche Abnahmevorgang ist eingetreten" [source],
  dates s.context.concluded a.received Moment.noLaterThan source
    "Die tatsächliche Abnahme gehört zur Zeit des bezeichneten Werkvertrags",
  fact source "Gerade dieses Werk oder dieser Werkteil wurde rechtswirksam abgenommen" a.legallyEffectiveAcceptance]

structure Demand where
  key : Key
  id : String
  sentBy : String
  addressee : String
  received : Observation
  firstAfterDeadline : Datum Moment
  setsReasonableAcceptancePeriod : Evidence := .unknown
  deriving Repr

def Demand.addressed (d : Demand) (s : Scope) (source : String) : Guard := .all [
  s.bound d.key source,
  .check "Der Unternehmer setzt diesem Besteller eine bezeichnete Abnahmefrist"
    (!d.id.isEmpty && d.sentBy == s.context.ref.contractor && d.addressee == s.context.ref.customer)]

private def demandAfterCompletion (c : Completion) (d : Demand) : Guard :=
  match c.occurred,d.received with
  | .occurred finished,.occurred received =>
    if received.noLaterThan finished && finished.noLaterThan received then
      gap deemedSource "Fertigstellung und Empfang tragen dieselbe Zeitmarke. Ihre Reihenfolge ist ungeklärt."
    else .check "Die Abnahmeaufforderung folgt auf die Fertigstellung des Werks" (earlier finished received)
  | _,_ => gap deemedSource "Die Reihenfolge von Fertigstellung und Abnahmeaufforderung muss feststehen"

def Demand.qualified (d : Demand) (s : Scope) (completion : Completion) : Guard := .all [
  completion.established s deemedSource,d.addressed s deemedSource,
  d.received.seen s.context.asOf "Die Abnahmeaufforderung ist dem Besteller zugegangen" [deemedSource],
  demandAfterCompletion completion d,
  fact deemedSource "Die für gerade dieses Werk gesetzte Abnahmefrist ist angemessen" d.setsReasonableAcceptancePeriod,
  match d.firstAfterDeadline with
  | .found boundary => dates d.received (.occurred boundary) earlier deemedSource
      "Das rechtlich bestimmte Ende der Abnahmefrist liegt nach Empfang der Aufforderung"
  | .unknown => gap deemedSource "Ausgewiesener Abnahmefristablauf"
  | .disputed => fact deemedSource "Maßgeblicher Abnahmefristablauf" .disputed]

structure ConsequenceNotice where
  key : Key
  demandId : String
  documentId : String
  received : Observation
  byContractorToThisCustomer : Evidence := .unknown
  deliveredTogetherWithThisDemand : Evidence := .unknown
  explainsSilence : Evidence := .unknown
  explainsRefusalWithoutDefect : Evidence := .unknown
  form : Form.Facts := {}
  deriving Repr

def ConsequenceNotice.delivered (n : ConsequenceNotice) (d : Demand) (s : Scope) : Guard := .all [
  s.bound n.key consumerWarningSource,d.addressed s consumerWarningSource,
  .check "Dokument und Abnahmeaufforderung sind einander zugeordnet" (!n.documentId.isEmpty && n.demandId == d.id),
  n.received.seen s.context.asOf "Folgenhinweis ist dem Besteller zugegangen" [consumerWarningSource],
  dates n.received d.received (fun a b => a.noLaterThan b && b.noLaterThan a) consumerWarningSource
    "Hinweis und Aufforderung wurden beim selben dokumentierten Zugang empfangen",
  fact consumerWarningSource "Der Hinweis stammt vom Unternehmer und ist an diesen Besteller gerichtet"
    n.byContractorToThisCustomer,
  fact consumerWarningSource "Der Hinweis wurde zusammen mit der zugeordneten Abnahmeaufforderung erteilt"
    n.deliveredTogetherWithThisDemand,
  fact consumerWarningSource "Der Hinweis nennt die Folge einer nicht erklärten Abnahme" n.explainsSilence,
  fact consumerWarningSource "Der Hinweis nennt die Folge einer Verweigerung ohne Mangelangabe"
    n.explainsRefusalWithoutDefect]

def ConsequenceNotice.inTextForm (n : ConsequenceNotice) : Guard := .all [
  .check "Textform betrifft gerade das bezeichnete Hinweisdokument" (!n.documentId.isEmpty && !n.form.declarations.isContract),
  Form.textForm n.form]

structure Refusal where
  key : Key
  demandId : String
  byCustomer : String
  received : Observation
  refusesAcceptance : Evidence := .unknown
  identifiesAtLeastOneAllegedDefect : Evidence := .unknown
  deriving Repr

def Refusal.within (f : Refusal) (s : Scope) (d : Demand) (boundary : Moment) : Guard := .all [
  s.bound f.key deemedSource,
  .check "Die Verweigerung stammt von diesem Besteller und betrifft dieselbe Aufforderung"
    (f.byCustomer == s.context.ref.customer && f.demandId == d.id),
  f.received.seen s.context.asOf "Die konkrete Verweigerung der Abnahme ist zugegangen" [deemedSource],
  dates d.received f.received Moment.noLaterThan deemedSource "Verweigerung gehört zum zugeordneten Aufforderungszeitraum",
  dates f.received (.occurred boundary) earlier deemedSource "Verweigerung ist vor Ablauf der Frist zugegangen",
  fact deemedSource "Die Erklärung verweigert die Abnahme" f.refusesAcceptance,
  fact deemedSource "Die Erklärung benennt mindestens einen behaupteten Mangel" f.identifiesAtLeastOneAllegedDefect]

structure DeemingReview where
  completion : Completion
  demand : Demand
  acceptanceExcludedByWorkNature : Evidence := .unknown
  customerActsAsConsumer : Evidence := .unknown
  hint : Datum (Option ConsequenceNotice) := .unknown
  refusals : List Refusal := []
  refusalHistoryCompleteThroughDeadline : Evidence := .unknown
  actual : Datum (Option ActualAcceptance) := .unknown
  deriving Repr

def DeemingReview.hintRequiredForFiction (d : DeemingReview) (s : Scope) : Guard := .all [
  d.demand.qualified s d.completion,
  fact consumerWarningSource "Besteller handelt in diesem Werkvertrag als Verbraucher" d.customerActsAsConsumer]

def DeemingReview.hintDelivered (d : DeemingReview) (s : Scope) : Guard :=
  match d.hint with
  | .found (some n) => n.delivered d.demand s
  | .found none => .bottom
  | .unknown => gap consumerWarningSource "Hinweis zur Rechtsfolge der Abnahmefrist"
  | .disputed => fact consumerWarningSource "Ob der zugeordnete Hinweis zugegangen ist, ist streitig" .disputed

def DeemingReview.hintForm (d : DeemingReview) : Guard :=
  match d.hint with
  | .found (some n) => n.inTextForm
  | .found none => .bottom
  | .unknown => gap warningFormSource "Textform des zugeordneten Hinweises"
  | .disputed => fact warningFormSource "Formbefund des zugeordneten Hinweises ist streitig" .disputed

def DeemingReview.consumerProtectionMet (d : DeemingReview) (s : Scope) : Guard :=
  let consumer := fact consumerWarningSource "Besteller handelt in diesem Werkvertrag als Verbraucher" d.customerActsAsConsumer
  .any [.deny consumer,.all [d.hintDelivered s,d.hintForm]]

def DeemingReview.qualifyingRefusal (d : DeemingReview) (s : Scope) (boundary : Moment) : Guard :=
  let unexamined := .all [
    .deny (fact deemedSource "Verweigerungsakte ist bis zum Fristablauf vollständig erfasst"
      d.refusalHistoryCompleteThroughDeadline),
    gap deemedSource "Weitere möglicherweise fristgerechte Verweigerung mit Mangelangabe"]
  .any (unexamined :: d.refusals.map (fun f => f.within s d.demand boundary))

def DeemingReview.acceptedByExpiry (d : DeemingReview) (s : Scope) (boundary : Moment) : Guard :=
  match d.actual with
  | .found (some a) =>
    if a.key != s.key then gap deemedSource "Tatsächliche Abnahme gerade dieses Werks ist belegt oder ausgeschlossen"
    else .all [a.qualified s deemedSource,
      dates a.received (.occurred boundary) earlier deemedSource
        "Dieses Werk wurde vor Ende der Abnahmefrist tatsächlich abgenommen"]
  | .found none => .bottom
  | .unknown => gap deemedSource "Tatsächliche Abnahme bis zur Fristgrenze"
  | .disputed => fact deemedSource "Tatsächliche Abnahme ist streitig" .disputed

def DeemingReview.effect (d : DeemingReview) (s : Scope) : Guard := .all [
  d.demand.qualified s d.completion,
  .deny (fact deemedSource "Die Beschaffenheit dieses Werks schließt eine Abnahme aus" d.acceptanceExcludedByWorkNature),
  d.consumerProtectionMet s,
  match d.demand.firstAfterDeadline with
  | .found boundary => .all [
    .check "Der rechtlich bestimmte Ablauf der Abnahmefrist ist erreicht" (boundary.noLaterThan s.context.asOf),
    .deny (d.qualifyingRefusal s boundary),.deny (d.acceptedByExpiry s boundary)]
  | .unknown => gap deemedSource "Maßgeblicher Ablauf der Abnahmefrist"
  | .disputed => fact deemedSource "Maßgeblicher Ablauf der Abnahmefrist ist streitig" .disputed]

inductive Acceptance where
  | actual (document : ActualAcceptance)
  | deemed (review : DeemingReview)
  deriving Repr

def Acceptance.checked (a : Acceptance) (s : Scope) (source : String) : Guard :=
  match a with
  | .actual a => a.qualified s source
  | .deemed d => d.effect s

def Acceptance.at? : Acceptance → Option Moment
  | .actual a => a.received.when?
  | .deemed d => d.demand.firstAfterDeadline.value?

structure KnownDefect where
  key : Key
  acceptanceId : String
  defect : String
  factsAt : Observation
  existedInAcceptedWork : Evidence := .unknown
  knownToCustomerAtAcceptance : Evidence := .unknown
  rightsReservedForThisDefectOnAcceptance : Evidence := .unknown
  deriving Repr

def KnownDefect.restriction (f : KnownDefect) (a : ActualAcceptance) (s : Scope) : Guard := .all [
  s.bound f.key retainedDefectRightsSource,a.qualified s retainedDefectRightsSource,
  .check "Mangelakte gehört genau zu der tatsächlich abgegebenen Abnahmeerklärung"
    (!f.defect.isEmpty && f.acceptanceId == a.id),
  dates f.factsAt a.received (fun x y => x.noLaterThan y && y.noLaterThan x) retainedDefectRightsSource
    "Mangelkenntnis und Vorbehalt werden für genau den Zeitpunkt der Abnahme beurteilt",
  fact retainedDefectRightsSource "Der bezeichnete Mangel liegt bei der Abnahme an diesem Werk vor" f.existedInAcceptedWork,
  fact retainedDefectRightsSource "Der Besteller kennt diesen Mangel bei der tatsächlichen Abnahme" f.knownToCustomerAtAcceptance,
  .deny (fact retainedDefectRightsSource "Bei der Abnahme liegt ein rechtlich ausreichender Vorbehalt für gerade diesen Mangel vor"
    f.rightsReservedForThisDefectOnAcceptance)]

end GermanLegalLean.BGB.WorkAcceptance
