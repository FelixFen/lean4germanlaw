import GermanLegalLean.Statutes.BGB.ConstructionContractScope
import GermanLegalLean.Statutes.BGB.ServiceContractDuration

namespace GermanLegalLean.BGB.ConstructionInterimRelief

open AvoidanceGrounds (Moment Observation)
open ConstructionContractScope (WorkScope UpkeepImportance)
open ServiceContractDuration (dates)
open WorkContracts (Review WorkRef caseFor fact finding gap)

abbrev reliefSource := "bgb.650d.1.no-need-to-substantiate-grounds-after-construction-start"

inductive ProceedingKind where
  | interimInjunction | arrest | mainAction | other | unknown | disputed
  deriving Repr

def ProceedingKind.qualifies : ProceedingKind → Guard
  | .interimInjunction => .top
  | .unknown => gap reliefSource "Der Antrag betrifft eine einstweilige Verfügung"
  | .disputed => fact reliefSource "Art des Verfahrens ist streitig" .disputed
  | _ => .bottom

inductive DisputeSubject where
  | direction (transaction : String) (legalIssueUnder650b : Evidence)
  | remunerationAdjustment (transaction : String) (legalIssueUnder650c : Evidence)
  | other (issue : String)
  | unknown | disputed
  deriving Repr

def DisputeSubject.qualifies : DisputeSubject → Guard
  | .direction transaction applicable => .all [
      .check "Die bezeichnete Änderung und der Anordnungsstreit sind identifiziert" !transaction.isEmpty,
      fact reliefSource "Die Streitfrage betrifft das Anordnungsrecht nach § 650b" applicable]
  | .remunerationAdjustment transaction applicable => .all [
      .check "Der bezeichnete Nachtrag und die beanspruchte Vergütungsanpassung sind identifiziert" !transaction.isEmpty,
      fact reliefSource "Die Streitfrage betrifft die Vergütungsanpassung nach § 650c" applicable]
  | .other _ => .bottom
  | .unknown => gap reliefSource "Der Streitgegenstand ist rechtlich eingeordnet"
  | .disputed => fact reliefSource "Einordnung des Streitgegenstands ist streitig" .disputed

structure InterimApplication where
  contract : WorkRef
  target : String
  docket : String
  requestingParty : String
  opposingParty : String
  application : Observation
  decisionAt : Moment
  kind : ProceedingKind := .unknown
  subject : DisputeSubject := .unknown
  sameWorkAndLegalIssue : Evidence := .unknown
  developerContract : Evidence := .unknown
  deriving Repr

def InterimApplication.scope (a : InterimApplication) (w : WorkScope) (i : UpkeepImportance) (r : Review) : Guard :=
  .all [w.chapterApplies r i,
    .check "Eilverfahren betrifft denselben Bauvertrag und denselben Vertragsgegenstand"
      (a.contract == r.ref && a.target == w.target.id && !a.docket.isEmpty),
    .check "Antragsteller und Gegner bilden die beiden Vertragsseiten"
      ((a.requestingParty == r.ref.customer && a.opposingParty == r.ref.contractor) ||
       (a.requestingParty == r.ref.contractor && a.opposingParty == r.ref.customer)),
    a.kind.qualifies, a.subject.qualifies,
    fact reliefSource "Das bezeichnete Verfahren betrifft diese Streitfrage und diesen baulichen Leistungsumfang"
      a.sameWorkAndLegalIssue,
    .deny (fact reliefSource "Es liegt ein Bauträgervertrag mit Ausschluss nach § 650u Absatz 2 vor" a.developerContract),
    a.application.seen r.asOf "Der Antrag auf einstweilige Verfügung ist anhängig geworden" [reliefSource],
    r.onOrAfterConclusion a.application reliefSource,
    dates a.application (.occurred a.decisionAt) Moment.noLaterThan reliefSource
      "Antrag und gerichtlicher Prüfzeitpunkt sind chronologisch zugeordnet",
    .check s!"Gerichtlicher Prüfzeitpunkt {a.decisionAt.display} liegt im Bewertungszeitraum"
      (a.decisionAt.noLaterThan r.asOf)]

structure ExecutionStart where
  contract : WorkRef
  target : String
  eventId : String
  began : Observation
  firstActualPhysicalExecution : Evidence := .unknown
  earlierThanDecisionDespiteSameMark : Evidence := .unknown
  deriving Repr

def ExecutionStart.beforeDecision (s : ExecutionStart) (a : InterimApplication) (r : Review) : Guard :=
  if s.contract != a.contract || s.target != a.target || s.eventId.isEmpty then
    gap reliefSource "Nachweis des Beginns betrifft genau das Bauvorhaben des Antrags"
  else
    let qualifies := Guard.all [
      s.began.seen r.asOf "Der als Ausführungsbeginn geprüfte Vorgang ist eingetreten" [reliefSource],
      fact reliefSource "Der Vorgang ist der rechtlich maßgebliche Beginn der tatsächlichen Bauausführung"
        s.firstActualPhysicalExecution]
    if qualifies.established false then
      gap reliefSource "Der vorgelegte Vorgang belegt den Beginn der tatsächlichen Ausführung nicht. Deren zeitliche Lage ist noch zu prüfen."
    else .all [qualifies,
      match s.began.when? with
      | some start =>
        if start.noLaterThan a.decisionAt && a.decisionAt.noLaterThan start then
          fact reliefSource "Bei gleicher Zeitmarke ging der Ausführungsbeginn dem gerichtlichen Prüfzeitpunkt voraus"
            s.earlierThanDecisionDespiteSameMark
        else .check "Der gerichtliche Prüfzeitpunkt liegt nach Beginn der Bauausführung"
          (start.noLaterThan a.decisionAt)
      | none => gap reliefSource "Reihenfolge von Ausführungsbeginn und gerichtlich maßgeblichem Zeitpunkt"]

inductive StartHistory where
  | established (start : ExecutionStart)
  | noExecutionThrough (contract : WorkRef) (target : String) (checkedThrough : Moment) (complete : Evidence)
  | unknown | disputed
  deriving Repr

def StartHistory.byDecision (s : StartHistory) (a : InterimApplication) (r : Review) : Guard :=
  let label := "Die Bauausführung hatte beim bezeichneten gerichtlichen Prüfzeitpunkt begonnen"
  match s with
  | .established start => start.beforeDecision a r
  | .noExecutionThrough ref target through complete =>
    if ref == a.contract && target == a.target && a.decisionAt.noLaterThan through && through.noLaterThan r.asOf then
      fact reliefSource label (absentEvidence complete)
    else gap reliefSource "Vollständiger negativer Ausführungsbefund deckt dieses Werk bis zum Prüfzeitpunkt ab"
  | .unknown => gap reliefSource label
  | .disputed => fact reliefSource label .disputed

structure InterimReview where
  application : InterimApplication
  construction : WorkScope
  upkeep : UpkeepImportance
  history : StartHistory
  deriving Repr

def InterimReview.waivesCredibilityOfGround (p : InterimReview) (r : Review) : Guard :=
  .all [p.application.scope p.construction p.upkeep r,p.history.byDecision p.application r]

structure ProcedureFile where
  contract : WorkRef
  docket : String
  credibleUnderlyingClaim : Evidence := .unknown
  independentConditionsForInterimOrder : Evidence := .unknown
  groundMadeCredible : Evidence := .unknown
  deriving Repr

def ProcedureFile.canProceedWithoutGroundProof (f : ProcedureFile) (p : InterimReview) (r : Review) : Guard := .all [
  p.waivesCredibilityOfGround r,
  .check "Die verfahrensrechtlichen Befunde betreffen genau diesen Antrag" (f.contract == r.ref && f.docket == p.application.docket),
  fact reliefSource "Der Verfügungsanspruch ist für dieses Verfahren glaubhaft gemacht" f.credibleUnderlyingClaim,
  fact reliefSource "Die getrennt zu prüfenden weiteren Voraussetzungen des Eilrechtsschutzes sind im Fall belegt"
    f.independentConditionsForInterimOrder]

namespace Examples

open Std.Time
open WorkContracts.Examples (day)

def date (n : Day.Ordinal) : Moment := day 2031 3 n
def reference : WorkRef := ⟨"Bauvertrag W90","Baufirma Linde","Ari Holm","Neubau der Halle W"⟩
def review : Review := ⟨reference,date 28,.occurred (date 2),.yes,.yes,.yes⟩
def scope : WorkScope := ⟨reference,⟨"Halle W",.main .buildingOrStructure,.yes⟩,.creation,.yes⟩
def upkeep : UpkeepImportance := ⟨reference,scope.target.id,scope.target.id,.no,.no,.no⟩
def application : InterimApplication := ⟨reference,scope.target.id,"EV 17/31",reference.customer,
  reference.contractor,.occurred (date 8),date 19,.interimInjunction,.direction "Anordnung U31" .yes,.yes,.no⟩
def commenced : ExecutionStart := ⟨reference,scope.target.id,"Ausführung A5",.occurred (date 12),.yes,.unknown⟩
def proceeding : InterimReview := ⟨application,scope,upkeep,.established commenced⟩
def creditorReview : ProcedureFile := ⟨reference,application.docket,.yes,.yes,.no⟩
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

theorem after_physical_execution_the_waiver_covers_both_statutory_disputes :
    (proceeding.waivesCredibilityOfGround review).established ∧
    ({proceeding with application.subject := .remunerationAdjustment "Nachtrag R51" .yes}.waivesCredibilityOfGround
      review).established ∧
    ({proceeding with application.subject := .other "Mangel des Bauwerks"}.waivesCredibilityOfGround
      review).established false ∧
    ({proceeding with application.kind := .mainAction}.waivesCredibilityOfGround review).established false ∧
    ({proceeding with construction.kind := .maintenance}.waivesCredibilityOfGround review).established false ∧
    ({proceeding with application.developerContract := .yes}.waivesCredibilityOfGround review).established false :=
  by decide

theorem what_matters_is_proved_qualified_start_of_the_same_work_before_decision :
    let sequenced := {proceeding with
      application.decisionAt := date 12
      history := .established {commenced with earlierThanDecisionDespiteSameMark := .yes}}
    ({proceeding with application.decisionAt := date 10}.waivesCredibilityOfGround review).established false ∧
    ({proceeding with history := .noExecutionThrough reference scope.target.id (date 19) .yes}.waivesCredibilityOfGround
      review).established false ∧
    openIssue ({proceeding with history := .established {commenced with firstActualPhysicalExecution := .no}}.waivesCredibilityOfGround
      review) ∧
    openIssue ({proceeding with history := .established {commenced with target := "Fremdes Bauobjekt"}}.waivesCredibilityOfGround
      review) ∧
    openIssue ({proceeding with application.decisionAt := date 12}.waivesCredibilityOfGround review) ∧
    (sequenced.waivesCredibilityOfGround review).established := by decide

theorem dispensing_with_ground_substantiation_does_not_replace_claim_and_other_procedural_evidence :
    (creditorReview.canProceedWithoutGroundProof proceeding review).established ∧
    ({creditorReview with groundMadeCredible := .unknown}.canProceedWithoutGroundProof proceeding review).established ∧
    ({creditorReview with credibleUnderlyingClaim := .no}.canProceedWithoutGroundProof proceeding review).established false ∧
    openIssue ({creditorReview with independentConditionsForInterimOrder := .unknown}.canProceedWithoutGroundProof
      proceeding review) := by decide

private def exampleCase (id description : String) (p : InterimReview) (f : ProcedureFile := creditorReview) : PackageCase :=
  let waiver := p.waivesCredibilityOfGround review
  let first := finding review "no-credibility-of-interim-ground-required" [reliefSource]
    "§ 650d lässt für dieses Verfahren die Glaubhaftmachung des Verfügungsgrunds entfallen." waiver
  let base := caseFor id description review [
    {first with eventAt := if waiver.established then p.application.decisionAt.tick? else none},
    finding review "interim-claim-and-procedure-independently-established" [reliefSource]
      "Verfügungsanspruch und weitere Voraussetzungen sind eigenständig belegt. Die Erleichterung zur Glaubhaftmachung greift."
      (f.canProceedWithoutGroundProof p review)]
  {base with premises := [
    ⟨"Glaubhaftmachung des Verfügungsgrunds im zugeordneten Verfahrensbefund",f.groundMadeCredible,.casePremise,[reliefSource]⟩]}

def cases : List PackageCase := [
  exampleCase "650d-ANORDNUNG-NACH-BAUBEGINN" "Bei Prüfung des Anordnungsstreits hat die Bauausführung begonnen. Der Verfügungsgrund wurde nicht glaubhaft gemacht."
    proceeding,
  exampleCase "650d-NACHTRAGSVERGUETUNG" "Die Streitfrage betrifft eine Vergütungsanpassung nach § 650c."
    {proceeding with application.subject := .remunerationAdjustment "Nachtrag R51" .yes},
  exampleCase "650d-VOR-BAUAUSFUEHRUNG" "Im Zeitpunkt der gerichtlichen Prüfung hatte die später belegte Ausführung noch nicht begonnen."
    {proceeding with application.decisionAt := date 10},
  exampleCase "650d-BAUBEGINN-AUSGESCHLOSSEN" "Die vollständige Bauakte schließt tatsächliche Ausführung bis zur gerichtlichen Prüfung ausdrücklich aus."
    {proceeding with history := .noExecutionThrough reference scope.target.id (date 19) .yes},
  exampleCase "650d-NUR-PLANUNGSVORGANG" "Der einzige vorgelegte Vorgang war Planung und kein Ausführungsbeginn. Weitere Befunde fehlen."
    {proceeding with history := .established {commenced with firstActualPhysicalExecution := .no}},
  exampleCase "650d-FREMDER-BAUBEGINN" "Der Ausführungsnachweis stammt aus einem anderen Bauvorhaben."
    {proceeding with history := .established {commenced with target := "Fremdes Bauobjekt"}},
  exampleCase "650d-STREIT-UEBER-MANGEL" "Der Antrag betrifft ausschließlich Mängelrechte aus einem anderen Regelungszusammenhang."
    {proceeding with application.subject := .other "Mangel des Bauwerks"},
  exampleCase "650d-BAUTRAEGER" "Der zugeordnete Vertrag ist ein Bauträgervertrag nach § 650u."
    {proceeding with application.developerContract := .yes},
  exampleCase "650d-ANSPRUCH-NICHT-GLAUBHAFT" "Die Erleichterung beim Verfügungsgrund greift. Der eigenständige Verfügungsanspruch ist nicht glaubhaft gemacht."
    proceeding {creditorReview with credibleUnderlyingClaim := .no}
]

end Examples

def package : Package := ⟨"construction-interim-relief","Einstweilige Verfügung im Bauvertragsrecht nach § 650d BGB",Examples.cases⟩

end GermanLegalLean.BGB.ConstructionInterimRelief
