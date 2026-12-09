import GermanLegalLean.Statutes.BGB.Deadlines
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.LimitationEffects

open Deadlines (Date dateText)

def capacitySource := "bgb.210.1.1.capacity-minimum"
def capacityShortSource := "bgb.210.1.2.shorter-period"
def proceduralSource := "bgb.210.2.1.procedural-capacity"
def estateSource := "bgb.211.1.estate-minimum"
def estateShortSource := "bgb.211.2.shorter-period"
def acknowledgementSource := "bgb.212.1.1.acknowledgement"
def enforcementSource := "bgb.212.1.2.enforcement"
def quashingSource := "bgb.212.2.1.quashing-enforcement"
def applicationSource := "bgb.212.3.1.application-exception"
def relatedSource := "bgb.213.1.alternative-claim"
def refusalSource := "bgb.214.1.1.refusal-defense"
def satisfactionSource := "bgb.214.2.1.satisfaction"
def securityRecoverySource := "bgb.214.2.2.acknowledgement-or-security"
def setOffSource := "bgb.215.1.set-off-or-retention"
def encumbranceSource := "bgb.216.1.1.encumbered-property"
def retransferSource := "bgb.216.2.1.retransfer"
def titleSource := "bgb.216.2.2.retention-of-title"
def recurringSource := "bgb.216.3.1.recurring-claims"
def accessorySource := "bgb.217.1.accessory-claim"
def rescissionSource := "bgb.218.1.1.rescission-bar"
def hypotheticalSource := "bgb.218.1.2.hypothetical-limitation"
def titlePrioritySource := "bgb.218.1.3.retention-of-title"
def analogousSource := "bgb.218.2.1.analogous-recovery"

inductive Effect where
  | minimum (lastDay : Option Date)
  | proceduralExclusion | recurringExclusion
  | restart | restartDeemedAbsent
  | alsoApplies (description : String)
  | mayRefuse | recoveryBarred | setOffPreserved | retentionPreserved
  | encumberedPropertyPreserved | retransferBarred | titleRescissionPreserved
  | accessoryTimeBar | rescissionIneffective | analogousRecovery
  deriving Repr

def Effect.text : Effect → String
  | .minimum (some date) => s!"Verjährung frühestens mit Ablauf des {dateText date}."
  | .minimum none => "Die Ablaufhemmung schützt bis zum Prüfzeitpunkt. Der spätere Mindestablauf ist offen."
  | .proceduralExclusion => "Prozessfähigkeit schließt die Ablaufhemmung nach § 210 Abs. 1 insoweit aus."
  | .recurringExclusion => "Für diese Zinsen oder wiederkehrenden Leistungen greifen § 216 Abs. 1 und 2 nicht ein."
  | .restart => "Die Verjährung beginnt durch das bezeichnete Ereignis erneut."
  | .restartDeemedAbsent => "Der Neubeginn durch gerade dieses Ereignis gilt als ausgeblieben."
  | .alsoApplies description => s!"{description} gilt auch für den bezeichneten Wahlanspruch."
  | .mayRefuse => "Der Schuldner ist berechtigt, die Leistung wegen Verjährung zu verweigern."
  | .recoveryBarred => "Verjährung trägt hier keinen Anspruch auf Rückforderung."
  | .setOffPreserved => "Verjährung schließt die bezeichnete Aufrechnungslage nicht aus."
  | .retentionPreserved => "Verjährung schließt die bezeichnete Zurückbehaltungslage nicht aus."
  | .encumberedPropertyPreserved => "Befriedigung aus dem belasteten Gegenstand bleibt wegen Verjährung möglich."
  | .retransferBarred => "Verjährung trägt keinen Anspruch auf Rückübertragung des Sicherungsrechts."
  | .titleRescissionPreserved => "Verjährung hindert den Rücktritt aus dem Eigentumsvorbehalt für sich genommen nicht."
  | .accessoryTimeBar => "Mit dem Hauptanspruch verjährt auch die bezeichnete abhängige Nebenleistung."
  | .rescissionIneffective => "Der Rücktritt ist im geprüften Verjährungsausschnitt unwirksam."
  | .analogousRecovery => "§ 214 Abs. 2 gilt für die bezeichnete Lage entsprechend."

inductive DayFact where
  | known (date : Date) | absentThroughAssessment | unknown | disputed
  deriving Repr

def DayFact.determined (fact : DayFact) : Evidence :=
  match fact with
  | .known _ | .absentThroughAssessment => .yes
  | .unknown => .unknown
  | .disputed => .disputed

def DayFact.atOrBefore (fact : DayFact) (asOf : Date) : Option Date :=
  match fact with
  | .known date => if (compare date asOf).isLE then some date else none
  | _ => none

inductive CapacityState where
  | incapable | limited | full | unknown | disputed
  deriving Repr

inductive MinimumCause where
  | capacity (state : CapacityState) (withoutRepresentative proceduralCapacity : Evidence)
      (becameFullyCapable representativeAppointed : DayFact)
  | estate (estateClaim : Evidence) (inheritanceAccepted insolvencyOpened representativeAvailable : DayFact)
  deriving Repr

def MinimumCause.source : MinimumCause → String
  | .capacity .. => capacitySource
  | .estate .. => estateSource

def MinimumCause.shortSource : MinimumCause → String
  | .capacity .. => capacityShortSource
  | .estate .. => estateShortSource

def MinimumCause.events : MinimumCause → List (String × DayFact)
  | .capacity _ _ _ attained cured =>
    [("Eintritt unbeschränkter Geschäftsfähigkeit", attained), ("Behebung des Vertretungsmangels", cured)]
  | .estate _ accepted opened representative =>
    [("Erbschaftsannahme", accepted), ("Eröffnung des Nachlassinsolvenzverfahrens", opened),
     ("Geltendmachung durch oder gegen einen Vertreter erstmals möglich", representative)]

def MinimumCause.qualification : MinimumCause → Guard
  | .capacity state noRepresentative procedural _ _ =>
    let restricted := match state with
      | .incapable | .limited => Evidence.yes
      | .full => .no
      | .unknown => .unknown
      | .disputed => .disputed
    .all [
      .fact "Geschäftsunfähigkeit oder beschränkte Geschäftsfähigkeit im bezeichneten Zeitraum"
        restricted [capacitySource],
      .fact "Gesetzliche Vertretung fehlt im bezeichneten Zeitraum" noRepresentative [capacitySource],
      match state with
      | .limited => .deny (.fact "Die beschränkt geschäftsfähige Person ist insoweit prozessfähig"
          procedural [proceduralSource])
      | _ => .top]
  | .estate related _ _ _ =>
    .fact "Der Anspruch gehört zum Nachlass oder richtet sich gegen ihn" related [estateSource]

inductive MinimumDuration where
  | sixMonths (noShorterPeriod : Evidence)
  | shorter (length : Deadlines.Span) (legallySelected : Evidence)
  deriving Repr

structure MinimumFacts where
  claim : String := "Anspruch H"
  asOf : Date
  cause : MinimumCause
  duration : MinimumDuration := .sixMonths .unknown
  limitationApplies : Evidence := .unknown
  ordinaryCalendarEndApplies : Evidence := .unknown
  deriving Repr

def minimumDate (start : Date) (duration : MinimumDuration) (source : String) : Option Date × Guard :=
  let endOf := fun length : Deadlines.Span =>
    ((Deadlines.periodEnd start .event length).toOption).map (·.lastDay)
  let six := endOf (.months 6)
  match duration with
  | .sixMonths confirmed => (six, .fact "Keine gesetzliche Verjährungsfrist unter sechs Monaten" confirmed [source])
  | .shorter length selected =>
    let short := endOf length
    (short, .all [.fact "Bezeichneter kürzerer gesetzlicher Zeitraum gilt" selected [source],
      .check "Der berechnete Zeitraum ist kürzer als sechs Monate"
        (short.any fun a => six.any fun b => compare a b == .lt)])

def minimumRule (facts : MinimumFacts) : Branch Effect :=
  let cases := facts.cause.events
  let release := (cases.filterMap (fun entry => entry.2.atOrBefore facts.asOf)).foldl
    (fun best date => some (best.elim date (fun earlier => if compare date earlier == .lt then date else earlier))) none
  let determinate := Guard.all (cases.map fun (name, value) =>
    .fact (name ++ " bis zum Bezugspunkt geklärt") value.determined [facts.cause.source])
  let (lastDay, durationGuard) := match release with
    | none => (none, Guard.top)
    | some date => minimumDate date facts.duration facts.cause.shortSource
  let ref := facts.cause.source
  let references := ref :: facts.cause.shortSource ::
    (match facts.cause with | .capacity .. => [proceduralSource] | .estate .. => [])
  ⟨"minimum-limitation-end", references, facts.claim, .minimum lastDay,
    .all [facts.cause.qualification, determinate,
      .fact "Laufende Verjährung für oder gegen die bezeichnete Person beziehungsweise den Nachlass"
        facts.limitationApplies [ref],
      match release with
      | none => .check "Keiner der gesetzlich bezeichneten Auslöser liegt bis zum Bezugspunkt vor" true
      | some date => .all [
        .check s!"Frühester belegter Auslöser liegt am {dateText date}" true,
        .check "Berechnung des Mindestendes möglich" lastDay.isSome, durationGuard,
        .fact "Das berechnete Kalenderende ist im Fall rechtlich maßgeblich"
          facts.ordinaryCalendarEndApplies [ref]]], none⟩

def proceduralException (facts : MinimumFacts) : Branch Effect :=
  let condition := match facts.cause with
    | .capacity .limited missing procedural _ _ => Guard.all [
        .fact "Gesetzliche Vertretung im bezeichneten Zeitraum fehlt" missing [capacitySource],
        .fact "Die beschränkt geschäftsfähige Person ist in dieser Lage prozessfähig" procedural [proceduralSource],
        .fact "Verjährung läuft für oder gegen die bezeichnete Person" facts.limitationApplies [capacitySource]]
    | _ => Guard.bottom
  ⟨"minimum-excluded-by-procedural-capacity", [proceduralSource], facts.claim, .proceduralExclusion, condition, none⟩

inductive AcknowledgementMode where
  | partialPayment | interestPayment | security | otherwise
  deriving Repr

inductive RestartKind where
  | acknowledgement (mode : AcknowledgementMode) | enforcementAct | application
  deriving Repr

inductive CancellationReason where
  | quashedAtCreditorRequest | quashedForMissingLegalRequirements
  | notGranted | withdrawnBeforeAct | obtainedActQuashedUnderSectionTwo | other
  deriving BEq, Repr

structure Cancellation where
  time : Tick
  relatesToEvent : Evidence
  decisiveReason : CancellationReason
  occurred : Evidence
  deriving Repr

structure RestartFacts where
  claim : String := "Anspruch H"
  time : Tick := 5
  asOf : Tick := 9
  kind : RestartKind
  qualifiedEvent : Evidence := .unknown
  restartStillPossible : Evidence := .unknown
  cancellation : Option Cancellation := none
  cancellationClosed : Evidence := .unknown
  deriving Repr

def RestartFacts.source (facts : RestartFacts) : String :=
  match facts.kind with | .acknowledgement _ => acknowledgementSource | _ => enforcementSource

def RestartFacts.cancellationRef (facts : RestartFacts) : Option String :=
  match facts.kind with
  | .acknowledgement _ => none
  | .enforcementAct => some quashingSource
  | .application => some applicationSource

def RestartFacts.excluded (facts : RestartFacts) : Guard :=
  match facts.cancellationRef, facts.cancellation with
  | none, _ => .bottom
  | some source, cancellation =>
    let another := Guard.fact "Weitere gesetzlich beachtliche Aufhebung oder Erledigung bis zum Bezugspunkt"
      (absentEvidence facts.cancellationClosed) [source]
    let selected := cancellation.toList.map fun finding => Guard.all [
      .fact "Entscheidung betrifft dasselbe Neustartereignis" finding.relatesToEvent [source],
      .fact "Aufhebung, Nichtstattgabe oder Rücknahme tatsächlich erfolgt" finding.occurred [source],
      .check "Erledigung ab dem Neustartereignis und bis zum Bezugspunkt"
        (facts.time ≤ finding.time ∧ finding.time ≤ facts.asOf),
      .check "Erledigung entspricht dem gesetzlichen Ausnahmegrund"
        (match facts.kind with
          | .enforcementAct => [.quashedAtCreditorRequest, .quashedForMissingLegalRequirements].contains
              finding.decisiveReason
          | .application => [.notGranted, .withdrawnBeforeAct, .obtainedActQuashedUnderSectionTwo].contains
              finding.decisiveReason
          | _ => false)]
    .any (another :: selected)

def restartRules (facts : RestartFacts) : List (Branch Effect) :=
  let sources := facts.source :: facts.cancellationRef.toList
  let base := Guard.all [
    observedTime "Bezeichnetes Neustartereignis" facts.time facts.asOf,
    .fact (match facts.kind with
      | .acknowledgement mode => s!"Schuldner erkannte diesen Anspruch gegenüber dem Gläubiger an ({reprStr mode})"
      | .enforcementAct => "Gerichtliche oder behördliche Vollstreckungshandlung für diesen Anspruch vorgenommen"
      | .application => "Gerichtliche oder behördliche Vollstreckungshandlung für diesen Anspruch beantragt")
      facts.qualifiedEvent sources,
    .fact "Für diesen Anspruch kommt gesetzlicher Neubeginn zum Ereigniszeitpunkt in Betracht"
      facts.restartStillPossible [facts.source]]
  [⟨"limitation-restart", sources, facts.claim, .restart, .all [base, .deny facts.excluded], some facts.time⟩,
   ⟨"limitation-restart-deemed-absent", sources, facts.claim, .restartDeemedAbsent,
      .all [base, facts.excluded], facts.cancellation.map (·.time)⟩]

inductive Modification where
  | suspension | minimumEnd | restart
  deriving Repr

def alternativeClaimRule (alternative : String) (effect : Modification) (originalEffect sameGround elective : Evidence) :
    Branch Effect :=
  let description := match effect with
    | .suspension => "Die Hemmung" | .minimumEnd => "Die Ablaufhemmung" | .restart => "Der Neubeginn"
  ⟨"limitation-alternative-claim", [relatedSource], alternative, .alsoApplies description, .all [
    .fact "Der bezeichnete Verjährungseffekt steht für den Ausgangsanspruch fest" originalEffect [relatedSource],
    .fact "Beide Ansprüche beruhen auf demselben rechtlichen Grund" sameGround [relatedSource],
    .fact "Der bezeichnete Anspruch steht wahlweise neben dem Ausgangsanspruch oder an seiner Stelle"
      elective [relatedSource]], none⟩

structure Claim where
  id : String := "Anspruch H"
  expired : Evidence := .unknown
  deriving Repr

def refusalRule (claim : Claim) : Branch Effect :=
  ⟨"limitation-defense", [refusalSource], claim.id, .mayRefuse,
    .fact "Verjährung des bezeichneten Anspruchs eingetreten" claim.expired [refusalSource], none⟩

inductive Satisfaction where
  | performance | contractualAcknowledgement | securityByDebtor
  deriving Repr

def recoveryRule (claim : Claim) (kind : Satisfaction) (provided : Evidence) : Branch Effect :=
  let (label, source) := match kind with
    | .performance => ("Leistung zur Befriedigung des bezeichneten Anspruchs", satisfactionSource)
    | .contractualAcknowledgement => ("Vertragsmäßiges Anerkenntnis des Schuldners", securityRecoverySource)
    | .securityByDebtor => ("Sicherheitsleistung des Schuldners", securityRecoverySource)
  ⟨"limitation-no-recovery", [source], claim.id, .recoveryBarred, .all [
    .fact "Anspruch war bei der bezeichneten Bewirkung bereits verjährt" claim.expired [source],
    .fact label provided [source]], none⟩

inductive DefenseKind where
  | setOff | retention
  deriving Repr

def earlierDefenseRule (claim : Claim) (kind : DefenseKind)
    (firstInFull unexpiredThen : Evidence) : Branch Effect :=
  let effect := match kind with | .setOff => Effect.setOffPreserved | .retention => .retentionPreserved
  ⟨"limitation-earlier-defense", [setOffSource], claim.id, effect, .all [
    .fact "Inzwischen Verjährung eingetreten" claim.expired [setOffSource],
    .fact "Erstes Vorliegen der betreffenden vollständigen Aufrechnungs- oder Zurückbehaltungslage bestimmt"
      firstInFull [setOffSource],
    .fact "Anspruch war beim erstmaligen Vorliegen dieser Lage noch unverjährt" unexpiredThen [setOffSource]], none⟩

inductive SecurityKind where
  | mortgage | shipMortgage | pledge | transferredRight | retainedTitle
  deriving Repr

def securityRule (claim : Claim) (kind : SecurityKind) (object : String)
    (secured recurring : Evidence) : Branch Effect :=
  let (effect, source) := match kind with
    | .mortgage | .shipMortgage | .pledge => (Effect.encumberedPropertyPreserved, encumbranceSource)
    | .transferredRight => (.retransferBarred, retransferSource)
    | .retainedTitle => (.titleRescissionPreserved, titleSource)
  ⟨"limitation-security", [source, recurringSource], object, effect, .all [
    .fact "Gesicherter Anspruch verjährt" claim.expired [source],
    .fact "Bezeichnete, einschlägige Sicherheit für diesen Anspruch besteht" secured [source],
    .deny (.fact "Der Anspruch betrifft Zinsen oder andere wiederkehrende Leistungen" recurring [recurringSource])], none⟩

def recurringSecurityException (claim : Claim) (object : String) (secured recurring : Evidence) : Branch Effect :=
  ⟨"limitation-recurring-security-exception", [recurringSource], object, .recurringExclusion, .all [
    .fact "Eine bezeichnete Sicherheit besteht für den verjährten Anspruch" secured [recurringSource],
    .fact "Anspruch ist verjährt" claim.expired [recurringSource],
    .fact "Der Anspruch betrifft Zinsen oder andere wiederkehrende Leistungen" recurring [recurringSource]], none⟩

def accessoryRule (accessory : String) (principal : Claim) (dependent : Evidence) : Branch Effect :=
  ⟨"accessory-claim-time-bar", [accessorySource], accessory, .accessoryTimeBar, .all [
    .fact s!"Hauptanspruch {principal.id} verjährt" principal.expired [accessorySource],
    .fact "Bezeichneter Anspruch ist davon abhängige Nebenleistung" dependent [accessorySource]], none⟩

structure RescissionFacts where
  contract : String := "Vertrag K"
  rescissionBecauseOfBreach : Evidence := .unknown
  performanceClaimExpired : Evidence := .unknown
  defectRemedyClaimExpired : Evidence := .unknown
  excusedBy275or439or635 : Evidence := .unknown
  performanceClaimWouldBeExpired : Evidence := .unknown
  defectRemedyClaimWouldBeExpired : Evidence := .unknown
  debtorInvokes : Evidence := .unknown
  retentionOfTitleException : Evidence := .unknown
  deriving Repr

def rescissionRules (facts : RescissionFacts) : List (Branch Effect) :=
  let context := Guard.all [
    .fact "Rücktritt wegen nicht oder nicht vertragsgemäß erbrachter Leistung" facts.rescissionBecauseOfBreach [rescissionSource],
    .fact "Schuldner beruft sich auf die Verjährung" facts.debtorInvokes [rescissionSource]]
  let exception := Guard.fact "Der Vorbehalt nach § 216 Abs. 2 Satz 2 greift ein"
    facts.retentionOfTitleException [titlePrioritySource, titleSource]
  let base := Guard.all [context, .deny exception]
  let actual := Guard.any [
    .fact "Anspruch auf Leistung ist verjährt" facts.performanceClaimExpired [rescissionSource],
    .fact "Nacherfüllungsanspruch ist verjährt" facts.defectRemedyClaimExpired [rescissionSource]]
  let hypothetical := Guard.all [
    .fact "Schuldner braucht nach § 275 Abs. 1 bis 3, § 439 Abs. 4 oder § 635 Abs. 3 nicht zu leisten"
      facts.excusedBy275or439or635 [hypotheticalSource],
    .any [.fact "Anspruch auf Leistung wäre verjährt" facts.performanceClaimWouldBeExpired [hypotheticalSource],
      .fact "Nacherfüllungsanspruch wäre verjährt" facts.defectRemedyClaimWouldBeExpired [hypotheticalSource]]]
  [⟨"rescission-bar-actual", [rescissionSource, titlePrioritySource], facts.contract, .rescissionIneffective,
      .all [base, actual], none⟩,
   ⟨"rescission-bar-hypothetical", [hypotheticalSource, rescissionSource, titlePrioritySource], facts.contract,
    .rescissionIneffective, .all [base, hypothetical], none⟩,
   ⟨"rescission-corresponding-recovery-rule", [analogousSource, satisfactionSource, securityRecoverySource],
      facts.contract, .analogousRecovery, .all [base, .any [actual, hypothetical]], none⟩,
   ⟨"rescission-retention-of-title", [titlePrioritySource, titleSource], facts.contract, .titleRescissionPreserved,
      .all [context, .any [actual, hypothetical], exception], none⟩]

private def january (day : Std.Time.Day.Ordinal) : Date := Std.Time.PlainDate.ofYearMonthDayClip 2026 1 day
private def capacity : MinimumFacts := {
  asOf := january 24
  cause := .capacity .limited .yes .no (.known (january 9)) (.known (january 12))
  duration := .sixMonths .yes
  limitationApplies := .yes
  ordinaryCalendarEndApplies := .yes }
private def estate : MinimumFacts := {
  capacity with cause := .estate .yes (.known (january 12)) .absentThroughAssessment (.known (january 9)) }
private def restart (kind : RestartKind) : RestartFacts := ⟨"Anspruch H", 5, 9, kind, .yes, .yes, none, .yes⟩
private def unrelatedCancellation : RestartFacts := {
  restart .enforcementAct with
  cancellationClosed := .unknown
  cancellation := some ⟨7, .no, .quashedForMissingLegalRequirements, .yes⟩ }
private def expired : Claim := ⟨"Anspruch H", .yes⟩
private def rescission : RescissionFacts := {
  rescissionBecauseOfBreach := .yes
  performanceClaimExpired := .yes
  defectRemedyClaimExpired := .no
  excusedBy275or439or635 := .no
  debtorInvokes := .yes
  retentionOfTitleException := .no }

private def atMinimum (facts : MinimumFacts) (date : Date) : Bool :=
  match (minimumRule facts).outcome with
  | .minimum (some actual) => (minimumRule facts).supported && decide (actual = date)
  | _ => false

private def openBranch (branch : Branch Effect) : Bool := !branch.supported && !branch.guard.established false

theorem minimumCases :
    atMinimum capacity (Std.Time.PlainDate.ofYearMonthDayClip 2026 7 9) = true ∧
    atMinimum { estate with duration := .shorter (.months 3) .yes }
      (Std.Time.PlainDate.ofYearMonthDayClip 2026 4 9) = true ∧
    (minimumRule { capacity with
      cause := .capacity .limited .yes .yes (.known (january 9)) .unknown }).supported = false ∧
    (proceduralException { capacity with
      cause := .capacity .limited .yes .yes (.known (january 9)) .unknown }).supported = true ∧
    openBranch (minimumRule { estate with
      cause := .estate .yes (.known (january 12)) .absentThroughAssessment .unknown }) = true := by decide

theorem restartCases :
    [AcknowledgementMode.partialPayment, .interestPayment, .security, .otherwise].all
      (fun mode => ((restartRules (restart (.acknowledgement mode))).map Branch.supported) == [true, false]) = true ∧
    ((restartRules { restart .enforcementAct with
      cancellation := some ⟨7, .yes, .quashedForMissingLegalRequirements, .yes⟩ }).map Branch.supported) = [false, true] ∧
    ((restartRules { restart .application with
      cancellation := some ⟨7, .yes, .withdrawnBeforeAct, .yes⟩ }).map Branch.supported) = [false, true] ∧
    [CancellationReason.notGranted, .obtainedActQuashedUnderSectionTwo].all
      (fun reason => (restartRules { restart .application with
        cancellation := some ⟨7, .yes, reason, .yes⟩ }).map Branch.supported == [false, true]) = true ∧
    ((restartRules { restart .application with restartStillPossible := .no }).map Branch.supported) = [false, false] ∧
    (restartRules unrelatedCancellation).all openBranch = true := by decide

theorem alternativeCases :
    (alternativeClaimRule "Alternative A" .restart .yes .yes .yes).supported = true ∧
    (alternativeClaimRule "Alternative A" .suspension .yes .no .yes).supported = false := by decide

theorem overdueEffectsCases :
    (refusalRule expired).supported = true ∧
    ([Satisfaction.performance, .contractualAcknowledgement, .securityByDebtor].all
      (fun kind => (recoveryRule expired kind .yes).supported)) = true ∧
    (earlierDefenseRule expired .setOff .yes .yes).supported = true ∧
    (earlierDefenseRule expired .retention .yes .no).supported = false ∧
    (accessoryRule "Nebenleistung" expired .yes).supported = true := by decide

theorem securityCases :
    (securityRule expired .mortgage "Grundstück" .yes .no).supported = true ∧
    (securityRule expired .transferredRight "Recht" .yes .no).supported = true ∧
    (securityRule expired .retainedTitle "Kaufsache" .yes .no).supported = true ∧
    (securityRule expired .pledge "Pfand" .yes .yes).supported = false ∧
    (recurringSecurityException expired "Pfand" .yes .yes).supported = true := by decide

theorem rescissionCases :
    ((rescissionRules rescission).map Branch.supported) = [true, false, true, false] ∧
    ((rescissionRules { rescission with debtorInvokes := .no }).map Branch.supported) = [false, false, false, false] ∧
    ((rescissionRules { rescission with retentionOfTitleException := .yes }).map Branch.supported) = [false, false, false, true] ∧
    ((rescissionRules { rescission with
      performanceClaimExpired := .no
      excusedBy275or439or635 := .yes
      performanceClaimWouldBeExpired := .yes }).map Branch.supported) = [false, true, true, false] := by decide

private def demo (id description : String) (findings : List (Branch Effect)) : PackageCase :=
  { id, description, findings := findings.map (Branch.map Effect.text) }

def package : Package := {
  id := "limitation-effects"
  title := "Ablaufhemmung, Neubeginn und Verjährungsfolgen (§§ 210–218 BGB)"
  cases := [
    demo "V-mindestablauf-gf" "Die beschränkt geschäftsfähige Person war ohne Vertretung und prozessunfähig. Volle Geschäftsfähigkeit kommt vor Bestellung eines Vertreters." [minimumRule capacity],
    demo "V-mindestablauf-prozess" "Die Person ist insoweit prozessfähig. Die Ausnahme von der Ablaufhemmung greift."
      [minimumRule { capacity with cause := .capacity .limited .yes .yes (.known (january 9)) .unknown },
        proceduralException { capacity with cause := .capacity .limited .yes .yes (.known (january 9)) .unknown }],
    demo "V-mindestablauf-kurz" "Gesetzliche Verjährungsfrist unter sechs Monaten. Die dreimonatige Untergrenze richtet sich nach dem am 9. Januar behobenen Vertretungsmangel."
      [minimumRule { capacity with
        duration := .shorter (.months 3) .yes
        cause := .capacity .incapable .yes .no (.known (january 12)) (.known (january 9)) }],
    demo "V-mindestablauf-nachlass" "Der Anspruch richtet sich gegen den Nachlass. Geltendmachung gegen den Vertreter ist vor der Erbschaftsannahme möglich." [minimumRule estate],
    demo "V-mindestablauf-nachlass-kurz" "Für denselben Nachlassanspruch beträgt die gesetzliche Verjährungsfrist drei Monate."
      [minimumRule { estate with duration := .shorter (.months 3) .yes }],
    demo "V-mindestablauf-nachlass-offen" "Die Erbschaft ist angenommen. Ein früherer Vertretungszeitpunkt bleibt offen."
      [minimumRule { estate with cause := .estate .yes (.known (january 12)) .absentThroughAssessment .unknown }],
    demo "V-anerkenntnis" "Der Schuldner erkennt gerade diesen Anspruch gegenüber dem Gläubiger durch Zinszahlung an."
      (restartRules (restart (.acknowledgement .interestPayment))),
    demo "V-vollstreckung" "Eine gerichtliche Vollstreckungshandlung erfolgt. Eine Aufhebung ist in der vollständigen Akte nicht erfolgt."
      (restartRules (restart .enforcementAct)),
    demo "V-aufhebung" "Die gerichtliche Vollstreckungshandlung wird wegen fehlender gesetzlicher Voraussetzungen aufgehoben."
      (restartRules { restart .enforcementAct with cancellation := some ⟨7, .yes, .quashedForMissingLegalRequirements, .yes⟩ }),
    demo "V-erledigung-sachfremd-offen" "Die dokumentierte Aufhebung betrifft eine andere Handlung. Die Erledigungsakte dieser Vollstreckung bleibt offen."
      (restartRules unrelatedCancellation),
    demo "V-ruecknahme" "Der Antrag wird noch vor der Vollstreckungshandlung zurückgenommen."
      (restartRules { restart .application with cancellation := some ⟨7, .yes, .withdrawnBeforeAct, .yes⟩ }),
    demo "V-antrag-abgelehnt" "Dem zunächst maßgeblichen Vollstreckungsantrag wird nicht stattgegeben."
      (restartRules { restart .application with cancellation := some ⟨7, .yes, .notGranted, .yes⟩ }),
    demo "V-erwirkte-handlung-aufgehoben" "Eine erwirkte Vollstreckungshandlung wird nach § 212 Abs. 2 aufgehoben."
      (restartRules { restart .application with
        cancellation := some ⟨7, .yes, .obtainedActQuashedUnderSectionTwo, .yes⟩ }),
    demo "V-alternative" "Der festgestellte Neubeginn betrifft auch den wahlweise gegebenen Anspruch aus demselben Grund."
      [alternativeClaimRule "Alternative A" .restart .yes .yes .yes],
    demo "V-einrede" "Der Anspruch ist verjährt. Der Schuldner kann die Leistung verweigern." [refusalRule expired],
    demo "V-rueckforderung" "Der Schuldner hat einen bereits verjährten Anspruch unwissentlich befriedigt."
      [recoveryRule expired .performance .yes],
    demo "V-sicherung-rueckforderung" "Der Schuldner gibt ein vertragsmäßiges Anerkenntnis oder bestellt Sicherheit für den bereits verjährten Anspruch."
      [recoveryRule expired .contractualAcknowledgement .yes, recoveryRule expired .securityByDebtor .yes],
    demo "V-aufrechnung" "Die erstmalige vollständige Aufrechnungslage bestand vor Eintritt der Verjährung."
      [earlierDefenseRule expired .setOff .yes .yes],
    demo "V-zurueckbehaltung" "Der Anspruch war bei erstmaliger vollständiger Zurückbehaltungslage bereits verjährt."
      [earlierDefenseRule expired .retention .yes .no],
    demo "V-zurueckbehaltung-erhalten" "Die vollständige Zurückbehaltungslage bestand vor Eintritt der Verjährung."
      [earlierDefenseRule expired .retention .yes .yes],
    demo "V-hypothek" "Eine Hypothek sichert den verjährten Anspruch. Er betrifft keine wiederkehrenden Leistungen."
      [securityRule expired .mortgage "belastetes Grundstück" .yes .no],
    demo "V-rueckuebertragung" "Ein zur Sicherung verschafftes Recht soll wegen Verjährung zurückübertragen werden."
      [securityRule expired .transferredRight "Sicherungsrecht" .yes .no],
    demo "V-eigentumsvorbehalt" "Eigentum ist vorbehalten. Der Sicherungsanspruch betrifft keine wiederkehrende Leistung."
      [securityRule expired .retainedTitle "Kaufsache" .yes .no],
    demo "V-wiederkehrende-zinsen" "Das Pfand sichert einen verjährten Zinsanspruch. Die Ausnahme für wiederkehrende Leistungen greift."
      [securityRule expired .pledge "Pfandgegenstand" .yes .yes,
        recurringSecurityException expired "Pfandgegenstand" .yes .yes],
    demo "V-nebenleistung" "Der Hauptanspruch ist verjährt. Die bezeichnete Nebenleistung ist von ihm abhängig."
      [accessoryRule "Nebenleistung" expired .yes],
    demo "V-ruecktritt" "Der Schuldner beruft sich beim Rücktritt wegen der Nichtleistung auf die eingetretene Verjährung des Leistungsanspruchs."
      (rescissionRules rescission),
    demo "V-ruecktritt-hypothetisch" "Der Schuldner braucht nach einer bezeichneten Vorschrift nicht zu leisten. Der Leistungsanspruch wäre verjährt."
      (rescissionRules { rescission with
        performanceClaimExpired := .no
        excusedBy275or439or635 := .yes
        performanceClaimWouldBeExpired := .yes }),
    demo "V-ruecktritt-vorbehalt" "Der Rücktritt aus dem Eigentumsvorbehalt soll trotz Verjährung möglich sein."
      (rescissionRules { rescission with retentionOfTitleException := .yes })] }

end GermanLegalLean.BGB.LimitationEffects
