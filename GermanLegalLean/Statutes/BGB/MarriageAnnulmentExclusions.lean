import GermanLegalLean.Statutes.BGB.MarriageImpediments
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.MarriageAnnulmentExclusions

open MarriageImpediments (Case Key)
open AvoidanceGrounds (Moment)
open Deadlines (Date)

abbrev adultConfirmationSource := "bgb.1315.1.1.1.a.confirmation-after-adulthood"
abbrev hardshipSource := "bgb.1315.1.1.1.b.exceptional-hardship-for-the-underage-spouse"
abbrev recoveredCapacitySource := "bgb.1315.1.1.2.confirmation-after-restored-capacity"
abbrev recoveredConsciousnessSource := "bgb.1315.1.1.3.confirmation-after-recovery-of-consciousness"
abbrev discoverySource := "bgb.1315.1.1.4.confirmation-after-discovery-or-end-of-coercion"
abbrev followingShamSource := "bgb.1315.1.1.5.spousal-life-after-agreement-to-exclude-obligations"
abbrev incapableConfirmationSource := "bgb.1315.1.2.incapacity-prevents-effective-confirmation"
abbrev earlierUnionSource := "bgb.1315.2.1.1.dissolution-of-earlier-union-announced-before-new-marriage"
abbrev personalFormSource := "bgb.1315.2.1.2.cohabitation-excludes-annulment-for-form-defect"

private def fact (refs : List String) (label : String) (value : Evidence) : Guard := .fact label value refs

private def emit (id subject outcome : String) (refs : List String) (guard : Guard) (atTime : Option Tick := none) :
    Branch String :=
  ⟨id, refs, subject, outcome, guard, if guard.established then atTime else none⟩

inductive Ground where
  | minorFromSixteen | incapacity | priorUnion | prohibitedKinship | personalForm
  | unconsciousOrTransientDisturbance | unawareOfWedding | fraud | threat | noMaritalObligations
  | other | unknown | disputed
  deriving BEq, Repr

structure GroundReview where
  marriage : Case
  id : String
  kind : Ground
  affectedSpouse : String := ""
  groundLegallyAttributedToThisMarriage : Evidence := .unknown
  groundInitiallyMet : Evidence := .unknown
  deriving Repr

def GroundReview.scope (r : GroundReview) (refs : List String) : Guard := .all [
  r.marriage.scope refs, .check "Der konkret untersuchte Aufhebungsgrund ist bezeichnet" !r.id.isEmpty,
  fact refs "Rechtliche Einordnung betrifft genau diesen Aufhebungsgrund der bezeichneten Eheschließung"
    r.groundLegallyAttributedToThisMarriage]

def GroundReview.matches (r : GroundReview) (allowed : List Ground) (refs : List String) : Guard :=
  .all [r.scope refs, match r.kind with
    | .unknown => fact refs "Art des Aufhebungsgrunds ist geprüft" .unknown
    | .disputed => fact refs "Art des Aufhebungsgrunds ist streitig" .disputed
    | known => .check "Der geprüfte Aufhebungsgrund ist von dieser Vorschrift erfasst" (allowed.contains known)]

def GroundReview.initiallyMet (r : GroundReview) (allowed : List Ground) (refs : List String) : Guard :=
  .all [r.matches allowed refs, fact refs "Der genau bezeichnete Aufhebungsgrund war bei Eheschließung erfüllt" r.groundInitiallyMet]

def GroundReview.concernsAffected (r : GroundReview) (person : String) (refs : List String) : Guard :=
  if r.affectedSpouse.isEmpty then fact refs "Die individuell betroffene Person ist ermittelt" .unknown
  else .check "Die Prüfung betrifft den Ehegatten mit dem bezeichneten Aufhebungsgrund"
    (r.marriage.key.contains person && person == r.affectedSpouse)

private def chronological (refs : List String) (label : String) (earlier later : Tick) : Guard :=
  if earlier == later then fact refs (label ++ " · Reihenfolge bei gleicher Zeitmarke offen") .unknown
  else .check label (earlier < later)

inductive ConfirmationTrigger where
  | adulthood | restoredCapacity | restoredConsciousness | discoveredError | discoveredFraud | coercionEnded
  | unknown | disputed
  deriving Repr

def ConfirmationTrigger.relevant (t : ConfirmationTrigger) (g : Ground) (refs : List String) : Guard :=
  match t, g with
  | .adulthood, .minorFromSixteen | .restoredCapacity, .incapacity
  | .restoredConsciousness, .unconsciousOrTransientDisturbance | .discoveredError, .unawareOfWedding
  | .discoveredFraud, .fraud | .coercionEnded, .threat => .top
  | .unknown, _ => fact refs "Das für die Bestätigung maßgebliche Folgeereignis ist festgestellt" .unknown
  | .disputed, _ => fact refs "Das für die Bestätigung maßgebliche Folgeereignis ist streitig" .disputed
  | _, .unknown => fact refs "Der für das Folgeereignis maßgebliche Aufhebungsgrund ist festgestellt" .unknown
  | _, .disputed => fact refs "Der für das Folgeereignis maßgebliche Aufhebungsgrund ist streitig" .disputed
  | _, _ => .bottom

structure Confirmation where
  marriage : Key
  caseId : String
  spouse : String
  id : String
  trigger : ConfirmationTrigger
  triggerAt : Tick
  declarationAt : Tick
  triggerActuallyAppliesToThisSpouse : Evidence := .unknown
  indicatedIntentionToContinueThisMarriage : Evidence := .unknown
  legallyCapableAtConfirmation : Evidence := .unknown
  deriving Repr

def Confirmation.commonGrounds : List Ground :=
  [.minorFromSixteen, .incapacity, .unconsciousOrTransientDisturbance, .unawareOfWedding, .fraud, .threat]

def Confirmation.action (a : Confirmation) (r : GroundReview) (refs : List String) : Guard := .all [
  r.initiallyMet Confirmation.commonGrounds refs,
  .check "Bestätigung und ihr Anlass sind genau diesem Eheschließungsvorgang und Aufhebungsgrund zugeordnet"
    (a.marriage == r.marriage.key && a.caseId == r.id && !a.id.isEmpty),
  r.concernsAffected a.spouse refs,
  a.trigger.relevant r.kind refs,
  fact refs "Das für den Rechtsgrund maßgebliche Ereignis ist bei dieser Person tatsächlich eingetreten"
    a.triggerActuallyAppliesToThisSpouse,
  .check "Das spätere Ereignis liegt bei oder nach der ursprünglichen Eheschließung" (r.marriage.atTime ≤ a.triggerAt),
  chronological refs "Die Bestätigung erfolgte nach diesem Ereignis" a.triggerAt a.declarationAt,
  .check "Die Bestätigung liegt spätestens beim aktuellen Prüfzeitpunkt" (a.declarationAt ≤ r.marriage.asOf),
  fact refs "Diese Person hat nachweislich zu erkennen gegeben, dass sie die bezeichnete Ehe fortsetzen will"
    a.indicatedIntentionToContinueThisMarriage]

def Confirmation.effective (a : Confirmation) (r : GroundReview) (allowed : List Ground)
    (refs : List String) : Guard := .all [
  r.matches allowed refs, a.action r refs,
  fact [incapableConfirmationSource] "Die bestätigende Person war bei ihrer Bestätigung nicht geschäftsunfähig"
    a.legallyCapableAtConfirmation]

def confirmationRules (r : GroundReview) (a : Confirmation) : List (Branch String) :=
  let habitual (id text : String) (src : String) (grounds : List Ground) :=
    emit id a.spouse text [src] (a.effective r grounds [src]) (some a.declarationAt)
  [
    habitual "1315-confirmation-after-adulthood" "Die nach Volljährigkeit wirksame Bestätigung schließt die Aufhebung aus."
      adultConfirmationSource [.minorFromSixteen],
    habitual "1315-confirmation-after-capacity-restored" "Die nach Wegfall der Geschäftsunfähigkeit wirksame Bestätigung schließt die Aufhebung aus."
      recoveredCapacitySource [.incapacity],
    habitual "1315-confirmation-after-consciousness-restored" "Die nach Wegfall der Bewusstlosigkeit oder Störung wirksame Bestätigung schließt die Aufhebung aus."
      recoveredConsciousnessSource [.unconsciousOrTransientDisturbance],
    habitual "1315-confirmation-after-discovery-or-end-of-threat" "Die nach Entdeckung oder Ende der Zwangslage wirksame Bestätigung schließt die Aufhebung aus."
      discoverySource [.unawareOfWedding, .fraud, .threat],
    emit "1315-confirmation-invalid-when-spouse-lacked-capacity" a.spouse
      "Die Bestätigung eines geschäftsunfähigen Ehegatten ist unwirksam." [incapableConfirmationSource]
      (.all [a.action r [incapableConfirmationSource], .deny (fact [incapableConfirmationSource]
        "Die Person war bei dieser Bestätigung nicht geschäftsunfähig" a.legallyCapableAtConfirmation)])
      (some a.declarationAt)]

structure MinorHardship where
  marriage : Key
  caseId : String
  spouse : String
  reviewedAt : Tick
  exceptionalCircumstances : Evidence := .unknown
  graveHardshipMakesPreservationExceptionalRequirement : Evidence := .unknown
  deriving Repr

def MinorHardship.excludes (h : MinorHardship) (r : GroundReview) : Guard :=
  let refs := [hardshipSource]
  .all [r.initiallyMet [.minorFromSixteen] refs, r.concernsAffected h.spouse refs,
    .check "Härtefallprüfung betrifft diese Ehe und ihren aktuellen Prüfzeitpunkt"
      (h.marriage == r.marriage.key && h.caseId == r.id && h.reviewedAt == r.marriage.asOf),
    fact refs "Außergewöhnliche Umstände sind festgestellt" h.exceptionalCircumstances,
    fact refs "Die Aufhebung wäre für diese betroffene Person so schwer, dass die Fortführung ausnahmsweise geboten ist"
      h.graveHardshipMakesPreservationExceptionalRequirement]

def hardshipRule (r : GroundReview) (h : MinorHardship) : Branch String :=
  emit "1315-grave-hardship-for-underage-spouse-excludes-annulment" h.spouse
    "Die außergewöhnlichen Umstände und die schwere Härte für den betroffenen Ehegatten schließen die Aufhebung aus."
    [hardshipSource] (h.excludes r) (some h.reviewedAt)

inductive PreviousUnionDecisionKind where
  | divorce | annulMarriage | annulLifePartnership | other | unknown | disputed
  deriving Repr

structure PreviousUnionDecision where
  marriage : Key
  groundId : String
  previousUnion : String
  judgment : String
  kind : PreviousUnionDecisionKind
  pronouncedAt : Tick
  finalAt : Tick
  concernsExactlyTheConflictingUnion : Evidence := .unknown
  actuallyPronouncedAndFinal : Evidence := .unknown
  deriving Repr

def PreviousUnionDecision.excludes (p : PreviousUnionDecision) (r : GroundReview) : Guard :=
  let refs := [earlierUnionSource]
  .all [r.initiallyMet [.priorUnion] refs,
    .check "Die frühere Verbindung und der gerichtliche Ausspruch sind derselben neuen Ehe zugeordnet"
      (p.marriage == r.marriage.key && p.groundId == r.id && !p.previousUnion.isEmpty && !p.judgment.isEmpty),
    fact refs "Der Ausspruch betrifft genau die Ehe oder Lebenspartnerschaft, die der neuen Ehe entgegenstand"
      p.concernsExactlyTheConflictingUnion,
    fact refs "Genau dieser Ausspruch und seine Rechtskraft sind belegt" p.actuallyPronouncedAndFinal,
    match p.kind with
      | .divorce | .annulMarriage | .annulLifePartnership => .top
      | .other => .bottom
      | .unknown => fact refs "Art des gerichtlichen Ausspruchs ist festgestellt" .unknown
      | .disputed => fact refs "Art des gerichtlichen Ausspruchs ist streitig" .disputed,
    chronological refs "Der Ausspruch liegt vor Schließung der neuen Ehe" p.pronouncedAt r.marriage.atTime,
    chronological refs "Seine Rechtskraft trat erst nach Schließung der neuen Ehe ein" r.marriage.atTime p.finalAt,
    .check "Die Rechtskraft ist zum Prüfzeitpunkt bereits eingetreten" (p.finalAt ≤ r.marriage.asOf)]

def previousUnionRule (r : GroundReview) (p : PreviousUnionDecision) : Branch String :=
  emit "1315-later-finality-of-earlier-union-dissolution-blocks-annulment" r.marriage.key.marriage
    "Der vor der neuen Eheschließung erfolgte und erst danach rechtskräftige Ausspruch schließt die Aufhebung wegen dieser früheren Verbindung aus."
    [earlierUnionSource] (p.excludes r) (some p.finalAt)

structure Cohabitation where
  marriage : Key
  start : Moment
  through : Moment
  livedAsSpouses : Evidence := .unknown
  uninterruptedAsSpouses : Evidence := .unknown
  deceasedAtEnd : Option String := none
  deathAtEndConfirmed : Evidence := .unknown
  deriving Repr

def Cohabitation.bound (h : Cohabitation) (r : GroundReview) (refs : List String) : Guard := .all [
  .check "Betrachtetes Zusammenleben betrifft dieselbe Ehe" (h.marriage == r.marriage.key),
  match h.start.tick?, h.through.tick? with
  | some low, some last => .all [
      chronological refs "Die Ehegatten lebten nach der Eheschließung miteinander" r.marriage.atTime last,
      .check "Das belegte Zusammenleben liegt von der Eheschließung bis zum Prüfzeitpunkt"
        (r.marriage.atTime ≤ low && low ≤ last && last ≤ r.marriage.asOf)]
  | _, _ => fact refs "Zeitliche Zuordnung des Zusammenlebens zur bezeichneten Ehe" .unknown,
  fact refs "Die Beteiligten lebten im bezeichneten Umfang als Ehegatten miteinander" h.livedAsSpouses]

private def Cohabitation.endOf (h : Cohabitation) (years : Nat) : Option Date :=
  (Deadlines.evaluate .statute (.period h.start.day .event (.years years) .other)).firstAfter?

private def Cohabitation.reached (h : Cohabitation) (years : Nat) (refs : List String) : Guard :=
  match h.endOf years with
  | some earliest => .check s!"Mindestens {years} Jahre wurden im bezeichneten Kalenderzeitraum vollendet"
      (compare h.through.day earliest != .lt)
  | none => fact refs "Ablauf des gesetzlichen Zeitraums ist kalendermäßig bestimmt" .unknown

structure PendingAtBoundary where
  marriage : Key
  checkedDay : Date
  annulmentApplicationWasPendingAtThisBoundary : Evidence := .unknown
  deriving Repr

private def PendingAtBoundary.nonePending (q : PendingAtBoundary) (r : GroundReview)
    (date : Option Date) : Guard :=
  let refs := [personalFormSource]
  if q.marriage == r.marriage.key && date.any (fun d => compare d q.checkedDay == .eq) then
    .deny (fact refs "Bei dieser gesetzlichen Zeitgrenze war die Aufhebung der Ehe bereits beantragt"
      q.annulmentApplicationWasPendingAtThisBoundary)
  else fact refs "Antragsstand ist für genau diese Ehe bei der ausgewählten gesetzlichen Zeitgrenze festgestellt" .unknown

def Cohabitation.excludesShamGround (h : Cohabitation) (r : GroundReview) : Guard :=
  .all [r.initiallyMet [.noMaritalObligations] [followingShamSource], h.bound r [followingShamSource]]

def Cohabitation.excludesPersonalFormGround (h : Cohabitation) (r : GroundReview)
    (q : PendingAtBoundary) : Guard :=
  let refs := [personalFormSource]
  let five := h.reached 5 refs
  let death := .all [
    .deny five, h.reached 3 refs,
    match h.deceasedAtEnd with
    | some person => .check "Verstorbene Person ist dieser Eheschließung als Ehegatte zugeordnet"
        (r.marriage.key.contains person)
    | none => fact refs "Verstorbener Ehegatte ist bezeichnet" .unknown,
    fact refs "Das Zusammenleben endete mit dem Tod der bezeichneten Person" h.deathAtEndConfirmed]
  .all [r.initiallyMet [.personalForm] refs, h.bound r refs,
    fact refs "Der gesetzlich verlangte Zeitraum ist als zusammenhängendes eheliches Zusammenleben belegt"
      h.uninterruptedAsSpouses,
    .any [.all [five, q.nonePending r (h.endOf 5)],
      .all [death, q.nonePending r (some h.through.day)]]]

def Cohabitation.personalFormExclusionAt (h : Cohabitation) (r : GroundReview)
    (q : PendingAtBoundary) : Option Tick := do
  let true := (h.excludesPersonalFormGround r q).established | none
  if (h.reached 5 [personalFormSource]).established then
    (h.endOf 5).bind (fun day => (⟨day,0⟩ : Moment).tick?)
  else h.through.tick?

def cohabitationRules (r : GroundReview) (h : Cohabitation) (q : PendingAtBoundary) : List (Branch String) := [
  emit "1315-spousal-life-excludes-annulment-for-original-sham" r.marriage.key.marriage
    "Nach der Eheschließung gelebte Ehe schließt die Aufhebung wegen der ursprünglichen Vereinbarung aus."
    [followingShamSource] (h.excludesShamGround r) h.through.tick?,
  emit "1315-statutory-cohabitation-and-no-pending-application-block-form-annulment" r.marriage.key.marriage
    "Das gesetzlich verlangte Zusammenleben ohne rechtzeitigen Aufhebungsantrag schließt die Aufhebung wegen des Formverstoßes aus."
    [personalFormSource] (h.excludesPersonalFormGround r q) (h.personalFormExclusionAt r q)]

namespace Examples

open Std.Time

private def date := PlainDate.ofYearMonthDayClip
private def wedding : Moment := ⟨date 2020 2 29, 0⟩
private def key : Key := ⟨"Ehe E91", "Ari", "Can"⟩
private def atTime := wedding.tick?.getD 0
private def asOf := (⟨date 2026 4 1, 0⟩ : Moment).tick?.getD 0
private def review (g : Ground) : GroundReview := ⟨⟨key, atTime, asOf, .yes, .yes⟩, "Aufhebung V2", g, "Ari", .yes, .yes⟩
private def affirmation (trigger : ConfirmationTrigger) : Confirmation :=
  ⟨key, "Aufhebung V2", "Ari", "Bestätigung S4", trigger, atTime + 140000, atTime + 215000, .yes, .yes, .yes⟩
private def hardship : MinorHardship := ⟨key, "Aufhebung V2", "Ari", asOf, .yes, .yes⟩
private def earlierUnion : PreviousUnionDecision :=
  ⟨key, "Aufhebung V2", "Frühere Verbindung C3", "Aufhebungsentscheidung E5", .annulLifePartnership,
    atTime - 21, atTime + 100, .yes, .yes⟩
private def together (last : Date) : Cohabitation := ⟨key, wedding, ⟨last, 0⟩, .yes, .yes, none, .no⟩
private def fiveYears := date 2025 3 1
private def threeYears := date 2023 3 1
private def noApplication (last : Date) : PendingAtBoundary := ⟨key, last, .no⟩

private def result (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  rows.any (fun row => row.id == id && row.guard.established polarity)

private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 12000000
set_option maxRecDepth 19000

theorem the_relevant_later_trigger_and_legal_capacity_control_confirmation :
    let adult := affirmation .adulthood
    let restored := affirmation .restoredCapacity
    let regained := affirmation .restoredConsciousness
    let fraud := affirmation .discoveredFraud
    let coercion := affirmation .coercionEnded
    let errorFound := affirmation .discoveredError
    let incapable := {adult with legallyCapableAtConfirmation := .no}
    result (confirmationRules (review .minorFromSixteen) adult) "1315-confirmation-after-adulthood" &&
    result (confirmationRules (review .incapacity) restored) "1315-confirmation-after-capacity-restored" &&
    result (confirmationRules (review .unconsciousOrTransientDisturbance) regained) "1315-confirmation-after-consciousness-restored" &&
    result (confirmationRules (review .fraud) fraud) "1315-confirmation-after-discovery-or-end-of-threat" &&
    result (confirmationRules (review .threat) coercion) "1315-confirmation-after-discovery-or-end-of-threat" &&
    result (confirmationRules (review .unawareOfWedding) errorFound) "1315-confirmation-after-discovery-or-end-of-threat" &&
    result (confirmationRules (review .threat) fraud) "1315-confirmation-after-discovery-or-end-of-threat" false &&
    result (confirmationRules (review .minorFromSixteen) {adult with declarationAt := adult.triggerAt - 1})
      "1315-confirmation-after-adulthood" false &&
    result (confirmationRules (review .minorFromSixteen) incapable) "1315-confirmation-invalid-when-spouse-lacked-capacity" &&
    result (confirmationRules (review .minorFromSixteen) incapable) "1315-confirmation-after-adulthood" false := by decide

theorem exceptional_hardship_is_specific_to_the_spouse_affected_by_the_minority_ground :
    (hardshipRule (review .minorFromSixteen) hardship).supported &&
    (hardshipRule (review .minorFromSixteen) {hardship with exceptionalCircumstances := .no}).guard.established false &&
    (hardshipRule (review .minorFromSixteen) {hardship with spouse := key.second}).guard.established false &&
    (hardshipRule (review .fraud) hardship).guard.established false := by decide

theorem earlier_union_termination_is_pronounced_before_and_final_after_the_new_wedding :
    (earlierUnion.excludes (review .priorUnion)).established &&
    ({earlierUnion with kind := .divorce}.excludes (review .priorUnion)).established &&
    ({earlierUnion with pronouncedAt := atTime + 1}.excludes (review .priorUnion)).established false &&
    ({earlierUnion with finalAt := atTime - 1}.excludes (review .priorUnion)).established false &&
    undecided ({earlierUnion with finalAt := atTime}.excludes (review .priorUnion)) &&
    ({earlierUnion with concernsExactlyTheConflictingUnion := .no}.excludes (review .priorUnion)).established false := by decide

theorem spousal_life_cures_the_agreement_without_importing_the_personal_form_duration :
    let recently := together (date 2020 3 2)
    (recently.excludesShamGround (review .noMaritalObligations)).established &&
    (recently.excludesPersonalFormGround (review .personalForm) (noApplication fiveYears)).established false &&
    (recently.excludesShamGround (review .personalForm)).established false := by decide

theorem personal_form_exclusion_uses_exact_cohabitation_and_application_boundaries :
    let form := review .personalForm
    let atFive := together fiveYears
    let atThreeWithDeath := {together threeYears with deceasedAtEnd := some key.first, deathAtEndConfirmed := .yes}
    let earlyDeath := {atThreeWithDeath with through := ⟨date 2023 2 28, 0⟩}
    (atFive.excludesPersonalFormGround form (noApplication fiveYears)).established &&
    (atFive.excludesPersonalFormGround form {noApplication fiveYears with
      annulmentApplicationWasPendingAtThisBoundary := .yes}).established false &&
    (atThreeWithDeath.excludesPersonalFormGround form (noApplication threeYears)).established &&
    (atThreeWithDeath.excludesPersonalFormGround form {noApplication threeYears with
      annulmentApplicationWasPendingAtThisBoundary := .yes}).established false &&
    (earlyDeath.excludesPersonalFormGround form (noApplication earlyDeath.through.day)).established false &&
    undecided (atFive.excludesPersonalFormGround form (noApplication threeYears)) := by decide

theorem the_exclusion_event_is_the_five_year_boundary_or_the_established_death :
    let form := review .personalForm
    let longer := together (date 2026 3 5)
    let death := {
      together (date 2024 8 9) with
      through.second := 37000
      deceasedAtEnd := some key.second
      deathAtEndConfirmed := .yes }
    let id := "1315-statutory-cohabitation-and-no-pending-application-block-form-annulment"
    let eventAt := fun h q => ((cohabitationRules form h q).find? (·.id == id)).bind (·.eventAt)
    eventAt longer (noApplication fiveYears) == (⟨fiveYears,0⟩ : Moment).tick? &&
    eventAt death (noApplication death.through.day) == death.through.tick? &&
    eventAt longer (noApplication longer.through.day) == none := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"MAE-" ++ id, description, rows, some asOf, [], []⟩

def cases : List PackageCase := [
  demo "ADULT-CONFIRMATION" "Die bei Eheschließung minderjährige Person bestätigt die Ehe nach Eintritt der Volljährigkeit."
    (confirmationRules (review .minorFromSixteen) (affirmation .adulthood)),
  demo "HARDSHIP" "Außergewöhnliche Umstände machen eine Aufhebung für diese ursprünglich minderjährige Person besonders hart."
    [hardshipRule (review .minorFromSixteen) hardship],
  demo "CONFIRMATION-AFTER-CAPACITY" "Der zur Bestätigung berechtigte Ehegatte erklärt seinen Fortsetzungswillen nach Wegfall der Geschäftsunfähigkeit."
    (confirmationRules (review .incapacity) (affirmation .restoredCapacity)),
  demo "CONFIRMATION-AFTER-RECOVERY" "Der betroffene Ehegatte erklärt seinen Fortsetzungswillen nach Wegfall der vorübergehenden Störung."
    (confirmationRules (review .unconsciousOrTransientDisturbance) (affirmation .restoredConsciousness)),
  demo "CONFIRMATION-AFTER-DISCOVERY" "Der getäuschte Ehegatte erklärt seinen Fortsetzungswillen nach Entdeckung der Täuschung."
    (confirmationRules (review .fraud) (affirmation .discoveredFraud)),
  demo "CONFIRMATION-DURING-INCAPACITY" "Die vormals minderjährige Person hat das notwendige Alter erreicht, ist aber bei ihrer Bestätigung geschäftsunfähig."
    (confirmationRules (review .minorFromSixteen) {affirmation .adulthood with legallyCapableAtConfirmation := .no}),
  demo "LATER-FINALITY" "Die frühere Lebenspartnerschaft wurde vor der neuen Ehe aufgehoben. Der Ausspruch wurde erst nach der neuen Eheschließung rechtskräftig."
    [previousUnionRule (review .priorUnion) earlierUnion],
  demo "SPOUSAL-LIFE-AFTER-SHAM" "Die Ehegatten lebten nach der Eheschließung als solche miteinander."
    (cohabitationRules (review .noMaritalObligations) (together (date 2020 3 2)) (noApplication fiveYears)),
  demo "FIVE-YEARS-WITHOUT-APPLICATION" "Als fünf Jahre des Zusammenlebens vollendet sind, ist keine Aufhebung beantragt."
    (cohabitationRules (review .personalForm) (together fiveYears) (noApplication fiveYears)),
  demo "LATER-COHABITATION-EVIDENCE" "Der Zeitraum ist über die fünfjährige Grenze hinaus belegt. Für den Ausschluss ist der Antragsstand bei Vollendung der fünf Jahre maßgeblich."
    (cohabitationRules (review .personalForm) (together (date 2026 3 5)) (noApplication fiveYears)),
  demo "THREE-YEARS-UNTIL-DEATH" "Ein Beteiligter stirbt nach drei vollendeten Jahren des Zusammenlebens. Bei seinem Tod ist keine Aufhebung beantragt."
    (cohabitationRules (review .personalForm)
      {together threeYears with deceasedAtEnd := some key.first, deathAtEndConfirmed := .yes} (noApplication threeYears)),
  demo "PENDING-BY-BOUNDARY" "Bei Vollendung der fünf Jahre ist die Aufhebung der geprüften Ehe bereits beantragt."
    (cohabitationRules (review .personalForm) (together fiveYears)
      {noApplication fiveYears with annulmentApplicationWasPendingAtThisBoundary := .yes})]

end Examples

def package : Package :=
  ⟨"marriage-annulment-exclusions", "Ausschluss der Eheaufhebung (§ 1315 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.MarriageAnnulmentExclusions
