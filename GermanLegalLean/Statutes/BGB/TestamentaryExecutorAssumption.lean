import GermanLegalLean.Statutes.BGB.Capacity
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorAppointment

namespace GermanLegalLean.BGB.TestamentaryExecutorAssumption

open InheritanceAcceptance (Observed)
open TestamentaryExecutorAppointment (Acceptance OfficeKey)

abbrev incapableSource := "bgb.2201.1.incapacity-at-time-to-take-office"
abbrev limitedSource := "bgb.2201.1.limited-capacity-at-time-to-take-office"
abbrev careSource := "bgb.2201.1.asset-care-under-section-1814-at-time-to-take-office"
abbrev startsSource := "bgb.2202.1.1.office-starts-with-acceptance"
abbrev addressedSource := "bgb.2202.2.1.acceptance-or-refusal-declared-to-probate-court"
abbrev afterDeathSource := "bgb.2202.2.2.declaration-only-issued-after-opening"
abbrev unconditionalSource := "bgb.2202.2.2.condition-or-time-determination-invalidates"
abbrev deadlineSource := "bgb.2202.3.1.court-may-set-acceptance-term-on-interested-persons-application"
abbrev lapseSource := "bgb.2202.3.2.refusal-deemed-if-no-acceptance-before-expiry"

private def eligibilitySources := [incapableSource,limitedSource,careSource]
private def declarationSources := [addressedSource,afterDeathSource,unconditionalSource]
private def submissionSources := [addressedSource,"bgb.105.1.1.incapacity","bgb.105.2.1.unconscious",
  "bgb.105.2.1.temporary-disorder","bgb.130.3.1.subsequent-incapacity","bgb.130.4.1.agency"]
private def fact (message : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact message evidence refs
private def gap (message : String) (refs : List String) : Guard := fact message .unknown refs

private def ordered (first second : Observed) (message : String) (refs : List String)
    (strict : Bool := false) : Guard :=
  match first.time, second.time with
  | some a, some b =>
    if strict && a == b then gap (message ++ " bei gleicher Zeitmarke geklärt") refs
    else .check message (if strict then a < b else a ≤ b)
  | _, _ => gap message refs

structure AppointmentRef where
  key : OfficeKey
  person : String
  id : String
  deriving BEq, Repr

structure Appointment where
  context : TestamentaryExecutorAppointment.Context
  person : String
  id : String
  effectiveFrom : Observed := {}
  otherwiseEffective : Evidence := .unknown
  deriving Repr

def Appointment.ref (a : Appointment) : AppointmentRef := ⟨a.context.key,a.person,a.id⟩

def Appointment.bound (a : Appointment) (refs : List String) : Guard :=
  let c := a.context
  .all [c.bound refs,
    .check "Die konkrete Ernennung und die ernannte Person sind bezeichnet"
      (!a.id.isEmpty && !a.person.isEmpty && a.person != c.will.testator),
    a.effectiveFrom.byTime "Rechtlicher Ausgangszeitpunkt dieser Ernennung ist belegt" c.asOf refs,
    ordered c.death a.effectiveFrom "Die Ernennung wird seit dem Erbfall rechtlich wirksam" refs,
    fact "Diese Ernennung erfüllt ihre übrigen Wirksamkeitsvoraussetzungen" a.otherwiseEffective refs]

structure Suitability where
  appointment : AppointmentRef
  whenOfficeMustBeTaken : Tick
  findingAt : Tick
  relevantTimeVerified : Evidence := .unknown
  capacity : PersonFacts := {}
  financialCareUnder1814 : Evidence := .unknown
  deriving Repr

def Suitability.bound (s : Suitability) (a : Appointment) : Guard :=
  let refs := eligibilitySources
  if s.appointment != a.ref || s.findingAt != s.whenOfficeMustBeTaken then
    gap "Persönliche Eignung gerade der ernannten Person zur Zeit des erforderlichen Amtsantritts" refs
  else .all [a.bound refs,
    fact "Der maßgebliche Zeitpunkt für den Amtsantritt ist für diese Ernennung rechtlich geprüft" s.relevantTimeVerified refs,
    (Observed.at s.findingAt).byTime "Befund zum maßgeblichen Zeitpunkt des Amtsantritts" a.context.asOf refs,
    ordered a.effectiveFrom (Observed.at s.findingAt) "Die Ernennung liegt bei dem maßgeblichen Amtsantritt vor" refs]

def Suitability.financialCare (s : Suitability) : Guard :=
  fact "Im maßgeblichen Zeitpunkt ist für die Vermögensangelegenheiten ein Betreuer nach § 1814 bestellt"
    s.financialCareUnder1814 [careSource,"bgb.1814.1.1.court-appoints-for-legal-inability"]

def Suitability.impediment (s : Suitability) : Guard :=
  .any [s.capacity.incapable s.findingAt,s.capacity.limited s.findingAt,s.financialCare]

def Suitability.assessed (s : Suitability) (a : Appointment) (reason : Guard) : Guard :=
  let scope := s.bound a
  if scope.established then .all [scope,reason] else scope

def Suitability.eligible (s : Suitability) (a : Appointment) : Guard :=
  s.assessed a (.deny s.impediment)

def Suitability.findings (s : Suitability) (a : Appointment) : List (Branch String) :=
  let branch := fun id ref description reason =>
    let test := s.assessed a reason
    (⟨id,[ref],a.person,description,test,if test.established then some s.findingAt else none⟩ : Branch String)
  [branch "2201-appointment-ineffective-for-incapacity" incapableSource
      "Die Ernennung ist wegen Geschäftsunfähigkeit im maßgeblichen Zeitpunkt unwirksam." (s.capacity.incapable s.findingAt),
   branch "2201-appointment-ineffective-for-limited-capacity" limitedSource
      "Die Ernennung ist wegen beschränkter Geschäftsfähigkeit im maßgeblichen Zeitpunkt unwirksam." (s.capacity.limited s.findingAt),
   branch "2201-appointment-ineffective-for-asset-care" careSource
      "Die Ernennung ist wegen der Betreuung für Vermögensangelegenheiten im maßgeblichen Zeitpunkt unwirksam." s.financialCare]

inductive Choice where
  | acceptance | refusal
  deriving BEq, Repr

structure SubmissionReview where
  appointment : AppointmentRef
  declaration : String
  examinedAt : Tick
  capacity : PersonFacts := {}
  deriving Repr

structure Election where
  appointment : AppointmentRef
  id : String
  court : String
  choice : Choice
  made : Observed := {}
  received : Observed := {}
  legallyReceivedAsThisElection : Evidence := .unknown
  conditional : Evidence := .unknown
  timeDetermined : Evidence := .unknown
  submission : Option SubmissionReview := none
  deriving Repr

def Election.validWhenMade (e : Election) : Guard :=
  match e.submission,e.made.time with
  | some s,some made =>
    if s.appointment == e.appointment && s.declaration == e.id && s.examinedAt == made then
      .all [
        fact "Bewusstlosigkeit und Geschäftsfähigkeit sind für die Abgabe dieser Erklärung geprüft"
          .yes submissionSources,
        .deny (s.capacity.nullDeclaration made)]
    else gap "Der Befund zur Geschäftsfähigkeit und Bewusstseinslage ist dieser Abgabe zeitlich zugeordnet" submissionSources
  | _,_ => gap "Die für § 105 maßgeblichen persönlichen Umstände bei Abgabe sind festgestellt" submissionSources

def Election.formallyValid (e : Election) (a : Appointment) : Guard :=
  let c := a.context
  let refs := declarationSources
  .all [a.bound refs,
    .check "Die abgegebene Erklärung ist genau dieser Person und dieser Ernennung zugeordnet"
      (e.appointment == a.ref && !e.id.isEmpty),
    c.courtIdentified e.court [addressedSource],
    e.made.byTime "Die ernannte Person hat die konkrete Erklärung abgegeben" c.asOf [afterDeathSource],
    e.received.byTime "Die Erklärung ist dem Nachlassgericht zugegangen" c.asOf [addressedSource],
    fact "Der Zugang ist für genau diese Annahme- oder Ablehnungserklärung rechtlich maßgeblich"
      e.legallyReceivedAsThisElection [addressedSource],
    ordered c.death e.made "Die Abgabe dieser Erklärung erfolgte nach dem Erbfall" [afterDeathSource] true,
    ordered e.made e.received "Der Zugang folgt der Abgabe der Erklärung" [addressedSource],
    ordered a.effectiveFrom e.received "Beim rechtlich maßgeblichen Zugang liegt die Ernennung vor" [addressedSource],
    e.validWhenMade,
    .deny (.any [
      fact "Die Erklärung steht unter einer Bedingung" e.conditional [unconditionalSource],
      fact "Die Erklärung steht unter einer Zeitbestimmung" e.timeDetermined [unconditionalSource]])]

private def contrary (a b : Evidence) : Bool :=
  (a == .yes && b == .no) || (a == .no && b == .yes)

private def differentConfirmedTimes (a b : Observed) : Bool :=
  a.occurred == .yes && b.occurred == .yes && a.time.isSome && b.time.isSome && a.time != b.time

def Election.sameOccurrence (e other : Election) : Bool :=
  e.appointment == other.appointment && e.id == other.id && e.court == other.court &&
    e.choice == other.choice && e.made.time == other.made.time && e.received.time == other.received.time

def Election.conflictsWith (e other : Election) : Bool :=
  e.appointment == other.appointment && e.id == other.id && !e.id.isEmpty &&
    (e.choice != other.choice || e.court != other.court ||
      differentConfirmedTimes e.made other.made || differentConfirmedTimes e.received other.received ||
      contrary e.made.occurred other.made.occurred || contrary e.received.occurred other.received.occurred ||
      contrary e.legallyReceivedAsThisElection other.legallyReceivedAsThisElection ||
      contrary e.conditional other.conditional || contrary e.timeDetermined other.timeDetermined ||
      (e.validWhenMade.established && other.validWhenMade.established false) ||
      (e.validWhenMade.established false && other.validWhenMade.established))

structure CourtDeadline where
  appointment : AppointmentRef
  court : String
  applicant : String
  motion : String
  order : String
  requested : Observed := {}
  issued : Observed := {}
  notified : Observed := {}
  applicantIsInterestedPerson : Evidence := .unknown
  effectiveTermVerified : Evidence := .unknown
  firstExcluded : Tick
  deriving Repr

def CourtDeadline.applies (d : CourtDeadline) (a : Appointment) : Guard :=
  let refs := [deadlineSource,lapseSource]
  let c := a.context
  .all [a.bound refs,c.courtIdentified d.court refs,
    .check "Antrag und Fristbeschluss betreffen genau diese Ernennung"
      (d.appointment == a.ref && !d.applicant.isEmpty && !d.motion.isEmpty && !d.order.isEmpty),
    fact "Der Antrag stammt von einem Beteiligten dieser Ernennung" d.applicantIsInterestedPerson refs,
    fact "Die rechtlich wirksame Annahmefrist und ihre erste ausgeschlossene Zeit sind geprüft"
      d.effectiveTermVerified refs,
    d.requested.byTime "Antrag auf Bestimmung einer Annahmefrist ist gestellt" c.asOf refs,
    d.issued.byTime "Nachlassgericht hat die Frist bestimmt" c.asOf refs,
    d.notified.byTime "Fristsetzung ist dem Ernannten rechtlich wirksam bekanntgegeben" c.asOf refs,
    ordered a.effectiveFrom d.requested "Antrag auf Annahmefrist betrifft eine vorliegende Ernennung" refs,
    ordered d.requested d.issued "Gerichtliche Fristbestimmung folgt dem Antrag" refs,
    ordered d.issued d.notified "Gerichtliche Bekanntgabe folgt dem Erlass des Beschlusses" refs,
    match d.notified.time with
    | some t => .check "Erste ausgeschlossene Zeit liegt nach der wirksamen Bekanntgabe" (t < d.firstExcluded)
    | none => gap "Zeitpunkt der Bekanntgabe ist zum Ablauf der Frist festgestellt" refs]

inductive DeadlineReview where
  | reviewed (deadline : CourtDeadline)
  | incomplete (deadline : CourtDeadline)
  | noneVerified
  | unknown | disputed
  deriving Repr

def CourtDeadline.cutsOff (d : CourtDeadline) (a : Appointment) (t : Tick) : Guard :=
  if d.appointment != a.ref then gap "Fristprüfung ist der konkret bezeichneten Ernennung zugeordnet" [lapseSource]
  else .all [d.applies a,.check "Die wirksam gesetzte Annahmefrist ist zu diesem Zeitpunkt abgelaufen"
    (d.firstExcluded ≤ t)]

def DeadlineReview.bars (r : DeadlineReview) (a : Appointment) (t : Tick) : Guard :=
  let refs := [lapseSource]
  match r with
  | .reviewed d => d.cutsOff a t
  | .incomplete d => .any [d.cutsOff a t,gap "Weitere Annahmefristen desselben Amts sind geprüft" refs]
  | .noneVerified => .bottom
  | .unknown => gap "Gerichtliche Annahmefrist ist für diese Ernennung geprüft" refs
  | .disputed => fact "Eine wirksame gerichtliche Annahmefrist ist streitig" .disputed refs

def DeadlineReview.record : DeadlineReview → Option CourtDeadline
  | .reviewed d | .incomplete d => some d
  | _ => none

structure Proceedings where
  appointment : Appointment
  suitabilityRecords : List Suitability := []
  elections : List Election := []
  decisionHistoryComplete : Evidence := .unknown
  term : DeadlineReview := .unknown
  deriving Repr

def Election.reviewed (e : Election) (a : Appointment) (records : List Election) : Guard :=
  .all [e.formallyValid a,
    if records.any (e.conflictsWith ·) then
      fact "Einträge zu derselben Erklärung widersprechen einander" .disputed declarationSources
    else .top]

def Proceedings.eligibilityAt (p : Proceedings) (receivedAt : Tick) : Guard :=
  let matching := p.suitabilityRecords.filter (fun s =>
    s.appointment == p.appointment.ref && s.whenOfficeMustBeTaken == receivedAt &&
      s.findingAt == receivedAt && s.relevantTimeVerified != .no)
  match matching with
  | [] => gap "Die persönliche Eignung ist zum Zeitpunkt dieser möglichen Amtsannahme festgestellt" eligibilitySources
  | _ =>
    let tests := matching.map (·.eligible p.appointment)
    let positive := tests.any (·.established)
    let negative := tests.any (·.established false)
    if positive && negative then
      fact "Persönliche Eignung ist für diesen Zeitpunkt derselben Ernennung widersprüchlich belegt" .disputed eligibilitySources
    else if negative then .all tests
    else .any tests

def Proceedings.personalEligibilityFor (p : Proceedings) (e : Election) : Guard :=
  match e.choice,e.received.time with
  | .refusal,_ => .top
  | .acceptance,some t => p.eligibilityAt t
  | .acceptance,none => gap "Der Zeitpunkt dieser möglichen Amtsannahme ist für die persönliche Eignung festgestellt" eligibilitySources

def Election.precludes (older current : Election) (p : Proceedings) : Guard :=
  if older.appointment != p.appointment.ref then .bottom
  else
    let valid := .all [
      older.reviewed p.appointment p.elections,
      p.personalEligibilityFor older]
    match older.received.time,current.received.time with
    | some earlier, some present =>
      if present < earlier then .bottom
      else if earlier < present then valid
      else if older.choice == current.choice then .bottom
      else .all [valid,fact "Gegensätzliche Erklärungen mit gleicher Zugangszeit sind streitig"
        .disputed declarationSources]
    | _,_ => .all [valid,gap "Reihenfolge möglicher weiterer Erklärungen über dieselbe Ernennung" declarationSources]

private def Proceedings.effectOfRecord (p : Proceedings) (e : Election) : Guard :=
  let a := p.appointment
  let history := p.decisionHistoryComplete
  .all [p.personalEligibilityFor e,e.reviewed a p.elections,
    fact "Annahme- und Ablehnungserklärungen für genau diese Ernennung sind vollständig geprüft"
      (if history == .no then .unknown else history) declarationSources,
    .deny (.any (p.elections.map (fun other => other.precludes e p))),
    match e.received.time with
    | some t => .deny (p.term.bars a t)
    | none => gap "Rechtlicher Zugang im Verhältnis zu einer etwaigen Annahmefrist" [lapseSource]]

def Proceedings.effective (p : Proceedings) (e : Election) : Guard :=
  if e.appointment != p.appointment.ref then
    gap "Die abgefragte Erklärung ist der konkret geprüften Ernennung zugeordnet" declarationSources
  else
    match p.elections.filter (·.sameOccurrence e) with
    | [] =>
      let recorded := match p.decisionHistoryComplete with
        | .yes => Evidence.no
        | .disputed => .disputed
        | _ => .unknown
      fact "Die konkret abgefragte Erklärung ist in der geprüften Erklärungsakte enthalten" recorded declarationSources
    | records => .any (records.map (p.effectOfRecord ·))

def Proceedings.officeBegins (p : Proceedings) (e : Election) : Guard :=
  .all [.check "Die wirksame Erklärung ist eine Annahme des Amts" (e.choice == .acceptance),p.effective e]

def Proceedings.acceptance (p : Proceedings) (e : Election) : Option Acceptance :=
  if (p.officeBegins e).established then e.received.time.map fun received =>
    ⟨p.appointment.context.key,p.appointment.person,p.appointment.id,Observed.at received,.yes⟩
  else none

def Proceedings.deemedRefusal (p : Proceedings) : Guard :=
  let a := p.appointment
  let history := p.decisionHistoryComplete
  .all [p.term.bars a a.context.asOf,
    fact "Die Annahmeerklärungen für diese Ernennung sind vollständig geprüft"
      (if history == .no then .unknown else history) [lapseSource],
    .deny (.any ((p.elections.filter (fun e => e.appointment == a.ref && e.choice == .acceptance)).map
      (fun e => p.officeBegins e)))]

private def emit (id person message : String) (refs : List String) (test : Guard)
    (when : Option Tick := none) : Branch String :=
  ⟨id,refs,person,message,test,if test.established then when else none⟩

def Proceedings.suitabilityFindings (p : Proceedings) : List (Branch String) :=
  p.suitabilityRecords.flatMap fun s =>
    let effect := p.eligibilityAt s.findingAt
    (s.findings p.appointment).map fun b =>
      if b.supported && !effect.established false then
        {b with guard := .all [b.guard,.deny effect],eventAt := none}
      else b

def Proceedings.findings (p : Proceedings) : List (Branch String) :=
  let a := p.appointment
  let declarations := (p.elections.filter (·.appointment == a.ref)).flatMap fun e =>
    [emit "2202-election-declared-in-the-prescribed-manner" a.person
      "Die konkrete Erklärung erfüllt die gesetzlichen Anforderungen an Abgabe, Zugang und Inhalt."
      declarationSources (e.reviewed a p.elections) e.received.time,
     if e.choice == .acceptance then
       emit "2202-executors-office-starts-with-effective-acceptance" a.person
         "Mit dem Zugang der wirksamen Annahme beginnt das Amt." [startsSource] (p.officeBegins e) e.received.time
     else
       emit "2202-appointment-expressly-refused" a.person
         "Die ernannte Person hat das Amt wirksam abgelehnt." declarationSources (p.effective e) e.received.time]
  p.suitabilityFindings ++ declarations ++
    (p.term.record.toList.map (fun t =>
      emit "2202-court-set-an-effective-term-for-this-appointment" a.person
        "Das Nachlassgericht hat auf Antrag eines Beteiligten eine wirksame Annahmefrist bestimmt."
        [deadlineSource] (t.applies a) t.notified.time)) ++
    [emit "2202-office-deemed-refused-at-expiry" a.person
      "Das Amt gilt mit dem Ablauf der wirksamen Annahmefrist als abgelehnt."
      [lapseSource] p.deemedRefusal (p.term.record.map (·.firstExcluded))]

namespace Examples

private def appointment (id : String) : Appointment :=
  ⟨⟨⟨⟨id,"",90,.yes⟩,"Testament T73","Luana",Observed.at 6⟩,"Nachlass N3","Ernennung zur Vollstreckung",
    20,Observed.at 20,.yes,"Nachlassgericht Bergheim",.yes⟩,
    "Nela","Ernennung A53",Observed.at 20,.yes⟩

private def capable : PersonFacts :=
  {completedAge := some 42,pathologicalDisorder := .no,unconscious := .no,temporaryDisturbance := .no}

private def lastingIncapacity : PersonFacts :=
  {capable with pathologicalDisorder := .yes,freeChoiceExcluded := .yes,transientByNature := .no}

private def suitability (a : Appointment) : Suitability :=
  ⟨a.ref,45,45,.yes,capable,.no⟩

private def atAssumption (s : Suitability) (t : Tick) : Suitability :=
  {s with whenOfficeMustBeTaken := t,findingAt := t}

private def election (a : Appointment) (choice : Choice) (id : String) (receivedAt : Tick)
    (issuedAt : Tick := 38) : Election :=
  ⟨a.ref,id,a.context.probateCourt,choice,Observed.at issuedAt,Observed.at receivedAt,.yes,.no,.no,
    some ⟨a.ref,id,issuedAt,capable⟩⟩

private def proceeding (id : String) : Proceedings :=
  let a := appointment id
  ⟨a,[suitability a],[election a .acceptance "Erklärung E41" 45],.yes,.noneVerified⟩

private def review (a : Appointment) : CourtDeadline :=
  ⟨a.ref,a.context.probateCourt,"Nuran","Antrag A13","Beschluss B61",
    Observed.at 24,Observed.at 27,Observed.at 29,.yes,.yes,50⟩

private def openQuestion (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

theorem suitability_uses_capacity_and_financial_care_at_the_legally_relevant_time :
    let f := proceeding "eligibility"
    let s := suitability f.appointment
    let a := f.appointment
    let minor := {s with capacity := {capable with completedAge := some 16}}
    let incapable := {s with capacity := {capable with completedAge := some 6}}
    let financial := {s with financialCareUnder1814 := .yes}
    (s.eligible a).established &&
    (minor.eligible a).established false &&
    (incapable.eligible a).established false &&
    (financial.eligible a).established false &&
    openQuestion ({financial with findingAt := 39}.eligible a) &&
    openQuestion ({financial with appointment := {(a.ref) with person := "andere Person"}}.eligible a) &&
    openQuestion ({s with financialCareUnder1814 := .unknown}.eligible a) := by decide

theorem effective_acceptance_opens_office_at_receipt_and_can_prove_a_later_office_role :
    let f := proceeding "starts"
    let s := suitability f.appointment
    let e := election f.appointment .acceptance "Erklärung E41" 45
    let refused := {e with choice := .refusal}
    let proof := f.acceptance e
    (f.officeBegins e).established &&
    (proof.bind (·.accepted.time)) == some 45 &&
    proof.any (fun a => (a.established f.appointment.context f.appointment.person [startsSource]).established) &&
    (({f with elections := [refused]}).officeBegins refused).established false &&
    openQuestion (({f with suitabilityRecords := [atAssumption s 50]}).officeBegins e) &&
    ({f with suitabilityRecords := [{s with financialCareUnder1814 := .yes}]}.acceptance e).isNone := by decide

theorem the_declaration_is_made_after_death_and_without_condition_or_term :
    let a := appointment "formal"
    let e := election a .acceptance "Erklärung E41" 45
    (e.formallyValid a).established &&
    (({e with court := "Amtsgericht ohne Zuständigkeit"}).formallyValid a).established false &&
    (({e with made := Observed.at 18}).formallyValid a).established false &&
    (({e with conditional := .yes}).formallyValid a).established false &&
    (({e with timeDetermined := .yes}).formallyValid a).established false &&
    openQuestion (({e with made := Observed.at a.context.fall}).formallyValid a) := by decide

theorem an_effective_previous_choice_precludes_a_second_and_conflicting_receipt_is_open :
    let f := proceeding "competing"
    let a := f.appointment
    let accept := election a .acceptance "Annahme E41" 45
    let refuse := election a .refusal "Ablehnung E43" 47
    let two := {f with elections := [accept,refuse]}
    let earlierRefusal := {refuse with received := Observed.at 44}
    let reversal := {f with elections := [accept,earlierRefusal]}
    let equalStamp := {refuse with received := Observed.at 45}
    let sameTime := {f with elections := [accept,equalStamp]}
    let sameId := {accept with received := Observed.at 48}
    let sameRecord := {f with elections := [accept,sameId]}
    (two.officeBegins accept).established &&
    (two.effective refuse).established false &&
    (reversal.effective earlierRefusal).established &&
    (reversal.officeBegins accept).established false &&
    openQuestion (sameTime.effective accept) &&
    openQuestion (sameTime.effective equalStamp) &&
    openQuestion (sameRecord.effective accept) := by decide

theorem the_elapsed_order_causes_refusal_only_without_timely_operative_acceptance :
    let f := proceeding "term"
    let a := f.appointment
    let s := suitability a
    let t := review a
    let timely := election a .acceptance "Erklärung E41" 49
    let late := {timely with received := Observed.at t.firstExcluded}
    let valid := {f with elections := [timely],term := .reviewed t,suitabilityRecords := [atAssumption s 49]}
    let expired := {valid with elections := [late],suitabilityRecords := [atAssumption s t.firstExcluded]}
    let invalidTerm := {expired with term := .reviewed {t with applicantIsInterestedPerson := .no}}
    let invalidAcceptance := {valid with elections := [{timely with conditional := .yes}]}
    (t.applies a).established &&
    (valid.officeBegins timely).established &&
    valid.deemedRefusal.established false &&
    (expired.officeBegins late).established false &&
    expired.deemedRefusal.established &&
    (invalidTerm.officeBegins late).established &&
    invalidTerm.deemedRefusal.established false &&
    invalidAcceptance.deemedRefusal.established &&
    openQuestion ({expired with elections := [],decisionHistoryComplete := .unknown}.deemedRefusal) := by decide

theorem the_same_complete_docket_controls_a_proved_start_and_the_refusal_on_expiry :
    let p := proceeding "docket"
    let a := p.appointment
    let e := election a .acceptance "Erklärung E41" 45
    let closed := {p with elections := [],term := .reviewed (review a)}
    let uncertain := {closed with decisionHistoryComplete := .unknown}
    let actual := {p with term := .reviewed (review a)}
    let conditional := {actual with elections := [{e with conditional := .yes}]}
    (closed.officeBegins e).established false &&
    (closed.acceptance e).isNone && closed.deemedRefusal.established &&
    openQuestion (uncertain.officeBegins e) && openQuestion uncertain.deemedRefusal &&
    (actual.officeBegins e).established && actual.deemedRefusal.established false &&
    (conditional.officeBegins e).established false && conditional.deemedRefusal.established := by decide

theorem invalidity_at_issue_and_eligibility_when_taking_office_use_separate_personal_states :
    let p := proceeding "personal-states"
    let a := p.appointment
    let s := suitability a
    let direct := election a .acceptance "Mündliche Annahme E71" 45 45
    let acuteProof : SubmissionReview := ⟨a.ref,direct.id,45,{capable with temporaryDisturbance := .yes}⟩
    let unconsciousProof : SubmissionReview := ⟨a.ref,direct.id,45,{capable with unconscious := .yes}⟩
    let acute := {direct with submission := some acuteProof}
    let unconscious := {direct with submission := some unconsciousProof}
    let written := election a .acceptance "Schriftliche Annahme E81" 45
    let laterUnfit := {s with capacity := lastingIncapacity}
    let recovered := election a .acceptance "Schriftliche Annahme E82" 47
    let laterRecovered := {p with
      elections := [recovered]
      suitabilityRecords := [{laterUnfit with relevantTimeVerified := .no},atAssumption s 47]}
    (s.eligible a).established &&
    (acute.validWhenMade).established false &&
    (unconscious.validWhenMade).established false &&
    ({p with elections := [acute]}.officeBegins acute).established false &&
    ({p with elections := [unconscious]}.officeBegins unconscious).established false &&
    (written.formallyValid a).established &&
    ({p with elections := [written],suitabilityRecords := [laterUnfit]}.officeBegins written).established false &&
    (laterRecovered.officeBegins recovered).established := by decide

theorem separately_dated_eligibility_resolves_the_first_effective_choice_without_restarting_the_office :
    let p := proceeding "dated-elections"
    let a := p.appointment
    let s := suitability a
    let first := election a .acceptance "Erklärung E41" 45
    let second := election a .acceptance "Erklärung E44" 54 51
    let candidates := {p with elections := [second,first],suitabilityRecords := [atAssumption s 54,s]}
    let conflict := {candidates with suitabilityRecords := candidates.suitabilityRecords ++
      [{s with financialCareUnder1814 := .yes}]}
    let invalidFirst := {candidates with elections := [{first with conditional := .yes},second]}
    (candidates.eligibilityAt 45).established &&
    (candidates.eligibilityAt 54).established &&
    (candidates.officeBegins first).established &&
    (candidates.officeBegins second).established false &&
    openQuestion (conflict.officeBegins first) &&
    openQuestion (conflict.officeBegins second) &&
    (invalidFirst.officeBegins second).established := by decide

private def showCase (p : Proceedings) (description : String) : PackageCase :=
  ({p.appointment.context.will.review with description} : TestamentaryDesignations.Evaluation).toCase
    p.findings ["Zeitpunkt des Amtsantritts, rechtlicher Gerichtszugang und etwaiger Fristablauf werden für die konkrete Ernennung belegt."]

def cases : List PackageCase := [
  (let p := proceeding "TV2201-geschaeftsunfaehigkeit-bei-amtsantritt"
   showCase {p with suitabilityRecords := [{suitability p.appointment with capacity := lastingIncapacity}]}
     "Der ernannte Testamentsvollstrecker ist bei dem vorgesehenen Amtsantritt geschäftsunfähig."),
  (let p := proceeding "TV2201-beschraenkte-geschaeftsfaehigkeit-bei-amtsantritt"
   showCase {p with suitabilityRecords := [{suitability p.appointment with capacity := {capable with completedAge := some 16}}]}
     "Der ernannte Testamentsvollstrecker ist bei dem vorgesehenen Amtsantritt sechzehn und beschränkt geschäftsfähig."),
  (let p := proceeding "TV2201-betreuung-fuer-vermoegen-bei-amtsantritt"
   showCase {p with suitabilityRecords := [{suitability p.appointment with financialCareUnder1814 := .yes}]}
     "Für die Vermögensangelegenheiten der Ernannten besteht zum maßgeblichen Zeitpunkt eine Betreuung nach § 1814."),
  (let p := proceeding "TV2201-frueherer-eignungsbefund"
   showCase {p with suitabilityRecords := [{suitability p.appointment with findingAt := 33,financialCareUnder1814 := .yes}]}
     "Eine Betreuung für Vermögensangelegenheiten ist allein für einen früheren Zeitpunkt belegt."),
  (let p := proceeding "TV2202-wirksame-annahme-beim-nachlassgericht"
   showCase p "Nach dem Erbfall geht dem zuständigen Nachlassgericht die wirksame Annahme der Ernannten zu."),
  (let p := proceeding "TV2202-erklaerte-ablehnung-beim-nachlassgericht"
   let e := election p.appointment .refusal "Ablehnung Z41" 45
   showCase {p with elections := [e]} "Die Ernannte erklärt beim zuständigen Nachlassgericht ausdrücklich die Ablehnung."),
  (let p := proceeding "TV2202-abgabe-vor-erbfall"
   let e := election p.appointment .acceptance "Annahme Z41" 45
   showCase {p with elections := [{e with made := Observed.at 18}]}
     "Eine Annahme wird bereits vor dem Erbfall abgegeben. Der zugeordnete Gerichtseingang liegt nach dem Erbfall."),
  (let p := proceeding "TV2202-annahme-mit-bedingung"
   let e := election p.appointment .acceptance "Annahme Z41" 45
   showCase {p with elections := [{e with conditional := .yes}]}
     "Die Ernannte erklärt die Annahme gegenüber dem Nachlassgericht unter einer Bedingung."),
  (let p := proceeding "TV2202-ablehnung-mit-zeitbestimmung"
   let e := election p.appointment .refusal "Ablehnung Z41" 45
   showCase {p with elections := [{e with timeDetermined := .yes}]}
     "Die Ernannte erklärt die Ablehnung gegenüber dem Nachlassgericht unter einer Zeitbestimmung."),
  (let p := proceeding "TV2202-voruebergehende-stoerung-bei-abgabe"
   let e := election p.appointment .acceptance "Annahme E54" 45 45
   let altered := {e with submission := some ⟨p.appointment.ref,e.id,45,{capable with temporaryDisturbance := .yes}⟩}
   showCase {p with elections := [altered]}
     "Bei Abgabe der Annahme ist eine vorübergehende Störung der Geistestätigkeit festgestellt. Die persönliche Eignung nach § 2201 wird gesondert geprüft."),
  (let p := proceeding "TV2202-geschaeftsunfaehigkeit-zwischen-abgabe-und-zugang"
   let s := suitability p.appointment
   let incapableAtStart := {s with capacity := lastingIncapacity}
   showCase {p with suitabilityRecords := [incapableAtStart]}
     "Bei Abgabe ist die Ernannte geschäftsfähig. Beim rechtlich maßgeblichen Gerichtszugang besteht inzwischen Geschäftsunfähigkeit."),
  (let p := proceeding "TV2202-zwei-annahmen-mit-zeitlich-getrennter-eignung"
   let s := suitability p.appointment
   let e := election p.appointment .acceptance "Zweite Annahme E53" 54 51
   showCase {p with elections := p.elections ++ [e],suitabilityRecords := [s,atAssumption s 54]}
     "Zwei Annahmeerklärungen sind zu getrennten Zeitpunkten beim Nachlassgericht eingegangen. Die Eignung ist zu beiden Zeitpunkten festgestellt."),
  (let p := proceeding "TV2202-annahme-vor-ablauf-der-gerichtlichen-frist"
   let t := review p.appointment
   showCase {p with term := .reviewed t} "Bei der Prüfung ist die gerichtliche Frist abgelaufen. Die wirksame Annahme ging zuvor zu."),
  (let p := proceeding "TV2202-fristablauf-ohne-rechtzeitige-annahme"
   let t := review p.appointment
   let e := election p.appointment .acceptance "Annahme Z41" t.firstExcluded
   showCase {p with term := .reviewed t,elections := [e]}
     "Die Ernannte gibt die Annahme vor Fristablauf ab. Sie geht zu der ersten ausgeschlossenen Zeit zu."),
  (let p := proceeding "TV2202-fristablauf-mit-vollstaendiger-leerer-akte"
   showCase {p with term := .reviewed (review p.appointment),elections := [],suitabilityRecords := []}
     "Die vollständige Erklärungsakte enthält nach Ablauf der wirksamen Frist keine Annahmeerklärung."),
  (let p := proceeding "TV2202-fristablauf-bei-unvollstaendiger-akte"
   showCase {p with term := .reviewed (review p.appointment),elections := [],decisionHistoryComplete := .unknown}
     "Die gerichtliche Frist ist verstrichen. Im bisher geprüften Teil der Akte findet sich keine Annahme.")]

end Examples

def package : Package :=
  ⟨"testamentary-executor-assumption","Persönliche Eignung und Aufnahme der Testamentsvollstreckung (§§ 2201–2202 BGB)",
    Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorAssumption
