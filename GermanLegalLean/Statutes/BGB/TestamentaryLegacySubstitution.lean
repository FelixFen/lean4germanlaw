import GermanLegalLean.Statutes.BGB.TestamentaryLegacyAccretion

namespace GermanLegalLean.BGB.TestamentaryLegacySubstitution

open TestamentaryLegacyAllocation (Legacy)
open TestamentaryLegacyAccretion
open Std.Internal (Rat mkRat)

abbrev directSource := "bgb.2190.1.substitute-legacy-for-the-nonacquiring-original-recipient"
abbrev triggerSource := "bgb.2190.1.corresponding-2097-for-inability-and-unwillingness"
abbrev reciprocalSource := "bgb.2190.1.corresponding-2098-1-for-proportional-substitution"
abbrev jointShareSource := "bgb.2190.1.corresponding-2098-2-for-the-joint-share-priority"
abbrev prioritySource := "bgb.2190.1.corresponding-2099-for-substitution-before-accretion"
private abbrev triggerRef := "bgb.2097.1.presumption-covers-inability-and-unwillingness"
private abbrev reciprocalRef := "bgb.2098.1.1.reciprocal-or-remaining-heirs-in-proportion-to-shares"
private abbrev jointShareRef := "bgb.2098.2.1.reciprocal-joint-share-members-prioritized"
private abbrev priorityRef := "bgb.2099.1.priority-of-substitute-over-accrual"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def disputed (label : String) (refs : List String) : Guard := premise label .disputed refs
private def complete (label : String) (value : Evidence) (refs : List String) : Guard :=
  premise label (if value == .no then .unknown else value) refs

private def report (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, guard, if guard.established then time else none⟩

inductive Reason where
  | unable | unwilling
  deriving BEq, Repr

structure OtherReview where
  key : Accretion.LossKey
  examinedAt : Tick
  didNotAcquireThisLegacy : Evidence := .unknown
  reason : Option Reason := none
  reasonEstablished : Evidence := .unknown
  deriving Repr

structure Vacancy where
  legacy : Legacy
  key : Accretion.LossKey
  event : Accretion.Event := .unknown
  externalReview : Option OtherReview := none
  deriving Repr

def Vacancy.actual (v : Vacancy) : Guard :=
  let refs := [directSource]
  .all [v.legacy.guard refs, v.event.qualified v.legacy.scope v.key,
    match v.event with
    | .predecease _ | .renunciation _ => .top
    | .reviewedNoLoss .. => .bottom
    | .other _ =>
      match v.externalReview with
      | some r =>
        if r.key != v.key || r.examinedAt != v.legacy.scope.asOf then
          gap "Nichterwerb ist für dieselbe ursprüngliche Zuwendung, denselben Vorgang und Fallstand geprüft" refs
        else premise "Die zuerst bedachte Person hat diese Zuwendung rechtlich nicht erworben" r.didNotAcquireThisLegacy refs
      | none => gap "Der andere Wegfall betrifft ausbleibenden Erwerb der Erstzuwendung" refs
    | .unknown => gap "Konkreter rechtlicher Nichterwerb der Erstzuwendung" refs
    | .disputed => disputed "Nichterwerb der Erstzuwendung ist streitig" refs]

def Vacancy.hasReason (v : Vacancy) (r : Reason) : Guard :=
  let refs := [triggerSource, triggerRef]
  .all [v.actual, match v.event with
    | .predecease _ => .check "Das bezeugte Vorversterben ordnet den Nichterwerb dem Nichtkönnen zu" (r == .unable)
    | .renunciation _ => .check "Die wirksame Ausschlagung ordnet den Nichterwerb dem Nichtwollen zu" (r == .unwilling)
    | .other _ =>
      match v.externalReview with
      | some details =>
        if details.key != v.key || details.examinedAt != v.legacy.scope.asOf then
          gap "Nichterwerbsgrund gehört genau zu diesem Ereignis und Fallstand" refs
        else match details.reason with
          | some named => .all [complete "Grund dieses rechtlichen Nichterwerbs ist belegt" details.reasonEstablished refs,
              .check "Belegter Grund des Nichterwerbs entspricht dem untersuchten Grund" (r == named)]
          | none => gap "Anderer Nichterwerb ist rechtlich als Nichtkönnen oder Nichtwollen eingeordnet" refs
      | none => gap "Einordnung als Nichtkönnen oder Nichtwollen" refs
    | .disputed => disputed "Nichterwerbsgrund ist streitig" refs
    | _ => gap "Nichterwerbsgrund gehört zu einem festgestellten Wegfall der Erstzuwendung" refs]

inductive Trigger where
  | anyQualifiedNonAcquisition
  | oneNamed (reason : Reason) (doubtAfterCompleteReview : Evidence)
  | unknown | disputed
  deriving Repr

structure Designation where
  key : Accretion.LossKey
  examinedAt : Tick
  clause : String
  person : String
  sameObjectTestamentarySubstitution : Evidence := .unknown
  trigger : Trigger := .unknown
  deriving Repr

def Designation.matched (d : Designation) (v : Vacancy) (refs : List String) : Guard :=
  if d.key != v.key || d.examinedAt != v.legacy.scope.asOf then
    gap "Ersatzanordnung gehört zur selben ausgefallenen Person, demselben Gegenstand und demselben Fallstand" refs
  else .all [v.legacy.guard refs,
    .check "Die Ersatzklausel und eine andere bedachte Person sind eindeutig bezeichnet"
      (!d.clause.isEmpty && !d.person.isEmpty && d.person != v.key.departed),
    premise "Für den Nichterwerb der ursprünglichen Person hat der Erblasser den Gegenstand dieser Person zugewendet"
      d.sameObjectTestamentarySubstitution refs]

def Designation.presumesBoth (d : Designation) (v : Vacancy) : Guard :=
  let refs := [triggerSource, triggerRef]
  .all [d.matched v refs, match d.trigger with
    | .oneNamed _ doubt => premise "Nach Einzelfallauslegung besteht Zweifel über die Beschränkung auf den genannten Nichterwerbsgrund" doubt refs
    | .anyQualifiedNonAcquisition => .bottom
    | .unknown => gap "Wortlaut der Ersatzbedingung und verbleibende Auslegungszweifel sind festgestellt" refs
    | .disputed => disputed "Wortlaut oder Anwendungsbereich der Ersatzbedingung ist streitig" refs]

def Designation.appliesToLoss (d : Designation) (v : Vacancy) : Guard :=
  let refs := [directSource, triggerSource, triggerRef]
  .all [v.actual, d.matched v refs, match d.trigger with
    | .anyQualifiedNonAcquisition => .top
    | .oneNamed r _ => .any [v.hasReason r, .all [d.presumesBoth v, v.hasReason (if r == .unable then .unwilling else .unable)]]
    | .unknown => gap "Die Ersatzanordnung erfasst gerade den rechtlich festgestellten Nichterwerbsgrund" refs
    | .disputed => disputed "Erfasster Nichterwerbsgrund ist streitig" refs]

structure Candidate where
  key : Accretion.LossKey
  person : String
  replacementClause : String
  examinedAt : Tick
  legallyEligibleInThisReplacement : Evidence := .unknown
  deriving Repr

def Candidate.applies (c : Candidate) (v : Vacancy) (person clause : String) (refs : List String) : Guard :=
  if c.key != v.key || c.person != person || c.replacementClause != clause || c.examinedAt != v.legacy.scope.asOf then
    gap "Erwerbsvoraussetzungen betreffen die konkret bezeichnete Ersatzperson und ihre Ersatzklausel" refs
  else premise "Persönliche und sonstige rechtliche Voraussetzungen für diesen Ersatz sind festgestellt" c.legallyEligibleInThisReplacement refs

structure Individual where
  vacancy : Vacancy
  designation : Designation
  candidate : Candidate
  fractionOfVacantInterest : Rat
  exactFractionLegallyAllocated : Evidence := .unknown
  deriving Repr

def Individual.right (a : Individual) : Guard :=
  let refs := [directSource]
  .all [a.designation.appliesToLoss a.vacancy,
    a.candidate.applies a.vacancy a.designation.person a.designation.clause refs,
    complete "Der rechtlich bestimmte Bruchteil dieser Ersatzberufung ist vollständig geprüft" a.exactFractionLegallyAllocated refs,
    .check "Der bezifferte Ersatz erfasst einen positiven Bruchteil der weggefallenen Stellung"
      (0 < a.fractionOfVacantInterest && a.fractionOfVacantInterest ≤ 1)]

def Individual.toAccretion (d : Individual) (raw : Accretion.Facts)
    (allReplacementOrdersInScopeReviewed : Evidence) : Option Accretion.Facts := do
  if raw.vacancy != d.vacancy.key || raw.scope.key != d.vacancy.legacy.scope.key ||
      raw.scope.asOf != d.vacancy.legacy.scope.asOf || !raw.lossApplicable.established || !d.right.established ||
      allReplacementOrdersInScopeReviewed != .yes then none
  else
    match raw.substitute with
    | .unknown =>
      let departed ← raw.departed
      let link : Accretion.Examination := ⟨raw.vacancy,raw.scope.key.extent,.yes⟩
      let share := departed.amount * d.fractionOfVacantInterest
      some { raw with substitute := .operative link d.designation.person share .yes }
    | _ => none

structure Interest where
  person : String
  share : Rat
  deriving Repr, DecidableEq

def Interest.total (xs : List Interest) : Rat := xs.foldl (fun sum r => sum + r.share) 0

private def certifiedPartition (xs : List Interest) (part : Rat) : Option (List Interest) :=
  if xs.all (fun r => 0 < r.share) && Interest.total xs == part then some xs else none

namespace Collective

inductive Pattern where
  | mutual | othersFor (person : String) | unknown | disputed
  deriving Repr

structure Facts where
  vacancy : Vacancy
  source : Accretion.Source
  clause : String
  pattern : Pattern
  candidateReviews : List Candidate
  exactArrangementOnThisNonAcquisition : Evidence := .unknown
  fractionOfVacantInterest : Rat := 1
  fractionLegallyBounded : Evidence := .unknown
  weightingInDoubt : Evidence := .unknown
  jointPriorityInDoubt : Evidence := .unknown
  deriving Repr

def Facts.layout (f : Facts) : Option Shares.Distribution := f.source.layout f.vacancy.legacy.scope

def Facts.departed (f : Facts) : Option Shares.Position := do
  let book ← f.layout
  book.positions.find? fun p => p.person == f.vacancy.key.departed && p.clause == f.vacancy.key.appointment

def Facts.others (f : Facts) : List Shares.Position :=
  (f.layout.map (·.positions)).getD [] |>.filter (·.person != f.vacancy.key.departed)

def Facts.inSameGroup (f : Facts) : List Shares.Position := match f.departed.bind (·.group) with
  | some g => f.others.filter (·.group == some g)
  | none => []

def Facts.patternApplies (f : Facts) : Guard :=
  let refs := [reciprocalSource, reciprocalRef]
  .all [f.vacancy.actual,
    .check "Die einschlägige Ersatzanordnung der mehreren Personen ist bezeichnet" (!f.clause.isEmpty),
    premise "Die bezeichnete Anordnung gilt für den konkreten Nichterwerb und denselben Vermächtnisgegenstand"
      f.exactArrangementOnThisNonAcquisition refs,
    (match f.pattern with
     | .mutual => .top
     | .othersFor person => .check "Die übrigen sind gerade für den bezeichneten Bedachten vorgesehen" (person == f.vacancy.key.departed)
     | .unknown => gap "Die wechselseitige oder auf den Ausfall einer Person bezogene Ersatzeinsetzung ist geprüft" refs
     | .disputed => disputed "Art der Ersatzeinsetzung mehrerer Bedachter ist streitig" refs),
    (if f.layout.isSome then .check "Die Ausgangsquote der Person und weitere Bedachte sind belegt"
       (f.departed.isSome && !f.others.isEmpty)
     else gap "Personen, Ausgangsquoten und gemeinschaftliche Anteile sind für diesen Gegenstand belegt" refs)]

def Facts.eligible (f : Facts) (p : Shares.Position) : Guard :=
  let refs := [reciprocalSource, reciprocalRef, jointShareSource, jointShareRef]
  let target := f.candidateReviews.filter fun c => c.key == f.vacancy.key && c.person == p.person &&
    c.replacementClause == f.clause && c.examinedAt == f.vacancy.legacy.scope.asOf
  match target with
  | [candidate] => candidate.applies f.vacancy p.person f.clause refs
  | [] => gap s!"Eignung der Ersatzperson {p.person} bei genau dieser Ersatzeinsetzung ist geprüft" refs
  | _ => disputed s!"Mehrere Befunde zur selben Ersatzperson {p.person} im selben Fallstand" refs

def Facts.groupPriority (f : Facts) : Guard :=
  let refs := [jointShareSource, jointShareRef]
  .all [f.patternApplies, match f.pattern with
    | .mutual => .all [
        premise "Für den Vorrang bei der gegenseitigen Ersatzeinsetzung verbleibt ein konkreter Auslegungszweifel"
          f.jointPriorityInDoubt refs,
        .check "Weitere wechselseitig Bedachte sind für dieselbe gemeinschaftliche Quote eingesetzt" !f.inSameGroup.isEmpty]
    | .othersFor _ => .bottom
    | .unknown => gap "Gegenseitige Ersatzeinsetzung und gemeinschaftlicher Anteil sind belegt" refs
    | .disputed => disputed "Voraussetzungen des Vorrangs im gemeinschaftlichen Anteil sind streitig" refs]

def Facts.cohort (f : Facts) : Option (List Shares.Position) :=
  match f.pattern with
  | .othersFor _ => some f.others
  | .mutual =>
    if f.inSameGroup.isEmpty then some f.others
    else if f.groupPriority.established then some f.inSameGroup
    else none
  | _ => none

def Facts.appointmentSharesKnown (f : Facts) : Guard :=
  let refs := [reciprocalSource, reciprocalRef]
  .all [f.patternApplies,
    premise "Für die Quote gilt nach Prüfung des Einzelfalls die gesetzliche Zweifelsregel" f.weightingInDoubt refs,
    complete "Der Umfang der weggefallenen Position, den diese Ersatzanordnung erfasst, ist festgestellt" f.fractionLegallyBounded refs,
    .check "Die Ersatzanordnung erfasst einen bezifferten positiven Teil der Wegfallposition"
      (0 < f.fractionOfVacantInterest && f.fractionOfVacantInterest ≤ 1),
    match f.cohort with
    | none => gap "Der Personenkreis nach Prüfung der gemeinschaftlichen Quote oder einer besonderen Anordnung steht fest" refs
    | some candidates => .check "Mindestens eine Ersatzposition ist zugeordnet" !candidates.isEmpty]

def Facts.distributable (f : Facts) : Guard :=
  let refs := [reciprocalSource, reciprocalRef]
  .all [f.appointmentSharesKnown, match f.cohort with
    | none => gap "Die persönlichen Erwerbsvoraussetzungen des bezeichneten Personenkreises sind geprüft" refs
    | some selected => .all (selected.map fun p =>
        let g := f.eligible p
        .any [g,.deny g])]

def Facts.shareToReplace (f : Facts) : Option Rat :=
  f.departed.map (fun p => p.amount * f.fractionOfVacantInterest)

def Facts.appointmentShares (f : Facts) : Option (List Interest) := do
  if !f.appointmentSharesKnown.established then none else
    let selected ← f.cohort
    let part ← f.shareToReplace
    let weight := selected.foldl (fun total p => total + p.amount) 0
    certifiedPartition (selected.map fun p => ⟨p.person,part * p.amount / weight⟩) part

def Facts.assignments (f : Facts) : Option (List Interest) := do
  if !f.distributable.established then none else
    let intended ← f.appointmentShares
    let selected ← f.cohort
    let entitled := (selected.filter fun p => (f.eligible p).established).map (·.person)
    some (intended.filter fun share => entitled.contains share.person)

theorem Facts.appointment_shares_conserve_the_intended_share (f : Facts) (xs : List Interest)
    (h : f.appointmentShares = some xs) : ∃ part, f.shareToReplace = some part ∧ Interest.total xs == part := by
  unfold appointmentShares at h
  split at h
  · contradiction
  · cases hCohort : f.cohort with
    | none => simp [hCohort] at h
    | some candidates =>
      cases hPart : f.shareToReplace with
      | none => simp [hCohort, hPart] at h
      | some part =>
        let weight := candidates.foldl (fun total p => total + p.amount) 0
        let shares := candidates.map fun p => (⟨p.person,part * p.amount / weight⟩ : Interest)
        have accepted : certifiedPartition shares part = some xs := by simpa [hCohort, hPart] using h
        unfold certifiedPartition at accepted
        split at accepted
        · rename_i check
          have conserved : Interest.total shares == part := (Bool.and_eq_true_iff.mp check).2
          exact ⟨part, rfl, (Option.some.inj accepted) ▸ conserved⟩
        · contradiction

end Collective

namespace Priority

inductive Basis where
  | individual (a : Individual)
  | collective (f : Collective.Facts)
  deriving Repr

def Basis.vacancy : Basis → Vacancy
  | .individual a => a.vacancy
  | .collective f => f.vacancy

structure Facts where
  accretion : Accretion.Facts
  basis : Basis
  directiveAndAccretionCompeteForTheSameInterest : Evidence := .unknown
  deriving Repr

def Facts.sameSlice (f : Facts) : Bool :=
  let v := f.basis.vacancy
  f.accretion.vacancy == v.key && f.accretion.scope.key == v.legacy.scope.key &&
    f.accretion.scope.asOf == v.legacy.scope.asOf

def Facts.competition (f : Facts) : Guard :=
  let refs := [prioritySource,priorityRef]
  if f.accretion.excludedHere.established && f.directiveAndAccretionCompeteForTheSameInterest == .yes then
    disputed "Angegebene Konkurrenz widerspricht dem nachgewiesenen Ausschluss der Anwachsung für diesen Anteil" refs
  else .all [.deny f.accretion.excludedHere,
    premise "Die Ersatzanordnung und die mögliche Anwachsung beanspruchen denselben Teil des Gegenstands"
      f.directiveAndAccretionCompeteForTheSameInterest refs]

def Facts.awards (f : Facts) : Option (List Interest) := do
  if !f.sameSlice || !f.accretion.lossApplicable.established || !f.competition.established then none
  else
    match f.basis with
    | .individual a =>
      if !a.right.established then none else
        let p ← f.accretion.departed
        some [⟨a.designation.person,p.amount * a.fractionOfVacantInterest⟩]
    | .collective a => if a.layout == f.accretion.layout then a.assignments else none

def Facts.unreplacedByThisDisposition (f : Facts) : Option Rat := do
  let p ← f.accretion.departed
  let xs ← f.awards
  let covered := Interest.total xs
  if 0 < covered && covered ≤ p.amount then some (p.amount - covered) else none

def Facts.applies (f : Facts) : Guard :=
  let refs := [prioritySource,priorityRef]
  .all [(if f.sameSlice then .top else gap "Ersatzanspruch und Anwachsungsprüfung betreffen denselben Wegfall und Gegenstand" refs),
    f.accretion.lossApplicable,
    f.competition,
    (match f.basis with
     | .individual a => a.right
     | .collective a => .all [a.distributable,
        if a.layout == f.accretion.layout then .top else gap "Beide Prüfungen verwenden dieselben festgestellten Ausgangsanteile" refs]),
    if f.unreplacedByThisDisposition.isSome then .top else gap "Exakter Vorrangumfang vor der Anwachsung" refs]

end Priority

private def legalStart (v : Vacancy) : Option Tick := v.event.legalStart v.legacy.scope v.key

private def individualRules (a : Individual) : List (Branch String) :=
  let s := a.vacancy.legacy.scope.subject
  [report "2190-identified-fallback-interpreted-to-cover-both-grounds" s
    "Die zweifelhafte Ersatzbedingung erfasst nach der gesetzlichen Zweifelsregel sowohl das Nichtkönnen als auch das Nichtwollen."
    [triggerSource,triggerRef] (a.designation.presumesBoth a.vacancy) a.vacancy.legacy.scope.gift.will.executed.time,
   report "2190-legatee-substituted-on-original-non-acquisition" s
    s!"{a.designation.person} ist als Ersatz für den ungedeckten Erwerb im bestätigten Anteil {a.fractionOfVacantInterest} der Wegfallposition berufen."
    [directSource] a.right (legalStart a.vacancy)]

private def collectiveRules (f : Collective.Facts) : List (Branch String) :=
  let s := f.vacancy.legacy.scope.subject
  let shares := (f.appointmentShares.getD []).map fun a => s!"{a.person} mit {a.share} des Gegenstands"
  let actual := f.assignments.map fun parts =>
    if parts.isEmpty then "Keine der eingesetzten Personen erwirbt ihre Ersatzquote."
    else String.intercalate ", " (parts.map fun a => s!"{a.person} erwirbt {a.share} des Gegenstands") ++ "."
  [report "2190-substitutes-in-proportion-to-their-original-legacy-shares" s
    ("Die Ersatzberufungen folgen dem Verhältnis der Ausgangsanteile. " ++ String.intercalate ", " shares)
    [reciprocalSource,reciprocalRef] (.all [f.appointmentSharesKnown,
      if f.appointmentShares.isSome then .top else gap "Die Quoten der Ersatzberufung sind geprüft" [reciprocalSource]]) (legalStart f.vacancy),
   report "2190-verified-acquisition-of-determined-substitute-shares" s
    (actual.getD "Der Erwerb der bestimmten Ersatzquoten wird für jede eingesetzte Person geprüft.")
    [reciprocalSource,reciprocalRef] (.all [f.distributable,
      if f.assignments.isSome then .top else gap "Erwerb der bestimmten Quoten ist fertig geprüft" [reciprocalSource]])
      (legalStart f.vacancy),
   report "2190-reciprocal-substitutes-within-joint-share-preferred" s
    "Bei der Ersatzberufung für den gemeinschaftlichen Anteil gehen die Mitbedachten derselben Gruppe im geprüften Zweifelsfall vor."
    [jointShareSource,jointShareRef] f.groupPriority (legalStart f.vacancy)]

private def priorityRule (f : Priority.Facts) : Branch String :=
  let rest := f.unreplacedByThisDisposition.map toString |>.getD "offen"
  report "2190-substitute-legacy-has-priority-over-accretion-within-its-extent" f.accretion.scope.subject
    s!"Für den Umfang der geprüften Ersatzanordnung ist die Anwachsung verdrängt. Diese Anordnung erfasst den Anteil {rest} des Gegenstands aus der Wegfallposition nicht."
    [prioritySource,priorityRef] f.applies (legalStart f.basis.vacancy)

namespace Examples

open InheritanceAcceptance (Observed)
open TestamentaryDesignations (Evaluation Gift Will)

private def legacy (id : String) : Legacy :=
  let review : Evaluation := ⟨id,"",52,.yes⟩
  let will : Will := ⟨review,"Testament W3","Ella",Observed.at 4⟩
  let gift : Gift := ⟨will,"Klausel A3","Nachlass Ella",30,.yes,.yes,.unknown,.unknown⟩
  ⟨⟨gift,"Bruchteile der Sammlung B1","im bezeichneten Umfang",.yes⟩,.yes⟩

private def vacancy (id : String) (unwilling := false) : Vacancy :=
  let l := legacy id
  let when := if unwilling then 41 else 24
  let k : Accretion.LossKey := ⟨l.scope.key,"Pia","Bedachte Pia","Ereignis E7",when⟩
  if unwilling then
    ⟨l,k,.renunciation ⟨k,"Jan","Jan",Observed.at when,.yes,.yes,.opening .yes⟩,none⟩
  else
    let detail : Life.Death := ⟨l.scope.key,"Pia",k.event,Observed.at when,.unclear⟩
    ⟨l,k,.predecease ⟨l,"Pia",k.appointment,.yes,.deadInRecord detail⟩,none⟩

private def candidate (v : Vacancy) (who clause : String) (eligible : Evidence := .yes) : Candidate :=
  ⟨v.key,who,clause,v.legacy.scope.asOf,eligible⟩

private def individual (v : Vacancy) (trigger : Trigger := .oneNamed .unable .yes) : Individual :=
  ⟨v,⟨v.key,v.legacy.scope.asOf,"Ersatzklausel E9","Emre",.yes,trigger⟩,candidate v "Emre" "Ersatzklausel E9",mkRat 1 3,.yes⟩

private def book (v : Vacancy) (joint : Bool := true) : Accretion.Source :=
  let g := if joint then some "Gruppe C2" else none
  .independentlyCertified ⟨v.key.scope,v.legacy.scope.asOf,
    ⟨[⟨"Pia",v.key.appointment,g,mkRat 1 2⟩,⟨"Lara","Bedachte Lara",g,mkRat 1 3⟩,
      ⟨"Sam","Bedachter Sam",none,mkRat 1 6⟩],0⟩,.yes,.yes⟩

private def rawAccretion (v : Vacancy) (initial : Accretion.Source) : Accretion.Facts :=
  ⟨v.legacy,initial,v.key,v.event,.noneInThisScope ⟨v.key,v.key.scope.extent,.yes⟩,.unknown,
    [⟨v.key,"Lara","Bedachte Lara",max v.key.scope.fall v.key.observedAt,.yes⟩,
     ⟨v.key,"Sam","Bedachter Sam",max v.key.scope.fall v.key.observedAt,.yes⟩],.yes,.yes⟩

private def collective (v : Vacancy) (pattern : Collective.Pattern := .mutual) : Collective.Facts :=
  let clause := "Ersatzanordnung für mehrere B5"
  ⟨v,book v,clause,pattern,[candidate v "Lara" clause,candidate v "Sam" clause],.yes,1,.yes,.yes,.yes⟩

private def undecided (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (undecided g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem declared_trigger_extends_to_the_other_cause_only_in_doubt :
    let v := vacancy "1" true
    let doubtful := individual v
    let clear := individual v (.oneNamed .unable .no)
    let incomplete := individual v (.oneNamed .unable .unknown)
    let predeceased := individual (vacancy "2") (.oneNamed .unable .no)
    doubtful.right.established = true ∧ clear.right.established false = true ∧ undecided incomplete.right ∧
    predeceased.right.established = true := by decide

theorem a_later_extinction_does_not_itself_become_original_nonacquisition :
    let v := vacancy "3"
    let key := {v.key with observedAt := 43}
    let loss : Accretion.OtherLoss := ⟨key,Observed.at 43,"Nachträglicher Erlöschensgrund",.yes,.atLoss .yes⟩
    let no := {v with key, event := .other loss, externalReview := some ⟨key,v.legacy.scope.asOf,.no,none,.unknown⟩}
    let openCase := {no with externalReview := none}
    (individual no .anyQualifiedNonAcquisition).right.established false = true ∧
    undecided (individual openCase .anyQualifiedNonAcquisition).right := by decide

theorem reciprocal_joint_share_priority_changes_the_group_but_keeps_the_replacement_extent :
    let v := vacancy "4"
    let joint := collective v
    let general := collective v (.othersFor "Pia")
    let missingReview := {joint with candidateReviews := joint.candidateReviews.drop 1}
    let includesAll := {general with weightingInDoubt := .no}
    joint.groupPriority.established = true ∧ joint.assignments = some [⟨"Lara",mkRat 1 2⟩] ∧
    general.groupPriority.established false = true ∧ general.assignments = some [⟨"Lara",mkRat 1 3⟩,⟨"Sam",mkRat 1 6⟩] ∧
    missingReview.assignments = none ∧ includesAll.assignments = none := by decide

theorem a_verified_replacement_preempts_only_its_exact_share_under_section_2099 :
    let v := vacancy "5"
    let a := individual v
    let raw := rawAccretion v (book v)
    let f : Priority.Facts := ⟨raw,.individual a,.yes⟩
    let all := {f with basis := .collective (collective v)}
    let wrong := {f with accretion := {raw with vacancy := {raw.vacancy with event := "Anderer Wegfall"}}}
    f.applies.established = true ∧ f.unreplacedByThisDisposition = some (mkRat 1 3) ∧
    all.applies.established = true ∧ all.unreplacedByThisDisposition = some 0 ∧
    (a.toAccretion raw .yes).isSome = true ∧ (a.toAccretion raw .unknown).isNone = true ∧
    wrong.awards = none := by decide

theorem an_ineligible_substitute_does_not_increase_the_other_designated_share :
    let v := vacancy "6"
    let f := collective v (.othersFor "Pia")
    let remaining := {f with candidateReviews := f.candidateReviews.map (fun (r : Candidate) =>
      if r.person == "Sam" then {r with legallyEligibleInThisReplacement := .no} else r)}
    let p : Priority.Facts := ⟨rawAccretion v (book v),.collective remaining,.yes⟩
    f.appointmentShares = some [⟨"Lara",mkRat 1 3⟩,⟨"Sam",mkRat 1 6⟩] ∧
    remaining.appointmentShares = f.appointmentShares ∧ remaining.assignments = some [⟨"Lara",mkRat 1 3⟩] ∧
    p.unreplacedByThisDisposition = some (mkRat 1 6) := by decide

theorem proven_exclusion_of_accretion_does_not_remove_the_individual_right :
    let v := vacancy "7"
    let a := individual v
    let raw := rawAccretion v (book v)
    let excluded := {raw with exclusion := .excludes ⟨v.key,v.key.scope.extent,.yes⟩}
    let conflicting : Priority.Facts := ⟨excluded,.individual a,.yes⟩
    a.right.established = true ∧ excluded.excludedHere.established = true ∧
    undecided conflicting.applies ∧ conflicting.awards = none := by decide

private def demo (v : Vacancy) (description : String) (results : List (Branch String)) : PackageCase :=
  ⟨v.key.scope.caseId,description,results,some v.legacy.scope.asOf,[],[]⟩

def cases : List PackageCase := [
  (let v := vacancy "V2190-ausschlagung-auch-bei-zweifelhafter-nennung-des-nichtkoennens" true
   let a := individual v
   demo v "Die erste Bedachte schlägt wirksam aus. Die Ersatzklausel nennt nur das Nichtkönnen. Bei der Auslegung bleibt zweifelhaft, ob sie den Ersatz allein darauf begrenzt." (individualRules a)),
  (let v := vacancy "V2190-ausschlagung-bei-ausdruecklicher-beschraenkung-auf-nichtkoennen" true
   demo v "Die ausdrücklich auf das Nichtkönnen begrenzte Ersatzklausel greift bei dieser Ausschlagung nicht." (individualRules (individual v (.oneNamed .unable .no)))),
  (let v := vacancy "V2190-nichtwollen-reichweite-der-ersatzanordnung-offen" true
   demo v "Ob der Ausfallgrund vom Willen des Erblassers erfasst wird, ist für die Ersatzklausel noch offen." (individualRules (individual v (.oneNamed .unable .unknown)))),
  (let v := vacancy "V2190-ersatz-nach-vorversterben-mit-begrenztem-vorrang"
   let a := individual v
   let check : Priority.Facts := ⟨rawAccretion v (book v),.individual a,.yes⟩
   demo v "Die erste Bedachte verstirbt vor dem Erbfall. Der Ersatz ist auf ein Drittel ihrer halben Position begrenzt. Aus der Wegfallposition bleibt ein Drittel des Gegenstands von dieser Anordnung unberührt." (individualRules a ++ [priorityRule check])),
  (let v := vacancy "V2190-wechselseitige-ersatzberufung-im-gemeinschaftlichen-teil"
   let f := collective v
   let check : Priority.Facts := ⟨rawAccretion v (book v),.collective f,.yes⟩
   demo v "Zwei weitere Bedachte sind wechselseitig vorgesehen. Lara gehört derselben Gruppe wie die zuerst Bedachte an und erhält im belegten Zweifelsfall den gesamten weggefallenen Teil." (collectiveRules f ++ [priorityRule check])),
  (let v := vacancy "V2190-uebrige-ersatzberechtigte-erhalten-anteilige-quoten"
   let f := collective v (.othersFor "Pia")
   demo v "Die übrigen sind für den Ausfall einer bestimmten Person vorgesehen. Deren Hälfte wird im Verhältnis von zwei zu eins auf die beiden qualifizierten Ersatzpersonen verteilt." (collectiveRules f)),
  (let v := vacancy "V2190-keine-neuverteilung-der-ersatzquote-ohne-weitere-pruefung"
   let f := collective v (.othersFor "Pia")
   let remaining := {f with candidateReviews := f.candidateReviews.map (fun (r : Candidate) =>
     if r.person == "Sam" then {r with legallyEligibleInThisReplacement := .no} else r)}
   let p : Priority.Facts := ⟨rawAccretion v (book v),.collective remaining,.yes⟩
   demo v "Sam erwirbt seinen Ersatzanteil nicht. Lara erwirbt die ihr ursprünglich für den Ersatz zugedachte Quote von einem Drittel des Gegenstands."
     (collectiveRules remaining ++ [priorityRule p])),
  (let v := vacancy "V2190-ersatzrecht-bei-ausgeschlossener-anwachsung"
   let a := individual v
   let raw := rawAccretion v (book v)
   let p : Priority.Facts := ⟨{raw with exclusion := .excludes ⟨v.key,v.key.scope.extent,.yes⟩},.individual a,.yes⟩
   demo v "Die Ersatzberufung ist wirksam. Die zugleich behauptete Konkurrenz widerspricht der festgestellten Ausschlussanordnung zur Anwachsung."
     (individualRules a ++ [priorityRule p]))
]

end Examples

def package : Package := ⟨"testamentary-legacy-substitution","Ersatzvermächtnis und sein Vorrang (§ 2190 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacySubstitution
