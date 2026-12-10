import GermanLegalLean.Statutes.BGB.TestamentaryLegacySubstitution
import GermanLegalLean.Statutes.BGB.TestamentaryLegacyDeferredRecipient

namespace GermanLegalLean.BGB.TestamentaryLegacySuccessors

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy ScopeKey)
open TestamentaryLegacyAccretion
open TestamentaryLegacyProcurement (observedThrough)
open Std.Internal (Rat mkRat)

abbrev burdenSource := "bgb.2191.1.1.first-legatee-burdened-by-later-bequest-of-the-same-object"
abbrev substituteAlsoSource := "bgb.2191.2.1.corresponding-2102-1-for-additional-replacement"
abbrev preferSubstituteSource := "bgb.2191.2.1.corresponding-2102-2-for-ambiguous-appointment"
abbrev defaultDeathSource := "bgb.2191.2.1.corresponding-2106-1-for-the-first-legatees-death"
abbrev childlessSource := "bgb.2191.2.1.corresponding-2107-for-a-descendant-without-descendants"
abbrev coverageSource := "bgb.2191.2.1.corresponding-2110-1-for-the-first-legatees-additional-share"
private abbrev substituteAlsoRef := "bgb.2102.1.1.successive-appointment-includes-substitute-in-doubt"
private abbrev preferSubstituteRef := "bgb.2102.2.1.prefer-substitute-when-roles-are-ambiguous"
private abbrev defaultDeathRef := "bgb.2106.1.1.initial-heir-death-in-absence-of-specified-trigger"
private abbrev childlessRef := "bgb.2107.1.childless-descendant-succession-presumption"
private abbrev coverageRef := "bgb.2110.1.1.successive-right-includes-accretion-in-doubt"
private abbrev accretionRef := "bgb.2158.1.1.proportional-legacy-accrual-on-legatees-loss"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def contested (label : String) (refs : List String) : Guard := premise label .disputed refs

private def report (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,refs.eraseDups,subject,outcome,g,if g.established then time else none⟩

private def before (first later : Option Tick) (label : String) (refs : List String) : Guard :=
  match first, later with
  | some a, some b => if a == b then gap (label ++ " bei gleicher Zeitmarke eindeutig geordnet") refs else .check label (a < b)
  | _, _ => gap label refs

inductive Reading where
  | laterOnly (doubtOverAdditionalReplacement : Evidence)
  | laterAndSubstitute
  | substituteOnly
  | uncertainWhich (completionAndLegalDoubt : Evidence)
  | unknown | disputed
  deriving Repr

structure SchemeKey where
  scope : ScopeKey
  clause : String
  first : String
  later : String
  deriving BEq, Repr

structure Arrangement where
  primary : Legacy
  clause : String
  first : String
  later : String
  exactSameObjectAndEffectiveTestamentaryWording : Evidence := .unknown
  reading : Reading := .unknown
  deriving Repr

def Arrangement.key (a : Arrangement) : SchemeKey := ⟨a.primary.scope.key,a.clause,a.first,a.later⟩
def Arrangement.asOf (a : Arrangement) : Tick := a.primary.scope.asOf

def Arrangement.scope (a : Arrangement) (refs : List String) : Guard := .all [a.primary.guard refs,
  .check "Erster Bedachter, nachfolgend Bedachter und konkrete Klausel sind bezeichnet"
    (!a.first.isEmpty && !a.later.isEmpty && a.first != a.later && !a.clause.isEmpty),
  premise "Die wirksame weitere testamentarische Anordnung betrifft denselben vermachten Gegenstand im geprüften Umfang"
    a.exactSameObjectAndEffectiveTestamentaryWording refs]

def Arrangement.asSuccessive (a : Arrangement) : Guard := .all [a.scope [burdenSource], match a.reading with
  | .laterOnly _ | .laterAndSubstitute => .top
  | .substituteOnly => .bottom
  | .uncertainWhich doubt =>
    if doubt == .yes then .deny (premise "Die gesetzliche Zweifelsregel ordnet die alternative Stellung dem Ersatzvermächtnis zu"
      .yes [preferSubstituteSource,preferSubstituteRef])
    else gap "Rechtlich geklärte Einordnung der weiteren Berufung" [burdenSource]
  | .unknown => gap "Erblasserwille zur Stellung des weiteren Bedachten ist festgestellt" [burdenSource]
  | .disputed => contested "Einordnung der weiteren Berufung ist streitig" [burdenSource]]

def Arrangement.additionalSubstitution (a : Arrangement) : Guard :=
  let refs := [substituteAlsoSource,substituteAlsoRef]
  .all [a.scope refs, match a.reading with
    | .laterOnly doubt => premise "Bei eindeutiger Nachberufung verbleibt ein Rechtszweifel über die zusätzliche Ersatzberufung" doubt refs
    | .laterAndSubstitute | .substituteOnly => .bottom
    | .uncertainWhich _ => .bottom
    | .unknown => gap "Eindeutige Nachberufung und Auslegungszweifel bei der zusätzlichen Ersatzbestimmung" refs
    | .disputed => contested "Zusätzliche Ersatzbestimmung ist streitig" refs]

def Arrangement.replacementInDoubt (a : Arrangement) : Guard :=
  let refs := [preferSubstituteSource,preferSubstituteRef]
  .all [a.scope refs, match a.reading with
    | .uncertainWhich doubt => premise "Auch nach Prüfung der konkreten Auslegung bleibt zweifelhaft, ob Ersatz- oder Nachvermächtnis vorliegt" doubt refs
    | .laterOnly _ | .laterAndSubstitute | .substituteOnly => .bottom
    | .unknown => gap "Rechtlicher Zweifel zwischen Ersatz- und Nachvermächtnis ist festgestellt" refs
    | .disputed => contested "Abgrenzung zwischen Ersatz- und Nachvermächtnis ist streitig" refs]

def Arrangement.toSubstitution (a : Arrangement) (v : TestamentaryLegacySubstitution.Vacancy)
    (d : TestamentaryLegacySubstitution.Designation) : Option TestamentaryLegacySubstitution.Designation :=
  if a.primary.scope.key != v.legacy.scope.key || a.asOf != v.legacy.scope.asOf || a.first != v.key.departed ||
      d.key != v.key || d.clause != a.clause || d.person != a.later || d.examinedAt != a.asOf ||
      d.sameObjectTestamentarySubstitution != .unknown then none
  else if (Guard.any [a.additionalSubstitution,a.replacementInDoubt]).established then
    some {d with sameObjectTestamentarySubstitution := .yes}
  else none

structure InitialReview where
  key : SchemeKey
  inspectedAt : Tick
  accrued : Observed := {}
  legalAccrualOfFirstLegacy : Evidence := .unknown
  deriving Repr

inductive InitialAccrual where
  | ordinary (f : TestamentaryLegacyClaimAccrual.Facts) (moment : TestamentaryLegacyClaimAccrual.MomentOfAccrual)
  | deferred (f : TestamentaryLegacyDeferredRecipient.Facts) (route : TestamentaryLegacyDeferredRecipient.RecipientRoute)
  | reviewed (r : InitialReview)
  | unknown | disputed

def InitialAccrual.guard (i : InitialAccrual) (a : Arrangement) : Guard :=
  let refs := [burdenSource]
  let wrong := gap "Anfallakte erfasst dasselbe Erstvermächtnis, denselben Bedachten und denselben Fallstand" refs
  .all [a.scope refs, match i with
    | .ordinary f m =>
      if f.legacy.scope.key != a.primary.scope.key || f.legacy.scope.asOf != a.asOf || f.recipient.person != a.first then wrong
      else f.accrues m
    | .deferred f r =>
      if f.legacy.scope.key != a.primary.scope.key || f.legacy.scope.asOf != a.asOf ||
          !(f.identified.any (·.person == a.first)) then wrong
      else f.accrues r
    | .reviewed r =>
      if r.key != a.key || r.inspectedAt != a.asOf then wrong else .all [
        observedThrough r.accrued "Der Anfall des ersten Vermächtnisses ist tatsächlich eingetreten" a.asOf refs,
        premise "Zeitpunkt ist der rechtliche Anfall genau dieses ersten Vermächtnisses" r.legalAccrualOfFirstLegacy refs,
        match r.accrued.time with
        | some t => .check "Der Anfall erfolgt mit oder nach dem Erbfall" (a.primary.scope.key.fall ≤ t)
        | none => gap "Zeitmarke für den Anfall des ersten Vermächtnisses" refs]
    | .unknown => gap "Rechtlicher Anfall der Erstzuwendung" refs
    | .disputed => contested "Rechtlicher Anfall der Erstzuwendung ist streitig" refs]

def InitialAccrual.when (i : InitialAccrual) (a : Arrangement) : Option Tick :=
  if !(i.guard a).established then none else
    match i with
    | .reviewed r => r.accrued.time
    | .ordinary f m => f.accrualAt m
    | .deferred f r => f.accruedAt r
    | _ => none

structure FirstDeath where
  key : SchemeKey
  person : String
  record : String
  examinedAt : Tick
  died : Observed := {}
  legallyVerified : Evidence := .unknown
  deriving Repr

def FirstDeath.checked (d : FirstDeath) (a : Arrangement) (refs : List String) : Guard :=
  if d.key != a.key || d.person != a.first || d.examinedAt != a.asOf then
    gap "Todesbefund betrifft dieselbe zuerst bedachte Person im selben Fallstand" refs
  else .all [.check "Der bezeichnete Tod ist eindeutig identifiziert" (!d.record.isEmpty),
    observedThrough d.died "Der Tod des ersten Vermächtnisnehmers ist festgestellt" a.asOf refs,
    premise "Das festgestellte Ereignis ist der rechtlich maßgebliche Tod des ersten Bedachten" d.legallyVerified refs]

inductive Trigger where
  | fixedTerm (time : Tick)
  | event (id : String) (occurred : Observed) (otherwiseConstrainedAfterFirstAccrual : Evidence)
  | deathOfFirst (d : FirstDeath) (otherwiseConstrainedAfterFirstAccrual : Evidence)
  | followingFirstDeath (d : FirstDeath) (occurred : Observed) (timingLegallyDependsOnThisDeath : Evidence)
  deriving Repr

structure ChosenClock where
  key : SchemeKey
  examinedAt : Tick
  name : String
  trigger : Trigger
  legallyIdentifiedAsTimingOfThisFurtherBequest : Evidence := .unknown
  deriving Repr

structure NoClockReview where
  key : SchemeKey
  examinedAt : Tick
  noTimeOrEventSpecifiedAfterInspection : Evidence := .unknown
  initialPersonNaturallyCapableOfDying : Evidence := .unknown
  deriving Repr

inductive Clock where
  | prescribed (r : ChosenClock)
  | noSpecifiedTime (r : NoClockReview) (death : Option FirstDeath := none)
  | unknown | disputed
  deriving Repr

structure Facts where
  arrangement : Arrangement
  first : InitialAccrual
  clock : Clock

def Facts.firstDate (f : Facts) : Option Tick := f.first.when f.arrangement

def Facts.chosenScope (f : Facts) (r : ChosenClock) : Guard :=
  let a := f.arrangement
  let refs := [burdenSource]
  if r.key != a.key || r.examinedAt != a.asOf then gap "Zeitbestimmung betrifft dieselbe Anordnung und denselben Fallstand" refs
  else .all [.check "Bestimmter Termin oder bestimmtes Ereignis ist bezeichnet" (!r.name.isEmpty),
    premise "Der angeordnete Termin oder das Ereignis regelt genau den Beginn dieser weiteren Zuwendung"
      r.legallyIdentifiedAsTimingOfThisFurtherBequest refs]

def Facts.specifiedOrder (f : Facts) (r : ChosenClock) : Guard :=
  let refs := [burdenSource]
  let a := f.arrangement
  let proveOrder := fun (observed : Observed) (constraint : Evidence) =>
    match observed.occurred, observed.time with
    | .yes, some t => before f.firstDate (some t) "Der bestimmte Auslöser liegt nach dem Anfall des ersten Vermächtnisses" refs
    | .disputed, _ => contested "Zeitliche Einordnung des Auslösers ist streitig" refs
    | _, _ => premise "Die Anordnung bindet den Auslöser rechtlich an einen Zeitpunkt nach dem Anfall des ersten Vermächtnisses"
        constraint refs
  .all [f.chosenScope r, f.first.guard a, match r.trigger with
    | .fixedTerm t => before f.firstDate (some t) "Bestimmter Termin liegt nach dem Anfall des ersten Vermächtnisses" refs
    | .event id occurred constraint => .all [.check "Der konkret bestimmte Vorgang ist bezeichnet" (!id.isEmpty),proveOrder occurred constraint]
    | .deathOfFirst d constraint =>
      if d.key != a.key || d.person != a.first || d.examinedAt != a.asOf then
        gap "Der bestimmte Tod ist dem ersten Bedachten dieser konkreten Zuwendung zugeordnet" refs
      else if d.died.occurred == .yes then .all [d.checked a refs,proveOrder d.died constraint]
      else proveOrder d.died constraint
    | .followingFirstDeath d occurrence linked =>
      if d.key != a.key || d.person != a.first || d.examinedAt != a.asOf then
        gap "Die spätere Zeitbestimmung betrifft den Tod genau dieses ersten Bedachten im selben Fallstand" refs
      else .all [
        premise "Der bestimmte Beginn knüpft nach der ausgelegten Anordnung rechtlich an eine spätere Zeit nach diesem Tod an"
          linked refs,
        if d.died.occurred == .yes || occurrence.occurred == .yes then .all [
          d.checked a refs,
          before f.firstDate d.died.time "Tod des Erstbedachten liegt nach dem Anfall seines Vermächtnisses" refs]
        else .top,
        if occurrence.occurred == .yes then
          before d.died.time occurrence.time "Der belegte testamentarische Auslöser liegt nach diesem Tod" refs
        else .top]]

def Facts.noClock (f : Facts) : Guard :=
  let a := f.arrangement
  let refs := [defaultDeathSource,defaultDeathRef]
  .all [a.asSuccessive, match f.clock with
    | .noSpecifiedTime r _ =>
      if r.key != a.key || r.examinedAt != a.asOf then gap "Prüfung der Zeitbestimmung gehört zur selben Anordnung und demselben Fallstand" refs
      else .all [premise "Nach Prüfung des Erblasserwillens ist für dieses Nachvermächtnis kein Zeitpunkt und kein Ereignis angeordnet"
          r.noTimeOrEventSpecifiedAfterInspection refs,
        premise "Die zuerst bedachte Person ist im hier verwendeten Todesmodell eine natürliche Person"
          r.initialPersonNaturallyCapableOfDying refs]
    | .prescribed r => if (f.chosenScope r).established then .bottom else gap "Eine mögliche Zeitbestimmung ist für diesen Fall geklärt" refs
    | .unknown => gap "Alle testamentarisch bestimmten Zeitpunkte oder Ereignisse sind für dieses Nachvermächtnis geprüft" refs
    | .disputed => contested "Das Fehlen eines vom Erblasser bestimmten Termins oder Ereignisses ist streitig" refs]

def Facts.burdenedFirst (f : Facts) : Guard :=
  let refs := [burdenSource,defaultDeathSource,defaultDeathRef]
  .all [f.arrangement.asSuccessive,f.first.guard f.arrangement,match f.clock with
    | .prescribed r => f.specifiedOrder r
    | .noSpecifiedTime _ (some d) =>
      .all [f.noClock, if d.died.occurred == .yes then .all [d.checked f.arrangement refs,
          before f.firstDate d.died.time "Tod des Erstbedachten liegt nach dem Anfall seines Vermächtnisses" refs]
        else if d.died.occurred == .disputed then contested "Tod des Erstbedachten ist streitig" refs else .top]
    | .noSpecifiedTime _ none => f.noClock
    | .unknown => gap "Späterer Beginn der Anordnung und seine Zuordnung zum ersten Anfall sind geklärt" refs
    | .disputed => contested "Späterer Beginn des Nachvermächtnisses ist streitig" refs]

def Facts.defaultDeathTiming (f : Facts) : Guard :=
  let refs := [defaultDeathSource,defaultDeathRef]
  .all [f.noClock,f.first.guard f.arrangement,match f.clock with
    | .noSpecifiedTime _ (some d) => .all [d.checked f.arrangement refs,
        before f.firstDate d.died.time "Tod des Erstbedachten liegt nach dem Anfall seines Vermächtnisses" refs]
    | _ => gap "Tatsächlicher Tod des ersten Bedachten und seine Reihenfolge relativ zum Anfall sind geprüft" refs]

def Facts.targetTime (f : Facts) : Option Tick :=
  match f.clock with
  | .prescribed r => match r.trigger with
    | .fixedTerm t => some t
    | .event _ e _ => e.time
    | .deathOfFirst d _ => d.died.time
    | .followingFirstDeath _ occurrence _ => occurrence.time
  | .noSpecifiedTime _ (some d) => d.died.time
  | _ => none

def Facts.clockMatured (f : Facts) : Guard :=
  let refs := [burdenSource,defaultDeathSource,defaultDeathRef]
  match f.clock with
  | .noSpecifiedTime .. => f.defaultDeathTiming
  | .prescribed r => .all [f.burdenedFirst,match r.trigger with
      | .fixedTerm t => .check "Der bestimmte Termin ist erreicht" (t ≤ f.arrangement.asOf)
      | .event _ e _ => observedThrough e "Das bestimmte Ereignis ist tatsächlich eingetreten" f.arrangement.asOf refs
      | .deathOfFirst d _ => d.checked f.arrangement refs
      | .followingFirstDeath d occurrence _ => .all [d.checked f.arrangement refs,
          observedThrough occurrence "Der an den Tod geknüpfte spätere Beginn ist tatsächlich eingetreten" f.arrangement.asOf refs]]
  | .unknown => gap "Maßgeblicher Zeitgrund für den Anfall des Nachvermächtnisses" refs
  | .disputed => contested "Zeitgrund für den Anfall des Nachvermächtnisses ist streitig" refs

def Facts.afterFirstDeath (f : Facts) : Guard := .all [f.burdenedFirst, match f.clock with
  | .noSpecifiedTime .. => f.noClock
  | .prescribed r => match r.trigger with
    | .deathOfFirst .. | .followingFirstDeath .. => .top
    | .event .. => gap "Rechtliche Bindung des Ereignisses an die Zeit nach dem Tod des Erstbedachten ist geprüft" [childlessSource]
    | .fixedTerm _ => .bottom
  | .unknown => gap "Die Zuwendung ist für die Zeit nach dem Tod des ersten Bedachten bestimmt" [childlessSource]
  | .disputed => contested "Die Anordnung für die Zeit nach dem Tod des ersten Bedachten ist streitig" [childlessSource]]

structure DescentAtExecution where
  key : SchemeKey
  executionTime : Tick
  firstIsTestatorsDescendant : Evidence := .unknown
  firstHadDescendant : Evidence := .unknown
  testatorKnewOfDescendant : Evidence := .unknown
  deriving Repr

structure DescentAtDeath where
  death : FirstDeath
  reviewedAtDeath : Tick
  leftDescendants : Evidence := .unknown
  deriving Repr

structure DescendantCondition where
  succession : Facts
  execution : DescentAtExecution
  contraryIntent : Evidence := .unknown
  atDeath : Option DescentAtDeath := none

def DescendantCondition.presumed (c : DescendantCondition) : Guard :=
  let refs := [childlessSource,childlessRef]
  let e := c.execution
  let a := c.succession.arrangement
  .all [c.succession.afterFirstDeath,
    if e.key != a.key || a.primary.scope.gift.will.executed.time != some e.executionTime then
      gap "Abstammung und Kenntnis betreffen denselben Erstbedachten zur konkreten Testamentserrichtung" refs
    else .all [premise "Der zuerst Bedachte ist Abkömmling dieses Erblassers" e.firstIsTestatorsDescendant refs,
      if e.firstHadDescendant == .no && e.testatorKnewOfDescendant == .yes then
        contested "Die Befunde zu Nachkommenschaft und Kenntnis bei Testamentserrichtung widersprechen sich" refs
      else .any [.deny (premise "Der erste Bedachte hatte bei Testamentserrichtung einen Abkömmling" e.firstHadDescendant refs),
        .deny (premise "Der Erblasser kannte bei Testamentserrichtung einen Abkömmling des zuerst Bedachten"
          e.testatorKnewOfDescendant refs)],
      .deny (premise "Die ausgelegte Anordnung sieht das Nachvermächtnis auch beim Tod mit Nachkommenschaft vor"
        c.contraryIntent refs)]]

private def Facts.deathRecord (f : Facts) : Option FirstDeath :=
  match f.clock with
  | .noSpecifiedTime _ d => d
  | .prescribed r => match r.trigger with
    | .deathOfFirst d _ | .followingFirstDeath d _ _ => some d
    | _ => none
  | _ => none

def DescendantCondition.deathReviewed (c : DescendantCondition) : Guard :=
  let refs := [childlessSource,childlessRef]
  let a := c.succession.arrangement
  match c.atDeath,c.succession.deathRecord with
  | some review,some trigger =>
    if review.death.record != trigger.record || review.death.died.time != trigger.died.time ||
        trigger.died.time != some review.reviewedAtDeath then
      gap "Nachkommenschaft ist zum wirklich maßgeblichen Tod des Erstbedachten geprüft" refs
    else review.death.checked a refs
  | _, _ => gap "Tod und rechtlich maßgebliche Nachkommenschaft des ersten Bedachten sind geprüft" refs

def DescendantCondition.hasDescendantsAtDeath (c : DescendantCondition) : Guard := .all [c.deathReviewed,
  premise "Der erste Vermächtnisnehmer hinterließ beim festgestellten Tod Nachkommenschaft"
    (c.atDeath.map (·.leftDescendants) |>.getD .unknown) [childlessSource,childlessRef]]

def DescendantCondition.satisfied (c : DescendantCondition) : Guard :=
  .all [c.presumed,c.deathReviewed,.deny c.hasDescendantsAtDeath]

def DescendantCondition.prevents (c : DescendantCondition) : Guard :=
  .all [c.presumed,c.hasDescendantsAtDeath]

def DescendantCondition.findings (c : DescendantCondition) : List (Branch String) :=
  let f := c.succession
  let refs := [childlessSource,childlessRef]
  let deathTime := f.deathRecord.bind (·.died.time)
  [report "2191-2107-presumed-childlessness-condition" f.arrangement.later
      "Nach der gesetzlichen Auslegung ist das Nachvermächtnis für den Tod des zuerst Bedachten ohne Nachkommenschaft angeordnet."
      refs c.presumed f.arrangement.primary.scope.gift.will.executed.time,
   report "2191-2107-presumed-condition-satisfied" f.arrangement.later
      "Beim maßgeblichen Tod ist die vermutete Voraussetzung fehlender Nachkommenschaft erfüllt."
      refs c.satisfied deathTime,
   report "2191-2107-presumed-condition-prevents-succession" f.arrangement.later
      "Die beim maßgeblichen Tod hinterlassene Nachkommenschaft schließt das entsprechend bedingte Nachvermächtnis aus."
      refs c.prevents deathTime]

structure AccretedExtent where
  succession : Facts
  accrual : Accretion.Facts
  route : Accretion.Route
  contraryIntent : Evidence := .unknown

def AccretedExtent.addition (e : AccretedExtent) : Option Accretion.Increase := do
  let all ← e.accrual.additions e.route
  all.find? (·.recipient == e.succession.arrangement.first)

def AccretedExtent.covers (e : AccretedExtent) : Guard :=
  let a := e.succession.arrangement
  let refs := [coverageSource,coverageRef,accretionRef]
  .all [e.succession.burdenedFirst,
    if e.accrual.scope.key != a.primary.scope.key || e.accrual.scope.asOf != a.asOf then
      gap "Anwachsungsprüfung betrifft genau den Gegenstand des Erstvermächtnisses im selben Fallstand" refs
    else .all [e.accrual.admitted e.route,
      match e.accrual.additions e.route with
      | some increases => .check "Ein Anteil am selben Gegenstand wächst dem ersten Bedachten durch Wegfall eines anderen Bedachten an"
          (increases.any (·.recipient == a.first))
      | none => gap "Der aus dem Wegfall eines anderen Bedachten anwachsende Anteil des Erstbedachten ist ermittelt" refs,
      .deny (premise "Die Auslegung der Anordnung schließt den anwachsenden Anteil vom Nachvermächtnis aus"
        e.contraryIntent refs)]]

def AccretedExtent.coveredShare (e : AccretedExtent) : Option Rat :=
  if e.covers.established then e.addition.map (·.gainedShare) else none

def AccretedExtent.finding (e : AccretedExtent) : Branch String :=
  let refs := [coverageSource,coverageRef,accretionRef]
  let a := e.succession.arrangement
  let amount := e.coveredShare.elim "" (fun q => s!" ({q})")
  report "2191-2110-includes-the-first-legatees-accreted-share" a.later
    s!"Das Nachvermächtnis erstreckt sich nach der gesetzlichen Auslegung auf den angewachsenen Anteil{amount}."
    refs e.covers (e.accrual.reason.legalStart e.accrual.scope e.accrual.vacancy)

def Facts.findings (f : Facts) : List (Branch String) :=
  let a := f.arrangement
  let subject := a.primary.scope.subject ++ " · " ++ a.later
  [report "2191-first-legatee-burdened-by-later-legacy" (subject ++ " · " ++ a.first)
      "Der erste Vermächtnisnehmer gilt durch die spätere Zuwendung desselben Gegenstands als beschwert."
      [burdenSource] f.burdenedFirst f.firstDate,
   report "2191-time-of-later-legacy-reached" subject
      "Der für das Nachvermächtnis maßgebliche Termin oder das dafür bestimmte Ereignis ist eingetreten."
      [burdenSource] f.clockMatured f.targetTime,
   report "2191-2102-successive-legacy-includes-replacement-in-doubt" subject
      "Die eindeutige Nachberufung umfasst im geprüften Zweifelsfall zusätzlich eine Berufung zum Ersatzvermächtnis."
      [substituteAlsoSource,substituteAlsoRef] a.additionalSubstitution a.primary.scope.gift.will.executed.time,
   report "2191-2102-ambiguous-appointment-is-substitution" subject
      "Die im geprüften Umfang zweifelhafte Einsetzung gilt als Ersatzvermächtnis."
      [preferSubstituteSource,preferSubstituteRef] a.replacementInDoubt a.primary.scope.gift.will.executed.time,
   report "2191-2106-default-time-is-first-legatees-death" subject
      "Mangels anderweitiger Zeitbestimmung ist der Tod des ersten Vermächtnisnehmers für den späteren Anfall maßgeblich."
      [defaultDeathSource,defaultDeathRef] f.noClock none,
   report "2191-2106-default-time-has-arrived-at-first-legatees-death" subject
      "Der Tod des ersten Vermächtnisnehmers hat den gesetzlichen Zeitpunkt des Nachvermächtnisses ausgelöst."
      [defaultDeathSource,defaultDeathRef] f.defaultDeathTiming f.targetTime]

namespace Examples

private def arrangement (id : String) (reading : Reading := .laterOnly .yes) : Arrangement :=
  ⟨TestamentaryLegacyAccretion.Examples.aLegacy id,"Nachvermächtnis N7","Mika","Ekin",.yes,reading⟩

private def firstAccrual (a : Arrangement) : InitialAccrual :=
  .reviewed ⟨a.key,a.asOf,Observed.at 33,.yes⟩

private def chosen (a : Arrangement) (name : String) (trigger : Trigger) : Facts :=
  ⟨a,firstAccrual a,.prescribed ⟨a.key,a.asOf,name,trigger,.yes⟩⟩

private def onDate (id : String) (time : Tick) (reading : Reading := .laterOnly .yes) : Facts :=
  let a := arrangement id reading
  chosen a "Bestimmter Anfang des Nachvermächtnisses" (.fixedTerm time)

private def died (a : Arrangement) (atTime : Tick) : FirstDeath :=
  ⟨a.key,a.first,"Todesbeleg M9",a.asOf,Observed.at atTime,.yes⟩

private def implicitDeath (id : String) (atTime : Option Tick) : Facts :=
  let a := arrangement id
  ⟨a, firstAccrual a, .noSpecifiedTime ⟨a.key,a.asOf,.yes,.yes⟩ (atTime.map (died a))⟩

private def line (f : Facts) (death : FirstDeath) (alreadyHad testatorKnew leaves : Evidence) :
    DescendantCondition :=
  ⟨f,⟨f.arrangement.key,5,.yes,alreadyHad,testatorKnew⟩,.no,
    death.died.time.map (fun t => ⟨death,t,leaves⟩)⟩

private def onDeath (id : String) (alreadyHad testatorKnew leaves : Evidence) : DescendantCondition :=
  let a := arrangement id
  let death := died a 56
  line (chosen a "Tod des Erstbedachten" (.deathOfFirst death .yes)) death alreadyHad testatorKnew leaves

private def afterDeathDate (id : String) (atTime : Tick) (leaves : Evidence) : DescendantCondition :=
  let a := arrangement id
  let death := died a 56
  line (chosen a "Testamentarisch bestimmter erster Todestag" (.followingFirstDeath death (Observed.at atTime) .yes))
    death .no .no leaves

private def accrualPart (id : String) : AccretedExtent :=
  let a := arrangement id
  let basis := TestamentaryLegacyAccretion.Examples.flatBeforeLoss id
  let first : InitialAccrual := .reviewed ⟨a.key,a.asOf,Observed.at a.primary.scope.key.fall,.yes⟩
  let f : Facts := ⟨a,first,.prescribed ⟨a.key,a.asOf,"Vermächtnisbeginn",.fixedTerm 60,.yes⟩⟩
  ⟨f,TestamentaryLegacyAccretion.Examples.fromPredecease basis,.allRemaining,.no⟩

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

theorem the_first_accrual_is_the_earliest_anchor_for_the_later_burden :
    ((onDate "1" 48).burdenedFirst).established &&
    ((onDate "1" 100).burdenedFirst).established &&
    ((onDate "1" 100).clockMatured).established false &&
    ((onDate "1" 25).burdenedFirst).established false &&
    unresolved (onDate "1" 33).burdenedFirst := by decide

theorem the_two_replacement_presumptions_have_distinct_legal_facts :
    let qualified := onDate "2" 48
    let ambiguous := onDate "2" 48 (.uncertainWhich .yes)
    let excluded := onDate "2" 48 (.laterOnly .no)
    qualified.arrangement.additionalSubstitution.established &&
    qualified.burdenedFirst.established &&
    !qualified.arrangement.replacementInDoubt.established &&
    ambiguous.arrangement.replacementInDoubt.established &&
    ambiguous.burdenedFirst.established false &&
    excluded.arrangement.additionalSubstitution.established false &&
    excluded.burdenedFirst.established := by decide

theorem only_the_correct_first_persons_post_accrual_death_sets_the_default_time :
    let known := implicitDeath "3" (some 54)
    let wrong := implicitDeath "3" none
    let a := wrong.arrangement
    let wrongDeath := {died a 54 with person := "Andere Person"}
    let other := {wrong with clock := .noSpecifiedTime ⟨a.key,a.asOf,.yes,.yes⟩ (some wrongDeath)}
    known.defaultDeathTiming.established &&
    known.targetTime == some 54 &&
    wrong.burdenedFirst.established &&
    unresolved wrong.defaultDeathTiming &&
    unresolved other.defaultDeathTiming &&
    (implicitDeath "3" (some 28)).defaultDeathTiming.established false := by decide

theorem the_descendant_condition_depends_on_execution_and_the_same_actual_death :
    let clear := onDeath "4" .no .no .no
    let afterChild := onDeath "4" .no .no .yes
    let unknownChild := onDeath "4" .yes .no .no
    let knownChild := onDeath "4" .yes .yes .no
    let wrongTime := {clear with atDeath := clear.atDeath.map (fun (d : DescentAtDeath) => {d with reviewedAtDeath := 57})}
    clear.satisfied.established &&
    afterChild.prevents.established && afterChild.satisfied.established false &&
    unknownChild.presumed.established && knownChild.presumed.established false &&
    unresolved wrongTime.satisfied &&
    ({clear with contraryIntent := .yes}.presumed).established false := by decide

theorem an_expressly_death_bound_later_event_keeps_the_descendant_condition :
    let anniversary := afterDeathDate "following death" 70 .yes
    let future := afterDeathDate "following death" 100 .no
    let beforeDeath := afterDeathDate "following death" 52 .yes
    anniversary.presumed.established &&
    anniversary.prevents.established && anniversary.succession.clockMatured.established &&
    future.satisfied.established && !future.succession.clockMatured.established &&
    beforeDeath.succession.burdenedFirst.established false := by decide

theorem the_supplement_only_covers_the_verified_accretion_of_the_first_legatee :
    let assessed := accrualPart "5"
    let different := {assessed with accrual := (accrualPart "andere Akte").accrual}
    assessed.coveredShare == some (mkRat 1 3) &&
    ({assessed with contraryIntent := .yes}.coveredShare).isNone &&
    different.coveredShare.isNone &&
    ({assessed with succession := {assessed.succession with arrangement :=
      {assessed.succession.arrangement with first := "Lea"}}}.coveredShare).isNone := by decide

private def showCase (f : Facts) (description : String) (more : List (Branch String) := []) : PackageCase :=
  ({f.arrangement.primary.scope.gift.will.review with description} : TestamentaryDesignations.Evaluation).toCase
    (f.findings ++ more)
    ["Die fallbezogene Zuordnung gilt der Beschwer durch das Nachvermächtnis, seinem maßgeblichen Zeitpunkt und den bezeichneten Zweifelsregeln.",
     "Sonstige Voraussetzungen der Berechtigung, Erfüllung und Wirkungen gegenüber Dritten werden anhand der hierfür einschlägigen Vorschriften beurteilt."]

def cases : List PackageCase := [
  showCase (onDate "V2191-erste-beschwer-vor-spaeterem-termin" 100)
    "Das Vermächtnis ist bereits angefallen. Die andere Person erhält denselben Gegenstand ab einem testamentarisch bestimmten späteren Termin.",
  showCase (onDate "V2191-termin-vor-erstem-anfall" 25)
    "Das Erstvermächtnis fällt erst bei t=33 an. Der bestimmte Termin bei t=25 liegt davor.",
  showCase (onDate "V2191-nachberufung-umfasst-bei-zweifel-ersatz" 54)
    "Eine eindeutige Nachberufung lässt nach Auslegung Zweifel am Umfang einer zusätzlichen Ersatzberufung.",
  showCase (onDate "V2191-zweifel-ob-ersatz-oder-nachvermaechtnis" 54 (.uncertainWhich .yes))
    "Nach Auslegung bleibt zwischen Ersatz- und Nachvermächtnis ein rechtlicher Zweifel.",
  showCase (implicitDeath "V2191-tod-als-gesetzlicher-zeitpunkt" (some 54))
    "Eine Nachberufung bestimmt keinen Auslöser. Der Tod des ersten Vermächtnisnehmers bei t=54 ist belegt.",
  showCase (implicitDeath "V2191-todeszeitpunkt-noch-offen" none)
    "Die gesetzliche Zeitbestimmung greift. Ein Nachweis zum Tod des zuerst Bedachten liegt noch nicht vor.",
  (let d := onDeath "V2191-abkoemmling-stirbt-ohne-nachkommenschaft" .yes .no .no
   showCase d.succession "Der Erblasser kannte zur Errichtung keinen Abkömmling des zuerst Bedachten. Der Erstbedachte stirbt ohne Nachkommenschaft."
     d.findings),
  (let d := onDeath "V2191-abkoemmling-hinterlaesst-nachkommenschaft" .no .no .yes
   showCase d.succession "Der zuerst bedachte Abkömmling war bei Errichtung kinderlos. Beim Tod hinterlässt er Nachkommenschaft."
     d.findings),
  (let d := onDeath "V2191-erblasser-kannte-abkoemmling" .yes .yes .yes
   showCase d.succession "Bei Errichtung kannte der Erblasser bereits die Nachkommenschaft des zuerst bedachten Abkömmlings."
     d.findings),
  (let d := afterDeathDate "V2191-ausdruecklicher-todestag-mit-nachkommenschaft" 70 .yes
   showCase d.succession "Das Testament knüpft an einen späteren Todestag des ersten Bedachten an. Der zuvor kinderlose Abkömmling hinterlässt beim festgestellten Tod Nachkommenschaft."
     d.findings),
  (let d := afterDeathDate "V2191-nachkommenschaft-vor-spaeterem-nachanfall-geprueft" 100 .no
   showCase d.succession "Der erste Bedachte ist bereits ohne Nachkommenschaft gestorben. Der daran anknüpfende testamentarische Termin steht noch bevor."
     d.findings),
  (let f := accrualPart "V2191-angewachsener-anteil-erfasst"
   showCase f.succession "Ein zuvor bedachter Mitvermächtnisnehmer fiel weg. Der festgestellte Zuwachs des Erstbedachten beträgt ein Drittel des Gegenstands."
     [f.finding]),
  (let f := accrualPart "V2191-erblasser-schliesst-angewachsenen-anteil-aus"
   let onlyInitially := {f with contraryIntent := .yes}
   showCase f.succession "Die ausgelegte Anordnung beschränkt das Nachvermächtnis auf die ursprünglich bedachte Quote."
     [onlyInitially.finding])]

end Examples

def package : Package :=
  ⟨"testamentary-legacy-successors", "Nachvermächtnis, Ersatzberufung und Anwachsung (§ 2191 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacySuccessors
