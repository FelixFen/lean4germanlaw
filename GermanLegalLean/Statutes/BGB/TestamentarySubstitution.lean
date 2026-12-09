import GermanLegalLean.Statutes.BGB.TestamentaryHeirShares

namespace GermanLegalLean.BGB.TestamentarySubstitution

open InheritanceAcceptance (Observed)
open TestamentaryDesignations (Gift)
open TestamentaryHeirShares
open Std.Internal (Rat mkRat)

private def separateShareId := "bgb.2095.1.accreted-share-separate-for-burdens-and-equalization"
private def substituteId := "bgb.2096.1.substitute-appointment-for-vacancy"
private def bothReasonsId := "bgb.2097.1.presumption-covers-inability-and-unwillingness"
private def reciprocalWeightsId := "bgb.2098.1.1.reciprocal-or-remaining-heirs-in-proportion-to-shares"
private def reciprocalPriorityId := "bgb.2098.2.1.reciprocal-joint-share-members-prioritized"
private def substitutePriorityId := "bgb.2099.1.priority-of-substitute-over-accrual"

private def capacityRef := "bgb.1923.1.1.alive-at-death"
private def prebornRef := "bgb.1923.2.1.conceived-before-death"
private def equalizationRef := "bgb.2051.1.1.descendant-replacing-withdrawn-heir"
private def legacyBurdenRef := "bgb.2147.1.legacy-burden-holder-for-accreted-share-reference"
private def chargeBurdenRef := "bgb.2192.1.charge-burden-reference-for-accreted-share"
private def successiveRef := "bgb.2100.1.successive-heir-scope-reference"
private def potentialOverlapRef := "bgb.2102.1.1.successive-substitute-overlap-scope-reference"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def openBy (label : String) (refs : List String) : Guard := fact label .unknown refs
private def gap (label : String) (e : Evidence) (refs : List String) : Guard :=
  fact label (if e == .disputed then .disputed else .unknown) refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, g, time⟩

private def sameWillContext (a b : Gift) : Bool :=
  a.will.id == b.will.id && a.will.testator == b.will.testator && a.estate == b.estate &&
    a.deathAt == b.deathAt && a.will.review.asOf == b.will.review.asOf

structure Slot where
  gift : Gift
  original : String
  origClause : String
  group : Option String := none
  deriving Repr

def Slot.identifies (s : Slot) (g : Gift) (person clause : String) (group : Option String) : Bool :=
  sameWillContext s.gift g && s.original == person && s.origClause == clause && s.group == group

def Slot.scope (s : Slot) (refs : List String) : Guard := .all [s.gift.guard refs,
  .check "Ursprüngliche Person, ihr Verfügungsausschnitt und gegebenenfalls der gemeinschaftliche Erbteil sind bestimmt"
    (!s.original.isEmpty && !s.origClause.isEmpty && s.group.all (!·.isEmpty))]

namespace AccretedShare

inductive BurdenKind where
  | legacy | charge | equalization | other | unclear | disputed
  deriving Repr

def BurdenKind.sources : BurdenKind → List String
  | .legacy => [separateShareId, legacyBurdenRef]
  | .charge => [separateShareId, chargeBurdenRef]
  | .equalization => [separateShareId, equalizationRef]
  | _ => [separateShareId]

inductive Role where
  | accruingHeir | departedHeir | someoneElse | unclear | disputed
  deriving Repr

structure Burden where
  id : String
  estate : String
  will : String
  original : String
  accrualSlot : String
  group : Option String := none
  accruedTo : String
  obligated : String
  role : Role
  kind : BurdenKind
  actuallyRelevantBurden : Evidence := .unknown
  deriving Repr

structure Facts where
  origin : Accrual.Facts
  route : Accrual.Route
  recipient : String
  burden : Burden
  deriving Repr

def Facts.accretion (f : Facts) : Option Accrual.Increase :=
  (f.origin.additions f.route).bind fun parts => parts.find? (·.person == f.recipient)

def Facts.matchingBurden (f : Facts) : Guard :=
  let b := f.burden
  let refs := b.kind.sources
  .all [.check "Last und aufgelöster Erbteil betreffen denselben Nachlass und genau diesen Anwachsungsvorgang"
      (!b.id.isEmpty && !f.recipient.isEmpty && b.estate == f.origin.gift.estate &&
        b.will == f.origin.gift.will.id && b.original == f.origin.vacancy.person &&
        b.accrualSlot == f.origin.vacancy.appointmentClause && b.group == f.origin.vacancy.group && b.accruedTo == f.recipient),
    match b.kind with
    | .legacy | .charge => match b.role with
      | .accruingHeir => .check "Vermächtnis oder Auflage beschwert den Anwachsungsempfänger" (b.obligated == f.recipient)
      | .departedHeir => .check "Vermächtnis oder Auflage beschwerte den weggefallenen Erben" (b.obligated == f.origin.vacancy.person)
      | .someoneElse => .bottom
      | .unclear => openBy "Zuordnung der Last zum Anwachsungsempfänger oder weggefallenen Erben ist geklärt" refs
      | .disputed => fact "Zuordnung der Last zu einem Erben ist streitig" .disputed refs
    | .equalization => .check "Die Ausgleichungsfrage betrifft den geprüften Empfänger oder den Verbleib der Pflicht aus der betroffenen weggefallenen Stellung"
        (b.obligated == f.recipient || b.obligated == f.origin.vacancy.person)
    | .other => .bottom
    | .unclear => openBy "Der bezeichnete Rechtskreis ist als Vermächtnis, Auflage oder Ausgleichungspflicht eingeordnet" refs
    | .disputed => fact "Rechtsnatur des bezeichneten Haftungs- oder Ausgleichungsgegenstands ist streitig" .disputed refs,
    fact "Der tatsächlich ausgewiesene Belastungs- oder Ausgleichungsbefund ist rechtlich für die bezeichnete Position zugeordnet"
      b.actuallyRelevantBurden refs]

def Facts.specialShare (f : Facts) : Guard := .all [f.origin.admitted f.route,
  if (f.origin.additions f.route).isSome then
    .check "Von § 2094 getragener positiver Zuwachs ist genau dem betreffenden Erben zugeordnet"
      (f.accretion.any (fun x => 0 < x.increment))
  else openBy "Rechtlich und rechnerisch tragfähige Anwachsung für die ausgewählte Position ist belegt" [separateShareId],
  f.matchingBurden]

def Facts.finding (f : Facts) : Branch String :=
  let amounts := match f.accretion with
    | some a => s!"Die bisherige Quote beträgt {a.previous}, der ausgewiesene Zuwachs {a.increment}."
    | none => "Die bezifferte Anwachsung ist noch ungeklärt."
  emit "2095-accreted-fraction-treated-as-separate-share-for-this-burden" f.burden.id
    ("Für die bezeichnete Last oder Ausgleichungsfrage gilt der angewachsene Teil als besonderer Erbteil. " ++ amounts)
    (f.burden.kind.sources ++ f.route.refs) f.specialShare f.origin.vacancy.event.time

end AccretedShare

namespace Vacancy

inductive Reason where
  | cannotBeHeir | willNotBeHeir | otherQualifyingVacancy | unclear | disputed
  deriving BEq, Repr

inductive Stage where
  | originalAppointmentFallsAway
  | subsequentSuccessionAfterFirstHeir
  | noVacancyInOriginalAppointment
  | unclear | disputed
  deriving BEq, Repr

structure Facts where
  slot : Slot
  happened : Observed := {}
  reason : Reason := .unclear
  stage : Stage := .unclear
  legallyRelevantLoss : Evidence := .unknown
  deriving Repr

def Facts.qualified (f : Facts) (refs : List String) : Guard :=
  let c := f.slot.gift
  .all [f.slot.scope refs,
    f.happened.byTime "Für die ursprüngliche Berufung geprüfter Wegfallvorgang ist festgestellt" c.will.review.asOf refs,
    match f.happened.time with
    | some t => if t == c.deathAt then openBy "Die rechtlich maßgebliche Wegfallreihenfolge bei gleicher Erbfallzeitmarke ist geklärt" refs
      else .top
    | none => openBy "Zeit des Wegfalls im Verhältnis zum einmaligen Erbfall ist festgestellt" refs,
    match f.stage with
    | .originalAppointmentFallsAway => .top
    | .subsequentSuccessionAfterFirstHeir | .noVacancyInOriginalAppointment => .bottom
    | .unclear => openBy "Ursprüngliche Berufung fällt weg oder es liegt ein späterer Erbfolgewechsel vor" refs
    | .disputed => fact "Betroffene Nachlassstufe beim Ereignis ist streitig" .disputed refs,
    fact "Das konkrete Ereignis führt bei der bezeichneten ursprünglichen Einsetzung im erfassten Umfang zum Wegfall"
      f.legallyRelevantLoss refs]

def Facts.matchesAccrual (f : Facts) (a : Accrual.Facts) : Bool :=
  f.slot.identifies a.gift a.vacancy.person a.vacancy.appointmentClause a.vacancy.group &&
    f.happened.time.isSome && f.happened.time == a.vacancy.event.time && f.happened.occurred == a.vacancy.event.occurred &&
    f.legallyRelevantLoss == a.vacancy.lostExactlyThisAppointment && f.stage == .originalAppointmentFallsAway

end Vacancy

namespace Substitute

inductive Role where
  | substitute
  | successiveHeirOnly
  | expressSubstituteAndSuccessiveHeir
  | unclear | disputed
  deriving Repr

inductive Trigger where
  | anyQualifiedVacancy
  | ifUnable | ifUnwilling | bothStated
  | unclear | disputed
  deriving Repr

inductive Standing where
  | availableForThisVacancy
  | lostBeforeTakingPosition
  | successiveOnly
  | unclear | disputed
  deriving Repr

structure Qualification where
  person : String
  will : String
  estate : String
  original : String
  origClause : String
  group : Option String := none
  replacementClause : String
  vacancyAt : Option Tick := none
  capacityAssessedAtFall : Option Tick := none
  state : Standing := .unclear
  capacityForSuccession : Evidence := .unknown
  elseEligibleInThisPosition : Evidence := .unknown
  deriving Repr

def Qualification.matches (q : Qualification) (v : Vacancy.Facts) (person clause : String) : Bool :=
  q.person == person && q.will == v.slot.gift.will.id && q.estate == v.slot.gift.estate &&
    q.original == v.slot.original && q.origClause == v.slot.origClause && q.group == v.slot.group &&
    q.replacementClause == clause && v.happened.time.isSome && q.vacancyAt == v.happened.time

def Qualification.eligible (q : Qualification) (v : Vacancy.Facts) (person clause : String) (refs : List String) : Guard :=
  if !q.matches v person clause then openBy "Rechtsstellung muss genau diese Ersatzberufung, die Person und den tatsächlichen Wegfall betreffen" refs
  else .all [match q.state with
    | .availableForThisVacancy => .top
    | .lostBeforeTakingPosition | .successiveOnly => .bottom
    | .unclear => openBy "Fortbestehende Stellung als in Betracht kommender Ersatzerbe ist für den Wegfall geklärt" refs
    | .disputed => fact "Fortbestehende Rechtsstellung beim konkreten Wegfall ist streitig" .disputed refs,
    if q.capacityAssessedAtFall == some v.slot.gift.deathAt then
      fact "Erbfähigkeit der bezeichneten Person ist für den maßgeblichen tatsächlichen Erbfall rechtlich geprüft"
        q.capacityForSuccession (refs ++ [capacityRef, prebornRef])
    else gap "Erbfähigkeitsbefund muss auf den tatsächlichen Erbfall bezogen sein" q.capacityForSuccession refs,
    fact "Weitere personelle Voraussetzungen der Berufung sind für diese Wegfallkonstellation geprüft"
      q.elseEligibleInThisPosition refs]

structure Appointment where
  slot : Slot
  clause : String
  recipient : String
  role : Role := .unclear
  trigger : Trigger := .unclear
  legallyAppointedInThisRole : Evidence := .unknown
  restrictiveIntentForNamedCase : Evidence := .unknown
  deriving Repr

def Appointment.scope (a : Appointment) (refs : List String) : Guard := .all [a.slot.scope refs,
  .check "Verfügung über die Ersatzberufung und andere bedachte Person sind eindeutig bezeichnet"
    (!a.clause.isEmpty && !a.recipient.isEmpty && a.recipient != a.slot.original),
  fact "Verfügung hat diese Person in der für den bezeichneten Nachlass geprüften Rolle eingesetzt"
    a.legallyAppointedInThisRole refs]

def Appointment.asSubstitute (a : Appointment) : Guard := .all [a.scope [substituteId], match a.role with
  | .substitute | .expressSubstituteAndSuccessiveHeir => .top
  | .successiveHeirOnly => .bottom
  | .unclear => openBy "Rechtliche Einordnung als Ersatzberufung oder nachfolgende Erbfolge ist geklärt" [substituteId]
  | .disputed => fact "Zuordnung als Ersatz- oder Nacherbe ist streitig" .disputed [substituteId]]

def Appointment.secondarySuccession (a : Appointment) : Guard := .all [a.scope [successiveRef, potentialOverlapRef], match a.role with
  | .successiveHeirOnly | .expressSubstituteAndSuccessiveHeir => .top
  | .substitute => .bottom
  | .unclear => openBy "Anordnung einer nachfolgenden Erbfolge ist bestimmt" [successiveRef]
  | .disputed => fact "Anordnung einer nachfolgenden Erbfolge ist streitig" .disputed [successiveRef]]

def Appointment.bothPresumed (a : Appointment) : Guard := .all [a.asSubstitute, a.slot.gift.inDoubt [bothReasonsId],
  match a.trigger with
  | .ifUnable | .ifUnwilling => .top
  | .anyQualifiedVacancy | .bothStated => .bottom
  | .unclear => openBy "Nennung nur des Könnens oder nur des Wollens ist geklärt" [bothReasonsId]
  | .disputed => fact "Inhalt der ausdrücklich genannten Wegfallgründe ist streitig" .disputed [bothReasonsId],
  .deny (fact "Der Erblasser beschränkte die Einsetzung tatsächlich auf den ausdrücklich genannten Grund"
    a.restrictiveIntentForNamedCase [bothReasonsId])]

def Appointment.triggers (a : Appointment) (reason : Vacancy.Reason) : Guard :=
  match a.trigger, reason with
  | .anyQualifiedVacancy, _ => .top
  | .bothStated, .cannotBeHeir | .bothStated, .willNotBeHeir | .ifUnable, .cannotBeHeir | .ifUnwilling, .willNotBeHeir => .top
  | .ifUnable, .willNotBeHeir | .ifUnwilling, .cannotBeHeir => a.bothPresumed
  | .disputed, _ | _, .disputed => fact "Genannter oder tatsächlich eingetretener Wegfallgrund ist streitig" .disputed [substituteId, bothReasonsId]
  | .unclear, _ | _, .unclear => openBy "Genannter und tatsächlich eingetretener Wegfallgrund sind rechtlich eingeordnet" [substituteId, bothReasonsId]
  | _, _ => .bottom

inductive Extent where
  | wholeVacantPosition
  | definedPart (identifier : String) (relativeAmount : Rat)
  | unclear | disputed
  deriving Repr

structure Facts where
  appointment : Appointment
  vacancy : Vacancy.Facts
  qualification : Qualification
  extent : Extent := .unclear
  extentVerified : Evidence := .unknown
  deriving Repr

def Facts.matches (f : Facts) (v : Vacancy.Facts) : Bool :=
  f.appointment.slot.identifies v.slot.gift v.slot.original v.slot.origClause v.slot.group &&
  f.vacancy.slot.identifies v.slot.gift v.slot.original v.slot.origClause v.slot.group &&
    f.vacancy.happened.time == v.happened.time && f.vacancy.happened.occurred == v.happened.occurred &&
    f.vacancy.reason == v.reason && f.vacancy.stage == v.stage && f.vacancy.legallyRelevantLoss == v.legallyRelevantLoss

def Facts.coverage (f : Facts) : Guard :=
  let refs := [substituteId, substitutePriorityId]
  .all [fact "Der Umfang der möglichen Ersatzberufung in der weggefallenen Stellung ist rechtlich bestimmt" f.extentVerified refs,
    match f.extent with
    | .wholeVacantPosition => .top
    | .definedPart id q => .check "Ersatzberufung erfasst einen bezeichneten echten Bruchteil der weggefallenen Stellung"
        (!id.isEmpty && 0 < q && q < 1)
    | .unclear => openBy "Vollständige oder nur teilweise Ersatzberufung ist geklärt" refs
    | .disputed => fact "Umfang der Ersatzberufung ist streitig" .disputed refs]

def Facts.coveredRight (f : Facts) : Guard :=
  let refs := [substituteId, bothReasonsId]
  .all [f.appointment.asSubstitute, f.vacancy.qualified refs,
    if f.matches f.vacancy then .top else openBy "Ersatzberufung ist der konkret weggefallenen ursprünglichen Stellung zugeordnet" refs,
    f.appointment.triggers f.vacancy.reason,
    f.qualification.eligible f.vacancy f.appointment.recipient f.appointment.clause refs,
    f.coverage]

def Facts.wholeRight (f : Facts) : Guard := .all [f.coveredRight, match f.extent with
  | .wholeVacantPosition => .top
  | .definedPart _ _ => .bottom
  | .unclear => openBy "Ersatzberufung erfasst die gesamte weggefallene Stellung" [substitutePriorityId]
  | .disputed => fact "Umfang der Ersatzberufung ist streitig" .disputed [substitutePriorityId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let a := f.appointment
  [emit "2096-testator-appoints-substitute-for-the-described-vacancy" a.recipient
     "Für den bezeichneten Wegfall ist nach der testamentarischen Verfügung eine andere Person als Ersatzerbe eingesetzt."
     [substituteId] a.asSubstitute,
   emit "2096-substitute-qualified-for-this-realized-vacancy" a.recipient
     (match f.extent with
      | .definedPart id q => s!"Die Ersatzberufung erfasst für den tatsächlichen Wegfall den bezeichneten Teil {id} im Verhältnis {q} zur weggefallenen Stellung."
      | .wholeVacantPosition => "Die Ersatzberufung erfasst für den tatsächlichen Wegfall die ganze bezeichnete Stellung."
      | _ => "Geprüft sind die personellen Voraussetzungen und der Wirkungsumfang der Ersatzberufung zu diesem Wegfall.")
     [substituteId] f.coveredRight f.vacancy.happened.time,
   emit "2097-presumptive-appointment-covers-inability-and-unwillingness" a.recipient
     "Die Ersatzberufung erfasst im Zweifel sowohl das rechtliche Nichtkönnen als auch das Nichtwollen des zuerst Berufenen."
     [bothReasonsId] a.bothPresumed,
   emit "2100-successive-heir-designation-needs-its-own-sequence" a.recipient
     "Für die angeordnete nachfolgende Erbfolge sind der ursprüngliche Erbfall und der spätere Nacherbfall nach §§ 2100 ff. zu prüfen."
     [successiveRef, potentialOverlapRef] a.secondarySuccession]

end Substitute

namespace Reciprocal

inductive Pattern where
  | mutuallyAppointed
  | allOthersFor (original : String)
  | unclear | disputed
  deriving Repr

structure Facts where
  vacancy : Vacancy.Facts
  source : Accrual.Source
  clause : String
  pattern : Pattern := .unclear
  arrangementAndTriggerVerified : Evidence := .unknown
  startingPositionsForThisVacancy : Evidence := .unknown
  qualification : List Substitute.Qualification := []
  extent : Substitute.Extent := .unclear
  extentVerified : Evidence := .unknown
  deriving Repr

def Facts.layout (f : Facts) : Option Accrual.Layout := f.source.layout f.vacancy.slot.gift

def Facts.vacated (f : Facts) : Option Accrual.Position := do
  let source ← f.layout
  let slot := f.vacancy.slot
  source.positions.find? fun p => p.person == slot.original && p.appointmentClause == slot.origClause && p.group == slot.group

def Facts.others (f : Facts) : List Accrual.Position :=
  ((f.layout.map (·.positions)).getD []).filter (·.person != f.vacancy.slot.original)

def Facts.sameJointShare (f : Facts) : List Accrual.Position := match f.vacancy.slot.group with
  | some g => f.others.filter (·.group == some g)
  | none => []

def Facts.patternGuard (f : Facts) : Guard := match f.pattern with
  | .mutuallyAppointed => .top
  | .allOthersFor person => .check "Die übrigen sind gerade für den bezeichneten weggefallenen Erben eingesetzt"
      (person == f.vacancy.slot.original)
  | .unclear => openBy "Wechselseitige Ersatzberufung oder Ersatzberufung der übrigen für eine Person ist geklärt" [reciprocalWeightsId]
  | .disputed => fact "Art der Ersatzberufung ist streitig" .disputed [reciprocalWeightsId]

def Facts.presumption (f : Facts) : Guard :=
  let refs := [reciprocalWeightsId]
  let v := f.vacancy
  .all [v.qualified refs, v.slot.gift.inDoubt refs, f.patternGuard,
    .check "Verfügung über die Ersatzberufung der übrigen Erben ist konkret bezeichnet" !f.clause.isEmpty,
    fact "Das geprüfte Muster der Ersatzberufung gilt für den rechtlich qualifizierten konkreten Wegfall"
      f.arrangementAndTriggerVerified refs,
    fact "Die vorliegenden Erbteile sind für diese testamentarische Wegfallkonstellation bestimmt"
      f.startingPositionsForThisVacancy refs,
    match f.layout with
    | none => openBy "Vollständiger personell zugeordneter Quotenbestand ist geprüft" refs
    | some layout =>
      let names := layout.positions.map (·.person)
      .check "Mehrere verschiedene eingesetzte Personen mit positiven Quoten und der maßgebliche Wegfall sind eindeutig zugeordnet"
        (2 ≤ names.length && names.all (!·.isEmpty) && names.eraseDups.length == names.length &&
          layout.positions.all (fun p => 0 < p.quota) && layout.statutoryResidue ≥ 0 && layout.total == 1 && f.vacated.isSome)]

def Facts.right (f : Facts) (p : Accrual.Position) : Guard :=
  let refs := [reciprocalWeightsId, reciprocalPriorityId]
  match f.qualification.filter (·.person == p.person) with
  | [q] => q.eligible f.vacancy p.person f.clause refs
  | [] => openBy s!"Rechtsstellung von {p.person} bei genau dieser Wegfallkonstellation ist geklärt" refs
  | _ => fact s!"Mehrere ungeklärte Befunde zur Rechtsstellung von {p.person} liegen vor" .disputed refs

def Facts.groupPriority (f : Facts) : Guard := match f.pattern with
  | .allOthersFor _ => .bottom
  | .mutuallyAppointed =>
    if f.layout.isSome then .any (f.sameJointShare.map f.right)
      else openBy "Verbleibende Personen des gemeinschaftlichen Erbteils sind vor geprüftem Vorrang bezeichnet" [reciprocalPriorityId]
  | .unclear => openBy "Der Vorrang setzt wechselseitig berufene Ersatzerben innerhalb der gleichen gemeinsamen Quote voraus" [reciprocalPriorityId]
  | .disputed => fact "Wechselseitige Ersatzberufung ist streitig" .disputed [reciprocalPriorityId]

def Facts.selectedCohort (f : Facts) : Option (List Accrual.Position) :=
  if f.groupPriority.established then some f.sameJointShare
  else if f.groupPriority.established false && f.layout.isSome then some f.others
  else none

def Facts.amountExtent (f : Facts) : Option Rat :=
  if f.extentVerified != .yes then none else match f.extent with
    | .wholeVacantPosition => some 1
    | .definedPart id q => if !id.isEmpty && 0 < q && q < 1 then some q else none
    | _ => none

def Facts.extentChecked (f : Facts) : Guard :=
  let refs := [reciprocalWeightsId]
  if f.amountExtent.isSome then
    fact "Anordnung erfasst den rechtlich ausgewiesenen Umfang der weggefallenen Stellung" f.extentVerified refs
  else match f.extent with
    | .disputed => fact "Umfang der Ersatzberufung aus dieser Anordnung ist streitig" .disputed refs
    | _ => gap "Der von der wechselseitigen oder einseitig gruppenbezogenen Ersatzberufung erfasste Umfang ist geklärt" f.extentVerified refs

def Facts.anyCoveredRight (f : Facts) : Guard := .all [f.presumption, f.extentChecked,
  if f.layout.isSome then .any (f.others.map f.right)
  else openBy "Es ist mindestens eine in dieser Konstellation ersatzberufene Position festgestellt"
    [reciprocalWeightsId, reciprocalPriorityId]]

def Facts.calculated (f : Facts) : Guard := .all [f.anyCoveredRight,
  match f.selectedCohort with
  | some cohort => .all (cohort.map fun p => .any [f.right p, .deny (f.right p)])
  | none => openBy "Sämtliche Rechtsstellungen im tatsächlich bevorzugten Personenkreis sind geprüft" [reciprocalWeightsId]]

structure Assignment where
  person : String
  relativeWeight : Rat
  shareOfEstate : Rat
  deriving Repr, DecidableEq

def Assignment.sum (xs : List Assignment) : Rat := xs.foldl (fun sum x => sum + x.shareOfEstate) 0

def Facts.assignments (f : Facts) : Option (List Assignment) := do
  if !f.calculated.established then none else
    let candidates ← f.selectedCohort
    let source ← f.vacated
    let scale ← f.amountExtent
    let eligible := candidates.filter fun p => (f.right p).established
    let sum := eligible.foldl (fun q p => q + p.quota) 0
    some (eligible.map fun p => ⟨p.person, p.quota / sum, p.quota / sum * source.quota * scale⟩)

def Facts.wholeRight (f : Facts) : Guard := .all [f.anyCoveredRight, match f.extent with
  | .wholeVacantPosition => .top
  | .definedPart _ _ => .bottom
  | .unclear => openBy "Berufene Ersatzerben erfassen gemeinsam die gesamte wegfallende Stellung" [substitutePriorityId]
  | .disputed => fact "Der von der Ersatzberufung umfasste Teil ist streitig" .disputed [substitutePriorityId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let scope := f.vacancy.slot.origClause
  let detail := match f.assignments with
    | some parts => "Die Ersatzquoten folgen im erfassten Umfang den bisherigen Anteilen. " ++
        String.intercalate ", " (parts.map (fun p => s!"{p.person} erhält {p.shareOfEstate} am Nachlass")) ++ "."
    | none => "Aufteilung unter den berufenen Ersatzerben hängt vom zugeordneten Quotenbestand und ihrem Rechtsstatus beim Wegfall ab."
  [emit "2098-proportional-substitute-assignments-in-checked-cohort" scope detail
    [reciprocalWeightsId] f.calculated f.vacancy.happened.time,
   emit "2098-reciprocal-joint-share-members-rank-first" scope
     "Bei wechselseitiger Ersatzberufung sind in dieser Wegfallkonstellation zunächst die berechtigten Personen desselben gemeinschaftlichen Erbteils zu berücksichtigen."
     [reciprocalPriorityId] (.all [f.presumption, f.groupPriority]) f.vacancy.happened.time]

end Reciprocal

namespace Priority

inductive Basis where
  | individual (value : Substitute.Facts)
  | coordinated (value : Reciprocal.Facts)
  deriving Repr

def Basis.sameCase (b : Basis) (v : Vacancy.Facts) : Bool := match b with
  | .individual f => f.matches v
  | .coordinated f => f.vacancy.slot.identifies v.slot.gift v.slot.original v.slot.origClause v.slot.group &&
      f.vacancy.happened.time == v.happened.time && f.vacancy.happened.occurred == v.happened.occurred &&
      f.vacancy.reason == v.reason && f.vacancy.stage == v.stage && f.vacancy.legallyRelevantLoss == v.legallyRelevantLoss

def Basis.anyRight (b : Basis) (v : Vacancy.Facts) : Guard :=
  if b.sameCase v then match b with
   | .individual f => f.coveredRight
   | .coordinated f => f.anyCoveredRight
  else openBy "Beleg einer Ersatzberufung ist der geprüften ursprünglichen Einsetzung und genau dem Wegfall zugeordnet" [substitutePriorityId]

def Basis.wholeRight (b : Basis) (v : Vacancy.Facts) : Guard :=
  if b.sameCase v then match b with
   | .individual f => f.wholeRight
   | .coordinated f => f.wholeRight
  else openBy "Beleg einer vollständigen Ersatzberufung gehört zu dieser Wegfallkonstellation" [substitutePriorityId]

structure Facts where
  vacancy : Vacancy.Facts
  candidates : List Basis := []
  allRelevantRoutesReviewed : Evidence := .unknown
  deriving Repr

def Facts.remainingOpen (f : Facts) : Guard :=
  if f.allRelevantRoutesReviewed == .yes then .bottom else
    gap "Einschlägige weitere Ersatzberufungen sind in diesem Ausschnitt vollständig geprüft"
      f.allRelevantRoutesReviewed [substitutePriorityId]

def Facts.knownPriority (f : Facts) : Guard := .all [f.vacancy.qualified [substitutePriorityId],
  .any (f.candidates.map (·.anyRight f.vacancy) ++ [f.remainingOpen])]

def Facts.fullPriority (f : Facts) : Guard := .all [f.vacancy.qualified [substitutePriorityId],
  .any (f.candidates.map (·.wholeRight f.vacancy) ++ [f.remainingOpen])]

def Facts.bridgeValue (f : Facts) : Evidence :=
  if f.fullPriority.established then .yes
  else if (f.vacancy.qualified [substitutePriorityId]).established && f.knownPriority.established false then .no
  else .unknown

private def combine (earlier current : Evidence) : Evidence :=
  match earlier, current with
  | .yes, .no | .no, .yes | .disputed, _ | _, .disputed => .disputed
  | .unknown, e | e, .unknown => e
  | e, _ => e

def Facts.applyToAccrual (f : Facts) (a : Accrual.Facts) : Option Accrual.Facts :=
  if f.vacancy.matchesAccrual a then
    let prior := a.substituteHasPriority.elim .unknown (fun o =>
      if o.will == a.gift.will.id && o.person == a.vacancy.person && o.appointmentClause == a.vacancy.appointmentClause &&
          o.group == a.vacancy.group then o.applies else .unknown)
    let updated := if prior == .no && f.knownPriority.established && !f.fullPriority.established then .disputed
      else combine prior f.bridgeValue
    let order : Accrual.ScopedOrder := ⟨a.gift.will.id, a.vacancy.person, a.vacancy.appointmentClause, a.vacancy.group,
      updated⟩
    some { a with substituteHasPriority := some order }
  else none

def Facts.findings (f : Facts) : List (Branch String) := [
  emit "2099-substitute-right-has-priority-in-proved-scope" f.vacancy.slot.original
    "Das Ersatzerbenrecht geht dem Anwachsungsrecht im nachgewiesenen Umfang vor."
    [substitutePriorityId] f.knownPriority f.vacancy.happened.time,
  emit "2099-complete-substitute-priority-prevents-accrual-of-whole-slot" f.vacancy.slot.original
    "Der Vorrang der Ersatzberufung erfasst die ganze weggefallene Stellung."
    [substitutePriorityId] f.fullPriority f.vacancy.happened.time]

end Priority

namespace Examples

private def gift (id description : String) : Gift :=
  ⟨⟨⟨id, description, 125, .yes⟩, "Testament R", "Karl", .at 20⟩, "Erbeinsetzung A", "Nachlass Karl",
    60, .yes, .yes, .yes, .yes⟩

private def vacancy (id description : String) (reason : Vacancy.Reason := .willNotBeHeir)
    (time : Tick := 79) (group : Option String := none) : Vacancy.Facts :=
  ⟨⟨gift id description, "Alex", "Erbeinsetzung A", group⟩, .at time, reason, .originalAppointmentFallsAway, .yes⟩

private def ordinaryLayout : Accrual.Layout := ⟨[
  ⟨"Alex", "Erbeinsetzung A", none, mkRat 1 2⟩,
  ⟨"Mira", "Erbeinsetzung M", none, mkRat 1 3⟩,
  ⟨"Bea", "Erbeinsetzung B", none, mkRat 1 6⟩], 0⟩

private def jointLayout : Accrual.Layout := ⟨[
  ⟨"Alex", "Erbeinsetzung A", some "Gruppe G", mkRat 2 5⟩,
  ⟨"Mira", "Erbeinsetzung M", some "Gruppe G", mkRat 1 5⟩,
  ⟨"Bea", "Erbeinsetzung B", none, mkRat 2 5⟩], 0⟩

private def order (v : Vacancy.Facts) (e : Evidence) : Accrual.ScopedOrder :=
  ⟨v.slot.gift.will.id, v.slot.original, v.slot.origClause, v.slot.group, e⟩

private def seed (v : Vacancy.Facts) (layout : Accrual.Layout := ordinaryLayout)
    (substitute : Option Accrual.ScopedOrder := none) : Accrual.Facts := {
  gift := v.slot.gift, source := .prechecked v.slot.gift layout .yes, coverage := .exclusivelyTestamentary .yes,
  vacancy := ⟨v.slot.original, v.slot.origClause, v.slot.group,
    (if v.reason == .willNotBeHeir then .renunciation else .other), v.happened, v.legallyRelevantLoss, .yes, .yes⟩,
  testamentaryExclusion := some (order v .no), substituteHasPriority := substitute }

private def burdenCase (id description : String) (kind : AccretedShare.BurdenKind) (role : AccretedShare.Role)
    (obligated : String) : AccretedShare.Facts :=
  let v := vacancy id description
  let origin := seed v ordinaryLayout (some (order v .no))
  ⟨origin, .allRemaining, "Mira", ⟨"Last X", "Nachlass Karl", v.slot.gift.will.id, v.slot.original,
    v.slot.origClause, v.slot.group, "Mira", obligated, role, kind, .yes⟩⟩

private def legacy := burdenCase "T2095-legacy-burden-of-departed-heir-separate"
  "Nach Alex' wirksamer Ausschlagung wächst Mira ein Drittel des Nachlasses an. Ein Vermächtnis beschwerte Alex in der weggefallenen Stellung."
  .legacy .departedHeir "Alex"
private def charge := burdenCase "T2095-charge-on-the-accruing-heir-separate"
  "Mira erhält durch Anwachsung einen weiteren Teil und ist persönlich mit einer zugeordneten Auflage beschwert."
  .charge .accruingHeir "Mira"
private def equalization := burdenCase "T2095-accretion-treated-separately-for-proved-equalization"
  "Für die geprüfte Nachlassverteilung ist eine Ausgleichungsfrage in Miras Stellung vorgeprüft, die ihren bisherigen und ihren angewachsenen Anteil betrifft."
  .equalization .accruingHeir "Mira"
private def otherDebt := burdenCase "T2095-other-debt-does-not-use-special-share-rule"
  "Die ausgewählte Forderung ist eine gewöhnliche Verbindlichkeit. Sie ist weder Vermächtnis noch Auflage noch Ausgleichungspflicht."
  .other .departedHeir "Alex"
private def wrongBurden := burdenCase "T2095-burden-of-unrelated-heir-is-out-of-scope"
  "Die Auflage beschwert Bea, von der weder der geprüfte Anteil stammt noch die konkrete Anwachsung empfangen wird."
  .charge .someoneElse "Bea"
private def accrualNotProved : AccretedShare.Facts := Id.run do
  let v := vacancy "T2095-court-review-of-accretion-not-yet-closed"
    "Die Last ist zugeordnet. Ob ein Ersatzerbenrecht der Anwachsung für die Stellung des Alex vorgeht, ist noch ungeklärt."
  pure { legacy with origin := seed v }

private def qualification (v : Vacancy.Facts) (person : String) : Substitute.Qualification :=
  ⟨person, v.slot.gift.will.id, v.slot.gift.estate, v.slot.original, v.slot.origClause, v.slot.group,
    "Ersatzberufung S", v.happened.time, some v.slot.gift.deathAt, .availableForThisVacancy, .yes, .yes⟩

private def substitute (v : Vacancy.Facts) (trigger : Substitute.Trigger) (recipient : String := "Nora") : Substitute.Facts :=
  ⟨⟨v.slot, "Ersatzberufung S", recipient, .substitute, trigger, .yes, .no⟩,
    v, qualification v recipient, .wholeVacantPosition, .yes⟩

private def directAfter := substitute (vacancy "T2096-named-substitute-for-proved-later-renunciation"
  "Für Alex' ausdrücklich genannten Ausschlagungsfall ist Nora eingesetzt. Alex schlägt wirksam bei t=79 aus. Noras Rechtsstellung betrifft genau diesen späteren Wegfall.") .ifUnwilling
private def directBefore := substitute (vacancy "T2096-replacement-before-death-with-capacity-at-actual-inheritance-opening"
  "Alex fällt bei t=44 aus. Nora wird für diesen Fall eingesetzt. Ihre Erbfähigkeit ist beim tatsächlichen Erbfall bei t=60 geprüft und ihre fortbestehende Stellung diesem Wegfall zugeordnet."
  .cannotBeHeir 44) .ifUnable
private def unableToUnwilling := substitute (vacancy "T2097-inability-wording-presumptively-covers-renunciation"
  "Das Testament nennt Alex' rechtliches Nichtkönnen. Bei verbleibendem Auslegungszweifel und keinem engeren Willen umfasst es auch seine tatsächlich erfolgte Ausschlagung.") .ifUnable
private def unwillingToUnable := substitute (vacancy "T2097-unwillingness-wording-presumptively-covers-inability"
  "Das Testament nennt Alex' Nichtwollen. Alex fällt aus einem belegten rechtlichen Nichtkönnen weg. Die Reichweite der Klausel ist zweifelhaft."
  .cannotBeHeir 43) .ifUnwilling
private def restrictedWill : Substitute.Facts := Id.run do
  let v := vacancy "T2097-actual-testator-intent-restricts-to-named-cause"
    "Der eindeutig festgestellte Wille beschränkt Nora auf Alex' Nichtkönnen. Seine tatsächliche Ausschlagung fällt nicht darunter."
  let ruling := { v.slot.gift with interpretiveDoubt := .no }
  let changed := { v with slot := { v.slot with gift := ruling } }
  let f := substitute changed .ifUnable
  pure { f with appointment := { f.appointment with restrictiveIntentForNamedCase := .yes } }
private def laterStatusNotEnough : Substitute.Facts := Id.run do
  let v := vacancy "T2096-status-only-at-later-observation-does-not-decide-right-at-vacancy"
    "Noras Rechtsstellung wurde für t=108 festgestellt. Es fehlt ein darauf bezogener Nachweis für Alex' Wegfall bei t=79."
  let f := substitute v .ifUnwilling
  pure { f with qualification := { f.qualification with vacancyAt := some 108 } }
private def wrongCapacityDate : Substitute.Facts := Id.run do
  let v := vacancy "T2096-qualification-uses-capacity-at-the-actual-inheritance-opening"
    "Noras Erbfähigkeitsbefund betrifft nur t=79. Der tatsächliche Erbfall war bei t=60 und bleibt für diesen Befund ungeklärt."
  let f := substitute v .ifUnwilling
  pure { f with qualification := { f.qualification with capacityAssessedAtFall := some 79 } }
private def wrongReplacementClause : Substitute.Facts := Id.run do
  let v := vacancy "T2096-right-recipient-and-date-but-wrong-substitution-clause-leaves-status-open"
    "Nora und die Wegfallzeit stimmen. Der positive Rechtsstellungsbefund betrifft eine andere Ersatzklausel."
  let f := substitute v .ifUnwilling
  pure { f with qualification := { f.qualification with replacementClause := "Andere Ersatzberufung" } }
private def assumedSuccession : Substitute.Facts := Id.run do
  let v := vacancy "T2096-2100-subsequent-succession-must-be-reviewed-in-its-own-stage"
    "Alex wurde zunächst Erbe. Die in dieser Klausel ausschließlich als Nacherbschaft eingeordnete Stellung Noras bezieht sich auf ein späteres Ereignis."
    .otherQualifyingVacancy
  let later := { v with stage := .subsequentSuccessionAfterFirstHeir, legallyRelevantLoss := .no }
  let f := substitute later .anyQualifiedVacancy
  pure { f with
    appointment := { f.appointment with role := .successiveHeirOnly },
    qualification := { f.qualification with state := .successiveOnly } }

private def coordinated (id description : String) (layout : Accrual.Layout) (pattern : Reciprocal.Pattern)
    (group : Option String := none) : Reciprocal.Facts :=
  let v := vacancy id description .willNotBeHeir 79 group
  ⟨v, .prechecked v.slot.gift layout .yes, "Ersatzberufung S", pattern, .yes, .yes,
    [qualification v "Mira", qualification v "Bea"], .wholeVacantPosition, .yes⟩
private def otherHeirs := coordinated "T2098-other-heirs-for-one-are-proportionate-without-joint-priority"
  "Nur für Alex sind die übrigen Erben als Ersatzerben eingesetzt. Mira gehört zwar zu derselben gemeinschaftlichen Quote. Die Einsetzung gilt im Verhältnis ihrer Erbteile."
  jointLayout (.allOthersFor "Alex") (some "Gruppe G")
private def reciprocal := coordinated "T2098-reciprocal-joint-share-members-prioritized"
  "Bei Alex' Wegfall sind die anderen wechselseitig als Ersatzerben berufen. Mira gehört zu demselben gemeinschaftlichen Erbteil, Bea zu einer getrennten Position."
  jointLayout .mutuallyAppointed (some "Gruppe G")
private def reciprocalWithoutGroup := coordinated "T2098-reciprocal-separate-shares-preserve-original-ratio"
  "Alle Erben sind ohne gemeinsame Gruppenquote wechselseitig als Ersatz eingesetzt. Bei Alex' Wegfall erhalten Mira und Bea den frei gewordenen Erbteil in ihrem ursprünglichen Verhältnis."
  ordinaryLayout .mutuallyAppointed
private def groupMemberLost : Reciprocal.Facts := Id.run do
  let f := coordinated "T2098-inactive-group-member-no-longer-preempts-outside-replacement"
    "Miras Ersatzberufung ist in der maßgeblichen Wegfallkonstellation bereits untergegangen. Bea bleibt als wechselseitig berufene Ersatzerbin verfügbar."
    jointLayout .mutuallyAppointed (some "Gruppe G")
  pure { f with qualification := [{ qualification f.vacancy "Mira" with state := .lostBeforeTakingPosition },
    qualification f.vacancy "Bea"] }
private def groupMemberOpen : Reciprocal.Facts := Id.run do
  let f := coordinated "T2098-outside-beneficiary-cannot-replace-open-joint-member-priority"
    "Beas Ersatzstellung ist gesichert. Miras Vorrang innerhalb der Gruppe bleibt wegen offener Rechtsstellung ungeklärt."
    jointLayout .mutuallyAppointed (some "Gruppe G")
  pure { f with qualification := [{ qualification f.vacancy "Mira" with state := .unclear }, qualification f.vacancy "Bea"] }

private def fullPriority : Priority.Facts := Id.run do
  let v := vacancy "T2099-effective-substitute-preempts-whole-accrual"
    "Die wirksame Ersatzberufung erfasst Alex' gesamte weggefallene Stellung. Die schon vorhandene potentielle Anwachsungsrechnung wird mit diesem Vorrang neu ausgewertet."
  pure ⟨v, [.individual (substitute v .ifUnwilling)], .yes⟩
private def partialPriority : Priority.Facts := Id.run do
  let v := vacancy "T2099-partial-priority-does-not-decide-whole-accrual"
    "Nora ist nur zur Hälfte der weggefallenen Stellung berufen. Das Modell weist den Vorrang für diesen Teil aus. Die Ganzpositionsrechnung bleibt offen."
  pure ⟨v, [.individual { substitute v .ifUnwilling with extent := .definedPart "Hälfte der Einsetzung A" (mkRat 1 2) }], .yes⟩
private def lostSubstitute : Priority.Facts := Id.run do
  let v := vacancy "T2099-no-priority-from-definitely-unavailable-substitute"
    "Die als Ersatzerbin bezeichnete Nora ist im fraglichen Zeitpunkt ausdrücklich nicht mehr berufbar. Die rechtlich geprüfte Akte schließt weitere Ersatzerben aus."
  let nominee := substitute v .ifUnwilling
  pure ⟨v, [.individual { nominee with qualification := { nominee.qualification with state := .lostBeforeTakingPosition } }], .yes⟩
private def unknownSubstitute : Priority.Facts := Id.run do
  let v := vacancy "T2099-unknown-status-does-not-allow-unchecked-accrual"
    "Die Ersatzklausel ist einschlägig. Noras Rechtsstellung zu genau diesem Wegfall ist ungeklärt."
  let nominee := substitute v .ifUnwilling
  pure ⟨v, [.individual { nominee with qualification := { nominee.qualification with state := .unclear } }], .yes⟩
private def coordinatedPriority : Priority.Facts := Id.run do
  let f := coordinated "T2099-coordinated-substitutes-preempt-accrual-even-while-ranking-open"
    "Im geprüften gemeinschaftlichen Erbteil ist der Vorrang unter den Ersatzerben noch offen. Mindestens eine in Frage kommende Ersatzberufung zur ganzen Stelle ist materiell belegt."
    jointLayout .mutuallyAppointed (some "Gruppe G")
  let f := { f with qualification := [{ qualification f.vacancy "Mira" with state := .unclear }, qualification f.vacancy "Bea"] }
  pure ⟨f.vacancy, [.coordinated f], .yes⟩
private def mismatch : Priority.Facts := Id.run do
  let v := vacancy "T2099-other-clause-cannot-preempt-selected-accrual"
    "Noras Ersatzberufung betrifft einen anderen ursprünglich berufenen Verfügungsausschnitt. Der Befund kann für die erfasste Anwachsung nicht übernommen werden."
  let nominee := substitute { v with slot := { v.slot with origClause := "Andere Klausel" } } .ifUnwilling
  pure ⟨v, [.individual nominee], .yes⟩

private def applied (f : Priority.Facts) (layout : Accrual.Layout := ordinaryLayout) : Option Accrual.Facts :=
  f.applyToAccrual (seed f.vacancy layout)

def cases : List PackageCase :=
  [legacy, charge, equalization, otherDebt, wrongBurden, accrualNotProved].map (fun f =>
    f.origin.gift.will.review.toCase [f.finding]
      ["Der besondere Erbteil wird auf die nachgewiesene Anwachsung und die erfasste Last bezogen. Höhe und Erfüllung der Last werden eigenständig geprüft."]) ++
  [directAfter, directBefore, unableToUnwilling, unwillingToUnable, restrictedWill, laterStatusNotEnough, wrongCapacityDate, wrongReplacementClause,
    assumedSuccession].map (fun f => f.vacancy.slot.gift.will.review.toCase f.findings
      ["Die Rechtsstellung für den konkreten Wegfall und die Erbfähigkeit beim tatsächlichen Erbfall werden datiert belegt."]) ++
  [otherHeirs, reciprocal, reciprocalWithoutGroup, groupMemberLost, groupMemberOpen].map (fun f =>
    f.vacancy.slot.gift.will.review.toCase f.findings
      ["Die Ersatzanteile werden mit exakten Brüchen aus dem rechtlich maßgeblichen Ausgangsbestand berechnet."]) ++
  [(fullPriority, ordinaryLayout), (partialPriority, ordinaryLayout), (lostSubstitute, ordinaryLayout),
    (unknownSubstitute, ordinaryLayout), (coordinatedPriority, jointLayout), (mismatch, ordinaryLayout)].map (fun (f, layout) =>
      f.vacancy.slot.gift.will.review.toCase (f.findings ++ (applied f layout).elim [] Accrual.Facts.findings)
        ["Vorrang und Anwachsung betreffen dieselbe weggefallene Stellung. Eine Teildeckung wird nur in ihrem belegten Umfang ausgewiesen."])

end Examples

private def supports (bs : List (Branch String)) (id : String) : Bool := bs.any fun b => b.id == id && b.guard.established
private def refutes (bs : List (Branch String)) (id : String) : Bool := bs.any fun b => b.id == id && b.guard.established false
private def unsettled (bs : List (Branch String)) (id : String) : Bool :=
  bs.any fun b => b.id == id && !b.guard.established && !b.guard.established false

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem accretedShareIsSeparateOnlyForTheReviewedBurden :
    legacy.specialShare.established = true ∧
    charge.specialShare.established = true ∧
    equalization.specialShare.established = true ∧
    (legacy.accretion.map (·.increment)) = some (mkRat 1 3) ∧
    (legacy.accretion.map (·.previous)) = some (mkRat 1 3) ∧
    otherDebt.specialShare.established false = true ∧ wrongBurden.specialShare.established false = true ∧
    unsettled [accrualNotProved.finding] "2095-accreted-fraction-treated-as-separate-share-for-this-burden" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem substitutePositionRequiresTheActualVacancyAndItsOwnLegalCapacity :
    directAfter.coveredRight.established = true ∧ directAfter.vacancy.happened.time = some 79 ∧
    directBefore.coveredRight.established = true ∧ directBefore.vacancy.happened.time = some 44 ∧
    directBefore.qualification.capacityAssessedAtFall = some 60 ∧
    unsettled laterStatusNotEnough.findings "2096-substitute-qualified-for-this-realized-vacancy" = true ∧
    unsettled wrongCapacityDate.findings "2096-substitute-qualified-for-this-realized-vacancy" = true ∧
    unsettled wrongReplacementClause.findings "2096-substitute-qualified-for-this-realized-vacancy" = true ∧
    supports assumedSuccession.findings "2100-successive-heir-designation-needs-its-own-sequence" = true ∧
    refutes assumedSuccession.findings "2096-substitute-qualified-for-this-realized-vacancy" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem doubtMakesBothVacancyReasonsEligibleButClearIntentRestricts :
    supports unableToUnwilling.findings "2097-presumptive-appointment-covers-inability-and-unwillingness" = true ∧
    unableToUnwilling.coveredRight.established = true ∧
    supports unwillingToUnable.findings "2097-presumptive-appointment-covers-inability-and-unwillingness" = true ∧
    unwillingToUnable.coveredRight.established = true ∧
    restrictedWill.appointment.asSubstitute.established = true ∧ restrictedWill.coveredRight.established false = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem proportionalSubstitutionKeepsReciprocityAndJointPriorityDistinct :
    otherHeirs.assignments = some [⟨"Mira", mkRat 1 3, mkRat 2 15⟩, ⟨"Bea", mkRat 2 3, mkRat 4 15⟩] ∧
    reciprocal.assignments = some [⟨"Mira", 1, mkRat 2 5⟩] ∧
    supports reciprocal.findings "2098-reciprocal-joint-share-members-rank-first" = true ∧
    refutes otherHeirs.findings "2098-reciprocal-joint-share-members-rank-first" = true ∧
    reciprocalWithoutGroup.assignments = some [⟨"Mira", mkRat 2 3, mkRat 1 3⟩, ⟨"Bea", mkRat 1 3, mkRat 1 6⟩] ∧
    (reciprocalWithoutGroup.assignments.map Reciprocal.Assignment.sum) = some (mkRat 1 2) ∧
    groupMemberLost.assignments = some [⟨"Bea", 1, mkRat 2 5⟩] ∧
    groupMemberOpen.assignments = none ∧ groupMemberOpen.anyCoveredRight.established = true := by decide

theorem Priority.Facts.bridge_requires_matching_actual_vacancy (f : Priority.Facts) (raw applied : Accrual.Facts)
    (h : f.applyToAccrual raw = some applied) : f.vacancy.matchesAccrual raw = true := by
  unfold Priority.Facts.applyToAccrual at h
  split at h
  · assumption
  · simp at h

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3900000 in
theorem establishedSubstitutePreemptsAccrualAndPartialProofStaysPartial :
    fullPriority.bridgeValue = .yes ∧
    ((applied fullPriority).map (fun raw => (raw.admitted .allRemaining).established false)) = some true ∧
    partialPriority.knownPriority.established = true ∧ partialPriority.fullPriority.established false = true ∧
    partialPriority.bridgeValue = .unknown ∧
    ((applied partialPriority).map (fun raw => (raw.admitted .allRemaining).established)) = some false ∧
    ((partialPriority.applyToAccrual (seed partialPriority.vacancy ordinaryLayout
        (some (order partialPriority.vacancy .no)))).bind (·.substituteHasPriority)).map (·.applies) = some .disputed ∧
    lostSubstitute.bridgeValue = .no ∧ ((applied lostSubstitute).map (fun raw => (raw.admitted .allRemaining).established)) = some true ∧
    unknownSubstitute.bridgeValue = .unknown ∧ mismatch.bridgeValue = .unknown ∧
    coordinatedPriority.bridgeValue = .yes ∧
    ((applied coordinatedPriority jointLayout).map (fun raw => (raw.admitted .fullJointPriority).established false)) = some true ∧
    (fullPriority.applyToAccrual (seed { fullPriority.vacancy with happened := .at 81 })).isNone = true := by decide

def package : Package :=
  ⟨"testamentary-substitution", "BGB §§ 2095–2099 – Angewachsener Erbteil und Ersatzberufung", Examples.cases⟩

end GermanLegalLean.BGB.TestamentarySubstitution
