import GermanLegalLean.Statutes.BGB.TestamentaryLegacyAllocation
import GermanLegalLean.Statutes.BGB.AlternativePerformance

namespace GermanLegalLean.BGB.TestamentaryLegacyChoice

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation
open Std.Internal (Rat mkRat)

private def apportionId := "bgb.2153.1.1.determination-of-what-each-nominee-receives"
private def apportionNoticeId := "bgb.2153.1.2.corresponding-recipients-for-determination"
private def equalPartsId := "bgb.2153.2.1.equal-parts-if-nominee-allocation-impossible"
private def apportionTermId := "bgb.2153.2.2.equal-parts-after-corresponding-judicial-time-limit"
private def alternativeId := "bgb.2154.1.1.alternative-legacy-items-designated"
private def thirdNoticeId := "bgb.2154.1.2.third-party-chooses-by-declaration-to-bearer"
private def transferId := "bgb.2154.2.1.choice-transfers-to-bearer-if-third-party-cannot-choose"
private def transferTermId := "bgb.2154.2.2.choice-transfers-after-corresponding-judicial-time-limit"
private def genusId := "bgb.2155.1.1.genus-item-suited-to-legatees-circumstances"
private def genusChoiceId := "bgb.2155.2.1.legatee-or-third-party-subject-to-2154-choice-rules"
private def evidentMismatchId := "bgb.2155.3.1.manifest-mismatch-restores-ordinary-genus-performance"
private def inabilityRef := "bgb.2151.3.1.joint-creditors-when-designated-decider-cannot-determine"
private def limitRef := "bgb.2151.3.2.joint-creditors-on-expiry-of-court-deadline"
private def bearerNoticeRef := "bgb.2151.2.1.burdened-person-declares-to-selected-legatee"
private def thirdNoticeRef := "bgb.2151.2.1.third-person-declares-to-burdened-person"
private def restrictedDelegationRef := "bgb.2065.2.1.third-party-cannot-determine-benefit-object"
private def defaultChooserRef := "bgb.262.1.debtors-choice-in-doubt"
private def partyNoticeRef := "bgb.263.1.1.choice-declared-to-other-party"
private def oneItemRef := "bgb.263.2.1.chosen-performance-alone-owed-from-beginning"
private def receiptRef := "bgb.130.1.1.absence-and-receipt"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def gap (label : String) (refs : List String) (evidence : Evidence := .unknown) : Guard :=
  fact label (if evidence == .disputed then .disputed else .unknown) refs

private def knownExclusion (g : Guard) (label : String) (refs : List String) : Guard :=
  if g.established then .deny g
  else gap label refs (if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown)

private def emitted (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs, subject, outcome, g, if g.established then time else none⟩

private def peopleOrItems (names : List String) (minCount : Nat) (refs : List String) : Guard := .all [
  .check "Erforderliche Anzahl verschiedener Bezeichnungen ist erreicht"
    (minCount ≤ names.eraseDups.length && names.all (!·.isEmpty)),
  if names.length == names.eraseDups.length then .top else
    fact "Dieselbe Bezeichnung kommt mehrfach in einer als eindeutig geführten Liste vor" .disputed refs]

inductive Kind where
  | shares | items | genus | purpose
  deriving BEq, Repr

structure MatterKey where
  legacy : ScopeKey
  task : String
  kind : Kind
  deriving BEq, Repr

structure Matter where
  burden : Burden.Facts
  task : String
  kind : Kind
  deriving Repr

def Matter.scope (m : Matter) : Scope := m.burden.legacy.scope

def Matter.key (m : Matter) : MatterKey := ⟨m.scope.key, m.task, m.kind⟩

def Matter.guard (m : Matter) (kind : Kind) : Guard := .all [
  m.burden.burdened, .check "Die konkrete Bestimmungsaufgabe gehört zu diesem Vermächtnis und Regelungstyp"
    (!m.task.isEmpty && m.kind == kind)]

structure Assignment where
  matter : MatterKey
  appointed : String
  decision : String
  attributedToTestator : Evidence := .unknown
  deriving Repr

def Assignment.guard (a : Assignment) (m : Matter) (chooser : String) (refs : List String) : Guard :=
  if a.matter != m.key then gap "Auslegungsbefund betrifft dieselbe testamentarische Bestimmungsaufgabe" refs
  else .all [.check "Die Bezeichnung gehört zur tatsächlichen Auswahlperson und zum konkreten testamentarischen Befund"
      (!chooser.isEmpty && a.appointed == chooser && !a.decision.isEmpty),
    fact "Der Erblasser hat dieser Person die bezeichnete, sachlich begrenzte Wahl oder Bestimmung zugewiesen"
      a.attributedToTestator refs]

structure Notice where
  matter : MatterKey
  id : String
  actor : String
  recipient : String
  declared : Observed := {}
  legalDeclarationOfThisDecision : Evidence := .unknown
  actorAuthorizedAtDispatch : Evidence := .unknown
  receipt : Selection.ReceiptProof := .unclear
  deriving Repr

def Notice.stamp (n : Notice) (m : Matter) : Option Stamp :=
  match n.receipt with
  | .checked id who stamp =>
    if id == n.id && who == n.recipient then some stamp else none
  | .calculated c =>
    if c.id == m.scope.key.caseId && c.asOf == m.scope.asOf && some c.madeAt == n.declared.time then
      c.toStamp? n.id n.recipient
    else none
  | _ => none

def Notice.declaration (n : Notice) (m : Matter) (actor recipient : String) (refs : List String) : Guard :=
  .all [.check "Erklärungsakte gehört zu derselben Aufgabe, zur konkreten Auswahlperson und zum richtigen Empfänger"
      (n.matter == m.key && n.actor == actor && !actor.isEmpty && n.recipient == recipient &&
        !recipient.isEmpty && !n.id.isEmpty),
    n.declared.byTime s!"Datum der Abgabe von {n.id} durch {actor} an {recipient}" m.scope.asOf refs,
    match n.declared.time with
    | some t => .check "Erklärung ist frühestens beim ursprünglichen Erbfall abgegeben" (m.scope.key.fall ≤ t)
    | none => gap "Zeitlich zugeordnete Abgabe dieser Erklärung ist festgestellt" refs,
    fact "Erklärung verkörpert gerade die bezeichnete Bestimmung für diesen Vermächtnisausschnitt"
      n.legalDeclarationOfThisDecision refs,
    fact "Die ausübende Person war für genau diesen Akt bei Abgabe befugt" n.actorAuthorizedAtDispatch refs]

def Notice.effective (n : Notice) (m : Matter) (actor recipient : String) (refs : List String)
    (considerPending : Bool := false) : Guard := .all [
  n.declaration m actor recipient refs,
  match n.stamp m with
  | some s => .all [
    .check "Zugangsbeleg gehört zur Abgabe desselben Erklärungsakts" (some s.madeAt == n.declared.time && s.madeAt ≤ s.time),
    if considerPending && m.scope.asOf < s.time then
      gap "Zugang einer möglicherweise zuvor maßgeblichen Erklärung steht am Stichtag noch aus" (receiptRef :: refs)
    else s.guard ("Erklärung " ++ n.id) m.scope.asOf]
  | none => match n.receipt with
    | .expresslyIneffective e => .deny (fact "Diese Erklärung bleibt gegenüber dem maßgeblichen Empfänger rechtlich unwirksam"
        e (receiptRef :: refs))
    | .disputed => fact "Rechtlich qualifizierter Zugang dieser Erklärung ist streitig" .disputed (receiptRef :: refs)
    | _ => gap "Für diese Erklärung und diesen Empfänger ist der wirksame Zugang belegt" (receiptRef :: refs)]

structure Completion where
  id : String
  made : Observed := {}
  noticesFullyDescribeThisDecision : Evidence := .unknown
  judicialTiming : Option Selection.DeadlineTiming := none
  deriving Repr

def Completion.guard (c : Completion) (m : Matter) (notices : List Notice) (refs : List String) : Guard := .all [
  .check "Konkrete vollständig betrachtete Bestimmung ist bezeichnet" !c.id.isEmpty,
  c.made.byTime s!"Bestimmung {c.id} ist getroffen" m.scope.asOf refs,
  peopleOrItems (notices.map (·.id)) 1 refs,
  fact "Die Erklärungen geben den vollständigen Inhalt genau dieser Bestimmung wieder"
    c.noticesFullyDescribeThisDecision refs,
  match c.made.time with
  | some madeAt => .all [.check "Bestimmung wurde nach oder bei dem ursprünglichen Erbfall getroffen" (m.scope.key.fall ≤ madeAt),
    .all (notices.map fun n =>
      match n.declared.time with
      | some t => .check "Bestimmung ging der Abgabe der sie enthaltenden Erklärung voraus" (madeAt ≤ t)
      | none => gap "Abgabezeit der einzelnen Erklärung ist festgestellt" refs)]
  | none => gap "Zeitpunkt der getroffenen Bestimmung ist bekannt" refs]

private def latest (times : List (Option Tick)) : Option Tick := (times.mapM id).map (·.foldl max 0)

def Completion.dispatch (notices : List Notice) : Option Tick := latest (notices.map (·.declared.time))

def Completion.reception (m : Matter) (notices : List Notice) : Option Tick :=
  latest (notices.map fun n => (n.stamp m).map (·.time))

private def strictlyBefore (first : Option Tick) (second : Tick) (refs : List String) : Guard :=
  match first with
  | some a => if a == second then gap "Reihenfolge der Ereignisse bei gleicher Zeitmarke ist geklärt" refs
    else .check s!"Maßgebliches Ereignis bei t={a} liegt vor t={second}" (a < second)
  | none => gap "Maßgebliche Ereigniszeit ist bekannt" refs

def Completion.earlierDispatch (notices : List Notice) (t : Tick) (refs : List String) : Guard :=
  strictlyBefore (dispatch notices) t refs

def Completion.timely (c : Completion) (m : Matter) (notices : List Notice) (order : String) (limit : Tick)
    (refs : List String) : Guard :=
  match dispatch notices with
  | none => gap "Abgabe aller für diese Bestimmung untersuchten Erklärungen ist datiert" refs
  | some sent =>
    if limit ≤ sent then .check "Bestimmung ist vor dieser rechtlichen Frist vollständig erklärt worden" false
    else
      match c.judicialTiming with
      | some legal =>
        if legal.order != order || legal.firstExcluded != limit then
          gap "Rechtlicher Erklärungszeitpunkt ist genau der geltenden gerichtlichen Frist zugeordnet" refs
        else
          let between := match reception m notices with
            | some received => .check "Rechtlich maßgebliche Marke liegt zwischen vollständiger Abgabe und Zugang der Bestimmung"
                (sent ≤ legal.legalOccurrence && legal.legalOccurrence ≤ received)
            | none => gap "Für diese Frist maßgebliche Erklärung ist ihren Zugangsereignissen zugeordnet" refs
          .all [fact "Der nach der gerichtlichen Frist maßgebliche Zeitpunkt dieser Bestimmung ist rechtlich geprüft"
              legal.timeSatisfiesSpecificOrder refs, between,
            .check s!"Die maßgebliche Erklärungszeit t={legal.legalOccurrence} wahrt die Grenze t={limit}"
              (legal.legalOccurrence < limit)]
      | none => match reception m notices with
        | some received => if received < limit then .check "Abgabe und Zugang aller nötigen Erklärungen wahren dieselbe Grenze" true
          else gap "Abgabe und Zugang fallen an verschiedene Seiten der Frist. Der maßgebliche Rechtszeitpunkt ist geprüft" refs
        | none => gap "Für die Frist geprüfter Zugang der maßgeblichen Erklärung ist bestimmt" refs

structure Coverage where
  matter : MatterKey
  chooser : String
  through : Tick
  reviewed : Evidence := .unknown
  deriving Repr

def Coverage.guard (c : Coverage) (m : Matter) (who : String) (t : Tick) (refs : List String) : Guard :=
  if c.matter != m.key || c.chooser != who || c.through < t || m.scope.asOf < c.through then
    gap "Vollständige Akte gehört zu genau dieser Person, Aufgabe und dem einschlägigen Zeitraum" refs
  else if c.reviewed == .yes then
    fact "Akte ist vollständig für die maßgebliche Person, Aufgabe und den Zeitraum" .yes refs
  else gap "Akte zur Auswahl oder Frist ist vollständig geprüft" refs c.reviewed

inductive Reviewed (α : Type) where
  | event (value : α)
  | examinedNone (record : Coverage)
  | unknown | disputed
  deriving Repr

structure Failure where
  matter : MatterKey
  detail : Selection.Inability
  deriving Repr

def Failure.guard (r : Failure) (m : Matter) (who : String) (refs : List String) : Guard :=
  let e := r.detail
  if r.matter != m.key || e.key != m.scope.key || e.chooser != who then
    gap "Unvermögen betrifft die benannte Person und genau diese testamentarische Entscheidung" refs
  else .all [.check "Ereignis des Unvermögens ist fest bezeichnet" !e.event.isEmpty,
    e.inability.byTime "Rechtlich maßgebliches Unvermögen ist zeitlich festgestellt" m.scope.asOf refs,
    match e.inability.time with
    | some t => .check "Unvermögen ist frühestens beim Erbfall für die geprüfte Aufgabe relevant" (m.scope.key.fall ≤ t)
    | none => gap "Zeitpunkt des Unvermögens ist bekannt" refs,
    fact "Die Person kann die bezeichnete Auswahl tatsächlich oder rechtlich nicht treffen" e.actuallyCannotDecide refs,
    if e.firstRelevantInabilityInHistory == .yes then .top
    else gap "Erstes rechtlich erhebliches Unvermögen ist im betreffenden Verlauf geprüft" refs e.firstRelevantInabilityInHistory]

structure CourtOrder where
  matter : MatterKey
  detail : Selection.Deadline
  deriving Repr

def CourtOrder.guard (o : CourtOrder) (m : Matter) (who : String) (refs : List String) : Guard :=
  let d := o.detail
  if o.matter != m.key || d.key != m.scope.key || d.chooser != who then
    gap "Die Frist ist derselben Auswahlperson und genau dieser testamentarischen Aufgabe zugeordnet" refs
  else .all [.check "Zuständiges Nachlassgericht, Beteiligter, Antrag und Beschluss sind bezeichnet"
      (!d.court.isEmpty && !d.applicant.isEmpty && !d.application.isEmpty && !d.order.isEmpty),
    d.request.byTime s!"Beteiligter {d.applicant} beantragt Frist zur Bestimmung" m.scope.asOf refs,
    fact "Antrag stammt von einem gesetzlich Beteiligten und bezieht sich auf diese Bestimmung"
      d.standingAndApplicationLegallyQualified refs,
    d.issued.byTime s!"Nachlassgericht setzt im Beschluss {d.order} die Frist" m.scope.asOf refs,
    d.properlyNotified.byTime s!"Die maßgebliche Frist ist {who} rechtlich wirksam bekannt gegeben" m.scope.asOf refs,
    fact "Zuständigkeit und wirksame Fristsetzung für diese Aufgabe sind geprüft" d.probateOrderSetsDeadlineForThisChooser refs,
    match d.request.time, d.issued.time, d.properlyNotified.time with
    | some a, some b, some c => .check "Erbfall, Antrag, Beschluss, Bekanntgabe und Grenze bilden dieselbe rechtliche Folge"
        (m.scope.key.fall ≤ a && a ≤ b && b ≤ c && c < d.firstExcluded)
    | _, _, _ => gap "Antrag, gerichtlicher Beschluss und Bekanntgabe sind vollständig datiert" refs,
    fact s!"Rechtlich ermittelter erster Zeitpunkt nach der Frist ist t={d.firstExcluded}" d.legalTimeLimitVerified refs,
    if d.operativeOrderHistoryVerified == .yes then .top
    else gap "Fortbestand der rechtlich maßgeblichen Frist ist geprüft" refs d.operativeOrderHistoryVerified]

structure Fallback where
  decisionHistory : Option Coverage := none
  inability : Reviewed Failure := .unknown
  deadline : Reviewed CourtOrder := .unknown
  deriving Repr

def Fallback.noneQualifies (f : Fallback) (m : Matter) (chooser : String) (t : Tick)
    (candidates : List (String × Guard)) (refs : List String) : Guard := .all [
  peopleOrItems (candidates.map (·.1)) 0 refs,
  match f.decisionHistory with
  | some record => record.guard m chooser t refs
  | none => gap "Alle einschlägigen Bestimmungen sind bis zum maßgeblichen Zeitpunkt erhoben" refs,
  .deny (.any (candidates.map (·.2)))]

def Fallback.byInability (f : Fallback) (m : Matter) (chooser : String) (atTime : Tick)
    (earlier : Tick → List (String × Guard)) (refs : List String) : Guard :=
  match f.inability with
  | .event e => match e.detail.inability.time with
    | some t =>
      if atTime < t then knownExclusion (e.guard m chooser refs) "Ob ein früheres Unvermögen bestand, ist geprüft" refs
      else .all [e.guard m chooser refs, f.noneQualifies m chooser t (earlier t) refs]
    | none => gap "Unvermögen und davor wirksam erklärte Bestimmungen sind zeitlich zugeordnet" refs
  | .examinedNone c => knownExclusion (c.guard m chooser atTime refs) "Unvermögen in diesem Verlauf ist vollständig geprüft" refs
  | .unknown => gap "Entscheidungsvermögen der bestimmten Person ist festgestellt" refs
  | .disputed => fact "Rechtlich maßgebliches Unvermögen ist streitig" .disputed refs

def Fallback.byDeadline (f : Fallback) (m : Matter) (chooser : String) (atTime : Tick)
    (timely : String → Tick → List (String × Guard)) (refs : List String) : Guard :=
  match f.deadline with
  | .event d =>
    if atTime < d.detail.firstExcluded then
      knownExclusion (d.guard m chooser refs) "Frühere rechtlich maßgebliche Fristsetzungen sind geprüft" refs
    else .all [d.guard m chooser refs, f.noneQualifies m chooser d.detail.firstExcluded
      (timely d.detail.order d.detail.firstExcluded) refs]
  | .examinedNone c => knownExclusion (c.guard m chooser atTime refs) "Nachlassgerichtliches Verfahren dieser Frist ist geprüft" refs
  | .unknown => gap "Zugeordnete wirksame gerichtliche Fristsetzung und Ablauf sind geprüft" refs
  | .disputed => fact "Gerichtliche Fristsetzung oder Fristablauf sind streitig" .disputed refs

def Fallback.inabilityTime (f : Fallback) : Option Tick :=
  match f.inability with
  | .event e => e.detail.inability.time
  | _ => none

def Fallback.deadlineTime (f : Fallback) : Option Tick :=
  match f.deadline with
  | .event o => some o.detail.firstExcluded
  | _ => none

namespace Apportionment

structure Facts where
  matter : Matter
  appointed : Selection.Actor
  assignment : Assignment
  beneficiaries : List String
  beneficiariesComplete : Evidence := .unknown
  sameBequeathedItem : Evidence := .unknown
  deriving Repr

def Facts.chooser (f : Facts) : String :=
  match f.appointed with
  | .bearer => f.matter.burden.holder
  | .third who => who

def Facts.authorized (f : Facts) : Guard :=
  let refs := [apportionId]
  .all [f.matter.guard .shares, f.assignment.guard f.matter f.chooser refs,
    if f.beneficiariesComplete == .yes then peopleOrItems f.beneficiaries 2 refs
    else gap "Vollständig bezeichneter Kreis der am selben Gegenstand Bedachten ist geprüft" refs f.beneficiariesComplete,
    fact "Derselbe vom Erblasser bestimmte Vermächtnisgegenstand ist insgesamt Gegenstand der Aufteilung"
      f.sameBequeathedItem refs,
    match f.appointed with
    | .bearer => .top
    | .third who => .check "Dritter ist weder der Erblasser noch der Beschwerte"
        (who != f.matter.burden.holder && who != f.matter.scope.key.testator)]

def Facts.addressees (f : Facts) : List String :=
  match f.appointed with
  | .bearer => f.beneficiaries
  | .third _ => [f.matter.burden.holder]

inductive Part where
  | fraction (quota : Rat)
  | item (part : String)
  deriving Repr

def Part.description : Part → String
  | .fraction p => toString p
  | .item name => name

structure Allocation where
  to : String
  part : Part
  deriving Repr

structure Choice where
  matter : MatterKey
  decision : Completion
  distribution : List Allocation
  exactDisjointWholeAssigned : Evidence := .unknown
  notices : List Notice := []
  deriving Repr

def Choice.content (c : Choice) (f : Facts) : Guard :=
  let refs := [apportionId]
  let names := c.distribution.map (·.to)
  let fractions := c.distribution.filterMap fun a => match a.part with
    | .fraction q => some q
    | .item _ => none
  let items := c.distribution.filterMap fun a => match a.part with
    | .item id => some id
    | .fraction _ => none
  if c.matter != f.matter.key then .bottom
  else .all [
    peopleOrItems names 2 refs,
    .check "Jede bedachte Person hat genau einen zugeordneten Teil des bezeichneten Gegenstands"
      (f.beneficiaries.all names.contains && names.all f.beneficiaries.contains),
    fact "Die Teile umfassen rechtlich den ganzen zu verteilenden Gegenstand ohne Überschneidung"
      c.exactDisjointWholeAssigned refs,
    if items.isEmpty then
      .check "Positive Anteile ergeben zusammen den ganzen Gegenstand"
        (fractions.all (fun q => 0 < q) && fractions.foldl (· + ·) 0 == 1)
    else if fractions.isEmpty then peopleOrItems items 2 refs
    else gap "Aufteilung in gleichzeitig benannte Sachstücke und ideelle Bruchteile ist gesondert zu prüfen" refs]

def Choice.effective (c : Choice) (f : Facts) (considerPending : Bool := false) : Guard :=
  let refs := [apportionNoticeId, bearerNoticeRef, thirdNoticeRef]
  let recipients := c.notices.map (·.recipient)
  .all [f.authorized, c.content f, c.decision.guard f.matter c.notices refs,
    .check "Für die vollständige Bestimmung liegt der rechtlich zugehörige Empfängerkreis vor"
      (recipients.length == f.addressees.length && f.addressees.all recipients.contains),
    .all (c.notices.map (fun note => note.effective f.matter f.chooser note.recipient refs considerPending))]

structure Review where
  facts : Facts
  choices : List Choice := []
  review : Fallback := {}
  deriving Repr

def Review.relevantChoices (r : Review) : List Choice := r.choices.filter (·.matter == r.facts.matter.key)

def Review.inability (r : Review) (atTime : Tick) : Guard :=
  let refs := [equalPartsId, inabilityRef]
  .all [r.facts.authorized, r.review.byInability r.facts.matter r.facts.chooser atTime
    (fun t => r.relevantChoices.map fun c =>
      (c.decision.id, .all [c.effective r.facts true, Completion.earlierDispatch c.notices t refs])) refs]

def Review.expiry (r : Review) (atTime : Tick) : Guard :=
  let refs := [apportionTermId, limitRef]
  .all [r.facts.authorized, r.review.byDeadline r.facts.matter r.facts.chooser atTime
    (fun order t => r.relevantChoices.map fun c =>
      (c.decision.id, .all [c.effective r.facts true, c.decision.timely r.facts.matter c.notices order t refs])) refs]

def Review.equalParts (r : Review) : Guard :=
  let t := r.facts.matter.scope.asOf
  .any [r.inability t, r.expiry t]

def Review.statutoryShares (r : Review) : Option (List (String × Rat)) :=
  if r.equalParts.established then
    let names := r.facts.beneficiaries
    some (names.map (fun who => (who, mkRat 1 names.length)))
  else none

def Review.operates (r : Review) (c : Choice) : Guard :=
  let m := r.facts.matter
  let refs := [apportionNoticeId, equalPartsId, apportionTermId]
  .all [c.effective r.facts,
    .check "Die konkret ausgewertete Bestimmung findet sich in derselben Akte"
      (r.relevantChoices.any (·.decision.id == c.decision.id)),
    match Completion.reception m c.notices with
    | some t => .all [.deny (.any [r.inability t, r.expiry t]),
      r.review.noneQualifies m r.facts.chooser t
        (r.relevantChoices.filterMap fun other =>
          if other.decision.id == c.decision.id then none
          else some (other.decision.id, .all [other.effective r.facts,
            strictlyBefore (Completion.reception m other.notices) t refs])) refs]
    | none => gap "Vollständig wirksame Bestimmung ist zeitlich gesichert" refs]

def Review.findings (r : Review) : List (Branch String) :=
  let m := r.facts.matter
  let s := m.scope.subject
  let t := m.scope.asOf
  let refs := [apportionNoticeId, apportionId, bearerNoticeRef, thirdNoticeRef, restrictedDelegationRef]
  let statutoryRefs := (if (r.inability t).established then [equalPartsId] else []) ++
    (if (r.expiry t).established then [apportionTermId] else [])
  [emitted "2153-apportionment-authorized" s
      "Die bezeichnete Person darf festlegen, welchen Teil des bezeichneten Gegenstands jede bedachte Person erhält."
      [apportionId, restrictedDelegationRef] r.facts.authorized,
    emitted "2153-equal-parts-upon-inability" s
      "Die festgestellte Unmöglichkeit der Bestimmung begründet die Berechtigung der Bedachten zu gleichen Teilen."
      [equalPartsId, inabilityRef] (r.inability t) r.review.inabilityTime,
    emitted "2153-equal-parts-upon-expiry" s
      "Die wirksam gesetzte Frist ist ohne rechtzeitige Bestimmung verstrichen. Die Bedachten sind zu gleichen Teilen berechtigt."
      [apportionTermId, limitRef] (r.expiry t) r.review.deadlineTime] ++
    (r.statutoryShares.getD []).map (fun (who, share) =>
      emitted "2153-statutory-equal-share" (s ++ " · " ++ who)
        s!"Der gesetzliche Anteil am bezeichneten Vermächtnisgegenstand beträgt {share}."
        statutoryRefs r.equalParts) ++
    r.relevantChoices.flatMap fun c =>
      let atTime := Completion.reception m c.notices
      [emitted "2153-full-allocation-explained-to-statutory-recipients" (s ++ " · " ++ c.decision.id)
        "Alle zur vollständigen Aufteilung erforderlichen Erklärungen haben die gesetzlichen Empfänger erreicht."
        refs (c.effective r.facts) atTime] ++
      c.distribution.map fun entry =>
        emitted "2153-part-under-effective-determination" (s ++ " · " ++ entry.to)
          s!"Die Bestimmung weist dieser Person den bezeichneten Teil {entry.part.description} zu."
          refs (r.operates c) atTime

end Apportionment

namespace ObjectChoice

open AlternativePerformance (AlternativeCase OptionItem Side ChoiceNotice)

inductive Holder where
  | bearer | legatee | third (person : String)
  deriving BEq, Repr

inductive Authority where
  | assigned (role : Holder) (record : Assignment)
  | noSpecialDesignation (matter : MatterKey) (legalReviewComplete : Evidence)
  | unknown | disputed
  deriving Repr

inductive Subject where
  | alternatives (items : List OptionItem) (complete exclusivelyOne : Evidence)
  | genus (genusName : String) (onlyGenericSpecification : Evidence)
  | unknown | disputed
  deriving Repr

structure OrdinaryLaw where
  matter : MatterKey
  obligation : AlternativeCase
  isTheLegacyDebt : Evidence := .unknown
  appliesInThisScope : Evidence := .unknown
  deriving Repr

structure Facts where
  matter : Matter
  legatee : String
  subject : Subject
  designated : Authority := .unknown
  ordinaryLaw : Option OrdinaryLaw := none
  legateeLegallyEstablished : Evidence := .unknown
  deriving Repr

def Facts.actor (f : Facts) : Holder → String
  | .bearer => f.matter.burden.holder
  | .legatee => f.legatee
  | .third person => person

def Facts.items (f : Facts) : List OptionItem :=
  match f.subject with | .alternatives items .. => items | _ => []

def Facts.design (f : Facts) (kind : Kind) : Guard :=
  let refs := [if kind == .items then alternativeId else genusId]
  .all [f.matter.guard kind,
    .check "Bestimmter Bedachter und bestimmter Beschwerter stehen sich in dieser Vermächtnisfrage gegenüber"
      (!f.legatee.isEmpty && f.legatee != f.matter.burden.holder),
    fact "Erblasser hat genau diese Person mit dem Gegenstand oder der so bestimmten Leistung bedacht"
      f.legateeLegallyEstablished refs,
    match f.subject with
    | .alternatives items complete onlyOne =>
      .all [.check "Bezeichneter Tatbestand betrifft das Wahlvermächtnis" (kind == .items),
        fact "Der Bedachte soll nur einen der bezeichneten Gegenstände erhalten" onlyOne refs,
        if complete != .yes then gap "Die Gegenstände des ausschließlichen Wahlvermächtnisses bilden eine vollständige Liste" refs complete
        else .all [peopleOrItems (items.map (·.id)) 2 refs, peopleOrItems (items.map (·.performance)) 2 refs]]
    | .genus name generic =>
      .all [.check "Sonst unbestimmte Sache ist durch eine bezeichnete Gattung festgelegt" (kind == .genus && !name.isEmpty),
        fact s!"Erblasser hat die Sache nur nach der Gattung {name} bestimmt" generic refs]
    | .unknown => gap "Ob ein Wahl- oder Gattungsvermächtnis vorliegt, ist für diese Sache rechtlich bestimmt" refs
    | .disputed => fact "Einordnung der Bestimmung von Gegenstand oder Leistung ist streitig" .disputed refs]

def Facts.noSpecial (f : Facts) (refs : List String) : Guard :=
  match f.designated with
  | .noSpecialDesignation key verified =>
    if key != f.matter.key then gap "Erblasseranordnung ist zur selben Bestimmungsaufgabe vollständig geprüft" refs
    else if verified == .yes then
      fact "Die Auslegung hat keine besondere Bestimmungszuweisung für diese Sache ergeben" .yes refs
    else gap "Die Auslegung erfasst mögliche besondere Bestimmungszuweisungen vollständig" refs verified
  | .assigned role a => knownExclusion (a.guard f.matter (f.actor role) refs)
      "Abweichende Zuweisung des Erblassers ist vollständig festgestellt" refs
  | .unknown => gap "Ob der Erblasser die konkrete Bestimmung ausdrücklich zugewiesen hat, ist geprüft" refs
  | .disputed => fact "Zuweisung der Bestimmung ist streitig" .disputed refs

def Facts.assigned (f : Facts) (role : Holder) : Guard :=
  let m := f.matter
  let refs := if m.kind == .items then [alternativeId, thirdNoticeId] else [genusChoiceId, thirdNoticeId]
  .all [f.design m.kind,
    match role with
    | .bearer => .check "Beschwerter als ursprüngliche Auswahlperson ist im Wahlvermächtnis geprüft" (m.kind == .items)
    | .legatee => .top
    | .third person => .check "Der bestellte Dritte ist verschieden von Erblasser, Beschwertem und Bedachtem"
        (!person.isEmpty && person != m.scope.key.testator && person != f.matter.burden.holder && person != f.legatee),
    match f.designated with
    | .assigned actual a => .all [a.guard m (f.actor actual) refs,
        .check "Vorgegebene überprüfte Auswahlrolle stimmt mit der Erblasseranordnung überein" (role == actual)]
    | .noSpecialDesignation .. => knownExclusion (f.noSpecial refs) "Eine besondere Bestimmungszuweisung ist geprüft" refs
    | .unknown => gap "Für diesen ausgewiesenen Ausschnitt ist bestimmt, wer wählen soll" refs
    | .disputed => fact "Auswahlbefugnis ist für diese Sache streitig" .disputed refs]

def Facts.delegatedRole (f : Facts) : Option Holder :=
  match f.designated with
  | .assigned (.third who) _ => some (.third who)
  | .assigned .legatee _ => if f.matter.kind == .genus then some .legatee else none
  | _ => none

def Facts.relatedOrdinary (f : Facts) (r : OrdinaryLaw) : Guard :=
  let refs := [defaultChooserRef, partyNoticeRef, oneItemRef]
  let c := r.obligation.case
  .all [f.design .items, .check "Wahlschuldakte gehört zur selben Bestimmung, Leistung und denselben Personen"
      (r.matter == f.matter.key && c.key.subject == f.matter.scope.benefit &&
        c.key.debtor == f.matter.burden.holder && c.key.creditor == f.legatee &&
        c.asOf == f.matter.scope.asOf && f.matter.scope.key.fall ≤ c.created.atTime &&
        r.obligation.options == f.items),
    fact "Der bereits identifizierte Leistungsanspruch ist die Wahlschuld aus diesem Vermächtnis" r.isTheLegacyDebt refs,
    fact "Die allgemeinen Wahlvorschriften sind für genau diese Wahl neben der Sonderregel anwendbar"
      r.appliesInThisScope refs,
    r.obligation.scope defaultChooserRef]

def Facts.defaultBearer (f : Facts) : Guard :=
  let refs := [alternativeId, defaultChooserRef]
  .all [f.design .items, f.noSpecial refs,
    match f.ordinaryLaw with
    | some r => .all [f.relatedOrdinary r, (AlternativePerformance.defaultChoiceRule r.obligation).guard]
    | none => gap "Gesetzlicher Zweifel und Anwendbarkeit der allgemeinen Regel für dieselbe Wahlschuld sind geprüft" refs]

def Facts.initial (f : Facts) (role : Holder) : Guard :=
  match role with
  | .bearer => .any [f.assigned .bearer, f.defaultBearer]
  | role => f.assigned role

def Facts.recipient (f : Facts) : Holder → String
  | .bearer => f.legatee
  | .legatee | .third _ => f.matter.burden.holder

structure Choice where
  matter : MatterKey
  decision : Completion
  role : Holder
  chosen : String
  availableForThisChoice : Evidence := .unknown
  belongsToThisGenus : Evidence := .unknown
  notice : Notice
  deriving Repr

def Choice.selectedItem (c : Choice) (f : Facts) (refs : List String) : Guard :=
  if c.matter != f.matter.key then .bottom
  else .all [.check "Gewählter Gegenstand ist individuell bezeichnet" !c.chosen.isEmpty,
    fact "Die bezeichnete Sache steht für diese Bestimmung rechtlich zur Wahl" c.availableForThisChoice refs,
    match f.subject with
    | .alternatives items complete _ =>
      if items.any (·.id == c.chosen) then .top
      else fact "Gewählte Sache ist eine der testamentarisch bestimmten Alternativen" (absentEvidence complete) refs
    | .genus name _ => fact s!"Gewählte Sache gehört rechtlich und tatsächlich zur Gattung {name}"
        c.belongsToThisGenus refs
    | .unknown => gap "Massgebliche Gegenstandsgruppe ist ermittelt" refs
    | .disputed => fact "Massgebliche Gegenstandsgruppe ist streitig" .disputed refs]

def Choice.declared (c : Choice) (f : Facts) (authority : Guard) (considerPending : Bool := false) : Guard :=
  let refs := if f.matter.kind == .genus then [genusChoiceId, thirdNoticeId, receiptRef]
    else match c.role with | .third _ => [thirdNoticeId, receiptRef] | _ => [partyNoticeRef, receiptRef]
  .all [authority, c.selectedItem f refs, c.decision.guard f.matter [c.notice] refs,
    c.notice.effective f.matter (f.actor c.role) (f.recipient c.role) refs considerPending]

structure Review where
  facts : Facts
  choices : List Choice := []
  lapse : Fallback := {}
  effectiveChoiceHistory : List Coverage := []
  deriving Repr

def Review.relevant (r : Review) : List Choice :=
  r.choices.filter (·.matter == r.facts.matter.key)

def Review.transferByInability (r : Review) (t : Tick) : Guard :=
  let refs := [if r.facts.matter.kind == .genus then genusChoiceId else transferId]
  let f := r.facts
  match f.delegatedRole with
  | none => match f.designated with
    | .assigned _ _ | .noSpecialDesignation .. => .bottom
    | .unknown => gap "Ob eine übertragene besondere Wahlbefugnis besteht, ist geprüft" refs
    | .disputed => fact "Zuordnung der überlassenen Wahlbefugnis ist streitig" .disputed refs
  | some role =>
    let authority := f.assigned role
    .all [authority, r.lapse.byInability f.matter (f.actor role) t (fun atTime =>
      (r.relevant.filter (·.role == role)).map (fun c =>
        (c.decision.id, .all [c.declared f authority true,
          Completion.earlierDispatch [c.notice] atTime refs]))) refs]

def Review.transferByExpiry (r : Review) (t : Tick) : Guard :=
  let f := r.facts
  let refs := [if f.matter.kind == .genus then genusChoiceId else transferTermId, limitRef]
  match f.delegatedRole with
  | none => match f.designated with
    | .assigned _ _ | .noSpecialDesignation .. => .bottom
    | .unknown => gap "Ob eine übertragene Bestimmungsbefugnis besteht, ist geprüft" refs
    | .disputed => fact "Zuweisung der für Fristsetzung maßgeblichen Wahlbefugnis ist streitig" .disputed refs
  | some role =>
    let authority := f.assigned role
    .all [authority, r.lapse.byDeadline f.matter (f.actor role) t (fun order atTime =>
      (r.relevant.filter (·.role == role)).map (fun c =>
        (c.decision.id, .all [c.declared f authority true,
          c.decision.timely f.matter [c.notice] order atTime refs]))) refs]

def Review.transferAt (r : Review) (t : Tick) : Guard :=
  .any [r.transferByInability t, r.transferByExpiry t]

def Review.newBearerAt (r : Review) (c : Choice) (refs : List String) : Guard :=
  .all [.check "Für den Übergang auf den Beschwerten wird dessen konkrete Wahlerklärung geprüft" (c.role == .bearer),
    match c.notice.declared.time with
    | some t => r.transferAt t
    | none => gap "Zeitpunkt der Wahlausübung und früherer Wechsel der Befugnis sind abgeglichen" refs]

def Review.competentFor (r : Review) (c : Choice) : Guard :=
  let f := r.facts
  let refs := [thirdNoticeId, partyNoticeRef, transferId]
  let original := f.initial c.role
  if c.role == .bearer then .any [original, r.newBearerAt c refs]
  else
    match f.delegatedRole with
    | some role => if role == c.role then .all [original, match (c.notice.stamp f.matter).map (·.time) with
        | some t => .deny (r.transferAt t)
        | none => gap "Wirksamkeitszeit dieser Wahl mit dem möglichen Übergang ist bestimmt" refs]
      else original
    | none => original

def Review.selected (r : Review) (c : Choice) : Guard :=
  let f := r.facts
  let m := f.matter
  let refs := [thirdNoticeId, partyNoticeRef]
  .all [c.declared f (r.competentFor c),
    .check "Wahl gehört als individuell bezeichnete Entscheidung zur erhobenen Akte"
      (r.relevant.any (fun recorded => recorded.decision.id == c.decision.id &&
        recorded.notice.id == c.notice.id && recorded.chosen == c.chosen && recorded.role == c.role)),
    match (c.notice.stamp m).map (·.time) with
    | some t =>
      let choices := r.relevant.filter (fun there => there.decision.id != c.decision.id && there.chosen != c.chosen)
      let earlier := choices.map (fun other =>
        (other.decision.id, .all [other.declared f (r.competentFor other),
          strictlyBefore ((other.notice.stamp m).map (·.time)) t refs]))
      .all [peopleOrItems (r.relevant.map (·.decision.id)) 0 refs,
        .any ((r.effectiveChoiceHistory.filter (·.chooser == f.actor c.role)).map
          (·.guard m (f.actor c.role) t refs) ++
          [gap "Rechtlich einschlägige Erklärungsakte dieser Auswahlperson bis zu dieser Wahl ist vollständig erhoben" refs]),
        .deny (.any (earlier.map (·.2)))]
    | none => gap "Rechtlich maßgebliche Wirksamkeitszeit der Auswahl ist festgestellt" refs]

/-- Der Weg über § 263 Abs. 2 verlangt einen selbständig zugeordneten Wahlanspruch
    und eine Erklärung des zu diesem Zeitpunkt wahlberechtigten Beschwerten oder Bedachten. -/
def Review.exclusiveFromOrigin (r : Review) (c : Choice) : Guard :=
  let f := r.facts
  let m := f.matter
  let refs := [alternativeId, oneItemRef]
  match c.role with
  | .third _ => .bottom
  | role =>
    let side : Side := if role == .bearer then .debtor else .creditor
    .all [r.selected c, match f.ordinaryLaw, c.notice.stamp m with
      | some ordinary, some stamp =>
        let active := {ordinary.obligation with chooser := .assigned side .yes}
        let notice : ChoiceNotice := ⟨active.case.key, c.notice.actor, c.notice.recipient, c.chosen,
          ⟨c.notice.id, stamp.time, stamp.access⟩, c.availableForThisChoice⟩
        .all [f.relatedOrdinary ordinary, notice.effective active side m.scope.asOf]
      | _, _ => gap "Anwendbare Regel für dieselbe Wahlschuld und der maßgebliche Erklärungszugang sind ermittelt" refs]

def Review.itemFindings (r : Review) : List (Branch String) :=
  let f := r.facts
  let m := f.matter
  let assessment := m.scope.asOf
  let subject := m.scope.subject
  [emitted "2154-single-item-from-closed-testamentary-set" subject
      "Das Wahlvermächtnis umfasst nach Auswahl genau einen der bezeichneten Gegenstände."
      [alternativeId] (f.design .items),
   emitted "2154-ordinary-debtor-choice-in-verified-doubt" subject
      "Für das Wahlvermächtnis steht das Wahlrecht dem Beschwerten nach der im Fall anwendbaren allgemeinen Zweifelsregel zu."
      [alternativeId, defaultChooserRef] f.defaultBearer,
   emitted "2154-choice-authority-transfers-to-bearer-upon-inability" subject
      "Der ursprünglich zur Wahl bestimmte Dritte kann diese Wahl nicht treffen. Das Wahlrecht geht auf den Beschwerten über."
      [transferId] (r.transferByInability assessment) r.lapse.inabilityTime,
   emitted "2154-choice-authority-transfers-to-bearer-on-expiry" subject
      "Die gerichtliche Frist ist ohne maßgebliche Wahl verstrichen. Das Wahlrecht geht auf den Beschwerten über."
      [transferTermId, limitRef] (r.transferByExpiry assessment) r.lapse.deadlineTime] ++
  r.relevant.flatMap fun c =>
    let refs := match c.role with | .third _ => [thirdNoticeId, restrictedDelegationRef] | _ => [partyNoticeRef]
    let name := subject ++ " · " ++ c.chosen
    [emitted "2154-object-chosen-by-competent-person-towards-required-addressee" name
      "Die rechtlich wirksame Erklärung wählt den bezeichneten Gegenstand aus dem Wahlvermächtnis."
      (alternativeId :: refs) (r.selected c) ((c.notice.stamp m).map (·.time)),
     emitted "2154-party-choice-sole-item-from-origin-if-ordinary-rule-applies" name
      "Aufgrund der geprüften Anwendung von § 263 Abs. 2 gilt die ausgewählte Leistung ab Entstehung der Wahlschuld allein als geschuldet."
      [alternativeId, oneItemRef] (r.exclusiveFromOrigin c) (f.ordinaryLaw.map (·.obligation.case.created.atTime))]

end ObjectChoice

namespace GenusLegacy

inductive Suitability where
  | appropriate | mismatchNotManifest | manifestlyInappropriate | unknown | disputed
  deriving Repr

def Suitability.checked (value : Suitability) (obvious : Bool) (refs : List String) : Guard :=
  fact (if obvious then "Die Sache entspricht den Verhältnissen des Bedachten offenbar nicht"
    else "Sache entspricht den rechtlich ermittelten Verhältnissen des Bedachten")
    (match value with
     | .appropriate => if obvious then .no else .yes
     | .mismatchNotManifest => .no
     | .manifestlyInappropriate => if obvious then .yes else .no
     | .unknown => .unknown
     | .disputed => .disputed) refs

structure Candidate where
  matter : MatterKey
  legatee : String
  item : String
  selection : Option String := none
  assessedAt : Tick
  rulesOfGenusSatisfied : Evidence := .unknown
  standard : Suitability := .unknown
  deriving Repr

def Candidate.assessed (g : Candidate) (f : ObjectChoice.Facts) (selected : Option ObjectChoice.Choice)
    (refs : List String) : Guard :=
  if g.matter != f.matter.key || g.legatee != f.legatee || g.selection != selected.map (·.decision.id) ||
      !(selected.all (·.chosen == g.item)) || g.assessedAt != f.matter.scope.asOf then
    gap "Angemessenheitsprüfung gehört exakt zu derselben Sache, dem Bedachten und der konkreten Bestimmung" refs
  else .all [.check "Zu prüfendes Exemplar der Gattung ist bezeichnet" !g.item.isEmpty,
    fact "Das Exemplar gehört zur bestimmten Gattung und erfüllt deren sachliche Anforderungen"
      g.rulesOfGenusSatisfied refs]

structure Facts where
  selection : ObjectChoice.Review
  tested : Candidate
  replaceableChoice : Option ObjectChoice.Choice := none
  statutoryPerformanceCandidate : Option Candidate := none
  deriving Repr

def Facts.choiceAssigned (f : Facts) : Guard :=
  let review := f.selection
  let o := review.facts
  .all [o.design .genus, match o.delegatedRole with
    | some role => o.assigned role
    | none => match o.designated with
      | .assigned _ _ | .noSpecialDesignation .. => .bottom
      | .unknown => gap "Wahlzuweisung an Bedachten oder Dritten ist für dieselbe Sache festgestellt" [genusChoiceId]
      | .disputed => fact "Wahlzuweisung an Bedachten oder Dritten ist streitig" .disputed [genusChoiceId]]

def Facts.manifestOutlier (f : Facts) : Guard :=
  let refs := [evidentMismatchId, genusChoiceId]
  let r := f.selection
  .all [r.facts.design .genus,
    match f.replaceableChoice with
    | some choice => .all [f.choiceAssigned,
      .check "Sonderbestimmung stammt vom Bedachten oder beauftragten Dritten" (choice.role != .bearer),
      r.selected choice, f.tested.assessed r.facts (some choice) refs, f.tested.standard.checked true refs]
    | none => gap "Ein bestimmtes Exemplar wurde durch den Bedachten oder Dritten ausgewählt" refs]

def Facts.selectionAcceptedInThisScope (f : Facts) : Guard :=
  let refs := [genusChoiceId, evidentMismatchId]
  let r := f.selection
  .all [r.facts.design .genus,
    match f.replaceableChoice with
    | some choice => .all [f.choiceAssigned,
      .check "Diese Bestimmung wurde unter der Sonderbefugnis ausgeübt" (choice.role != .bearer),
      r.selected choice, f.tested.assessed r.facts (some choice) refs, .deny (f.tested.standard.checked true refs)]
    | none => gap "Eine unter § 2155 Abs. 2 ausgeübte Bestimmung ist festgestellt" refs]

def Facts.ordinaryPerformanceRequired (f : Facts) : Guard :=
  let r := f.selection
  let o := r.facts
  let refs := [genusId, genusChoiceId, evidentMismatchId]
  .all [o.design .genus, .any [o.noSpecial refs, f.manifestOutlier, r.transferAt o.matter.scope.asOf]]

def Facts.conformingStatutoryItem (f : Facts) : Guard :=
  let refs := [genusId, evidentMismatchId]
  .all [f.ordinaryPerformanceRequired,
    match f.statutoryPerformanceCandidate with
    | some candidate => .all [candidate.assessed f.selection.facts none refs, candidate.standard.checked false refs]
    | none => gap "Sachlich und nach den Verhältnissen des Bedachten geeignetes Exemplar ist bestimmt" refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let r := f.selection
  let s := r.facts.matter.scope
  let t := s.asOf
  [emitted "2155-genus-ordinary-performance-is-suitable-for-legatee" s.subject
      "Der Beschwerte schuldet eine Sache aus der Gattung, die den ermittelten Verhältnissen des Bedachten entspricht."
      [genusId, genusChoiceId, evidentMismatchId] f.ordinaryPerformanceRequired,
   emitted "2155-suitable-identified-item-satisfies-statutory-requirement" (s.subject ++ " · " ++
      (f.statutoryPerformanceCandidate.map (·.item)).getD "Exemplar offen")
      "Das konkret geprüfte Exemplar entspricht der bezeichneten Gattung und den festgestellten Verhältnissen des Bedachten."
      [genusId] f.conformingStatutoryItem,
   emitted "2155-special-selection-by-legatee-or-third" s.subject
      "Bedachter oder Dritter ist zur Bestimmung einer Sache aus der Gattung befugt. Es gelten die Vorschriften zur Wahl des Dritten entsprechend."
      [genusChoiceId, thirdNoticeId] f.choiceAssigned,
   emitted "2155-inability-returns-determination-to-bearer" s.subject
      "Das festgestellte Unvermögen der zur Bestimmung berechtigten Person überlässt die Bestimmung der Sache dem Beschwerten."
      [genusChoiceId, transferId] (r.transferByInability t) r.lapse.inabilityTime,
   emitted "2155-expired-court-deadline-returns-determination-to-bearer" s.subject
      "Ohne rechtzeitige wirksame Bestimmung geht die Auswahl entsprechend § 2154 auf den Beschwerten über."
      [genusChoiceId, transferTermId, limitRef] (r.transferByExpiry t) r.lapse.deadlineTime,
   emitted "2155-manifest-mismatch-restores-ordinary-performance" (s.subject ++ " · " ++ f.tested.item)
      "Weil das bestimmte Exemplar den Verhältnissen des Bedachten offenbar nicht entspricht, gilt die Leistungspflicht ohne die besondere Bestimmungszuweisung."
      [evidentMismatchId, genusId] f.manifestOutlier,
   emitted "2155-special-choice-operates-without-manifest-mismatch" (s.subject ++ " · " ++ f.tested.item)
      "Die wirksame Bestimmung ist im bezeichneten Umfang als besondere Auswahl maßgeblich. Eine offenbare Abweichung ist im geprüften Fall ausgeschlossen."
      [genusChoiceId, evidentMismatchId, thirdNoticeId] f.selectionAcceptedInThisScope]

end GenusLegacy

namespace Examples

def matter (id : String) (kind : Kind) : Matter :=
  ⟨TestamentaryLegacyAllocation.Examples.defaultHeir id, "Bestimmungsaufgabe N3", kind⟩

def assigned (m : Matter) (who : String) : Assignment := ⟨m.key, who, "Geprüfte Zuweisung N3", .yes⟩

def coverage (m : Matter) (who : String) : Coverage := ⟨m.key, who, m.scope.asOf, .yes⟩

def clearance (m : Matter) (who : String) : Fallback :=
  ⟨some (coverage m who), .examinedNone (coverage m who), .examinedNone (coverage m who)⟩

def inability (m : Matter) (person : String) : Failure :=
  ⟨m.key, ⟨m.scope.key, person, "Nachgewiesenes erstes Unvermögen", Observed.at 60, .yes, .yes⟩⟩

def deadline (m : Matter) (person : String) : CourtOrder := {
  matter := m.key
  detail := {
    key := m.scope.key
    chooser := person
    court := "Nachlassgericht V"
    application := "Antrag A6"
    applicant := "Nora"
    request := Observed.at 37
    standingAndApplicationLegallyQualified := .yes
    order := "Beschluss B6"
    issued := Observed.at 40
    properlyNotified := Observed.at 43
    probateOrderSetsDeadlineForThisChooser := .yes
    legalTimeLimitVerified := .yes
    operativeOrderHistoryVerified := .yes
    firstExcluded := 70 } }

def notice (m : Matter) (id issuer recipient : String) (sent received : Tick) : Notice :=
  ⟨m.key, id, issuer, recipient, Observed.at sent, .yes, .yes,
    .checked id recipient ⟨sent, received, .yes, .yes⟩⟩

def apportionments (id : String) (actor : Selection.Actor := .bearer) : Apportionment.Review :=
  let m := matter id .shares
  let who := match actor with | .bearer => m.burden.holder | .third person => person
  ⟨⟨m, actor, assigned m who, ["Nora", "Mika"], .yes, .yes⟩, [], clearance m who⟩

def distribution (f : Apportionment.Facts) : Apportionment.Choice :=
  let m := f.matter
  let who := f.chooser
  let notes := match f.appointed with
    | .bearer => [notice m "Erklärung N" who "Nora" 45 46, notice m "Erklärung M" who "Mika" 45 48]
    | .third _ => [notice m "Erklärung B" who m.burden.holder 45 48]
  ⟨m.key, ⟨"Teilbestimmung T3", Observed.at 44, .yes, none⟩,
    [⟨"Nora", .fraction (mkRat 1 4)⟩, ⟨"Mika", .fraction (mkRat 3 4)⟩], .yes, notes⟩

def items : List AlternativePerformance.OptionItem :=
  [⟨"G1", "Lieferung der Grafik G1"⟩, ⟨"G2", "Lieferung der Grafik G2"⟩]

def objectChoices (id : String) (kind : Kind := .items)
    (role : ObjectChoice.Holder := .third "Ruth") : ObjectChoice.Review :=
  let m := matter id kind
  let facts : ObjectChoice.Facts := ⟨m, "Nora",
    if kind == .items then .alternatives items .yes .yes else .genus "Grafiken aus der bezeichneten Sammlung" .yes,
    .unknown, none, .yes⟩
  let who := facts.actor role
  let marked := {facts with designated := .assigned role (assigned m who)}
  let records := if who == m.burden.holder then [coverage m who] else [coverage m who, coverage m m.burden.holder]
  ⟨marked, [], clearance m who, records⟩

def choose (f : ObjectChoice.Facts) (role : ObjectChoice.Holder) (item : String := "G1")
    (sent : Tick := 55) (received : Tick := 58) (id : String := "Wahl W") : ObjectChoice.Choice :=
  let m := f.matter
  ⟨m.key, ⟨id, Observed.at sent, .yes, none⟩, role, item, .yes, .yes,
    notice m (id ++ " Erklärung") (f.actor role) (f.recipient role) sent received⟩

def ordinary (f : ObjectChoice.Facts) : ObjectChoice.OrdinaryLaw :=
  let m := f.matter
  let c := AlternativePerformance.Examples.debtorCase
  let debt : CreditorDefault.Performance :=
    ⟨"Recht aus dem Wahlvermächtnis", "Wahlgegenstand", m.scope.benefit, m.burden.holder, f.legatee⟩
  ⟨m.key, {c with
    case := {c.case with key := debt, created := ⟨"Geprüfte Entstehung", 21, .yes⟩, asOf := m.scope.asOf}
    options := items}, .yes, .yes⟩

def defaultObject (id : String) : ObjectChoice.Review :=
  let r := objectChoices id .items .bearer
  let f := r.facts
  {r with facts := {f with designated := .noSpecialDesignation f.matter.key .yes, ordinaryLaw := some (ordinary f)}}

def plainGenus (id : String) : GenusLegacy.Facts :=
  let m := matter id .genus
  let f : ObjectChoice.Facts :=
    ⟨m, "Nora", .genus "Grafiken aus der bezeichneten Sammlung" .yes,
      .noSpecialDesignation m.key .yes, none, .yes⟩
  let r : ObjectChoice.Review := ⟨f, [], clearance m f.legatee, []⟩
  let candidate : GenusLegacy.Candidate :=
    ⟨m.key, f.legatee, "Sammlungsstück aus der Gattung", none, m.scope.asOf, .yes, .appropriate⟩
  ⟨r, candidate, none, some candidate⟩

def assignedGenus (id : String) (standard : GenusLegacy.Suitability)
    (role : ObjectChoice.Holder := .legatee) : GenusLegacy.Facts :=
  let r := objectChoices id .genus role
  let c := choose r.facts role
  let plain := plainGenus id
  let selected := {plain.tested with item := c.chosen, selection := some c.decision.id, standard := standard}
  ⟨{r with choices := [c]}, selected, some c, plain.statutoryPerformanceCandidate⟩

private def report (m : Matter) (text : String) (fs : List (Branch String)) (limits : List String := []) : PackageCase :=
  ({m.scope.gift.will.review with description := text} : TestamentaryDesignations.Evaluation).toCase fs limits

private def reportParts (r : Apportionment.Review) (text : String) : PackageCase :=
  report r.facts.matter text r.findings ["Bewertet wird die vollständige Verteilung. Teilweise Bestimmungen und ihre etwaige selbständige Wirkung bleiben gesondert zu prüfen."]

private def reportItems (r : ObjectChoice.Review) (text : String) : PackageCase :=
  report r.facts.matter text r.itemFindings ["Die ausgewählte Schuldleistung, ihr tatsächlicher Vollzug und ein möglicher dinglicher Erwerb sind getrennte Fragen."]

private def reportGenus (f : GenusLegacy.Facts) (text : String) : PackageCase :=
  report f.selection.facts.matter text f.findings ["Eignung nach den Verhältnissen des Bedachten und offenbare Ungeeignetheit sind konkret beurteilte Eingaben."]

def cases : List PackageCase := [
  let r := apportionments "V2153-beschwerte-an-alle-beguenstigten"
  reportParts {r with choices := [distribution r.facts]}
    "Karla weist Nora ein Viertel und Mika drei Viertel zu. Beide erhalten die vollständige, für sie bestimmte Erklärung.",
  let r := apportionments "V2153-dritte-an-beschwerte" (.third "Ruth")
  reportParts {r with choices := [distribution r.facts]}
    "Die als Dritte eingesetzte Ruth bestimmt beide Anteile gegenüber der Beschwerten Karla.",
  let r := apportionments "V2153-nur-einer-erreicht"
  let c := distribution r.facts
  reportParts {r with choices := [{c with notices := c.notices.take 1}]}
    "Karla beabsichtigt die vollständige Aufteilung. Nur Noras Teil wurde ihr gegenüber erklärt.",
  let r := apportionments "V2153-gleiche-anteile-bei-unvermoegen"
  let failure := inability r.facts.matter r.facts.chooser
  reportParts {r with review := {r.review with inability := .event failure}}
    "Die Beschwerte kann nicht bestimmen. Die vollständige Vorgeschichte enthält keine vorher maßgebliche Bestimmung.",
  let r := apportionments "V2153-gleiche-anteile-nach-frist"
  let term := deadline r.facts.matter r.facts.chooser
  reportParts {r with review := {r.review with deadline := .event term}}
    "Auf Antrag setzt das Nachlassgericht wirksam eine Frist. Bei t=70 ist sie ohne zeitgerechte Aufteilung verstrichen.",
  let r := apportionments "V2153-frist-ohne-vollstaendige-akte"
  let term := deadline r.facts.matter r.facts.chooser
  reportParts {r with review := {r.review with deadline := .event term, decisionHistory := none}}
    "Der Fristablauf ist belegt. Die Behörde kann die Vollständigkeit der Erklärungsakte nicht bestätigen.",
  let r := apportionments "V2153-fruehere-aufteilung-bleibt"
  let term := deadline r.facts.matter r.facts.chooser
  reportParts {r with review := {r.review with deadline := .event term}, choices := [distribution r.facts]}
    "Beide Erklärungen erreichen ihre jeweiligen Empfänger bis t=48. Die Frist verstreicht erst bei t=70.",
  let r := objectChoices "V2154-dritte-waehlt-rechtzeitig"
  reportItems {r with choices := [choose r.facts (.third "Ruth")]}
    "Nora soll Grafik G1 oder G2 erhalten. Ruth wählt G1 rechtzeitig mit Erklärung an Karla.",
  let r := objectChoices "V2154-keine-wahl-ausserhalb-alternativen"
  reportItems {r with choices := [choose r.facts (.third "Ruth") "G3"]}
    "Ruth erklärt gegenüber Karla die Auswahl von G3. Erblasserin Ada hat ausschließlich G1 und G2 vorgesehen.",
  let r := objectChoices "V2154-dritte-unfaehig-uebergang"
  let failure := inability r.facts.matter "Ruth"
  reportItems {r with lapse := {r.lapse with inability := .event failure}}
    "Ruth kann ab t=60 nicht wählen. Die Akte schließt eine zuvor abgegebene wirksame Erklärung aus.",
  let r := objectChoices "V2154-fristwechsel-und-spaetere-wahl"
  let term := deadline r.facts.matter "Ruth"
  let moved := {r with lapse := {r.lapse with deadline := .event term}}
  let late := choose r.facts (.third "Ruth") "G1" 72 75 "Späte Wahl Ruth"
  let valid := choose r.facts .bearer "G2" 78 81 "Wahl Karla"
  reportItems {moved with choices := [late, valid]}
    "Bei t=70 läuft Ruths Frist ab. Ihre spätere Erklärung ist für die Wahl unmaßgeblich. Karla wählt danach G2.",
  let r := defaultObject "V2154-allgemeines-wahlrecht-belegt"
  let c := choose r.facts .bearer
  reportItems {r with choices := [c]}
    "Die anwendbare allgemeine Wahlschuld und der gesetzliche Zweifelsfall sind rechtlich belegt. Karla erklärt die Wahl gegenüber Nora.",
  let r := defaultObject "V2154-nicht-nur-ein-gegenstand"
  let f := {r.facts with subject := .alternatives items .yes .no}
  reportItems {r with facts := f} "Ada hat G1 und G2 kumulativ vermacht.",
  reportGenus (plainGenus "V2155-passendes-gattungsexemplar")
    "Die Verfügung bestimmt die Gattung und überträgt die besondere Auswahl keiner Person. Ein konkretes Exemplar passt zu Noras Verhältnissen.",
  reportGenus (assignedGenus "V2155-bedachte-waehlt" .appropriate)
    "Nora bestimmt gegenüber Karla ein Exemplar aus der Gattung. Das konkrete Exemplar entspricht erkennbar ihren Verhältnissen.",
  reportGenus (assignedGenus "V2155-dritter-waehlt-offenbar-unpassend" .manifestlyInappropriate (.third "Ruth"))
    "Ruth wählt ein Gattungsexemplar, das Noras Verhältnissen offenbar nicht entspricht. Ein anderes geeignetes Exemplar ist festgestellt.",
  reportGenus (assignedGenus "V2155-fehlende-eignungspruefung" .unknown)
    "Die Bedachte hat das Exemplar bezeichnet. Wie deutlich es gegebenenfalls nicht zu ihren Verhältnissen passt, bleibt offen.",
  reportGenus (assignedGenus "V2155-nur-einfache-abweichung" .mismatchNotManifest)
    "Die Bestimmung entspricht Noras Verhältnissen nicht vollständig. Ein offenbar unpassendes Ergebnis ist ausdrücklich ausgeschlossen.",
  let f := assignedGenus "V2155-vermaechtnisnehmerin-kann-nicht-bestimmen" .unknown
  let r := f.selection
  let failure := inability r.facts.matter "Nora"
  reportGenus {f with selection := {r with choices := [], lapse := {r.lapse with inability := .event failure}}, replaceableChoice := none}
    "Nora kann die Gattungssache nicht bestimmen. Die vollständige Erklärungsakte enthält keine vorherige Auswahl.",
  let f := assignedGenus "V2155-verstrichene-frist-des-dritten" .unknown (.third "Ruth")
  let r := f.selection
  let term := deadline r.facts.matter "Ruth"
  reportGenus {f with selection := {r with choices := [], lapse := {r.lapse with deadline := .event term}}, replaceableChoice := none}
    "Ruth bestimmt trotz wirksam gesetzter und abgelaufener gerichtlicher Frist keine Gattungssache."]

theorem different_recipient_sets_for_complete_distribution :
    let a := apportionments "Beweis Verteilung durch Beschwerte"
    let b := apportionments "Beweis Verteilung durch Dritte" (.third "Ruth")
    let x := distribution a.facts
    let y := distribution b.facts
    (x.effective a.facts).established = true ∧ (y.effective b.facts).established = true ∧
    (({x with notices := x.notices.take 1} : Apportionment.Choice).effective a.facts).established false = true ∧
    (x.effective b.facts).established false = true := by decide

theorem adjudged_expiry_and_inability_yield_equal_parts_and_preserve_prior_distribution :
    let r := apportionments "Beweis Verteilungsauffang"
    let f := r.facts
    let term := deadline f.matter f.chooser
    let fail := inability f.matter f.chooser
    let byExpiry := {r with review := {r.review with deadline := .event term}}
    let byFailure := {r with review := {r.review with inability := .event fail}}
    let recorded := {byExpiry with choices := [distribution f]}
    let unknown := {byExpiry with review := {byExpiry.review with decisionHistory := none}}
    byExpiry.statutoryShares = some [("Nora", mkRat 1 2), ("Mika", mkRat 1 2)] ∧
    byFailure.statutoryShares = some [("Nora", mkRat 1 2), ("Mika", mkRat 1 2)] ∧
    recorded.statutoryShares = none ∧ (recorded.operates (distribution f)).established = true ∧
    unknown.statutoryShares = none ∧ unknown.equalParts.established false = false := by decide

theorem only_a_designated_item_can_be_chosen_by_third_party_before_transfer :
    let r := objectChoices "Beweis Drittauswahl"
    let c := choose r.facts (.third "Ruth")
    let outsider := choose r.facts (.third "Ruth") "G3"
    let changed := {c with notice := notice r.facts.matter c.notice.id "Ruth" "Nora" 55 58}
    (({r with choices := [c]} : ObjectChoice.Review).selected c).established = true ∧
    (({r with choices := [outsider]} : ObjectChoice.Review).selected outsider).established false = true ∧
    (({r with choices := [changed]} : ObjectChoice.Review).selected changed).established false = true := by decide

theorem inability_transfers_choice_only_without_an_earlier_effective_determination :
    let r := objectChoices "Beweis Unvermögen Wahlvermächtnis"
    let event := inability r.facts.matter "Ruth"
    let withFailure := {r with lapse := {r.lapse with inability := .event event}}
    let c := choose r.facts (.third "Ruth")
    let withChoice := {withFailure with choices := [c]}
    let noDossier := {withFailure with lapse := {withFailure.lapse with decisionHistory := none}}
    (withFailure.transferByInability 60).established = true ∧
    (withChoice.transferByInability 60).established false = true ∧ (withChoice.selected c).established = true ∧
    (noDossier.transferByInability 60).established = false ∧ (noDossier.transferByInability 60).established false = false := by decide

theorem lapse_transfers_specific_authority_and_ordinary_choice_needs_its_own_basis :
    let r := objectChoices "Beweis Frist Wahlvermächtnis"
    let f := r.facts
    let t := deadline f.matter "Ruth"
    let old := choose f (.third "Ruth") "G1" 72 75 "Wahl alt"
    let new := choose f .bearer "G2" 78 81 "Wahl neu"
    let expired := {r with lapse := {r.lapse with deadline := .event t}, choices := [old, new]}
    let default := defaultObject "Beweis §§262–263"
    let choice := choose default.facts .bearer
    (expired.transferByExpiry 70).established = true ∧ (expired.selected old).established false = true ∧
    (expired.selected new).established = true ∧ default.facts.defaultBearer.established = true ∧
    (({default with choices := [choice]} : ObjectChoice.Review).exclusiveFromOrigin choice).established = true ∧
    ({default.facts with ordinaryLaw := none} : ObjectChoice.Facts).defaultBearer.established = false := by decide

theorem genus_manifest_threshold_and_actual_scope_are_separate :
    let ordinary := plainGenus "Beweis Gattungsleistung"
    let extreme := assignedGenus "Beweis offenbare Abweichung" .manifestlyInappropriate (.third "Ruth")
    let mild := assignedGenus "Beweis einfache Abweichung" .mismatchNotManifest
    let openCase := assignedGenus "Beweis offene Angemessenheit" .unknown
    ordinary.ordinaryPerformanceRequired.established = true ∧ ordinary.conformingStatutoryItem.established = true ∧
    extreme.manifestOutlier.established = true ∧ extreme.conformingStatutoryItem.established = true ∧
    extreme.selectionAcceptedInThisScope.established false = true ∧ mild.selectionAcceptedInThisScope.established = true ∧
    mild.manifestOutlier.established false = true ∧ openCase.manifestOutlier.established = false ∧
    openCase.manifestOutlier.established false = false := by decide

theorem genus_delegated_legatee_loses_choice_on_qualified_inability :
    let f := assignedGenus "Beweis Ausfall Gattung" .unknown
    let r := f.selection
    let fail := inability r.facts.matter r.facts.legatee
    let shown := {f with selection := {r with choices := [], lapse := {r.lapse with inability := .event fail}}, replaceableChoice := none}
    let different := {shown with selection := {shown.selection with
      lapse := {shown.selection.lapse with inability := .event {fail with detail := {fail.detail with chooser := "Ruth"}}}}}
    (shown.selection.transferByInability 60).established = true ∧ shown.ordinaryPerformanceRequired.established = true ∧
    (different.selection.transferByInability 60).established = false := by decide

end Examples

def package : Package := ⟨"testamentary-legacy-choice", "BGB §§ 2153–2155 · Aufteilung, Wahl- und Gattungsvermächtnis", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyChoice
