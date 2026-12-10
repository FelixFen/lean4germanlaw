import GermanLegalLean.Statutes.BGB.TestamentaryDesignations
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.TestamentaryExecutorAppointment

open InheritanceAcceptance (Observed)
open TestamentaryDesignations (Evaluation Will)

abbrev directSource := "bgb.2197.1.1.testator-appoints-one-or-more-executors"
abbrev replacementSource := "bgb.2197.2.1.testator-appoints-replacement-on-executors-vacancy"
abbrev thirdSource := "bgb.2198.1.1.testator-delegates-appointment-to-third-party"
abbrev courtReceiptSource := "bgb.2198.1.2.declaration-to-probate-court"
abbrev authenticationSource := "bgb.2198.1.2.publicly-authenticated-declaration"
abbrev expiresSource := "bgb.2198.2.1.third-partys-right-expires-on-probate-court-deadline"
private abbrev openingSource := "bgb.1922.1.1.universal-succession"
abbrev coExecutorSource := "bgb.2199.1.1.authorize-executor-to-appoint-coexecutors"
abbrev successorSource := "bgb.2199.2.1.authorize-executor-to-appoint-successor"
abbrev executorFormSource := "bgb.2199.3.1.appointment-in-the-form-of-section-2198"
abbrev courtSource := "bgb.2200.1.1.probate-court-may-appoint-on-testamentary-request"
abbrev hearingSource := "bgb.2200.2.1.hear-interested-persons-before-court-appointment"
abbrev hearingExceptionSource := "bgb.2200.2.1.delay-or-disproportionate-cost-affects-hearing"

private def fact (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs
private def contested (label : String) (refs : List String) : Guard := fact label .disputed refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs, subject, outcome, g, if g.established then time else none⟩

private def ordered (first second : Observed) (label : String) (refs : List String) (strict := false) : Guard :=
  match first.time, second.time with
  | some a, some b =>
    if strict && a == b then gap (label ++ " bei gleicher Zeitmarke eindeutig geordnet") refs
    else .check label (if strict then a < b else a ≤ b)
  | _, _ => gap label refs

structure OfficeKey where
  caseId : String
  estate : String
  testator : String
  will : String
  clause : String
  fall : Tick
  deriving BEq, Repr

structure Context where
  will : Will
  estate : String
  clause : String
  fall : Tick
  death : Observed := {}
  effectiveTestamentaryProvision : Evidence := .unknown
  probateCourt : String := ""
  competentCourtForThisEstate : Evidence := .unknown
  deriving Repr

def Context.key (c : Context) : OfficeKey := ⟨c.will.review.caseId,c.estate,c.will.testator,c.will.id,c.clause,c.fall⟩
def Context.asOf (c : Context) : Tick := c.will.review.asOf

def Context.bound (c : Context) (refs : List String) : Guard := .all [c.will.guard refs,
  .check "Nachlass und konkret geprüfte testamentarische Anordnung sind bezeichnet" (!c.estate.isEmpty && !c.clause.isEmpty),
  c.death.byTime "Der Erbfall ist tatsächlich eingetreten" c.asOf refs,
  .check "Todesbeleg des Erblassers bestimmt diesen Erbfall" (c.death.time == some c.fall),
  ordered c.will.executed c.death "Das Testament wurde vor dem Erbfall errichtet" refs true,
  fact "Die Anordnung des Erblassers ist im konkret geprüften Umfang testamentarisch wirksam"
    c.effectiveTestamentaryProvision refs]

def Context.courtIdentified (c : Context) (court : String) (refs : List String) : Guard := .all [
  .check "Das bezeichnete Gericht ist dem Nachlassverfahren zugeordnet" (!court.isEmpty && court == c.probateCourt),
  fact "Die Zuständigkeit als Nachlassgericht ist für diesen Vorgang belegt" c.competentCourtForThisEstate refs]

private def named (people : List String) (testator : String) : Guard :=
  .check "Eine oder mehrere verschiedene Personen sind für das Amt bezeichnet"
    (!people.isEmpty && people.eraseDups.length == people.length &&
      people.all (fun p => !p.isEmpty && p != testator))

structure DirectAppointment where
  context : Context
  nominees : List String
  namedInThisTestament : Evidence := .unknown
  deriving Repr

def DirectAppointment.appoints (a : DirectAppointment) : Guard :=
  let refs := [directSource]
  .all [a.context.bound refs,named a.nominees a.context.will.testator,
    fact "Genau diese Personen sind durch die Ernennung im Testament bezeichnet" a.namedInThisTestament refs]

def DirectAppointment.finding (a : DirectAppointment) : Branch String :=
  emit "2197-testator-appoints-executors-by-will" a.context.estate
    s!"Der Erblasser hat durch Testament ernannt: {String.intercalate ", " a.nominees}."
    [directSource] a.appoints a.context.will.executed.time

structure Acceptance where
  key : OfficeKey
  person : String
  appointment : String
  accepted : Observed := {}
  effectiveForThisAppointment : Evidence := .unknown
  deriving Repr

def Acceptance.established (a : Acceptance) (c : Context) (person : String) (refs : List String) : Guard :=
  .all [
    .check "Annahme und konkret bezeichnete Ernennung betreffen dieselbe Person und denselben Nachlass"
      (a.key == c.key && a.person == person && !a.appointment.isEmpty),
    a.accepted.byTime "Bezeichnete Person hat das Amt als Testamentsvollstrecker angenommen" c.asOf refs,
    fact "Diese Annahme des betreffenden Amts ist rechtlich wirksam" a.effectiveForThisAppointment refs,
    ordered c.death a.accepted "Die Amtsannahme folgte dem Erbfall" refs true]

inductive TimingOfVacancy where
  | beforeAcceptance (noEffectiveAcceptanceBeforeVacancy : Evidence)
  | afterAcceptance (a : Acceptance)
  | unknown | disputed
  deriving Repr

structure ExecutorVacancy where
  key : OfficeKey
  original : String
  loss : String
  event : Observed := {}
  endedThisPersonsAppointmentOrOffice : Evidence := .unknown
  timing : TimingOfVacancy := .unknown
  deriving Repr

def ExecutorVacancy.qualifies (v : ExecutorVacancy) (a : DirectAppointment) : Guard :=
  let c := a.context
  let refs := [replacementSource]
  .all [a.appoints,.check "Bezeichneter Wegfall betrifft genau einen durch dieses Testament Ernannten"
      (v.key == c.key && a.nominees.contains v.original && !v.loss.isEmpty),
    v.event.byTime "Konkretes Wegfallereignis ist eingetreten" c.asOf refs,
    fact "Das Ereignis bewirkte den rechtlichen Wegfall dieser Ernennung oder des Amts"
      v.endedThisPersonsAppointmentOrOffice refs,
    match v.timing with
    | .beforeAcceptance review => fact "Der ursprünglich Ernannte ist vor einer rechtlich wirksamen Amtsannahme weggefallen" review refs
    | .afterAcceptance accepted => .all [accepted.established c v.original refs,
        ordered accepted.accepted v.event "Der Wegfall trat nach der wirksamen Annahme ein" refs true]
    | .unknown => gap "Wegfall vor oder nach wirksamer Amtsannahme ist geprüft" refs
    | .disputed => contested "Zeitliche Zuordnung des Wegfalls zur Amtsannahme ist streitig" refs]

structure ReplacementAppointment where
  primary : DirectAppointment
  vacancy : ExecutorVacancy
  replacement : String
  namedForThisVacancyByWill : Evidence := .unknown
  deriving Repr

def ReplacementAppointment.appoints (r : ReplacementAppointment) : Guard :=
  let refs := [replacementSource]
  .all [r.vacancy.qualifies r.primary,named [r.replacement] r.primary.context.will.testator,
    .check "Als Ersatz ist eine vom Weggefallenen verschiedene Person benannt" (r.replacement != r.vacancy.original),
    fact "Der Erblasser hat diese Person im Testament für den belegten Wegfall ernannt" r.namedForThisVacancyByWill refs]

def ReplacementAppointment.finding (r : ReplacementAppointment) : Branch String :=
  emit "2197-testamentary-substitute-appointed-on-proved-vacancy" r.replacement
    "Die im Testament ersatzweise ernannte Person ist für den belegten Wegfall des zuerst Ernannten berufen."
    [replacementSource] r.appoints (r.vacancy.event.time.map (max r.primary.context.fall))

structure Declaration where
  key : OfficeKey
  id : String
  actor : String
  court : String
  nominees : List String
  made : Observed := {}
  received : Observed := {}
  legallyReceivedAsThisDeclaration : Evidence := .unknown
  formConfirmsThisExactDocument : Evidence := .unknown
  form : Form.Facts := {}
  deriving Repr

def Declaration.addressedToCourt (d : Declaration) (c : Context) (person : String) (refs : List String) : Guard :=
  .all [c.bound refs,.check "Erklärung und Erklärender sind der konkreten Amtsbestimmung zugeordnet"
      (d.key == c.key && d.actor == person && !d.actor.isEmpty && !d.id.isEmpty),
    named d.nominees c.will.testator,c.courtIdentified d.court refs,
    d.made.byTime "Die konkrete Bestimmung ist erklärt worden" c.asOf refs,
    d.received.byTime "Die Erklärung ist dem Nachlassgericht zugegangen" c.asOf refs,
    fact "Der Eingang bei diesem Nachlassgericht ist der maßgebliche Zugang dieser Bestimmung"
      d.legallyReceivedAsThisDeclaration refs,
    ordered d.made d.received "Die Abgabe der Erklärung liegt spätestens bei ihrem Zugang" refs]

def Declaration.authenticated (d : Declaration) (refs : List String) : Guard :=
  .all [.check "Formbefund betrifft die einseitige Bestimmungserklärung" !d.form.declarations.isContract,
    fact "Formbeleg gehört genau zu der beim Gericht eingegangenen Erklärung" d.formConfirmsThisExactDocument refs,
    Form.authenticationForm {d.form with authenticationChoice := .unrestricted}]

structure ThirdAuthority where
  context : Context
  person : String
  delegatedDeterminationByWill : Evidence := .unknown
  deriving Repr

def ThirdAuthority.authorized (a : ThirdAuthority) : Guard :=
  let refs := [thirdSource]
  .all [a.context.bound refs,
    .check "Der zur Bestimmung berufene Dritte ist identifiziert" (!a.person.isEmpty && a.person != a.context.will.testator),
    fact "Der Erblasser hat gerade diesem Dritten die Bestimmung des Testamentsvollstreckers im Testament überlassen"
      a.delegatedDeterminationByWill refs]

structure ProbateDeadline where
  key : OfficeKey
  chooser : String
  court : String
  applicant : String
  request : String
  order : String
  applied : Observed := {}
  issued : Observed := {}
  effectiveNotice : Observed := {}
  applicantLegallyInterestedInThisAppointment : Evidence := .unknown
  operativeTermForThisDetermination : Evidence := .unknown
  firstExcluded : Tick
  deriving Repr

def ProbateDeadline.applies (d : ProbateDeadline) (a : ThirdAuthority) : Guard :=
  let c := a.context
  let refs := [expiresSource]
  .all [a.authorized,c.courtIdentified d.court refs,
    .check "Frist, Entscheidung, Antrag und Beteiligte gehören zu derselben Bestimmung"
      (d.key == c.key && d.chooser == a.person && !d.applicant.isEmpty && !d.request.isEmpty && !d.order.isEmpty),
    d.applied.byTime "Antrag eines Beteiligten auf gerichtliche Fristsetzung ist gestellt" c.asOf refs,
    d.issued.byTime "Das Nachlassgericht hat die Fristsetzung für den Dritten entschieden" c.asOf refs,
    d.effectiveNotice.byTime "Die Frist wurde gerade diesem Dritten rechtlich wirksam bekannt gegeben" c.asOf refs,
    fact "Der Antragsteller ist im Verfahren über die konkrete Ernennung Beteiligter"
      d.applicantLegallyInterestedInThisAppointment refs,
    fact "Die nach gerichtlicher Fristsetzung rechtlich bestimmte Grenze ist für diese Bestimmung maßgeblich"
      d.operativeTermForThisDetermination refs,
    ordered c.death d.applied "Das Nachlassgericht wird für die Fristsetzung seit dem Erbfall angerufen" refs,
    ordered d.applied d.issued "Die Fristsetzung erfolgte auf den bezeichneten Antrag" refs,
    ordered d.issued d.effectiveNotice "Die wirksame Bekanntgabe folgte der Fristentscheidung" refs,
    match d.effectiveNotice.time with
    | some notice => .check "Die erste ausgeschlossene Zeitmarke liegt nach wirksamer Fristsetzung"
        (notice < d.firstExcluded)
    | none => gap "Die gerichtliche Frist ist zu Bekanntgabe und Ablauf datiert" refs]

inductive DeadlineReview where
  | ordered (deadline : ProbateDeadline)
  | incomplete (recorded : ProbateDeadline)
  | noneInThisScope (historyVerified : Evidence)
  | unknown | disputed
  deriving Repr

def ProbateDeadline.barsAt (d : ProbateDeadline) (a : ThirdAuthority) (atTime : Tick) : Guard :=
  if d.key != a.context.key || d.chooser != a.person then
    gap "Der Fristvorgang ist dem geprüften Bestimmungsrecht zugeordnet" [expiresSource]
  else .all [d.applies a,.check "Die wirksam gesetzte Frist ist zum Wirkungszeitpunkt abgelaufen"
    (d.firstExcluded ≤ atTime)]

def DeadlineReview.liveAt (r : DeadlineReview) (a : ThirdAuthority) (atTime : Tick) : Guard :=
  let refs := [expiresSource]
  match r with
  | .ordered d => .deny (d.barsAt a atTime)
  | .incomplete d => .all [.deny (d.barsAt a atTime),
      gap "Weitere gerichtliche Fristen für genau dieses Bestimmungsrecht sind vollständig geprüft" refs]
  | .noneInThisScope history => fact "Keine wirksame gerichtliche Frist schränkt diese Bestimmung zeitlich ein" history refs
  | .unknown => gap "Fortbestand des Bestimmungsrechts hinsichtlich einer gerichtlichen Frist" refs
  | .disputed => contested "Gerichtliche Fristsetzung oder Ablauf sind streitig" refs

def DeadlineReview.expired (r : DeadlineReview) (a : ThirdAuthority) : Guard :=
  let refs := [expiresSource]
  match r with
  | .ordered d => d.barsAt a a.context.asOf
  | .incomplete d => .any [d.barsAt a a.context.asOf,
      gap "Weitere gerichtliche Fristen für genau dieses Bestimmungsrecht sind vollständig geprüft" refs]
  | .noneInThisScope .yes => .bottom
  | .disputed | .noneInThisScope .disputed => contested "Fristsetzung oder Fristablauf ist streitig" refs
  | _ => gap "Wirksame gerichtliche Frist für genau die Bestimmung ist geprüft" refs

def DeadlineReview.boundary : DeadlineReview → Option Tick
  | .ordered d | .incomplete d => some d.firstExcluded
  | _ => none

structure ThirdDetermination where
  authority : ThirdAuthority
  declaration : Declaration
  deadline : DeadlineReview := .unknown
  scopeOfAuthorizationCoversThisNomination : Evidence := .unknown
  earlyDeclarationLegallyUsableAfterDeath : Evidence := .unknown
  deriving Repr

def ThirdDetermination.earliestEffect (f : ThirdDetermination) : Option Tick :=
  f.declaration.received.time.map (max f.authority.context.fall)

def ThirdDetermination.usableWhenAuthorityBegins (f : ThirdDetermination) : Guard :=
  let refs := [thirdSource,courtReceiptSource,openingSource]
  match f.declaration.made.time with
  | some made =>
    if made < f.authority.context.fall then
      fact "Die vor dem Erbfall abgegebene Erklärung kann für diese Bestimmung ab der durch Erbfall und Zugang bestimmten Zeit rechtlich wirksam werden"
        f.earlyDeclarationLegallyUsableAfterDeath refs
    else .top
  | none => gap "Abgabe der Bestimmung ist zeitlich zum Erbfall zugeordnet" refs

def ThirdDetermination.effective (f : ThirdDetermination) : Guard :=
  let a := f.authority
  let e := f.declaration
  let refs := [thirdSource,courtReceiptSource,authenticationSource,expiresSource]
  .all [a.authorized,e.addressedToCourt a.context a.person refs,e.authenticated refs,
    fact "Die konkret erklärten Bestimmungen liegen im Umfang der testamentarisch überlassenen Auswahl"
      f.scopeOfAuthorizationCoversThisNomination refs,
    f.usableWhenAuthorityBegins,
    match f.earliestEffect with
    | some operative => f.deadline.liveAt a operative
    | none => gap "Früheste mögliche Wirkung der zugegangenen Bestimmung ist zum Fristablauf zeitlich bestimmt" refs]

def ThirdDetermination.findings (f : ThirdDetermination) : List (Branch String) :=
  let a := f.authority
  let e := f.declaration
  [emit "2198-testator-powers-the-third-party-to-select" a.person
      "Der Erblasser hat dem bezeichneten Dritten die Bestimmung überlassen." [thirdSource] a.authorized a.context.will.executed.time,
   emit "2198-declaration-reached-the-correct-probate-court" a.person
      "Die konkrete Bestimmung ist gegenüber dem zuständigen Nachlassgericht erklärt." [courtReceiptSource]
      (e.addressedToCourt a.context a.person [courtReceiptSource]) e.received.time,
   emit "2198-form-for-the-exact-appointment-declaration" a.person
      "Der Formbeleg zur konkret bezeichneten einseitigen Bestimmung erfüllt die öffentliche Beglaubigung oder eine gesetzliche Ersatzform."
      [authenticationSource] (e.authenticated [authenticationSource]) e.received.time,
   emit "2198-delegated-selection-was-validly-made" a.context.estate
      ("Durch die Erklärung des Dritten sind bestimmt: " ++ String.intercalate ", " e.nominees ++ ".")
      [thirdSource,courtReceiptSource,authenticationSource,expiresSource] f.effective f.earliestEffect,
   emit "2198-expired-court-deadline-ends-the-third-partys-right" a.person
      "Das Bestimmungsrecht des Dritten ist mit Ablauf der wirksam gesetzten gerichtlichen Frist erloschen."
      [expiresSource] (f.deadline.expired a) f.deadline.boundary]

inductive NominationKind where
  | coExecutors | successor
  deriving BEq, Repr

def NominationKind.source : NominationKind → String
  | .coExecutors => coExecutorSource
  | .successor => successorSource

private abbrev declarationChangeRef := "bgb.130.3.1.subsequent-incapacity"
private abbrev agencyReceiptRef := "bgb.130.4.1.agency"

structure OfficeEnd where
  key : OfficeKey
  incumbent : String
  appointment : String
  event : Observed := {}
  actuallyEndedThisOffice : Evidence := .unknown
  deriving Repr

structure ExecutorNomination where
  context : Context
  incumbent : String
  accepted : Acceptance
  declaration : Declaration
  kind : NominationKind
  authorizedForThisKindByTestator : Evidence := .unknown
  incumbentHeldOperativeOfficeAtIssue : Evidence := .unknown
  nominationWithinThisAuthorization : Evidence := .unknown
  recordedOfficeEnd : Option OfficeEnd := none
  deriving Repr

def ExecutorNomination.authorized (f : ExecutorNomination) : Guard :=
  let refs := [f.kind.source]
  .all [f.context.bound refs,
    .check "Der ermächtigte Testamentsvollstrecker ist bezeichnet"
      (!f.incumbent.isEmpty && f.incumbent != f.context.will.testator),
    fact "Der Erblasser hat gerade diesen Testamentsvollstrecker zum bezeichneten Ernennungsweg ermächtigt"
      f.authorizedForThisKindByTestator refs]

def ExecutorNomination.officeEndDoesNotBar (f : ExecutorNomination) (ended : OfficeEnd) : Guard :=
  let refs := [f.kind.source,executorFormSource,declarationChangeRef,agencyReceiptRef]
  if ended.actuallyEndedThisOffice == .no || ended.event.occurred == .no then .top
  else if ended.key != f.context.key || ended.incumbent != f.incumbent || ended.appointment != f.accepted.appointment then
    gap "Ein mögliches Amtsende ist gerade der bereits angetretenen Vollstreckung zugeordnet" refs
  else
    match f.declaration.made.time, ended.event.time with
    | some made, some endAt =>
      if made < endAt then
        fact "Das geprüfte Ereignis liegt nach Abgabe der Erklärung" ended.event.occurred refs
      else if made == endAt then
        contested "Reihenfolge von Abgabe und möglichem Amtsende bei gleicher Zeitmarke" refs
      else .deny (.all [
        fact "Das vor Abgabe datierte Ereignis ist eingetreten" ended.event.occurred refs,
        fact "Das Ereignis beendete genau dieses Amt des Erklärenden" ended.actuallyEndedThisOffice refs])
    | _, _ => gap "Abgabe und mögliches Ende des konkreten Amts sind zeitlich eingeordnet" refs

def ExecutorNomination.officeAtDeclaration (f : ExecutorNomination) : Guard :=
  let refs := [f.kind.source,executorFormSource]
  let e := f.declaration
  .all [f.accepted.established f.context f.incumbent refs,
    ordered f.accepted.accepted e.made "Die Erklärung wurde seit der wirksamen Amtsaufnahme abgegeben" refs,
    fact "Der Erklärende besaß bei Abgabe dieser Erklärung das erforderliche Amt und die Ernennungsbefugnis"
      f.incumbentHeldOperativeOfficeAtIssue refs,
    match f.recordedOfficeEnd with
    | none => .top
    | some ended => f.officeEndDoesNotBar ended]

def ExecutorNomination.effective (f : ExecutorNomination) : Guard :=
  let refs := [f.kind.source,executorFormSource,courtReceiptSource,authenticationSource]
  let e := f.declaration
  .all [f.authorized,f.officeAtDeclaration,
    e.addressedToCourt f.context f.incumbent refs,e.authenticated refs,
    fact "Die bezeichnete Ernennung hält sich im sachlichen Umfang der testamentarischen Ermächtigung"
      f.nominationWithinThisAuthorization refs,
    .check "Der ernennende Vollstrecker bezeichnet eine andere Person" (!e.nominees.contains f.incumbent),
    match f.kind with
    | .coExecutors => .top
    | .successor => .check "Der Vollstrecker hat einen Nachfolger bestimmt" (e.nominees.length == 1)]

def ExecutorNomination.findings (f : ExecutorNomination) : List (Branch String) :=
  let ref := f.kind.source
  let persons := String.intercalate ", " f.declaration.nominees
  let result := match f.kind with
    | .coExecutors => "Der Testamentsvollstrecker hat Mitvollstrecker ernannt: " ++ persons ++ "."
    | .successor => "Der Testamentsvollstrecker hat als Nachfolger ernannt: " ++ persons ++ "."
  [emit "2199-authority-to-appoint-coexecutor-or-successor" f.incumbent
      "Die testamentarische Ermächtigung zur geprüften Ernennung ist belegt." [ref] f.authorized f.context.will.executed.time,
   emit "2199-nomination-made-by-the-authorized-executor" f.context.estate result
      [ref,executorFormSource] f.effective f.declaration.received.time]

structure CourtAppointment where
  context : Context
  nominees : List String
  order : String
  issued : Observed := {}
  testatorRequestedProbateCourtToAppoint : Evidence := .unknown
  actualAppointmentWithinRequest : Evidence := .unknown
  deriving Repr

def CourtAppointment.mayAppoint (f : CourtAppointment) : Guard :=
  let refs := [courtSource]
  let c := f.context
  .all [c.bound refs,c.courtIdentified c.probateCourt refs,
    fact "Der Erblasser hat das Nachlassgericht in diesem Testament um Ernennung ersucht"
      f.testatorRequestedProbateCourtToAppoint refs]

def CourtAppointment.appointed (f : CourtAppointment) : Guard :=
  let refs := [courtSource]
  .all [f.mayAppoint,named f.nominees f.context.will.testator,
    .check "Gerichtlicher Ernennungsbeschluss ist bezeichnet" !f.order.isEmpty,
    f.issued.byTime "Gericht hat den Ernennungsbeschluss erlassen" f.context.asOf refs,
    ordered f.context.death f.issued "Die Ernennung durch das Nachlassgericht folgt dem Erbfall" refs true,
    fact "Das Nachlassgericht hat die bezeichnete Person im Umfang des Ersuchens tatsächlich ernannt"
      f.actualAppointmentWithinRequest refs]

structure Hearing where
  key : OfficeKey
  order : String
  interestedPerson : String
  heard : Observed := {}
  heardInThisMatter : Evidence := .unknown
  record : String := ""
  deriving Repr

private def inconsistent (a b : Evidence) : Bool :=
  a == .disputed || b == .disputed || (a == .yes && b == .no) || (a == .no && b == .yes)

def Hearing.conflictsWith (h other : Hearing) : Bool :=
  let sameRecord := !h.record.isEmpty && h.record == other.record
  let sameUnidentifiedTime := (h.record.isEmpty || other.record.isEmpty) &&
    h.heard.time.isSome && h.heard.time == other.heard.time
  let differentConfirmedTime := h.heard.occurred == .yes && other.heard.occurred == .yes &&
    h.heard.time.isSome && other.heard.time.isSome && h.heard.time != other.heard.time
  h.key == other.key && h.order == other.order && h.interestedPerson == other.interestedPerson &&
    (sameRecord || sameUnidentifiedTime) &&
    (inconsistent h.heard.occurred other.heard.occurred ||
      inconsistent h.heardInThisMatter other.heardInThisMatter || differentConfirmedTime)

def Hearing.qualifiesBefore (hearing : Hearing) (f : CourtAppointment) (records : List Hearing) : Guard :=
  let refs := [hearingSource]
  .all [
    .check "Die Anhörung gehört genau zum gerichtlichen Ernennungsverfahren"
      (hearing.key == f.context.key && hearing.order == f.order && !hearing.interestedPerson.isEmpty),
    ordered f.context.death hearing.heard "Die gerichtliche Anhörung fand seit Erbfall statt" refs,
    ordered hearing.heard f.issued "Die Anhörung ging der Ernennung voraus" refs true,
    if records.any (hearing.conflictsWith ·) then
      contested "Belege zu derselben möglichen Anhörung widersprechen einander" refs
    else .all [hearing.heard.byTime "Beteiligte Person wurde vor gerichtlicher Ernennung angehört" f.context.asOf refs,
      fact "Anhörung war nach ihrem Gegenstand auf diesen Ernennungsbeschluss gerichtet" hearing.heardInThisMatter refs]]

structure HearingReview where
  key : OfficeKey
  order : String
  interestedPersons : List String
  rosterLegallyComplete : Evidence := .unknown
  hearings : List Hearing := []
  significantDelayWouldResult : Evidence := .unknown
  disproportionateCostsWouldResult : Evidence := .unknown
  deriving Repr

def HearingReview.bound (h : HearingReview) (f : CourtAppointment) (refs : List String) : Guard :=
  if h.key != f.context.key || h.order != f.order || h.order.isEmpty then
    gap "Anhörungsverlauf betrifft den bezeichneten gerichtlichen Ernennungsvorgang" refs
  else f.mayAppoint

def HearingReview.excused (h : HearingReview) (f : CourtAppointment) : Guard :=
  let refs := [hearingExceptionSource]
  .all [h.bound f refs,.any [
    fact "Eine Anhörung würde die Ernennung erheblich verzögern" h.significantDelayWouldResult refs,
    fact "Eine Anhörung wäre mit unverhältnismäßigen Kosten verbunden" h.disproportionateCostsWouldResult refs]]

def HearingReview.shouldHear (h : HearingReview) (f : CourtAppointment) : Guard :=
  .all [h.bound f [hearingSource],.deny (h.excused f)]

def HearingReview.heardAllBefore (h : HearingReview) (f : CourtAppointment) : Guard :=
  let refs := [hearingSource]
  .all [h.bound f refs,f.appointed,
    fact "Alle vor Ernennung zu berücksichtigenden Beteiligten sind rechtlich ermittelt" h.rosterLegallyComplete refs,
    .check "Die Beteiligten sind vollständig und ohne doppelte Personenkennzeichen bezeichnet"
      (h.interestedPersons.all (!·.isEmpty) && h.interestedPersons.eraseDups.length == h.interestedPersons.length),
    .all (h.interestedPersons.map fun person =>
      match h.hearings.filter (fun x => x.interestedPerson == person && x.key == h.key && x.order == h.order) with
      | [] => gap s!"Anhörung der beteiligten Person {person} in dieser Ernennungssache" refs
      | records => .any (records.map (fun hearing => hearing.qualifiesBefore f records)))]

def CourtAppointment.findings (f : CourtAppointment) (h : HearingReview) : List (Branch String) :=
  let c := f.context
  [emit "2200-probate-court-may-appoint-on-request-in-the-will" c.estate
      "Das Nachlassgericht kann auf das testamentarische Ersuchen hin einen Testamentsvollstrecker ernennen."
      [courtSource] f.mayAppoint c.will.executed.time,
   emit "2200-probate-court-has-made-the-appointment" c.estate
      ("Das Nachlassgericht hat ernannt: " ++ String.intercalate ", " f.nominees ++ ".")
      [courtSource] f.appointed f.issued.time,
   emit "2200-hearing-of-parties-required-before-appointment" c.estate
      "Die Beteiligten sollen vor der Ernennung angehört werden."
      [hearingSource] (h.shouldHear f),
   emit "2200-hearing-requirement-limited-by-delay-or-cost" c.estate
      "Die festgestellte erhebliche Verzögerung oder unverhältnismäßigen Kosten stehen der vorherigen Anhörung entgegen."
      [hearingExceptionSource] (h.excused f),
   emit "2200-hearings-occurred-before-this-appointment" c.estate
      "Die konkret zu berücksichtigenden Beteiligten wurden vor der Ernennung in dieser Sache angehört."
      [hearingSource] (h.heardAllBefore f) f.issued.time]

namespace Examples

private def context (id : String) (asOf : Tick := 90) : Context :=
  ⟨⟨⟨id,"",asOf,.yes⟩,"Testament W71","Judith",Observed.at 5⟩,
    "Nachlass N71","Vollstreckerklausel V71",20,Observed.at 20,.yes,"Nachlassgericht Nord",.yes⟩

private def direct (id : String) : DirectAppointment :=
  ⟨context id,["Mina","Hannes"],.yes⟩

private def accepted (c : Context) (who : String := "Mina") : Acceptance :=
  ⟨c.key,who,"Ernennung V71",Observed.at 31,.yes⟩

private def replaceAt (a : DirectAppointment) (vacancyAt : Tick) (timing : TimingOfVacancy) : ReplacementAppointment :=
  ⟨a,⟨a.context.key,"Mina","Ausfall V73",Observed.at vacancyAt,.yes,timing⟩,"Yara",.yes⟩

private def paper : Form.Facts := {declarations := .single {actualDocument := .yes,certifiedPaperSignature := .yes}}
private def unsigned : Form.Facts := {declarations := .single {
    actualDocument := .yes
    handwrittenNameSignature := .yes
    certifiedPaperSignature := .no
    certifiedPaperMark := .no
    actualElectronicDocument := .no}, jointNotarialRecording := .no, judicialSettlement := .no}

private def declaration (c : Context) (actor : String) (people : List String) (receivedAt : Tick := 46) : Declaration :=
  ⟨c.key,"Erklärung E71",actor,c.probateCourt,people,Observed.at 38,Observed.at receivedAt,.yes,.yes,paper⟩

private def authorization (id : String) : ThirdAuthority := ⟨context id,"Inez",.yes⟩

private def probateDeadline (a : ThirdAuthority) : ProbateDeadline :=
  ⟨a.context.key,a.person,a.context.probateCourt,"Hannes","Antrag 21","Beschluss 9",
    Observed.at 25,Observed.at 28,Observed.at 29,.yes,.yes,50⟩

private def thirdChooses (id : String) (receivedAt : Tick := 46) : ThirdDetermination :=
  let a := authorization id
  { authority := a
    declaration := declaration a.context a.person ["Nila"] receivedAt
    deadline := .ordered (probateDeadline a)
    scopeOfAuthorizationCoversThisNomination := .yes }

private def earlyChoice (id : String) (earlyReview : Evidence := .unknown) : ThirdDetermination :=
  let f := thirdChooses id
  { f with
    declaration := {f.declaration with made := Observed.at 16,received := Observed.at 17}
    earlyDeclarationLegallyUsableAfterDeath := earlyReview }

private def byExecutor (id : String) (kind : NominationKind) (nominees : List String) : ExecutorNomination :=
  let c := context id
  ⟨c,"Mina",accepted c,declaration c "Mina" nominees,kind,.yes,.yes,.yes,none⟩

private def officeEndsAt (f : ExecutorNomination) (atTime : Tick) : OfficeEnd :=
  ⟨f.context.key,f.incumbent,f.accepted.appointment,Observed.at atTime,.yes⟩

private def byCourt (id : String) : CourtAppointment :=
  ⟨context id,["Karl"],"Amtsbeschluss G72",Observed.at 49,.yes,.yes⟩

private def hearing (f : CourtAppointment) (who : String) (heardAt : Tick) : Hearing :=
  ⟨f.context.key,f.order,who,Observed.at heardAt,.yes,s!"Anhörung {who} bei {heardAt}"⟩

private def reviewHearing (f : CourtAppointment) : HearingReview :=
  ⟨f.context.key,f.order,["Pia","Hannes"],.yes,[hearing f "Pia" 42,hearing f "Hannes" 46],.no,.no⟩

private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem the_testator_can_appoint_several_executors_and_replace_before_or_after_acceptance :
    let a := direct "direct"
    let before := replaceAt a 29 (.beforeAcceptance .yes)
    let after := replaceAt a 40 (.afterAcceptance (accepted a.context))
    let wrongOrder := replaceAt a 30 (.afterAcceptance (accepted a.context))
    a.appoints.established &&
    ({a with nominees := ["Mina"]}.appoints).established &&
    ({a with nominees := ["Mina","Mina"]}.appoints).established false &&
    before.appoints.established &&
    after.appoints.established &&
    wrongOrder.appoints.established false &&
    ({after with vacancy := {after.vacancy with event := .absent}}.appoints).established false := by decide

theorem a_thirds_declaration_requires_the_right_court_and_public_authentication :
    let f := thirdChooses "declares"
    let uncertified := {f with declaration := {f.declaration with form := unsigned}}
    let recorded := {f with declaration := {f.declaration with form := {jointNotarialRecording := .yes}}}
    let wrongCourt := {f with declaration := {f.declaration with court := "Nachlassgericht Süd"}}
    f.effective.established &&
    uncertified.effective.established false &&
    recorded.effective.established &&
    wrongCourt.effective.established false &&
    undecided ({f with declaration := {f.declaration with received := {}}}.effective) := by decide

theorem probate_deadline_cuts_off_later_receipt_but_preserves_earlier_declaration :
    let timely := thirdChooses "deadline" 49
    let late := thirdChooses "deadline" 50
    let altered := {late with deadline := .ordered {probateDeadline late.authority with
      applicantLegallyInterestedInThisAppointment := .no}}
    timely.effective.established &&
    (timely.deadline.expired timely.authority).established &&
    late.effective.established false &&
    (altered.deadline.expired late.authority).established false &&
    ({late with deadline := .noneInThisScope .yes}.effective).established &&
    undecided ({late with deadline := .unknown}.effective) := by decide

theorem only_an_operative_deadline_can_bar_the_selection_when_it_takes_effect :
    let f := thirdChooses "ignorable-deadline" 54
    let term := probateDeadline f.authority
    let invalid := {term with applicantLegallyInterestedInThisAppointment := .no}
    let future := {term with
      applied := Observed.at 92
      issued := Observed.at 95
      effectiveNotice := Observed.at 98
      firstExcluded := 103 }
    let other := {term with chooser := "Andere Person"}
    ({f with deadline := .ordered invalid}.effective).established &&
    ({f with deadline := .ordered future}.effective).established &&
    (DeadlineReview.expired (.ordered invalid) f.authority).established false &&
    (DeadlineReview.expired (.ordered future) f.authority).established false &&
    ({f with deadline := .incomplete term}.effective).established false &&
    undecided ({f with deadline := .incomplete invalid}.effective) &&
    undecided ({f with deadline := .ordered other}.effective) := by decide

theorem predeath_declaration_needs_a_legal_basis_to_take_effect_from_the_opening :
    let early := earlyChoice "predeath"
    let approved := {early with earlyDeclarationLegallyUsableAfterDeath := .yes}
    let excluded := {early with earlyDeclarationLegallyUsableAfterDeath := .no}
    let approvedWithLaterReceipt := {approved with declaration := {approved.declaration with received := Observed.at 45}}
    let receiptTime := fun (f : ThirdDetermination) =>
      (f.findings.find? (fun b => b.id == "2198-declaration-reached-the-correct-probate-court")).bind (·.eventAt)
    let effectTime := fun (f : ThirdDetermination) =>
      (f.findings.find? (fun b => b.id == "2198-delegated-selection-was-validly-made")).bind (·.eventAt)
    receiptTime early == some 17 &&
    undecided early.effective &&
    (effectTime early).isNone &&
    approved.effective.established &&
    effectTime approved == some approved.authority.context.fall &&
    effectTime approvedWithLaterReceipt == some 45 &&
    excluded.effective.established false := by decide

theorem the_executor_can_appoint_multiple_coexecutors_or_one_successor_in_the_same_form :
    let co := byExecutor "co-executor" .coExecutors ["Nila","Ron"]
    let succeeds := byExecutor "successor" .successor ["Nila"]
    let tooMany := byExecutor "successor" .successor ["Nila","Ron"]
    let afterOffice := {co with recordedOfficeEnd := some (officeEndsAt co 36)}
    let reachedAfterDeath := {succeeds with recordedOfficeEnd := some (officeEndsAt succeeds 42)}
    let beforeAcceptance := {co with accepted := {co.accepted with accepted := Observed.at 44}}
    let noCertificate := {succeeds with declaration := {succeeds.declaration with form := unsigned}}
    co.effective.established &&
    succeeds.effective.established &&
    tooMany.effective.established false &&
    afterOffice.effective.established false &&
    reachedAfterDeath.effective.established &&
    beforeAcceptance.effective.established false &&
    noCertificate.effective.established false &&
    ({succeeds with authorizedForThisKindByTestator := .no}.effective).established false := by decide

theorem office_end_facts_are_relevant_only_to_authority_when_the_declaration_is_made :
    let f := byExecutor "office-end" .successor ["Nila"]
    let harmless := {f with recordedOfficeEnd := some {(officeEndsAt f 34) with actuallyEndedThisOffice := .no}}
    let future := {f with recordedOfficeEnd := some (officeEndsAt f (f.context.asOf + 1))}
    let previous := {f with recordedOfficeEnd := some (officeEndsAt f 34)}
    let disputed := {f with recordedOfficeEnd := some {(officeEndsAt f 34) with actuallyEndedThisOffice := .disputed}}
    let sameTime := {f with recordedOfficeEnd := some (officeEndsAt f 38)}
    harmless.effective.established &&
    future.effective.established &&
    previous.effective.established false &&
    undecided disputed.effective &&
    undecided sameTime.effective := by decide

theorem probate_court_discretion_and_hearing_duties_are_separate :
    let f := byCourt "court"
    let review := reviewHearing f
    let noAppointment := {f with issued := .absent}
    let delayed := {review with significantDelayWouldResult := .yes}
    let costly := {review with disproportionateCostsWouldResult := .yes}
    let late := {review with hearings := [hearing f "Pia" 42,hearing f "Hannes" 52]}
    f.appointed.established &&
    noAppointment.mayAppoint.established &&
    noAppointment.appointed.established false &&
    ({f with testatorRequestedProbateCourtToAppoint := .no}.mayAppoint).established false &&
    (review.shouldHear f).established &&
    (review.heardAllBefore f).established &&
    (delayed.excused f).established && (delayed.shouldHear f).established false &&
    (costly.excused f).established &&
    (late.heardAllBefore f).established false &&
    undecided ({review with disproportionateCostsWouldResult := .unknown}.shouldHear f) := by decide

theorem a_person_can_be_heard_more_than_once_before_the_same_court_decision :
    let f := byCourt "repeated-hearing"
    let h := reviewHearing f
    let first := hearing f "Pia" 42
    let second := hearing f "Pia" 45
    let otherPerson := hearing f "Hannes" 46
    let late := hearing f "Pia" 51
    let negative := {first with heardInThisMatter := .no}
    let dateConflict := {first with heard := Observed.at 51}
    ({h with hearings := [first,second,otherPerson]}.heardAllBefore f).established &&
    ({h with hearings := [first,late,otherPerson]}.heardAllBefore f).established &&
    undecided ({h with hearings := [first,negative,otherPerson]}.heardAllBefore f) &&
    undecided ({h with hearings := [first,dateConflict,otherPerson]}.heardAllBefore f) &&
    ({h with hearings := [first,dateConflict,second,otherPerson]}.heardAllBefore f).established := by decide

private def showCase (c : Context) (description : String) (findings : List (Branch String)) : PackageCase :=
  ({c.will.review with description} : Evaluation).toCase findings
    ["Die geprüfte Ernennung, Befugnis und gerichtliche Verfahrenshandlung sind derselben testamentarischen Anordnung und demselben Nachlass zugeordnet.",
     "Die persönliche Eignung der ernannten Personen und die Aufnahme des Amts bedürfen eigener Feststellungen."]

def cases : List PackageCase := [
  (let f := direct "TV2197-mehrere-testamentsvollstrecker"
   showCase f.context "Der Erblasser hat zwei bestimmte Testamentsvollstrecker in seinem Testament ernannt." [f.finding]),
  (let a := direct "TV2197-ausfall-vor-amtsannahme"
   let f := replaceAt a 29 (.beforeAcceptance .yes)
   showCase a.context "Eine Ernannte fällt vor Annahme des Amts weg. Eine andere Person ist im Testament für gerade diesen Wegfall vorgesehen." [a.finding,f.finding]),
  (let a := direct "TV2197-ausfall-nach-amtsannahme"
   let f := replaceAt a 40 (.afterAcceptance (accepted a.context))
   showCase a.context "Eine Ernannte hat das Amt angenommen und fällt später weg. Das Testament nennt die dafür bestimmte Ersatzperson." [a.finding,f.finding]),
  (let f := thirdChooses "TV2198-bestimmung-des-dritten-beim-nachlassgericht"
   showCase f.authority.context "Der testamentarisch ermächtigte Dritte erklärt beim Nachlassgericht in beglaubigter Form die Bestimmung." f.findings),
  (let f := thirdChooses "TV2198-unbeglaubigte-unterschrift"
   let deficient := {f with declaration := {f.declaration with form := unsigned}}
   showCase f.authority.context "Die schriftlich unterzeichnete Bestimmung geht dem richtigen Nachlassgericht zu. Die gesetzliche Beglaubigung fehlt." deficient.findings),
  (let f := thirdChooses "TV2198-falsches-nachlassgericht"
   let wrong := {f with declaration := {f.declaration with court := "Nachlassgericht Süd"}}
   showCase f.authority.context "Die Bestimmung geht einem für diesen Nachlass nicht zuständigen Gericht zu." wrong.findings),
  (let f := thirdChooses "TV2198-fristgerechter-zugang" 49
   showCase f.authority.context "Die wirksam gesetzte Frist ist bei der Prüfung schon verstrichen. Der Zugang der Bestimmung erfolgte noch innerhalb der Frist." f.findings),
  (let f := thirdChooses "TV2198-zugang-erst-nach-fristablauf" 50
   showCase f.authority.context "Der Dritte gibt seine Erklärung vor Fristablauf ab. Beim zuständigen Nachlassgericht geht sie erst ab der ersten ausgeschlossenen Zeit ein." f.findings),
  (let f := thirdChooses "TV2198-fristsetzung-auf-antrag-einer-unbeteiligten-person" 54
   let t := {probateDeadline f.authority with applicantLegallyInterestedInThisAppointment := .no}
   showCase f.authority.context "Bei Zugang der Bestimmung ist die einzige erfasste Frist rechnerisch verstrichen. Der Antragsteller war nachweislich kein Beteiligter."
     {f with deadline := .ordered t}.findings),
  (let f := thirdChooses "TV2198-fristbeschluss-nach-bewertungsstichtag"
   let t := {probateDeadline f.authority with
     applied := Observed.at 92
     issued := Observed.at 95
     effectiveNotice := Observed.at 98
     firstExcluded := 103 }
   showCase f.authority.context "Das Nachlassgericht setzt die einzige erfasste Frist erst nach Zugang und Bewertungszeitpunkt."
     {f with deadline := .ordered t}.findings),
  (let f := earlyChoice "TV2198-zugang-vor-erbfall"
   showCase f.authority.context "Die beglaubigte Bestimmung geht vor dem Erbfall zu. Die rechtliche Verwendbarkeit der vorzeitig abgegebenen Erklärung ist ungeklärt." f.findings),
  (let f := earlyChoice "TV2198-vorherige-erklaerung-rechtlich-verwendbar" .yes
   showCase f.authority.context "Die Bestimmung geht vor dem Erbfall zu. Für diese Erklärung ist rechtlich geprüft, dass sie mit dem Erbfall wirksam werden kann." f.findings),
  (let f := byExecutor "TV2199-zwei-mitvollstrecker" .coExecutors ["Nila","Ron"]
   showCase f.context "Die Vollstreckerin hat das Amt angenommen. Von der testamentarischen Ermächtigung erfasst ernennt sie zwei Mitvollstrecker." f.findings),
  (let f := byExecutor "TV2199-beglaubigte-nachfolgerernennung" .successor ["Nila"]
   showCase f.context "Die testamentarisch ermächtigte Vollstreckerin ernennt einen Nachfolger durch öffentlich beglaubigte Erklärung gegenüber dem Nachlassgericht." f.findings),
  (let f := byExecutor "TV2199-nachfolgerernennung-nach-amtsverlust" .successor ["Nila"]
   let noLongerInOffice := {f with recordedOfficeEnd := some (officeEndsAt f 36)}
   showCase f.context "Die Ernennungserklärung wird erst nach dem belegten Amtsende abgegeben."
     noLongerInOffice.findings),
  (let f := byExecutor "TV2199-zugang-nach-tod-der-vollstreckerin" .successor ["Nila"]
   let declaredInOffice := {f with recordedOfficeEnd := some (officeEndsAt f 42)}
   showCase f.context "Die ermächtigte Vollstreckerin gibt die beglaubigte Ernennung im Amt ab. Sie stirbt vor dem nachgewiesenen Zugang beim Nachlassgericht."
     declaredInOffice.findings),
  (let f := byExecutor "TV2199-kein-amtsende-durch-vorgang" .successor ["Nila"]
   let continuing := {f with recordedOfficeEnd := some {(officeEndsAt f 34) with actuallyEndedThisOffice := .no}}
   showCase f.context "Ein vor Abgabe dokumentierter Vorgang beendet das Amt nachweislich nicht." continuing.findings),
  (let f := byExecutor "TV2199-amtsende-nach-bewertungsstichtag" .successor ["Nila"]
   let continuing := {f with recordedOfficeEnd := some (officeEndsAt f (f.context.asOf + 1))}
   showCase f.context "Das belegte Amtsende folgt auf Abgabe, gerichtlichen Zugang und den Bewertungszeitpunkt." continuing.findings),
  (let f := byCourt "TV2200-gericht-ernennt-nach-anhoerung"
   showCase f.context "Der Erblasser hat das Nachlassgericht im Testament um die Ernennung ersucht. Das Gericht ernennt nach dokumentierter Anhörung der Beteiligten."
     (f.findings (reviewHearing f))),
  (let f := byCourt "TV2200-gericht-noch-ohne-ernennung"
   let pending := {f with issued := .absent,actualAppointmentWithinRequest := .unknown}
   showCase f.context "Das testamentarische Ersuchen ist rechtswirksam. Ein Ernennungsbeschluss ist noch nicht ergangen."
     (pending.findings (reviewHearing pending))),
  (let f := byCourt "TV2200-unverhaeltnismaessige-anhoerungskosten"
   let h := {reviewHearing f with disproportionateCostsWouldResult := .yes,hearings := []}
   showCase f.context "Die Anhörung hätte festgestellte unverhältnismäßige Kosten. Das Gericht hat die bezeichnete Person ernannt."
     (f.findings h)),
  (let f := byCourt "TV2200-anhoerung-erst-nach-ernennung"
   let h := {reviewHearing f with hearings := [hearing f "Pia" 42,hearing f "Hannes" 52]}
   showCase f.context "Ein Beteiligter ist erst nach Erlass des Ernennungsbeschlusses angehört worden."
     (f.findings h)),
  (let f := byCourt "TV2200-zwei-eindeutige-anhoerungen-einer-beteiligten-person"
   let h := reviewHearing f
   showCase f.context "Dieselbe Person ist vor dem gerichtlichen Beschluss in zwei getrennt dokumentierten Terminen angehört worden."
     (f.findings {h with hearings := h.hearings ++ [hearing f "Pia" 45]})),
  (let f := byCourt "TV2200-widerspruch-in-derselben-anhoerungsakte"
   let h := reviewHearing f
   let conflict := {hearing f "Pia" 42 with heardInThisMatter := .no}
   showCase f.context "Zwei Einträge zur selben Anhörung widersprechen einander in der Zuordnung zur Ernennung."
     (f.findings {h with hearings := h.hearings ++ [conflict]}))]

end Examples

def package : Package :=
  ⟨"testamentary-executor-appointment", "Ernennung, Auswahl und Nachfolge des Testamentsvollstreckers (§§ 2197–2200 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorAppointment
