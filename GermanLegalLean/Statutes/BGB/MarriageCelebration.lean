import GermanLegalLean.Statutes.BGB.MarriageImpediments
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.MarriageCelebration

open MarriageImpediments (Case Key)
open Deadlines (Date)

abbrev ordinarySource := "bgb.1310.1.1.marriage-declarations-before-registrar"
abbrev cooperationSource := "bgb.1310.1.2.registrar-must-assist-when-requirements-met"
abbrev apparentGroundSource := "bgb.1310.1.3.1.refuse-for-obvious-ground-under-1314-two"
abbrev foreignGroundSource := "bgb.1310.1.3.2.refuse-under-egbgb-article-13-three"
abbrev publicRegistrarSource := "bgb.1310.2.1.publicly-acting-registrar-with-register-entry"
abbrev healingSource := "bgb.1310.3.1.cure-by-mutual-declaration-official-act-and-cohabitation"
abbrev entrySource := "bgb.1310.3.1.1.marriage-register-entry"
abbrev birthRecordSource := "bgb.1310.3.1.2.common-child-birth-register-reference"
abbrev familyDeclarationSource := "bgb.1310.3.1.3.recorded-family-declaration-and-certificate"
abbrev presenceSource := "bgb.1311.1.personal-declaration-with-simultaneous-presence"
abbrev unconditionalSource := "bgb.1311.2.no-condition-or-time-designation"
abbrev ceremonySource := "bgb.1312.1.individual-questions-and-marriage-pronouncement"
abbrev witnessesSource := "bgb.1312.2.one-or-two-witnesses-if-both-request"

private def fact (refs : List String) (label : String) (ev : Evidence) : Guard := .fact label ev refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs, subject, outcome, g, if g.established then time else none⟩

structure RegistryEntry where
  marriage : Key
  recorder : String
  id : String
  recordedAt : Tick
  actualEntryInMarriageRegister : Evidence := .unknown
  deriving Repr

def RegistryEntry.qualifies (e : RegistryEntry) (c : Case) (who : String) (refs : List String) : Guard := .all [
  .check "Registereintrag und eintragende Person sind derselben Eheschließung zugeordnet"
    (e.marriage == c.key && e.recorder == who && !e.id.isEmpty),
  .check "Registereintrag liegt bei der Eheschließung oder zwischen ihr und dem Prüfzeitpunkt"
    (c.atTime ≤ e.recordedAt && e.recordedAt ≤ c.asOf),
  fact refs "Der bezeichnete Eintrag im Eheregister ist tatsächlich vorgenommen worden" e.actualEntryInMarriageRegister]

inductive OfficerStatus where
  | registrar (actsAsCompetentRegistrarForThisMarriage : Evidence)
  | apparentRegistrar (personIsNotARegistrar publiclyExercisedThisOffice : Evidence) (entry : RegistryEntry)
  | other | unknown | disputed
  deriving Repr

structure Officer where
  marriage : Key
  person : String
  status : OfficerStatus
  deriving Repr

def Officer.apparent (o : Officer) (c : Case) : Guard :=
  let refs := [publicRegistrarSource]
  .all [c.scope refs,
    .check "Die Person übt das Standesamt für genau diese Eheschließung aus"
      (o.marriage == c.key && !o.person.isEmpty && !c.key.contains o.person),
    match o.status with
    | .apparentRegistrar notOfficer publicAct entry => .all [
      fact refs "Die betreffende Person war kein Standesbeamter" notOfficer,
      fact refs "Sie übte das Amt des Standesbeamten öffentlich aus" publicAct,
      entry.qualifies c o.person refs]
    | .registrar _ | .other => .bottom
    | .unknown => fact refs "Öffentliche Amtsausübung und Eheregistereintrag sind geprüft" .unknown
    | .disputed => fact refs "Öffentliche Amtsausübung oder Eheregistereintrag sind streitig" .disputed]

def Officer.qualifies (o : Officer) (c : Case) : Guard :=
  let refs := [ordinarySource, publicRegistrarSource]
  .all [c.scope refs,
    .check "Der Standesbeamte ist dieser Eheschließung zugeordnet"
      (o.marriage == c.key && !o.person.isEmpty && !c.key.contains o.person),
    match o.status with
    | .registrar e => fact refs "Die Person hat als zuständiger Standesbeamter für diese Ehe gehandelt" e
    | .apparentRegistrar .. => o.apparent c
    | .other => .bottom
    | .unknown => fact refs "Standesbeamteneigenschaft der konkret bezeichneten Person ist geprüft" .unknown
    | .disputed => fact refs "Standesbeamteneigenschaft ist streitig" .disputed]

structure Consent where
  marriage : Key
  party : String
  ceremony : String
  receivedBy : String
  givenAt : Tick
  declaredActualIntentToMarryTheOther : Evidence := .unknown
  givenBeforeNamedRecipient : Evidence := .unknown
  personallyDeclared : Evidence := .unknown
  bothPartiesPresentThen : Evidence := .unknown
  containsCondition : Evidence := .unknown
  containsTimeDesignation : Evidence := .unknown
  deriving Repr

structure Declarations where
  marriage : Key
  ceremony : String
  first : Consent
  second : Consent
  deriving Repr

private def Consent.bound (d : Consent) (c : Case) (who ceremony : String) (refs : List String) : Guard :=
  .all [.check "Erklärung ist der bestimmten Person, dem anderen Beteiligten und dem Eheschließungsvorgang zugeordnet"
      (d.marriage == c.key && d.party == who && d.ceremony == ceremony && !ceremony.isEmpty),
    .check "Erklärung liegt bis zum geprüften Abschluss der Eheschließung" (d.givenAt ≤ c.atTime),
    fact refs "Die bezeichnete Person hat erklärt, die Ehe mit der anderen eingehen zu wollen"
      d.declaredActualIntentToMarryTheOther]

def Declarations.exchanged (d : Declarations) (c : Case) (refs : List String) : Guard := .all [
  c.scope refs,
  .check "Die beiden Erklärungen gehören zum konkret bezeichneten Eheschließungsvorgang"
    (d.marriage == c.key && !d.ceremony.isEmpty && max d.first.givenAt d.second.givenAt == c.atTime),
  d.first.bound c c.key.first d.ceremony refs,
  d.second.bound c c.key.second d.ceremony refs]

def Declarations.personalAndSimultaneous (d : Declarations) (c : Case) : Guard :=
  let refs := [presenceSource]
  .all [d.exchanged c refs,
    fact refs "Die erste Person erklärte selbst in gleichzeitiger Anwesenheit der Beteiligten"
      d.first.personallyDeclared,
    fact refs "Beide Personen waren bei Abgabe der ersten Erklärung anwesend" d.first.bothPartiesPresentThen,
    fact refs "Die zweite Person erklärte selbst in gleichzeitiger Anwesenheit der Beteiligten"
      d.second.personallyDeclared,
    fact refs "Beide Personen waren bei Abgabe der zweiten Erklärung anwesend" d.second.bothPartiesPresentThen]

def Declarations.unconditional (d : Declarations) (c : Case) : Guard :=
  let refs := [unconditionalSource]
  .all [d.exchanged c refs,
    .deny (.any [
      fact refs "Erste Erklärung enthält eine Bedingung" d.first.containsCondition,
      fact refs "Zweite Erklärung enthält eine Bedingung" d.second.containsCondition,
      fact refs "Erste Erklärung enthält eine Zeitbestimmung" d.first.containsTimeDesignation,
      fact refs "Zweite Erklärung enthält eine Zeitbestimmung" d.second.containsTimeDesignation])]

def Declarations.beforeThisOfficer (d : Declarations) (o : Officer) (refs : List String) : Guard :=
  .all [
    .check "Beide Erklärungen wurden vor derselben hierfür maßgeblichen Person abgegeben"
      (d.first.receivedBy == o.person && d.second.receivedBy == o.person),
    fact refs "Die erste Erklärung ist vor der zugeordneten Person abgegeben" d.first.givenBeforeNamedRecipient,
    fact refs "Die zweite Erklärung ist vor der zugeordneten Person abgegeben" d.second.givenBeforeNamedRecipient]

def ordinaryForm (c : Case) (o : Officer) (d : Declarations) : Guard :=
  .all [o.qualifies c, d.personalAndSimultaneous c, d.unconditional c,
    d.beforeThisOfficer o [ordinarySource]]

def celebrationFormRules (c : Case) (o : Officer) (d : Declarations) : List (Branch String) := [
  emit "1310-marriage-declarations-in-ordinary-form" c.key.marriage
    "Die Erklärungen vor dem Standesbeamten entsprechen der ordentlichen Form der Eheschließung."
    [ordinarySource, presenceSource, unconditionalSource] (ordinaryForm c o d) (some c.atTime),
  emit "1310-apparent-officer-deemed-registrar" o.person
    "Die öffentlich handelnde Person gilt für diese Ehe aufgrund des zugeordneten Eheregistereintrags als Standesbeamter."
    [publicRegistrarSource] (o.apparent c) (some c.atTime),
  emit "1311-both-declarations-personal-in-joint-presence" c.key.marriage
    "Beide Beteiligten haben ihre Erklärungen persönlich bei gleichzeitiger Anwesenheit abgegeben."
    [presenceSource] (d.personalAndSimultaneous c) (some c.atTime),
  emit "1311-no-condition-or-time-designation" c.key.marriage
    "Beide Erklärungen sind ohne Bedingung und ohne Zeitbestimmung abgegeben."
    [unconditionalSource] (d.unconditional c) (some c.atTime)]

inductive ForeignAgeReview where
  | ineffective | annulmentInConsideration | noSuchGround | unknown | disputed
  deriving Repr

def ForeignAgeReview.requiresRefusal (f : ForeignAgeReview) : Guard :=
  let refs := [foreignGroundSource]
  match f with
  | .ineffective | .annulmentInConsideration => .top
  | .noSuchGround => .bottom
  | .unknown => fact refs "Unwirksamkeit oder in Betracht kommende Aufhebung nach Art. 13 Abs. 3 EGBGB geprüft" .unknown
  | .disputed => fact refs "Ehemündigkeit und Folge nach Art. 13 Abs. 3 EGBGB sind streitig" .disputed

structure CooperationReview where
  marriage : Key
  registrar : String
  checkedAt : Tick
  competentForThisWedding : Evidence := .unknown
  marriageRequirementsMet : Evidence := .unknown
  plainlyVoidableUnderSection1314Paragraph2 : Evidence := .unknown
  foreignAge : ForeignAgeReview := .unknown
  deriving Repr

def CooperationReview.scope (r : CooperationReview) (c : Case) (refs : List String) : Guard :=
  let k := c.key
  .all [.check "Prüfung betrifft das Paar und ein bezeichnetes für die Trauung zuständiges Amt"
      (r.marriage == k && !k.marriage.isEmpty && !k.first.isEmpty && !k.second.isEmpty &&
        k.first != k.second && !r.registrar.isEmpty && !k.contains r.registrar &&
        r.checkedAt ≤ c.atTime && r.checkedAt ≤ c.asOf),
    fact refs "Genau diese geplante Eheschließung und ihr Zeitpunkt werden rechtlich geprüft"
      c.legalReviewConcernsThisMarriageAtThisTime,
    fact refs "Die gepinnte Fassung ist für diese Eheschließung maßgeblich" c.pinnedRulesApply,
    fact refs "Der bezeichnete Standesbeamte ist für diese geplante Eheschließung zuständig" r.competentForThisWedding]

def CooperationReview.refuseForPlainGround (r : CooperationReview) : Guard :=
  fact [apparentGroundSource] "Die Aufhebbarkeit nach § 1314 Abs. 2 ist offenkundig"
    r.plainlyVoidableUnderSection1314Paragraph2

def cooperationRules (c : Case) (r : CooperationReview) : List (Branch String) :=
  let domestic := r.refuseForPlainGround
  let foreign := r.foreignAge.requiresRefusal
  [
    emit "1310-registrar-may-not-refuse-cooperation" r.registrar
      "Liegen die Eheschließungsvoraussetzungen vor, darf der Standesbeamte seine Mitwirkung nicht verweigern."
      [cooperationSource]
      (.all [r.scope c [cooperationSource], fact [cooperationSource] "Die Voraussetzungen der Eheschließung sind erfüllt"
        r.marriageRequirementsMet, .deny (.any [domestic, foreign])]) (some r.checkedAt),
    emit "1310-registrar-must-refuse-plain-annulment-ground" r.registrar
      "Wegen offenkundiger Aufhebbarkeit nach § 1314 Absatz 2 muss der Standesbeamte seine Mitwirkung verweigern."
      [apparentGroundSource] (.all [r.scope c [apparentGroundSource], domestic]) (some r.checkedAt),
    emit "1310-registrar-must-refuse-under-egbgb" r.registrar
      "Wegen Unwirksamkeit oder in Betracht kommender Aufhebung nach Art. 13 Absatz 3 EGBGB muss die Mitwirkung unterbleiben."
      [foreignGroundSource] (.all [r.scope c [foreignGroundSource], foreign]) (some r.checkedAt)]

structure CalendarPoint where
  time : Tick
  date : Date
  deriving Repr

def CalendarPoint.calendarOrder (earlier later : CalendarPoint) : Guard :=
  let days := compare earlier.date later.date
  if (earlier.time == later.time && days != .eq) || (earlier.time < later.time && days == .gt) then
    fact [healingSource] "Zeitmarken und Kalenderdaten des amtlichen Vorgangs und des Zusammenlebens widersprechen sich" .disputed
  else .top

inductive RecognitionKind where
  | marriageRegister (actualEntry : Evidence)
  | commonChildBirthRegister (child : String) (registrationOfChildsBirth sameCoupleAreParents
      marriageReferenceDuringThatRegistration : Evidence)
  | familyLawDeclaration (declaration certificate : String)
      (actuallyReceivedFromSpouses existingMarriageRequired certificateProvidedByLawAndIssued : Evidence)
  | other | unknown | disputed
  deriving Repr

def RecognitionKind.satisfies (k : RecognitionKind) : Guard :=
  match k with
  | .marriageRegister e => fact [entrySource] "Der Standesbeamte hat die Ehe in das Eheregister eingetragen" e
  | .commonChildBirthRegister child birth common linked => .all [
    .check "Das gemeinsame Kind ist bezeichnet" !child.isEmpty,
    fact [birthRecordSource] "Bei der Geburt wurde ein Geburtenregistereintrag für dieses Kind beurkundet" birth,
    fact [birthRecordSource] "Das Kind stammt rechtlich von beiden beurteilten Beteiligten ab" common,
    fact [birthRecordSource] "Der Standesbeamte hat dabei einen Hinweis auf genau diese Eheschließung eingetragen" linked]
  | .familyLawDeclaration statement certificate received necessary issued => .all [
    .check "Familienrechtliche Erklärung und gesetzliche Bescheinigung sind bezeichnet"
      (!statement.isEmpty && !certificate.isEmpty),
    fact [familyDeclarationSource] "Der Standesbeamte hat die Erklärung beider Beteiligter entgegengenommen" received,
    fact [familyDeclarationSource] "Für die Wirksamkeit der Erklärung ist eine bestehende Ehe erforderlich" necessary,
    fact [familyDeclarationSource] "Die dafür gesetzlich vorgesehene Bescheinigung ist den Beteiligten erteilt" issued]
  | .other => .bottom
  | .unknown => fact [healingSource] "Anerkennungsvorgang ist einem der gesetzlichen Tatbestände zugeordnet" .unknown
  | .disputed => fact [healingSource] "Anerkennungsvorgang oder rechtliche Zuordnung ist streitig" .disputed

def RecognitionKind.sources : RecognitionKind → List String
  | .marriageRegister _ => [entrySource]
  | .commonChildBirthRegister .. => [birthRecordSource]
  | .familyLawDeclaration .. => [familyDeclarationSource]
  | _ => [entrySource, birthRecordSource, familyDeclarationSource]

structure OfficialRecognition where
  marriage : Key
  registrar : String
  id : String
  completed : CalendarPoint
  registrarOfficiallyActedForThisMarriage : Evidence := .unknown
  legallyRelevantCompletionOfThisAct : Evidence := .unknown
  kind : RecognitionKind := .unknown
  deriving Repr

def OfficialRecognition.bound (r : OfficialRecognition) (c : Case) : Guard :=
  let refs := healingSource :: r.kind.sources
  .all [c.scope refs,
    .check "Anerkennung, Standesbeamter und Eheschließung sind verknüpft"
      (r.marriage == c.key && !r.registrar.isEmpty && !r.id.isEmpty && !c.key.contains r.registrar),
    .check "Vorgang wurde bei oder nach den Eheerklärungen bis zum Prüfzeitpunkt abgeschlossen"
      (c.atTime ≤ r.completed.time && r.completed.time ≤ c.asOf),
    fact refs "Ein Standesbeamter hat amtlich für diese Eheschließung gehandelt"
      r.registrarOfficiallyActedForThisMarriage,
    fact refs "Das kalendermäßige Datum ist dem rechtlich vollständigen Vorgang zugeordnet"
      r.legallyRelevantCompletionOfThisAct,
    r.kind.satisfies]

inductive EndOfLivingTogether where
  | otherOrOngoing
  | death (deceased : String) (actuallyDiedAtEnd : Evidence)
  | unknown | disputed
  deriving Repr

structure Cohabitation where
  marriage : Key
  officialAct : String
  began : CalendarPoint
  through : CalendarPoint
  endDescription : EndOfLivingTogether := .unknown
  livedContinuouslyAsSpousesDuringThisPeriod : Evidence := .unknown
  endpointsVerified : Evidence := .unknown
  deriving Repr

def Cohabitation.bound (p : Cohabitation) (r : OfficialRecognition) (c : Case) : Guard :=
  let refs := [healingSource]
  .all [
    .check "Zusammenleben und amtlicher Vorgang gehören zu derselben Ehe"
      (p.marriage == c.key && p.officialAct == r.id && p.began.time ≤ p.through.time && p.through.time ≤ c.asOf),
    .check "Die Zeit des Zusammenlebens reicht mindestens vom Abschluss des amtlichen Vorgangs bis zum geprüften Ende"
      (p.began.time ≤ r.completed.time && r.completed.time ≤ p.through.time),
    p.began.calendarOrder r.completed,
    r.completed.calendarOrder p.through,
    fact refs "Beide Beteiligte haben durchgehend in dem Zeitraum als Ehegatten miteinander gelebt"
      p.livedContinuouslyAsSpousesDuringThisPeriod,
    fact refs "Beginn und Ende des Zusammenlebens sind in den maßgeblichen Kalender eingetragen"
      p.endpointsVerified]

def Cohabitation.reached (p : Cohabitation) (r : OfficialRecognition) (years : Nat) : Guard :=
  let refs := [healingSource]
  if r.legallyRelevantCompletionOfThisAct == .yes && p.endpointsVerified == .yes then
    let dates := r.completed.calendarOrder p.through
    if dates.established then
      match (Deadlines.evaluate .statute (.period r.completed.date .event (.years years) .other)).firstAfter? with
      | some firstAfter => .check (s!"Mindestens {years} Jahre seit dem amtlichen Vorgang sind vollendet")
          (r.completed.time ≤ p.through.time && compare firstAfter p.through.date != .gt)
      | none => fact refs "Zeitgrenze für die vollendeten Ehejahre ist kalendermäßig bestimmt" .unknown
    else dates
  else fact refs "Die kalendermäßig maßgeblichen Zeitpunkte sind geprüft"
    (if r.legallyRelevantCompletionOfThisAct == .disputed || p.endpointsVerified == .disputed then .disputed else .unknown)

def Cohabitation.throughDeath (p : Cohabitation) (r : OfficialRecognition) (c : Case) : Guard :=
  let refs := [healingSource]
  .all [p.reached r 5,
    match p.endDescription with
    | .death who ev => .all [
        .check "Verstorbene Person ist einer der beiden Beteiligten" (c.key.contains who),
        fact refs "Das Zusammenleben reichte bis zum Tod genau dieser Person" ev]
    | .otherOrOngoing => .bottom
    | .unknown => fact refs "Der Endzeitpunkt als Tod eines der Beteiligten ist geprüft" .unknown
    | .disputed => fact refs "Der Tod eines Ehegatten am Ende des Zeitraums ist streitig" .disputed]

def healingRules (c : Case) (d : Declarations) (r : OfficialRecognition) (p : Cohabitation) :
    List (Branch String) :=
  let refs := healingSource :: r.kind.sources
  let qualified := .all [d.exchanged c refs, r.bound c, p.bound r c,
    .any [p.reached r 10, p.throughDeath r c]]
  [
    emit "1310-official-act-qualifies-for-statutory-cure" r.id
      "Der bezeichnete Vorgang erfüllt für diese Ehe eine der amtlichen Anerkennungsvoraussetzungen der Heilung."
      refs (r.bound c) (some r.completed.time),
    emit "1310-marriage-deemed-concluded-after-required-cohabitation" c.key.marriage
      "Die Ehe gilt nach § 1310 Absatz 3 als geschlossen, weil Erklärungen, amtlicher Vorgang und Zusammenleben belegt sind."
      refs qualified (some p.through.time)]

structure Solemnization where
  marriage : Key
  ceremony : String
  officer : String
  firstAskedAt : Tick
  secondAskedAt : Tick
  pronouncedAt : Tick
  askedIndividuallyAboutThisMarriage : Evidence := .unknown
  bothAnsweredThoseQuestionsAffirmatively : Evidence := .unknown
  declaredLawfullyMarried : Evidence := .unknown
  deriving Repr

def Solemnization.followsStatutoryProcedure (s : Solemnization) (c : Case) (o : Officer)
    (d : Declarations) : Guard :=
  let refs := [ceremonySource]
  .all [o.qualifies c, d.exchanged c refs, d.beforeThisOfficer o refs,
    .check "Trauung, Erklärungen und Standesbeamter sind derselben Eheschließung zugeordnet"
      (s.marriage == c.key && s.ceremony == d.ceremony && s.officer == o.person),
    .check "Jede Frage wurde spätestens bei der dazugehörigen Antwort gestellt. Der Ausspruch folgte den Antworten"
      (s.firstAskedAt ≤ d.first.givenAt && s.secondAskedAt ≤ d.second.givenAt &&
        c.atTime ≤ s.pronouncedAt && s.pronouncedAt ≤ c.asOf),
    fact refs "Der Standesbeamte hat beide einzeln zu dieser beabsichtigten Ehe befragt" s.askedIndividuallyAboutThisMarriage,
    fact refs "Beide haben die jeweils ihnen gestellte Frage bejaht" s.bothAnsweredThoseQuestionsAffirmatively,
    fact refs "Der Standesbeamte erklärte anschließend die rechtmäßige Eheverbindung kraft Gesetzes" s.declaredLawfullyMarried]

structure Witnesses where
  marriage : Key
  ceremony : String
  persons : List String
  bothPartiesWishedWitnesses : Evidence := .unknown
  presentAtThisWedding : Evidence := .unknown
  deriving Repr

def Witnesses.qualify (w : Witnesses) (c : Case) (d : Declarations) : Guard :=
  let refs := [witnessesSource]
  .all [d.exchanged c refs,
    .check "Ein oder zwei Personen sind zusätzlich zu den Eheschließenden und dem Standesbeamten als Zeugen zugeordnet"
      (w.marriage == c.key && w.ceremony == d.ceremony && (w.persons.length == 1 || w.persons.length == 2) &&
        w.persons.eraseDups.length == w.persons.length &&
        w.persons.all (fun name => !name.isEmpty && !c.key.contains name &&
          name != d.first.receivedBy && name != d.second.receivedBy)),
    fact refs "Beide Eheschließenden haben die Anwesenheit der bezeichneten Zeugen gewünscht" w.bothPartiesWishedWitnesses,
    fact refs "Die Zeugen waren bei dieser Eheschließung anwesend" w.presentAtThisWedding]

def ceremonyRules (c : Case) (o : Officer) (d : Declarations) (s : Solemnization) (w : Witnesses) :
    List (Branch String) := [
  emit "1312-individual-questions-and-subsequent-pronouncement" c.key.marriage
    "Der Standesbeamte hat beide einzeln befragt und nach beider Ja die rechtmäßige Eheverbindung ausgesprochen."
    [ceremonySource] (s.followsStatutoryProcedure c o d) (some s.pronouncedAt),
  emit "1312-witnesses-present-at-both-parties-request" c.key.marriage
    "Ein oder zwei Zeugen waren bei dieser Trauung auf Wunsch beider Eheschließenden anwesend."
    [witnessesSource] (.all [w.qualify c d,
      .check "Die für diese Eheschließung als Standesbeamter auftretende Person ist von den Zeugen verschieden"
        (!w.persons.contains o.person)]) (some c.atTime)]

namespace Examples

open Std.Time

private def c : Case := ⟨⟨"Ehe E21", "Minh", "Seda"⟩, 32, 200, .yes, .yes⟩
private def officer : Officer := ⟨c.key, "Florian", .registrar .yes⟩
private def consent (who : String) (t : Tick) : Consent :=
  ⟨c.key, who, "Trauung C48", officer.person, t, .yes, .yes, .yes, .yes, .no, .no⟩
private def declarations : Declarations :=
  ⟨c.key, "Trauung C48", consent c.key.first 31, consent c.key.second 32⟩
private def entry : RegistryEntry := ⟨c.key, officer.person, "Eheregistereintrag R8", 35, .yes⟩
private def apparent : Officer := {officer with status := .apparentRegistrar .yes .yes entry}
private def facility : CooperationReview := ⟨c.key, officer.person, 25, .yes, .yes, .no, .noSuchGround⟩
private def ceremony : Solemnization :=
  ⟨c.key, declarations.ceremony, officer.person, 31, 32, 33, .yes, .yes, .yes⟩
private def present : Witnesses := ⟨c.key, declarations.ceremony, ["Zeuge A", "Zeugin B"], .yes, .yes⟩
private def date := PlainDate.ofYearMonthDayClip
private def recognised (k : RecognitionKind := .marriageRegister .yes) : OfficialRecognition :=
  ⟨c.key, officer.person, "Amtlicher Vorgang R8", ⟨50, date 2016 2 29⟩, .yes, .yes, k⟩
private def living (through : Date) (endType : EndOfLivingTogether := .otherOrOngoing) : Cohabitation :=
  ⟨c.key, (recognised (.marriageRegister .yes)).id, ⟨40, date 2016 2 20⟩, ⟨150, through⟩, endType, .yes, .yes⟩

private def held (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  rows.any (fun b => b.id == id && b.guard.established polarity)

private def openFinding (rows : List (Branch String)) (id : String) : Bool :=
  rows.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

set_option maxHeartbeats 9500000
set_option maxRecDepth 18000

theorem genuine_and_publicly_acting_officers_are_bound_to_the_same_ceremony_and_register :
    (ordinaryForm c officer declarations).established &&
    (ordinaryForm c apparent declarations).established &&
    (apparent.apparent c).established &&
    ({apparent with status := .apparentRegistrar .yes .yes {entry with recorder := "Andere Person"}}.apparent c).established false &&
    ({apparent with status := .apparentRegistrar .yes .no entry}.apparent c).established false &&
    (ordinaryForm c officer {declarations with second.receivedBy := "Andere Person"}).established false &&
    (ordinaryForm c officer {declarations with second.givenBeforeNamedRecipient := .no}).established false := by decide

theorem each_person_makes_a_personal_and_unconditional_declaration_in_the_presence_of_both :
    (declarations.personalAndSimultaneous c).established &&
    (declarations.unconditional c).established &&
    ({declarations with first.personallyDeclared := .no}.personalAndSimultaneous c).established false &&
    ({declarations with second.bothPartiesPresentThen := .no}.personalAndSimultaneous c).established false &&
    ({declarations with second.containsCondition := .yes}.unconditional c).established false &&
    ({declarations with first.containsTimeDesignation := .yes}.unconditional c).established false := by decide

theorem both_statutory_refusal_grounds_apply_independently_and_can_be_assessed_in_advance :
    let planned := {c with asOf := 29}
    let accepted := "1310-registrar-may-not-refuse-cooperation"
    let domestic := "1310-registrar-must-refuse-plain-annulment-ground"
    let foreign := "1310-registrar-must-refuse-under-egbgb"
    held (cooperationRules planned facility) accepted &&
    held (cooperationRules planned {facility with plainlyVoidableUnderSection1314Paragraph2 := .yes}) domestic &&
    held (cooperationRules planned {facility with foreignAge := .ineffective}) foreign &&
    held (cooperationRules planned {facility with foreignAge := .annulmentInConsideration}) foreign &&
    held (cooperationRules planned {facility with foreignAge := .ineffective}) accepted false &&
    openFinding (cooperationRules planned {facility with foreignAge := .unknown}) accepted := by decide

theorem statutory_cure_requires_mutual_declarations_and_one_of_the_three_official_acts :
    let id := "1310-marriage-deemed-concluded-after-required-cohabitation"
    let together := living (date 2026 3 1) .otherOrOngoing
    let registry := recognised (.marriageRegister .yes)
    let birth := recognised (.commonChildBirthRegister "Kind O" .yes .yes .yes)
    let statement := recognised (.familyLawDeclaration "Erklärung Z" "Bescheinigung BB" .yes .yes .yes)
    let unrelated := recognised (.commonChildBirthRegister "Kind O" .yes .no .yes)
    let noDocument := recognised (.familyLawDeclaration "Erklärung Z" "Bescheinigung BB" .yes .yes .no)
    held (healingRules c declarations registry together) id &&
    held (healingRules c declarations birth together) id &&
    held (healingRules c declarations statement together) id &&
    held (healingRules c declarations unrelated together) id false &&
    held (healingRules c declarations noDocument together) id false &&
    held (healingRules c {declarations with second.declaredActualIntentToMarryTheOther := .no} registry together) id false := by
  decide

theorem ordinary_cure_reaches_ten_years_or_continues_until_a_spouses_death_for_at_least_five :
    let id := "1310-marriage-deemed-concluded-after-required-cohabitation"
    let r := recognised (.marriageRegister .yes)
    let lifetime : EndOfLivingTogether := .death c.key.second .yes
    held (healingRules c declarations r (living (date 2026 3 1) .otherOrOngoing)) id &&
    held (healingRules c declarations r (living (date 2026 2 28) .otherOrOngoing)) id false &&
    held (healingRules c declarations r (living (date 2021 3 1) lifetime)) id &&
    held (healingRules c declarations r (living (date 2021 2 28) lifetime)) id false &&
    held (healingRules c declarations r (living (date 2021 3 1) (.death "Nicht beteiligt" .yes))) id false &&
    held (healingRules c declarations r {living (date 2026 3 1) .otherOrOngoing with
      livedContinuouslyAsSpousesDuringThisPeriod := .no}) id false := by decide

theorem the_speeches_and_optional_witnesses_describe_ceremonial_conduct :
    (ceremony.followsStatutoryProcedure c officer declarations).established &&
    ({ceremony with pronouncedAt := 31}.followsStatutoryProcedure c officer declarations).established false &&
    (present.qualify c declarations).established &&
    ({present with persons := ["Ein Zeuge"]}.qualify c declarations).established &&
    ({present with persons := ["A", "B", "C"]}.qualify c declarations).established false &&
    ({present with bothPartiesWishedWitnesses := .no}.qualify c declarations).established false &&
    (ordinaryForm c officer declarations).established := by decide

theorem the_registrar_and_the_witness_roles_are_distinct_and_answers_are_before_the_registrar :
    let w := {present with persons := [officer.person]}
    let d := {declarations with first.givenBeforeNamedRecipient := .no}
    (w.qualify c declarations).established false &&
    held (ceremonyRules c officer declarations ceremony w) "1312-witnesses-present-at-both-parties-request" false &&
    held (ceremonyRules c officer d ceremony present) "1312-individual-questions-and-subsequent-pronouncement" false :=
  by decide

theorem different_calendar_dates_at_the_same_time_leave_completed_years_undetermined :
    let r := recognised (.marriageRegister .yes)
    let p := {living (date 2026 3 1) with through.time := r.completed.time}
    let id := "1310-marriage-deemed-concluded-after-required-cohabitation"
    openFinding (healingRules c declarations r p) id &&
    (p.reached r 10).gaps.any (fun premise => premise.evidence == .disputed) &&
    ({p with through.date := r.completed.date}.reached r 10).established false := by decide

private def demo (id description : String) (rows : List (Branch String)) (time : Tick := c.asOf) : PackageCase :=
  ⟨"MC-" ++ id, description, rows, some time, [], []⟩

def cases : List PackageCase := [
  demo "ORDINARY-CELEBRATION" "Beide Beteiligte erklären persönlich und gleichzeitig anwesend, dass sie die Ehe eingehen wollen. Der Standesbeamte stellt beiden die Frage einzeln und spricht anschließend die Eheverbindung aus."
    (celebrationFormRules c officer declarations ++ ceremonyRules c officer declarations ceremony present),
  demo "PUBLICLY-ACTING-OFFICER" "Die Person übt das Amt öffentlich aus und trägt diese Ehe selbst in das Eheregister ein. Sie wurde nicht zum Standesbeamten bestellt."
    (celebrationFormRules c apparent declarations),
  demo "APPARENT-OFFICER-WITHOUT-OWN-ENTRY" "Eine andere Person als der öffentlich auftretende Nichtstandesbeamte trägt die Ehe in das Register ein."
    (celebrationFormRules c {apparent with status := .apparentRegistrar .yes .yes {entry with recorder := "Andere Person"}} declarations),
  demo "CONDITIONAL-DECLARATION" "Ein Beteiligter verbindet seine Erklärung mit einer Bedingung."
    (celebrationFormRules c officer {declarations with second.containsCondition := .yes}),
  demo "DECLARATION-WITHOUT-BOTH-PRESENT" "Bei einer der persönlich abgegebenen Erklärungen war die andere Person nicht anwesend."
    (celebrationFormRules c officer {declarations with first.bothPartiesPresentThen := .no}),
  demo "COOPERATION-BEFORE-APPOINTMENT" "Die Voraussetzungen und das Fehlen der bezeichneten Versagungsgründe sind vor dem Trauungstermin festgestellt."
    (cooperationRules {c with asOf := 29} facility) 29,
  demo "OBVIOUS-ANNULMENT-GROUND" "Der Fall weist einen offenkundigen Aufhebungsgrund nach § 1314 Absatz 2 auf."
    (cooperationRules c {facility with plainlyVoidableUnderSection1314Paragraph2 := .yes}),
  demo "FOREIGN-LAW-AGE-ANNULMENT" "Die Aufhebung einer beabsichtigten Eheschließung kommt nach Art. 13 Absatz 3 EGBGB in Betracht."
    (cooperationRules c {facility with foreignAge := .annulmentInConsideration}),
  demo "MARRIAGE-REGISTER-TEN-YEARS" "Seit der maßgeblichen Eintragung in das Eheregister haben die Beteiligten zehn Jahre als Ehegatten miteinander gelebt."
    (healingRules c declarations (recognised (.marriageRegister .yes)) (living (date 2026 3 1) .otherOrOngoing)),
  demo "COMMON-CHILD-REGISTER" "Bei der Beurkundung der Geburt des gemeinsamen Kindes wurde auf die bezeichnete Eheschließung im Geburtenregister hingewiesen. Die Ehegatten haben seitdem zehn Jahre zusammengelebt."
    (healingRules c declarations (recognised (.commonChildBirthRegister "Kind O" .yes .yes .yes))
      (living (date 2026 3 1) .otherOrOngoing)),
  demo "FAMILY-DECLARATION-UNTIL-DEATH" "Die amtlich entgegengenommene Erklärung erforderte die Ehe. Nach der gesetzlich vorgesehenen Bescheinigung lebten die Beteiligten bis zum Tod eines von ihnen mindestens fünf Jahre als Ehegatten."
    (healingRules c declarations (recognised (.familyLawDeclaration "Erklärung Z" "Bescheinigung BB" .yes .yes .yes))
      (living (date 2021 3 1) (.death c.key.second .yes))),
  demo "DEATH-BEFORE-FIVE-YEARS" "Ein Beteiligter starb vor der gesetzlichen Fünfjahresgrenze seit dem amtlichen Vorgang."
    (healingRules c declarations (recognised (.marriageRegister .yes)) (living (date 2021 2 28) (.death c.key.first .yes))),
  demo "CONFLICTING-CALENDAR-DATES" "Amtlicher Vorgang und Ende des Zusammenlebens tragen dieselbe Zeitmarke. Die dazu angegebenen Kalenderdaten widersprechen einander."
    (let r := recognised (.marriageRegister .yes)
     healingRules c declarations r {living (date 2026 3 1) with through.time := r.completed.time}),
  demo "LATE-OR-MISSING-ANNOUNCEMENT" "Der vorgesehene Ausspruch ist für die Trauung nicht belegt. Die Erklärungsform ist ansonsten geprüft."
    (celebrationFormRules c officer declarations ++
      ceremonyRules c officer declarations {ceremony with declaredLawfullyMarried := .no} present),
  demo "ANSWER-OUTSIDE-THE-REGISTRARS-PRESENCE" "Eine der bezeichneten Erklärungen wurde außerhalb der Anwesenheit des Standesbeamten abgegeben."
    (ceremonyRules c officer {declarations with first.givenBeforeNamedRecipient := .no} ceremony present),
  demo "REGISTRAR-IS-THE-ONLY-NAMED-WITNESS" "Als einziger Trauzeuge ist der Standesbeamte angegeben, der diese Ehe schließt."
    (ceremonyRules c officer declarations ceremony {present with persons := [officer.person]}),
  demo "WITNESSES-WITHOUT-JOINT-WISH" "Die Zeugenteilnahme war nicht von beiden Beteiligten gewünscht."
    (ceremonyRules c officer declarations ceremony {present with bothPartiesWishedWitnesses := .no})]

end Examples

def package : Package :=
  ⟨"marriage-celebration", "Standesamtliche Eheschließung, Heilung und Trauung (§§ 1310–1312 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.MarriageCelebration
