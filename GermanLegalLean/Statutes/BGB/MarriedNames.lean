import GermanLegalLean.Statutes.BGB.AdoptionStatusAndName
import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.MarriageImpediments

namespace GermanLegalLean.BGB.MarriedNames

open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open AdoptionStatusAndName (RecordedFamilyName)

abbrev abilitySource := "bgb.1355.1.1.spouses-may-choose-a-common-surname"
abbrev carrySource := "bgb.1355.1.2.spouses-carry-the-chosen-surname"
abbrev defaultSource := "bgb.1355.1.3.keep-surnames-at-wedding-without-designation"
abbrev birthChoiceSource := "bgb.1355.2.1.1.birth-surname-of-one-spouse"
abbrev currentChoiceSource := "bgb.1355.2.1.2.current-surname-of-one-spouse"
abbrev doubleChoiceSource := "bgb.1355.2.1.3.double-surname-from-both-spouses"
abbrev doubleHyphenSource := "bgb.1355.2.2.hyphen-default-for-double-surname"
abbrev doubleWaiverSource := "bgb.1355.2.2.express-unhyphenated-double-surname"
abbrev subsetSource := "bgb.1355.3.1.1.one-or-some-components-of-one-spouses-name"
abbrev oneOnlySource := "bgb.1355.3.1.2.only-one-component-per-spouse-in-double-surname"
abbrev ceremonySource := "bgb.1355.4.1.designation-should-be-at-wedding"
abbrev authenticateSource := "bgb.1355.4.2.later-designation-needs-authentication"
abbrev retainedSource := "bgb.1355.5.1.widowed-or-divorced-spouse-keeps-common-surname"
abbrev formerFormSource := "bgb.1355.5.2.form-of-declaration-after-widowhood-or-divorce"
abbrev regainBirthSource := "bgb.1355.5.2.1.widowed-or-divorced-spouse-may-regain-birth-name"
abbrev regainPreviousSource := "bgb.1355.5.2.2.widowed-or-divorced-spouse-may-regain-former-name"
abbrev formerCompanionSource := "bgb.1355.5.2.3.companion-name-after-widowhood-or-divorce"
abbrev definitionSource := "bgb.1355.6.1.birth-name-to-be-entered-at-declaration"

def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

def gap (source label : String) : Guard := fact source label .unknown

def emit (id subject outcome : String) (sources : List String) (test : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,test,if test.established then time else none⟩

structure Context where
  marriage : Key
  wedding : Tick
  asOf : Tick
  legallyConcluded : Evidence := .unknown
  pinnedNamingLawApplies : Evidence := .unknown
  deriving Repr

def Context.scope (c : Context) (source : String) : Guard := .all [
  .check "Die Ehe und zwei verschiedene Ehegatten sind bezeichnet"
    (!c.marriage.marriage.isEmpty && !c.marriage.first.isEmpty && !c.marriage.second.isEmpty &&
      c.marriage.first != c.marriage.second && c.wedding ≤ c.asOf),
  fact source "Genau diese Ehe ist rechtlich wirksam geschlossen" c.legallyConcluded,
  fact source "Für die konkrete Namensfrage gilt der gepinnte Wortlaut" c.pinnedNamingLawApplies]

structure CurrentMarriage where
  context : Context
  atTime : Tick
  subsistsAtTime : Evidence := .unknown
  deriving Repr

def CurrentMarriage.applies (m : CurrentMarriage) (source : String) : Guard := .all [
  m.context.scope source,
  .check "Der Prüftag liegt im möglichen Bestand dieser Ehe" (m.context.wedding ≤ m.atTime && m.atTime ≤ m.context.asOf),
  fact source "Genau diese Ehe besteht zu diesem Zeitpunkt" m.subsistsAtTime]

inductive FilingKind where
  | common | regain | companion | adapt | revokeCompanion | revokeAdaptation
  deriving BEq, Repr

structure Filing where
  marriage : Key
  id : String
  kind : FilingKind
  first : String
  second : Option String
  declarationAt : Tick
  received : Event
  office : String
  declaredThisAct : Evidence := .unknown
  officeCompetentAndReceiptLegallyRelevant : Evidence := .unknown
  atWeddingCeremony : Evidence := .unknown
  form : Option Form.Facts := none
  formAttestationConcernsThisFiling : Evidence := .unknown
  deriving Repr

def Filing.declared (d : Filing) (c : Context) (kind : FilingKind) (source : String) : Guard :=
  let persons := match kind,d.second with
    | .common,some second => c.marriage.contains d.first && c.marriage.contains second && d.first != second
    | .common,none => false
    | _,none => c.marriage.contains d.first
    | _,some _ => false
  .all [c.scope source,
    .check "Erklärung ist dieser Ehe und der erforderlichen Zahl der Beteiligten zugeordnet"
      (d.marriage == c.marriage && persons && d.kind == kind && !d.id.isEmpty),
    .check "Standesamt und Abgabezeitpunkt dieser Erklärung sind bezeichnet"
      (!d.office.isEmpty && c.wedding ≤ d.declarationAt && d.declarationAt ≤ c.asOf),
    fact source "Die bezeichneten Beteiligten haben genau diese Erklärung abgegeben" d.declaredThisAct]

def Filing.bound (d : Filing) (c : Context) (kind : FilingKind) (source : String) : Guard := .all [
    d.declared c kind source,
    d.received.byCutoff source "Genau diese Erklärung ist beim benannten Standesamt eingegangen" c.asOf,
    fact source "Der Eingang bei diesem zuständigen Standesamt ist rechtlich maßgeblich"
      d.officeCompetentAndReceiptLegallyRelevant,
    match d.received.time with
    | some receipt => .check "Eingang liegt bei oder nach der Abgabe der Erklärung" (d.declarationAt ≤ receipt)
    | none => gap source "Die zeitliche Einordnung des Erklärungseingangs ist festgestellt"]

def Filing.atCeremony (d : Filing) (c : Context) (source : String) : Guard :=
  .all [.check "Die Zeitmarke der Erklärung ist die Zeitmarke der Eheschließung" (d.declarationAt == c.wedding),
    fact source "Die konkrete Erklärung wurde bei der Eheschließung abgegeben" d.atWeddingCeremony]

def Filing.authenticated (d : Filing) (source : String) : Guard :=
  match d.form with
  | none => gap source "Form und öffentliche Beglaubigung genau dieser Erklärung sind festgestellt"
  | some forms => .all [
    fact source "Die Formbelege betreffen genau diese Erklärung und ihre Erklärenden" d.formAttestationConcernsThisFiling,
    .check "Zur Zahl der Erklärenden sind die entsprechenden Formbelege zugeordnet"
      (forms.declarations.isContract == d.second.isSome),
    Form.authenticationForm forms]

def Filing.inRequiredForm (d : Filing) (c : Context) (source : String) : Guard :=
  .any [d.atCeremony c source,d.authenticated source]

inductive NameRole where
  | birthRegister | currentlyCarried | atWedding | beforeCommonName
  deriving BEq, Repr

structure AttestedName where
  marriage : Key
  person : String
  role : NameRole
  atTime : Tick
  record : String
  name : RecordedFamilyName
  legallyCorrectNameForThisRole : Evidence := .unknown
  deriving Repr

def wellFormedName (n : RecordedFamilyName) : Bool :=
  !n.display.isEmpty && !n.components.isEmpty && n.components.all (! ·.isEmpty)

def AttestedName.matches (a : AttestedName) (c : Context) (person : String) (role : NameRole)
    (t : Tick) (source : String) : Guard := .all [
  .check "Namensbeleg betrifft genau die Person, die Ehe, die Art des Namens und den maßgeblichen Zeitpunkt"
    (a.marriage == c.marriage && a.person == person && c.marriage.contains person &&
      a.role == role && a.atTime == t && !a.record.isEmpty && wellFormedName a.name),
  fact source (match role with
    | .birthRegister => "Das ist der zu diesem Zeitpunkt rechtlich in die Geburtsurkunde einzutragende Name"
    | .currentlyCarried => "Das ist der zu diesem Zeitpunkt tatsächlich rechtmäßig geführte Familienname"
    | .atWedding => "Das ist der bei der Eheschließung geführte Name"
    | .beforeCommonName => "Das ist der bis zur Bestimmung des Ehenamens geführte Name")
    a.legallyCorrectNameForThisRole]

def AttestedName.birthRule (a : AttestedName) (d : Filing) (c : Context) : Branch String :=
  emit "birth-name-is-legally-registerable-at-this-declaration" a.person
    s!"Der in die Geburtsurkunde bei dieser Erklärung einzutragende Familienname ist {a.name.display}."
    [definitionSource] (.all [d.bound c .common definitionSource,
      a.matches c a.person .birthRegister d.declarationAt definitionSource]) (some d.declarationAt)

inductive SingleRoute where
  | birth | current
  deriving BEq, Repr

def SingleRoute.role : SingleRoute → NameRole
  | .birth => .birthRegister
  | .current => .currentlyCarried

inductive SingleSelection where
  | whole | subset (form : RecordedFamilyName) (legalRenderingOfSelectedComponents : Evidence)
  deriving Repr

def SingleSelection.name (s : SingleSelection) (original : RecordedFamilyName) : RecordedFamilyName :=
  match s with | .whole => original | .subset n _ => n

private def selectsFrom : List String → List String → Bool
  | [],_ => true
  | head :: tail,original =>
    original.contains head && selectsFrom tail (original.erase head)

def SingleSelection.admitted (s : SingleSelection) (n : RecordedFamilyName) : Guard :=
  match s with
  | .whole => .top
  | .subset form legalRendering => .all [
    .check "Die Auswahl übernimmt einen echten Teil der registrierten Mehrfachnamensbestandteile"
      (wellFormedName form && form.components.length < n.components.length &&
        selectsFrom form.components n.components),
    fact subsetSource "Die angegebene Namensschreibweise entspricht rechtlich dieser Auswahl" legalRendering]

structure DoublePart where
  original : AttestedName
  route : SingleRoute
  component : String
  deriving Repr

def DoublePart.admitted (p : DoublePart) (c : Context) (d : Filing) : Guard := .all [
  p.original.matches c p.original.person p.route.role d.declarationAt doubleChoiceSource,
  .check "Genau ein amtlich erfasster Bestandteil dieses Namens wurde herangezogen"
    (!p.component.isEmpty && p.original.name.components.contains p.component)]

inductive Choice where
  | single (route : SingleRoute) (original : AttestedName) (selection : SingleSelection)
  | double (first second : DoublePart) (firstComesFirst : Bool) (expressWithoutHyphen : Evidence)
  deriving Repr

def Choice.admitted (x : Choice) (c : Context) (d : Filing) : Guard :=
  match x with
  | .single route original selection =>
    let source := match route with | .birth => birthChoiceSource | .current => currentChoiceSource
    .all [original.matches c original.person route.role d.declarationAt source,selection.admitted original.name]
  | .double first second _ without =>
    let unhyphenated := fact doubleWaiverSource "Gemeinsame Erklärung bestimmt ausdrücklich einen Doppelnamen ohne Bindestrich" without
    .all [first.admitted c d,second.admitted c d,
      .check "Für den Doppelnamen wird genau ein Bestandteil je verschiedenem Ehegatten gewählt"
        (first.original.person != second.original.person),
      .any [unhyphenated,.deny unhyphenated]]

def Choice.name : Choice → Option RecordedFamilyName
  | .single _ original selection => some (selection.name original.name)
  | .double first second firstComesFirst without =>
    let (a,b) := if firstComesFirst then (first.component,second.component) else (second.component,first.component)
    match without with
    | .yes => some ⟨a ++ " " ++ b,[a,b]⟩
    | .no => some ⟨a ++ "-" ++ b,[a,b]⟩
    | _ => none

def Choice.people : Choice → List String
  | .single _ original _ => [original.person]
  | .double a b _ _ => [a.original.person,b.original.person]

inductive NameValidity where
  | continuesThrough (cutoff : Tick)
  | ceasedAt (time : Tick)
  | unknown | disputed
  deriving Repr

def NameValidity.covers (v : NameValidity) (becameEffective t : Tick) (source : String) : Guard :=
  match v with
  | .continuesThrough cutoff =>
    if cutoff < becameEffective || cutoff < t then gap source "Fortbestand dieses Ehenamens ist bis zum maßgeblichen Zeitpunkt geprüft"
    else fact source "Das Fortbestehen genau dieses Ehenamens bis zum maßgeblichen Zeitpunkt ist belegt" .yes
  | .ceasedAt time =>
    if time < becameEffective then gap source "Wirksame Bestimmung und Ende dieses Ehenamens sind zeitlich geordnet"
    else .check "Der belegte Wegfall des bisherigen Ehenamens liegt nach dem geprüften Zeitpunkt" (t < time)
  | .unknown => gap source "Fortbestand dieses Ehenamens am maßgeblichen Zeitpunkt ist geprüft"
  | .disputed => fact source "Fortbestand dieses Ehenamens ist streitig" .disputed

structure CommonNameAt where
  marriage : Key
  id : String
  designationAt : Tick
  effectiveAt : Tick
  name : RecordedFamilyName
  contributors : List String
  validity : NameValidity
  legallyEstablishedDesignation : Evidence := .unknown
  deriving Repr

def CommonNameAt.bound (n : CommonNameAt) (c : Context) (source : String) (t : Tick) : Guard := .all [
  c.scope source,
  .check "Genau dieser Ehename wurde für diese Ehe wirksam bestimmt"
    (n.marriage == c.marriage && !n.id.isEmpty && wellFormedName n.name &&
      c.wedding ≤ n.designationAt && n.designationAt ≤ n.effectiveAt && n.effectiveAt ≤ t && t ≤ c.asOf &&
      !n.contributors.isEmpty && n.contributors.length ≤ 2 && n.contributors.all c.marriage.contains &&
      n.contributors.eraseDups == n.contributors),
  fact source "Der Namensbestand, der Bestimmungszeitpunkt und seine Herkunft gelten rechtlich für diese Ehe"
    n.legallyEstablishedDesignation,
  n.validity.covers n.effectiveAt t source]

structure TransitionCohort where
  cutoff : Tick
  legallyCorrespondsToFirstOfMay2025 : Evidence := .unknown
  alreadyCarriedThisCommonName : Evidence := .unknown
  deriving Repr

def TransitionCohort.qualifies (h : TransitionCohort) (n : CommonNameAt) (c : Context) (d : Filing) : Guard :=
  let preexists := c.wedding ≤ h.cutoff && n.effectiveAt ≤ h.cutoff
  .all [
  .check "Eheschließung und bestehende Ehenamensbestimmung fallen spätestens auf den Stichtag der Sonderregel"
    (preexists && h.cutoff ≤ d.declarationAt),
  (if !preexists && h.legallyCorrespondsToFirstOfMay2025 == .yes && h.alreadyCarriedThisCommonName == .yes then
    fact doubleChoiceSource "Der behauptete Bestand des Ehenamens am Stichtag widerspricht den Ehe- oder Namensdaten" .disputed
  else .top),
  fact doubleChoiceSource "Der Stichtag in der konkret verwendeten Zeitdarstellung bezeichnet rechtlich den 1. Mai 2025"
    h.legallyCorrespondsToFirstOfMay2025,
  n.bound c doubleChoiceSource h.cutoff,
  fact doubleChoiceSource "Beide Ehegatten führten diesen Ehenamen in dieser Ehe bereits am 1. Mai 2025"
    h.alreadyCarriedThisCommonName]

inductive DesignationHistory where
  | noneThroughFiling (confirmed : Evidence)
  | existing (current : CommonNameAt)
  | transitionalDouble (current : CommonNameAt) (transition : TransitionCohort)
  | unknown | disputed
  deriving Repr

def DesignationHistory.permits (h : DesignationHistory) (c : Context) (d : Filing) (choice : Choice) : Guard :=
  match h with
  | .noneThroughFiling confirmed =>
    fact abilitySource "Für genau diese Ehe ist bis zu dieser Erklärung keine frühere wirksame Ehenamensbestimmung vorhanden"
      confirmed
  | .existing n =>
    let existing := n.bound c abilitySource d.declarationAt
    if existing.established then
      fact abilitySource "Der bereits wirksam bestimmte Ehename steht einer erneuten gewöhnlichen Bestimmung entgegen" .no
    else if (existing.premises.any (·.evidence == .disputed)) then
      fact abilitySource "Eine fortbestehende Ehenamensbestimmung ist zum Erklärungstag streitig" .disputed
    else gap abilitySource "Eine fortbestehende Ehenamensbestimmung ist für genau diese Ehe zum Erklärungstag geprüft"
  | .transitionalDouble n transition =>
    .all [n.bound c doubleChoiceSource d.declarationAt,
      transition.qualifies n c d,
      .check "Die Neubestimmung nach der Übergangsvorschrift wählt einen Doppelnamen aus beiden Namen"
        (match choice with | .double .. => true | .single .. => false)]
  | .unknown => gap abilitySource "Frühere Ehenamensbestimmung beziehungsweise rechtliche Ausnahme ist für genau diese Ehe geprüft"
  | .disputed => fact abilitySource "Frühere Ehenamensbestimmung ist streitig" .disputed

structure Designation where
  marriage : CurrentMarriage
  filing : Filing
  choice : Choice
  history : DesignationHistory := .unknown
  deriving Repr

def Designation.bound (d : Designation) (source : String) : Guard :=
  .all [d.marriage.applies source,
    .check "Der Bestand der Ehe ist für den Erklärungstag geprüft" (d.marriage.atTime == d.filing.declarationAt),
    d.filing.bound d.marriage.context .common source]

def Designation.entitled (d : Designation) : Guard := .all [
  d.marriage.applies abilitySource,
  .check "Der rechtliche Status der Ehe ist für genau den Erklärungstag geprüft" (d.marriage.atTime == d.filing.declarationAt),
  d.history.permits d.marriage.context d.filing d.choice]

def Designation.inForm (d : Designation) : Guard :=
  d.filing.inRequiredForm d.marriage.context authenticateSource

def Designation.effective (d : Designation) : Guard := .all [
  d.entitled,d.bound carrySource,d.inForm,d.choice.admitted d.marriage.context d.filing]

def rendered (n : Option RecordedFamilyName) : String :=
  match n with | some name => name.display | none => "offen"

def Designation.selectionRules (d : Designation) : List (Branch String) :=
  let c := d.marriage.context
  let endTime := d.filing.received.time
  let ok := d.effective
  let nameText := rendered d.choice.name
  match d.choice with
  | .single route original selection =>
    let rule := match route with
      | .birth => emit "choose-one-spouses-birth-name" c.marriage.marriage
          s!"Der gewählte Geburtsname eines Ehegatten wird zum Ehenamen: {nameText}."
          [birthChoiceSource] ok endTime
      | .current => emit "choose-one-spouses-carried-family-name" c.marriage.marriage
          s!"Der bei der Erklärung geführte Familienname eines Ehegatten wird zum Ehenamen: {nameText}."
          [currentChoiceSource] ok endTime
    let portion := match selection with
      | .whole => []
      | .subset _ _ =>
        [emit "one-or-some-components-of-one-spouses-name-chosen" c.marriage.marriage
          s!"Die gewählten Teile des Mehrfachnamens ergeben den Ehenamen {nameText}." [subsetSource] ok endTime]
    [rule] ++ portion ++ (if route == .birth then [original.birthRule d.filing c] else [])
  | .double a b _ without =>
    let omitted := fact doubleWaiverSource "Die Ehegatten verzichten in der Erklärung ausdrücklich auf den Bindestrich" without
    let chosen := .all [d.entitled,d.bound doubleChoiceSource,d.inForm,a.admitted c d.filing,b.admitted c d.filing,
      .check "Die beiden Namensbestandteile stammen von verschiedenen Ehegatten" (a.original.person != b.original.person)]
    [emit "common-double-name-from-both-spouses" c.marriage.marriage
      s!"Der Doppelname wird aus dem Namen beider Ehegatten gewählt. Namensform: {nameText}." [doubleChoiceSource] ok endTime,
     emit "only-one-component-from-each-spouse-for-double-name" c.marriage.marriage
      "Aus dem Mehrfachnamen eines Ehegatten darf für den Doppelnamen nur ein Bestandteil verwendet werden."
      [oneOnlySource] chosen endTime,
     emit "double-common-name-default-hyphen" c.marriage.marriage
      s!"Die beiden Namensbestandteile werden durch einen Bindestrich verbunden: {nameText}."
      [doubleHyphenSource] (.all [chosen,.deny omitted]) endTime,
     emit "double-common-name-express-unhyphenated" c.marriage.marriage
      s!"Auf ausdrückliche Bestimmung werden die Namensbestandteile ohne Bindestrich verbunden: {nameText}."
      [doubleWaiverSource] (.all [chosen,omitted]) endTime] ++
    (if a.route == .birth then [a.original.birthRule d.filing c] else []) ++
    (if b.route == .birth then [b.original.birthRule d.filing c] else [])

def Designation.rules (d : Designation) : List (Branch String) :=
  let c := d.marriage.context
  [emit "spouses-may-choose-a-common-surname" c.marriage.marriage
     "Diese Ehegatten können einen gemeinsamen Familiennamen bestimmen." [abilitySource] d.entitled (some d.marriage.atTime),
   emit "both-spouses-carry-chosen-common-surname" c.marriage.marriage
     s!"Die Ehegatten führen den wirksam bestimmten Ehenamen {rendered d.choice.name}."
     [carrySource] d.effective d.filing.received.time,
   emit "common-name-should-be-designated-at-wedding" c.marriage.marriage
     "Die Bestimmung des Ehenamens soll bei der Eheschließung erfolgen." [ceremonySource] d.entitled (some c.wedding),
   emit "later-common-name-declaration-requires-public-authentication" d.filing.id
     "Für die spätere Erklärung ist öffentliche Beglaubigung erforderlich." [authenticateSource]
     (.all [d.marriage.applies authenticateSource,
       .check "Bestand der Ehe ist dem Erklärungstag zugeordnet" (d.marriage.atTime == d.filing.declarationAt),
       d.filing.declared c .common authenticateSource,.deny (d.filing.atCeremony c authenticateSource)])
     (some d.filing.declarationAt)] ++
  d.selectionRules

structure NoDesignation where
  marriage : CurrentMarriage
  person : String
  noCommonNameDesignatedThroughAssessment : Evidence := .unknown
  nameAtWedding : AttestedName
  deriving Repr

def NoDesignation.keeps (f : NoDesignation) : Guard :=
  let c := f.marriage.context
  .all [f.marriage.applies defaultSource,
    fact defaultSource "Bis zum Zeitpunkt dieser Prüfung haben die Ehegatten keinen Ehenamen bestimmt"
      f.noCommonNameDesignatedThroughAssessment,
    f.nameAtWedding.matches c f.person .atWedding c.wedding defaultSource]

def NoDesignation.rule (f : NoDesignation) : Branch String :=
  emit "spouse-keeps-surname-carried-at-wedding" f.person
    s!"Mangels Ehenamensbestimmung führt die Person weiter den bei der Eheschließung geführten Namen {f.nameAtWedding.name.display}."
    [defaultSource] f.keeps (some f.marriage.atTime)

def CommonNameAt.fromDesignation (d : Designation) : Option CommonNameAt :=
  if d.effective.established then do
    let name ← d.choice.name
    let effectiveAt ← d.filing.received.time
    pure ⟨d.marriage.context.marriage,d.filing.id,d.filing.declarationAt,effectiveAt,name,d.choice.people,
      .continuesThrough effectiveAt,.yes⟩
  else none

inductive EndKind where
  | widowed | divorced
  deriving Repr

structure FormerMarriage where
  context : Context
  person : String
  commonName : CommonNameAt
  kind : EndKind
  legallyEffectiveEnd : Event
  legallyWidowedOrDivorcedInExactlyThisMarriage : Evidence := .unknown
  deriving Repr

def FormerMarriage.bound (f : FormerMarriage) (source : String) (t : Tick) : Guard :=
  .all [f.context.scope source,
    .check "Der verwitwete oder geschiedene Ehegatte ist dieser Ehe zugeordnet" (f.context.marriage.contains f.person),
    f.legallyEffectiveEnd.byCutoff source (match f.kind with
      | .widowed => "Die bezeichnete Ehe ist durch Tod beendet"
      | .divorced => "Die bezeichnete Ehe ist rechtskräftig geschieden") t,
    fact source "Die beurteilte Person ist in genau dieser Ehe verwitwet oder geschieden"
      f.legallyWidowedOrDivorcedInExactlyThisMarriage,
    match f.legallyEffectiveEnd.time with
    | some ended => f.commonName.bound f.context source ended
    | none => gap source "Der Ehename und das Ende dieser Ehe sind zeitlich zugeordnet"]

def FormerMarriage.keepRule (f : FormerMarriage) : Branch String :=
  emit "former-spouse-keeps-marital-surname" f.person
    s!"Mit der Verwitwung oder Scheidung bleibt der wirksam bestimmte Ehename {f.commonName.name.display} erhalten."
    [retainedSource] (f.bound retainedSource f.context.asOf) f.legallyEffectiveEnd.time

def FormerMarriage.filingFormRule (f : FormerMarriage) (d : Filing) (kind : FilingKind) : Branch String :=
  emit "former-spouses-name-declaration-requires-public-authentication" d.id
    "Die Namensänderung nach Verwitwung oder Scheidung wird gegenüber dem Standesamt erklärt und muss öffentlich beglaubigt werden."
    [formerFormSource] (.all [f.bound formerFormSource d.declarationAt,
      .check "Der betroffene frühere Ehegatte erklärt die Wiederannahme oder einen Begleitnamen"
        (d.first == f.person && (kind == .regain || kind == .companion)),
      d.declared f.context kind formerFormSource]) (some d.declarationAt)

inductive RegainKind where
  | birth | previouslyCarried
  deriving Repr

structure Reacquisition where
  former : FormerMarriage
  filing : Filing
  kind : RegainKind
  chosenName : AttestedName
  deriving Repr

def Reacquisition.effective (r : Reacquisition) : Guard :=
  let f := r.former
  let c := f.context
  let d := r.filing
  let (source,role,when) := match r.kind with
    | .birth => (regainBirthSource,NameRole.birthRegister,f.commonName.designationAt)
    | .previouslyCarried => (regainPreviousSource,NameRole.beforeCommonName,f.commonName.designationAt)
  .all [f.bound source d.declarationAt,d.bound c .regain source,
    .check "Die Erklärung stammt vom betreffenden verwitweten oder geschiedenen Ehegatten" (d.first == f.person),
    d.authenticated formerFormSource,r.chosenName.matches c f.person role when source]

def Reacquisition.rule (r : Reacquisition) : Branch String :=
  let (source,id) := match r.kind with
    | .birth => (regainBirthSource,"former-spouse-regains-birth-name")
    | .previouslyCarried => (regainPreviousSource,"former-spouse-regains-name-from-before-designation")
  emit id r.former.person s!"Die wirksame Erklärung führt zur Wiederannahme von {r.chosenName.name.display}."
    [source] r.effective r.filing.received.time

end GermanLegalLean.BGB.MarriedNames
