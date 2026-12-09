import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.Limitation

abbrev Date := Deadlines.Date

inductive Finding (α : Type) where
  | known (value : α) | absent | unknown | disputed
  deriving DecidableEq, Repr

def Finding.value? : Finding α → Option α
  | .known value => some value
  | _ => none

def Finding.test (finding : Finding α) (test : α → Evidence) : Evidence :=
  match finding with
  | .known value => test value
  | .absent => .no
  | .unknown => .unknown
  | .disputed => .disputed

def Finding.evidence (finding : Finding α) : Evidence := finding.test (fun _ => .yes)

inductive Content where
  | action | omission
  deriving BEq, DecidableEq, Repr

inductive Land where
  | ownershipTransfer | rightCreation | rightTransfer | rightTermination | rightContent | consideration
  deriving BEq, DecidableEq, Repr

inductive Recovery where
  | ownership | otherPropertyRight | inheritance2018 | inheritance2130 | inheritance2362 | service
  deriving BEq, DecidableEq, Repr

inductive Injury where
  | life | body | health | liberty | sexualAutonomy | other
  deriving BEq, DecidableEq, Repr

def Injury.is199Personal : Injury → Bool
  | .life | .body | .health | .liberty => true
  | .sexualAutonomy | .other => false

def Injury.is197Personal (injury : Injury) : Bool := injury.is199Personal || injury == .sexualAutonomy

structure Damage where
  injuries : List Injury
  intentional : Evidence
  deriving Repr

inductive Title where
  | judgment | settlement | document | insolvency | enforcementCosts
  deriving BEq, DecidableEq, Repr

def Title.futureEligible : Title → Bool
  | .enforcementCosts => false
  | _ => true

inductive Start where
  | event (day : Date) | atDayStart (day : Date)
  deriving DecidableEq, Repr

def Start.day : Start → Date
  | .event date | .atDayStart date => date

def Start.basis : Start → Deadlines.StartBasis
  | .event _ => .event
  | .atDayStart _ => .dayStart

inductive FutureTitleStart where
  | annual | titleBound
  deriving BEq, DecidableEq, Repr

inductive HistoryStatus where
  | noInfluenceGiven | needsReview | disputed
  deriving BEq, DecidableEq, Repr

inductive PendingTopic where
  | workdayAdjustment | suspension | expirySuspension | restart | transition | defense214
  deriving BEq, DecidableEq, Repr

structure Claim where
  id : String
  content : Finding Content := .unknown
  fromUnprescriptibleCrime : Evidence := .unknown
  familyFutureState : Evidence := .unknown
  familyGeneticConsent : Evidence := .unknown
  land : Finding Land := .unknown
  damage : Finding Damage := .unknown
  recovery : Finding Recovery := .unknown
  title : Finding Title := .unknown
  titleDate : Finding Date := .unknown
  futureDue : Evidence := .unknown
  recurring : Evidence := .unknown
  /-- Spezielle Fristbestimmung außerhalb der modellierten Tatbestände. -/
  otherDuration : Evidence := .unknown
  /-- Konkreter gesetzlicher Spezialbeginn. `absent` belegt sein Fehlen. -/
  otherStart : Finding Start := .unknown
  futureTitleStart : Finding FutureTitleStart := .unknown
  creation : Finding Date := .unknown
  infringement : Finding Date := .unknown
  /-- Frühester belegter Tag umfassender Kenntnis beider gesetzlicher Gegenstände. -/
  knowledge : Finding Date := .unknown
  /-- Frühester Tag, an dem die Kenntnis beider Gegenstände ohne grobe Fahrlässigkeit vorgelegen hätte. -/
  negligentIgnorance : Finding Date := .unknown
  /-- Maßgebliche Handlung, Pflichtverletzung oder anderes schadensauslösendes Ereignis. -/
  damagingEvent : Finding Date := .unknown
  inheritanceCause : Evidence := .unknown
  testamentKnowledgeNeeded : Evidence := .unknown
  /-- Anwendbarkeit der Höchstfristen auf die konkrete Frist und den Anspruch. -/
  absoluteCapsApplicable : Evidence := .unknown
  history : HistoryStatus := .needsReview
  deriving Repr

/-- Gemeinsam verneinte Alternativen in ausdrücklich vollständigen Modellfällen. -/
def Claim.synthetic (id : String) : Claim := {
  id, content := .known .action, fromUnprescriptibleCrime := .no, familyFutureState := .no,
  familyGeneticConsent := .no, land := .absent, damage := .absent, recovery := .absent,
  title := .absent, titleDate := .absent, futureDue := .no, recurring := .no,
  otherDuration := .no, otherStart := .absent, futureTitleStart := .absent,
  negligentIgnorance := .absent, inheritanceCause := .no, testamentKnowledgeNeeded := .no,
  absoluteCapsApplicable := .yes, history := .noInfluenceGiven }

def pendingTopics (claim : Claim) : List PendingTopic :=
  [.workdayAdjustment, .defense214] ++
    if claim.history = .noInfluenceGiven then []
    else [.suspension, .expirySuspension, .restart, .transition]

def scopeSource := "bgb.194.1.1.claim"
def crimeSource := "bgb.194.2.1.unprescriptible-crime"
def familyFutureSource := "bgb.194.2.2.future-family-state"
def familyGeneticSource := "bgb.194.2.2.genetic-consent"
def regularSource := "bgb.195.1.regular-three-years"
def landSource := "bgb.196.1.land-rights-and-consideration"
def specialSource := "bgb.197.1.1.other-rule-reservation"
def intentInjurySource := "bgb.197.1.1.intentional-personal-injury"
def recoverySource := "bgb.197.1.2.recovery-and-auxiliary-claims"
def futureSource := "bgb.197.2.1.future-recurring"
def successorSource := "bgb.198.1.successor-credit"
def annualSource := "bgb.199.1.1.end-of-year"
def creationSource := "bgb.199.1.1.creation"
def knowledgeSource := "bgb.199.1.2.knowledge-or-gross-negligence"
def personalCapSource := "bgb.199.2.1.personal-injury-cap"
def damageBirthCapSource := "bgb.199.3.1.damage-creation-cap"
def damageEventCapSource := "bgb.199.3.2.damage-event-cap"
def earlierCapSource := "bgb.199.3.2.earlier-cap"
def inheritanceCapSource := "bgb.199.3a.1.inheritance-cap"
def otherCapSource := "bgb.199.4.1.other-claims-cap"
def omissionSource := "bgb.199.5.1.omission-infringement"
def specialStartSource := "bgb.200.1.special-start"
def specialOmissionSource := "bgb.200.2.omission-reference"
def titleStartSource := "bgb.201.1.title-start"
def titleCreationSource := "bgb.201.1.creation-floor"
def titleOmissionSource := "bgb.201.2.omission-reference"
def easeSource := "bgb.202.1.1.advance-easing-intent"
def burdenSource := "bgb.202.2.1.burden-over-thirty-years"

def Title.source : Title → String
  | .judgment => "bgb.197.1.3.final-judgment"
  | .settlement | .document => "bgb.197.1.4.enforceable-instrument"
  | .insolvency => "bgb.197.1.5.insolvency-determination"
  | .enforcementCosts => "bgb.197.1.6.enforcement-costs"

private def makeBranch {α : Type} (id : String) (sources : List String) (subject : String)
    (outcome : α) (guard : Guard) : Branch α := ⟨id, sources, subject, outcome, guard, none⟩

private def ofBool (test : Bool) : Evidence := if test then .yes else .no

def claimScope (claim : Claim) : Guard :=
  .fact "Recht auf Tun oder Unterlassen eines anderen" claim.content.evidence [scopeSource]

def exceptions (claim : Claim) : List (Branch String) := [
  makeBranch "limitation-excluded-crime" [crimeSource] claim.id
    "Ausnahme für Anspruch aus nicht verjährbarem Verbrechen"
    (.all [claimScope claim, .fact "Anspruch erwächst aus nicht verjährbarem Verbrechen"
      claim.fromUnprescriptibleCrime [crimeSource]]),
  makeBranch "limitation-excluded-family-future" [familyFutureSource] claim.id
    "Ausnahme für Herstellung des familienrechtlichen Zustands für die Zukunft"
    (.all [claimScope claim, .fact "Familienrechtlicher Anspruch auf den entsprechenden Zustand für die Zukunft"
      claim.familyFutureState [familyFutureSource]]),
  makeBranch "limitation-excluded-family-genetic" [familyGeneticSource] claim.id
    "Ausnahme für Einwilligung in die genetische Abstammungsuntersuchung"
    (.all [claimScope claim, .fact "Familienrechtlicher Anspruch auf Einwilligung in die genetische Untersuchung"
      claim.familyGeneticConsent [familyGeneticSource]])]

def subjectToLimitation (claim : Claim) : Guard :=
  .all (claimScope claim :: (exceptions claim).map (fun branch => .deny branch.guard))

inductive TermPath where
  | regular | special | title (reason : Title) | futureTitle (reason : Title)
  deriving DecidableEq, Repr

structure Term where
  years : Nat
  path : TermPath
  explanation : String
  deriving Repr

private def damage197 (claim : Claim) : Evidence :=
  claim.damage.test fun damage =>
    if damage.injuries.any Injury.is197Personal then damage.intentional else .no

private def titleEvidence (claim : Claim) (category : Title) : Evidence :=
  claim.title.test fun title => ofBool (title == category)

private def futureGuard (claim : Claim) (category : Title) : Guard :=
  .all [.check "Kategorie aus § 197 Abs. 1 Nr. 3 bis 5" category.futureEligible,
    .fact "Leistung wird künftig fällig" claim.futureDue [futureSource],
    .fact "Leistung kehrt regelmäßig wieder" claim.recurring [futureSource]]

private def titleTerms (claim : Claim) (applicable : Guard) (title : Title) : List (Branch Term) :=
  let titleId := match title with
    | .judgment => "judgment" | .settlement => "settlement" | .document => "document"
    | .insolvency => "insolvency" | .enforcementCosts => "enforcement-costs"
  let source := title.source
  let described := .fact "Anspruch gehört zu der bezeichneten Titel- oder Kostenart"
    (titleEvidence claim title) [source]
  let future := futureGuard claim title
  [makeBranch s!"limitation-thirty-{titleId}" [specialSource, source] claim.id
    ⟨30, .title title, "30 Jahre für die bezeichnete Titel- oder Kostenart"⟩
    (.all [applicable, described, .deny future]),
   makeBranch s!"limitation-future-{titleId}" [specialSource, source, futureSource, regularSource] claim.id
    ⟨3, .futureTitle title, "3 Jahre für künftig fällige regelmäßig wiederkehrende Leistungen"⟩
    (.all [applicable, described, future])]

def durationBranches (claim : Claim) : List (Branch Term) :=
  let eligible := subjectToLimitation claim
  let other := .fact "Eine andere Dauer ist bestimmt" claim.otherDuration [specialSource]
  let land := .fact "Grundstücksrecht oder Gegenleistung in § 196" claim.land.evidence [landSource]
  let injury := .fact "Vorsätzlicher Schaden an einem in § 197 Abs. 1 Nr. 1 benannten Rechtsgut"
    (damage197 claim) [intentInjurySource]
  let recovery := .fact "Herausgabe- oder Hilfsanspruch in § 197 Abs. 1 Nr. 2"
    claim.recovery.evidence [recoverySource]
  let title := .fact "Titel- oder Kostenanspruch der bezeichneten Art" claim.title.evidence []
  let thirty := .all [eligible, .deny other]
  [makeBranch "limitation-regular" [regularSource] claim.id ⟨3, .regular, "Regelmäßig 3 Jahre"⟩
    (.all [eligible, .deny other, .deny land, .deny injury, .deny recovery, .deny title]),
   makeBranch "limitation-land" [landSource] claim.id ⟨10, .special, "10 Jahre für § 196"⟩
    (.all [eligible, land, .deny other]),
   makeBranch "limitation-thirty-injury" [specialSource, intentInjurySource] claim.id
    ⟨30, .special, "30 Jahre für vorsätzliche Verletzung eines bezeichneten Rechtsguts"⟩
    (.all [thirty, injury]),
   makeBranch "limitation-thirty-recovery" [specialSource, recoverySource] claim.id
    ⟨30, .special, "30 Jahre für Herausgabe und zugehörige Hilfsansprüche"⟩
    (.all [thirty, recovery])] ++
  [.judgment, .settlement, .document, .insolvency, .enforcementCosts].flatMap (titleTerms claim thirty)

def Finding.map (f : α → β) : Finding α → Finding β
  | .known value => .known (f value)
  | .absent => .absent
  | .unknown => .unknown
  | .disputed => .disputed

def earlier (left right : Date) : Date := if compare left right = .gt then right else left

def later (left right : Date) : Date := if compare left right = .lt then right else left

private def earlierFinding : Finding Date → Finding Date → Finding Date
  | .known left, .known right => .known (earlier left right)
  | .known date, .absent | .absent, .known date => .known date
  | .absent, .absent => .absent
  | .disputed, _ | _, .disputed => .disputed
  | _, _ => .unknown

def effectiveCreation (claim : Claim) : Finding Date :=
  match claim.content with
  | .known .action => claim.creation
  | .known .omission => claim.infringement
  | .absent => .absent
  | .unknown => .unknown
  | .disputed => .disputed

def knowledgeDate (claim : Claim) : Finding Date := earlierFinding claim.knowledge claim.negligentIgnorance

private def annualAfter (date : Date) : Start :=
  .atDayStart (Deadlines.interpretMonthTerm (date.year + 1) 1 .first).lastDay

/-- Der Jahresabschluss setzt den Eintritt beider Umstände voraus. Ein belegter
    Kenntnistag spätestens im Entstehungsjahr genügt auch bei offenem früherem Zugang. -/
def annualStart (claim : Claim) : Finding Start :=
  match effectiveCreation claim, knowledgeDate claim with
  | .known creation, .known knowledge => .known (annualAfter (later creation knowledge))
  | .known creation, .unknown =>
    let noLaterThanCreationYear := fun evidence => match evidence with
      | .known (date : Date) => decide (date.year.toInt ≤ creation.year.toInt)
      | _ => false
    if noLaterThanCreationYear claim.knowledge || noLaterThanCreationYear claim.negligentIgnorance then
      .known (annualAfter creation)
    else .unknown
  | .disputed, _ | _, .disputed => .disputed
  | .absent, _ | _, .absent => .absent
  | _, _ => .unknown

def establishedTitleStart (claim : Claim) : Finding Start :=
  match claim.titleDate, effectiveCreation claim with
  | .known title, .known creation => .known (.event (later title creation))
  | .disputed, _ | _, .disputed => .disputed
  | .absent, _ | _, .absent => .absent
  | _, _ => .unknown

structure StartFinding where
  date : Finding Start
  sources : List String
  deriving Repr

private def withOmission (claim : Claim) (sources : List String) : List String :=
  match claim.content with
  | .known .omission => omissionSource :: sources
  | _ => sources

private def titledStart (claim : Claim) : StartFinding :=
  let sources := [titleStartSource, titleCreationSource]
  let sources := match claim.content with
    | .known .omission => titleOmissionSource :: sources
    | _ => sources
  ⟨establishedTitleStart claim, withOmission claim sources⟩

def startFor (claim : Claim) (path : TermPath) : StartFinding :=
  let annual := [annualSource, creationSource, knowledgeSource]
  let special := [specialStartSource]
  let sources := match path with
    | .regular => annual
    | .special => special
    | .title _ => [titleStartSource]
    | .futureTitle _ => [annualSource, titleStartSource, futureSource]
  match claim.otherStart with
  | .known specific => ⟨.known specific, sources⟩
  | .unknown => ⟨.unknown, sources⟩
  | .disputed => ⟨.disputed, sources⟩
  | .absent =>
    match path with
    | .regular => ⟨annualStart claim, withOmission claim annual⟩
    | .special =>
      let special := match claim.content with
        | .known .omission => specialOmissionSource :: special
        | _ => special
      ⟨(effectiveCreation claim).map Start.event, withOmission claim special⟩
    | .title _ => titledStart claim
    | .futureTitle _ => match claim.futureTitleStart with
      | .known .annual => ⟨annualStart claim, futureSource :: withOmission claim annual⟩
      | .known .titleBound =>
        let selected := titledStart claim
        { selected with sources := futureSource :: selected.sources }
      | .disputed => ⟨.disputed, sources⟩
      | _ => ⟨.unknown, sources⟩

/-- Rechnerische Tagesgrenze; die Geltung von § 193 für die konkrete
    Verjährungsfrist ist eine zusätzliche Rechtsprüfung. -/
def calendarEnd (beginning : Finding Start) (years : Nat) : Finding Date :=
  match beginning with
  | .known start =>
    match Deadlines.periodEnd start.day start.basis (.years years) with
    | .ok endDay => .known endDay.lastDay
    | .error _ => .unknown
  | .absent => .absent
  | .unknown => .unknown
  | .disputed => .disputed

def termEnd (claim : Claim) (term : Term) : Finding Date :=
  calendarEnd (startFor claim term.path).date term.years

private def personal199 (claim : Claim) : Evidence :=
  claim.damage.test (fun damage => ofBool (damage.injuries.any Injury.is199Personal))

private def inheritanceGuard (claim : Claim) : Guard :=
  .any [.fact "Anspruch beruht auf Erbfall" claim.inheritanceCause [inheritanceCapSource],
    .fact "Geltendmachung setzt Kenntnis einer Verfügung von Todes wegen voraus"
      claim.testamentKnowledgeNeeded [inheritanceCapSource]]

def damageCapMinimum (creation event : Finding Date) : Finding Date :=
  let fromBirth := calendarEnd (creation.map Start.event) 10
  let fromEvent := calendarEnd (event.map Start.event) 30
  match fromBirth, fromEvent with
  | .known first, .known second => .known (earlier first second)
  | .disputed, _ | _, .disputed => .disputed
  | _, _ => .unknown

structure Cap where
  description : String
  lastDay : Finding Date
  candidateForOverallEnd : Bool
  deriving Repr

def capBranches (claim : Claim) : List (Branch Cap) :=
  let eligible := .all [subjectToLimitation claim, .fact "Höchstfristen für diesen Anspruch einschlägig"
    claim.absoluteCapsApplicable [personalCapSource, otherCapSource]]
  let damages := .fact "Schadensersatzanspruch" claim.damage.evidence [damageBirthCapSource]
  let personal := .fact "Verletzung von Leben, Körper, Gesundheit oder Freiheit" (personal199 claim)
    [personalCapSource]
  let inherited := inheritanceGuard claim
  let nonpersonal := .all [eligible, damages, .deny personal]
  let creation := effectiveCreation claim
  let last (date : Finding Date) (years : Nat) := calendarEnd (date.map Start.event) years
  [makeBranch "limitation-cap-personal" [personalCapSource] claim.id
      ⟨"30 Jahre ab schadensauslösendem Ereignis", last claim.damagingEvent 30, true⟩
      (.all [eligible, damages, personal]),
   makeBranch "limitation-cap-damage-creation" (withOmission claim [damageBirthCapSource]) claim.id
      ⟨"10 Jahre ab maßgeblicher Entstehung", last creation 10, false⟩ nonpersonal,
   makeBranch "limitation-cap-damage-event" [damageEventCapSource] claim.id
      ⟨"30 Jahre ab schadensauslösendem Ereignis", last claim.damagingEvent 30, false⟩ nonpersonal,
   makeBranch "limitation-cap-damage-minimum"
      (withOmission claim [damageBirthCapSource, damageEventCapSource, earlierCapSource]) claim.id
      ⟨"Früherer Ablauf der zwei Schadensersatz-Höchstfristen", damageCapMinimum creation claim.damagingEvent, true⟩
      nonpersonal,
   makeBranch "limitation-cap-inheritance" (withOmission claim [inheritanceCapSource]) claim.id
      ⟨"30 Jahre ab maßgeblicher Entstehung für den bezeichneten Erbfallbezug", last creation 30, true⟩
      (.all [eligible, inherited]),
   makeBranch "limitation-cap-other" (withOmission claim [otherCapSource]) claim.id
      ⟨"10 Jahre ab maßgeblicher Entstehung für sonstige Ansprüche", last creation 10, true⟩
      (.all [eligible, .deny damages, .deny inherited])]

private def uniqueSupported {α : Type} (branches : List (Branch α)) : Option α :=
  match branches.filter (fun branch => !branch.guard.established false) with
  | [branch] => if branch.supported then some branch.outcome else none
  | _ => none

private def selectedCap (claim : Claim) : Option Cap :=
  uniqueSupported ((capBranches claim).filter (·.outcome.candidateForOverallEnd))

private def combineEndDays (ordinary absolute : Finding Date) : Finding Date :=
  match ordinary, absolute with
  | .known ordinary, .known absolute => .known (earlier ordinary absolute)
  | .disputed, _ | _, .disputed => .disputed
  | _, _ => .unknown

/-- Rechnerischer Ausgangspunkt für Folgepakete bei einem belegten Normpfad
    und geklärter Fristgeschichte. -/
def unmodifiedLastDay (claim : Claim) : Finding Date :=
  match claim.history with
  | .disputed => .disputed
  | .needsReview => .unknown
  | .noInfluenceGiven =>
    match uniqueSupported (durationBranches claim) with
    | none => .unknown
    | some term =>
      match claim.absoluteCapsApplicable with
      | .no => termEnd claim term
      | .yes =>
        match selectedCap claim with
        | some cap => combineEndDays (termEnd claim term) cap.lastDay
        | none => .unknown
      | .unknown => .unknown
      | .disputed => .disputed

structure Succession where
  rightInRem : Evidence := .unknown
  possessionPassedBySuccession : Evidence := .unknown
  sameThing : Evidence := .unknown
  identifiedSuccessor : String
  sourcePossessor : String
  timeEligible : Evidence := .unknown
  deriving Repr

def successorCredit (input : Succession) : Branch String :=
  makeBranch "limitation-successor-credit" [successorSource] input.identifiedSuccessor
    s!"Verstrichene Verjährungszeit während des Besitzes von {input.sourcePossessor} kommt dieser Person zugute."
    (.all [.fact "Dinglicher Anspruch besteht" input.rightInRem [successorSource],
      .fact "Besitz der Sache durch Rechtsnachfolge auf diese Person übergegangen"
        input.possessionPassedBySuccession [successorSource],
      .fact "Dinglicher Anspruch und Rechtsnachfolge betreffen dieselbe Sache" input.sameThing [successorSource],
      .fact "Verjährungszeit während Besitz des Rechtsvorgängers verstrichen" input.timeEligible [successorSource]])

structure Agreement where
  id : String
  byLegalAct : Evidence := .unknown
  advance : Evidence := .unknown
  liabilityForIntent : Evidence := .unknown
  eases : Evidence := .unknown
  burdens : Evidence := .unknown
  statutoryBeginning : Finding Start := .unknown
  proposedLastDay : Finding Date := .unknown
  deriving Repr

def exceedsThirty (agreement : Agreement) : Evidence :=
  match calendarEnd agreement.statutoryBeginning 30, agreement.proposedLastDay with
  | .known ceiling, .known proposed => ofBool (compare proposed ceiling = .gt)
  | .disputed, _ | _, .disputed => .disputed
  | _, _ => .unknown

def agreementBranches (agreement : Agreement) : List (Branch String) :=
  let act := .fact "Vereinbarung durch Rechtsgeschäft" agreement.byLegalAct [easeSource, burdenSource]
  [makeBranch "limitation-agreement-easing" [easeSource] agreement.id
    "Vorweggenommene Erleichterung bei Haftung wegen Vorsatzes insoweit unzulässig"
    (.all [act, .fact "Erleichterung der Verjährung" agreement.eases [easeSource],
      .fact "Rechtsgeschäft im Voraus" agreement.advance [easeSource],
      .fact "Haftung wegen Vorsatzes" agreement.liabilityForIntent [easeSource]]),
   makeBranch "limitation-agreement-burden" [burdenSource] agreement.id
    "Erschwerung über 30 Jahre ab gesetzlichem Verjährungsbeginn insoweit unzulässig"
    (.all [act, .fact "Erschwerung der Verjährung" agreement.burdens [burdenSource],
      .fact "Vereinbarter Ablauf nach der 30-Jahre-Grenze ab gesetzlichem Beginn"
        (exceedsThirty agreement) [burdenSource]])]

private def showDate : Finding Date → String
  | .known date => Deadlines.dateText date
  | .absent => "als ausgeblieben belegt"
  | .unknown => "offen"
  | .disputed => "widersprüchlich"

private def topicText : PendingTopic → String
  | .workdayAdjustment => "Anwendbarkeit einer Änderung des letzten Tages nach § 193."
  | .suspension => "Hemmung des Fristlaufs."
  | .expirySuspension => "Ablaufhemmung."
  | .restart => "Neubeginn der Frist."
  | .transition => "Übergangsrecht."
  | .defense214 => "Rechtsfolgen und Einrede nach § 214."

private def relevant {α : Type} (branches : List (Branch α)) : List (Branch α) :=
  branches.filter (fun branch => !branch.guard.established false)

private def showTerm (claim : Claim) (branch : Branch Term) : List (Branch String) :=
  if !branch.supported then [branch.map (·.explanation)] else
  let start := startFor claim branch.outcome.path
  let day := termEnd claim branch.outcome
  let startDay := start.date.map Start.day
  let note := match start.date with
    | .known (.atDayStart _) => "Tagesbeginn"
    | .known (.event _) => "maßgebliches Ereignis"
    | _ => "maßgeblicher Fristbeginn"
  [branch.map (·.explanation),
    makeBranch (branch.id ++ "-start") start.sources claim.id
      s!"Berechnungsanker ({note}) {showDate startDay}"
      (.all [branch.guard, .fact "Berechnungsanker bestimmt" start.date.evidence start.sources]),
    makeBranch (branch.id ++ "-last-day") (branch.sources ++ start.sources).eraseDups claim.id
      s!"Rechnerisch letzter Tag für diesen Fristzweig {showDate day}"
      (.all [branch.guard, .fact "Rechnerisches Ende bestimmt" day.evidence start.sources])]

private def citedDate (label : String) (date : Finding Date) (sources : List String) : Premise :=
  ⟨s!"{label} {showDate date}", date.evidence, .casePremise, sources⟩

def claimCase (claim : Claim) (description : String) : PackageCase := Id.run do
  let terms := relevant (durationBranches claim)
  let caps := relevant (capBranches claim)
  let scope := makeBranch "limitation-scope" [scopeSource] claim.id
    "Der Anspruch unterliegt der Verjährung im erfassten Ausschnitt" (subjectToLimitation claim)
  let otherDuration := makeBranch "limitation-external-duration" [specialSource] claim.id
    "Eine abweichende Frist ist als externe Rechtsprämisse angegeben"
    (.all [scope.guard, .fact "Andere Dauer bestimmt" claim.otherDuration [specialSource]])
  let supportedTerms := terms.filter (·.supported)
  let supportedCaps := caps.filter (·.supported)
  let total := unmodifiedLastDay claim
  let final := total.value?.toList.map fun date =>
    let sources := (supportedTerms.flatMap (·.sources) ++
      supportedTerms.flatMap (fun term => (startFor claim term.outcome.path).sources) ++
      supportedCaps.flatMap (·.sources)).eraseDups
    makeBranch "limitation-baseline-last-day" sources claim.id
      s!"Rechnerisch frühester kombinierter letzter Tag {Deadlines.dateText date}" .top
  let capsFindings := caps.flatMap fun branch => [branch.map (·.description),
    makeBranch (branch.id ++ "-last-day") branch.sources claim.id
      s!"Rechnerisch letzter Tag für diese Höchstfrist {showDate branch.outcome.lastDay}"
      (.all [branch.guard, .fact "Rechnerisches Ende der Höchstfrist bestimmt"
        branch.outcome.lastDay.evidence branch.sources])]
  let mut issues := (pendingTopics claim).map topicText
  if scope.supported && terms.length > 1 then
    issues := issues ++ ["Mehrere Dauerzweige kommen in Betracht. Die einschlägige Sonderregel bleibt festzustellen."]
  if scope.supported && claim.history != .noInfluenceGiven then
    issues := issues ++ ["Einfluss der Fristgeschichte offen oder widersprüchlich."]
  if supportedTerms.any (fun term => (startFor claim term.outcome.path).date.value?.isNone) then
    issues := issues ++ ["Mindestens ein Fristbeginn bleibt offen. Bei § 197 Abs. 2 kann insbesondere das Verhältnis zu § 201 eine Auslegungsprämisse erfordern."]
  if supportedCaps.any (fun cap => cap.outcome.lastDay.value?.isNone) then
    issues := issues ++ ["Mindestens eine rechnerische Höchstfrist bleibt zeitlich unbestimmt."]
  let premises := [
    citedDate "Entstehung" claim.creation [creationSource],
    citedDate "Zuwiderhandlung" claim.infringement [omissionSource],
    citedDate "Kenntnis von anspruchsbegründenden Umständen und Person des Schuldners"
      claim.knowledge [knowledgeSource],
    citedDate "Kenntnis beider Umstände ohne grobe Fahrlässigkeit" claim.negligentIgnorance [knowledgeSource],
    citedDate "Schadensauslösendes Ereignis" claim.damagingEvent [personalCapSource, damageEventCapSource],
    citedDate "Maßgebliches Titelereignis" claim.titleDate [titleStartSource]]
  return ⟨claim.id, description, scope :: relevant (exceptions claim) ++ relevant [otherDuration] ++
    terms.flatMap (showTerm claim) ++ capsFindings ++ final, none, premises, issues⟩

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal)
    (valid : year.Valid month date := by decide) : Date := ⟨year, month, date, valid⟩

private def originDay := day 2020 5 4
private def laterKnowledge := day 2021 8 3
private def landDay := day 2020 6 8
private def titleDay := day 2020 1 4
private def titleCreation := day 2022 4 7
private def claimRegular := { Claim.synthetic "L-REGULAR" with
  creation := .known originDay, knowledge := .known laterKnowledge }
private def claimNegligent := { claimRegular with
  id := "L-NEGLIGENCE", knowledge := .known (day 2024 8 3), negligentIgnorance := .known laterKnowledge }
private def claimLand := { Claim.synthetic "L-LAND-CONSIDERATION" with
  land := .known .consideration, creation := .known landDay, absoluteCapsApplicable := .no }
private def claimTitle (id : String) (title : Title) : Claim := { Claim.synthetic id with
  title := .known title, titleDate := .known titleDay, creation := .known titleCreation,
  absoluteCapsApplicable := .no }
private def claimFuture := { claimTitle "L-TITLE-FUTURE" .judgment with
  futureDue := .yes, recurring := .yes, futureTitleStart := .known .annual,
  knowledge := .known titleCreation, absoluteCapsApplicable := .yes }
private def claimOldRecurring := { claimTitle "L-TITLE-PAST" .judgment with futureDue := .no, recurring := .yes }
private def claimCosts := { claimTitle "L-ENFORCEMENT-COSTS" .enforcementCosts with
  futureDue := .yes, recurring := .yes }
private def claimIntention := { Claim.synthetic "L-INTENT-SEXUAL-AUTONOMY" with
  damage := .known ⟨[.sexualAutonomy], .yes⟩, creation := .known originDay,
  damagingEvent := .known originDay, absoluteCapsApplicable := .unknown }
private def claimPersonal := { Claim.synthetic "L-PERSONAL-CAP" with
  damage := .known ⟨[.body], .no⟩, damagingEvent := .known originDay }
private def claimOtherDamage (id : String) (event : Date) : Claim := { Claim.synthetic id with
  damage := .known ⟨[.other], .no⟩, creation := .known (day 2015 6 1), damagingEvent := .known event }
private def claimOmission := { claimRegular with
  id := "L-OMISSION-REGULAR", content := .known .omission, infringement := .known titleCreation,
  knowledge := .known titleCreation }
private def claimSpecialOmission := { Claim.synthetic "L-OMISSION-SPECIAL" with
  content := .known .omission, recovery := .known .service, infringement := .known titleCreation,
  absoluteCapsApplicable := .no }
private def claimTitledOmission := { claimTitle "L-OMISSION-TITLE" .judgment with
  content := .known .omission, infringement := .known (day 2024 4 7) }
private def claimSpecialStart := { claimLand with
  id := "L-SPECIAL-START", otherStart := .known (.atDayStart (day 2024 1 1)) }
private def successor : Succession := ⟨.yes, .yes, .yes, "N", "P", .yes⟩
private def agreementBase : Agreement := {
  id := "V", byLegalAct := .yes, advance := .yes, liabilityForIntent := .yes,
  eases := .yes, burdens := .no, statutoryBeginning := .known (.atDayStart (day 2020 1 1)) }
private def agreementExcess := { agreementBase with
  eases := .no, burdens := .yes, proposedLastDay := .known (day 2050 1 1) }
private def agreementAtLimit := { agreementExcess with proposedLastDay := .known (day 2049 12 31) }

private def successorCase (id description : String) (input : Succession) : PackageCase :=
  ⟨id, description, [successorCredit input], none, [],
    ["Dauer und weitere Voraussetzungen der Anrechnung sind als Fallprämissen bezeichnet."]⟩

private def agreementCase (id description : String) (input : Agreement) : PackageCase :=
  ⟨id, description, agreementBranches input, none,
    [citedDate "Tag des gesetzlichen Beginns" (input.statutoryBeginning.map Start.day) [burdenSource],
      citedDate "Vereinbarter letzter Tag" input.proposedLastDay [burdenSource]],
    ["Die Unzulässigkeit betrifft die jeweilige Vereinbarungsrichtung. Weitere Vertragsfolgen erfordern eine eigene Prüfung."]⟩

def package : Package := ⟨"limitation", "Grundnormen der Verjährung (§§ 194–202 BGB)", [
  claimCase claimRegular "Anspruch 2020 entstanden. Vollständige Kenntnis 2021. Synthetischer Fall mit verneinten Ausnahmen.",
  claimCase claimNegligent "Grob fahrlässige Unkenntnis bereits 2021, tatsächliche Kenntnis erst 2024.",
  claimCase { claimRegular with id := "L-KNOWLEDGE-OPEN", knowledge := .unknown }
    "Entstehung 2020 steht fest. Umfassende Kenntnis bleibt offen.",
  claimCase { Claim.synthetic "L-CRIME" with fromUnprescriptibleCrime := .yes }
    "Der Anspruch erwächst nach gesetzter Grundlage aus einem nicht verjährbaren Verbrechen.",
  claimCase { Claim.synthetic "L-FAMILY-FUTURE" with familyFutureState := .yes }
    "Anspruch auf Herstellung des dem Familienverhältnis entsprechenden Zustands für die Zukunft.",
  claimCase { Claim.synthetic "L-FAMILY-GENETIC" with familyGeneticConsent := .yes }
    "Familienrechtlicher Anspruch auf Einwilligung in genetische Abstammungsklärung.",
  claimCase { claimRegular with id := "L-FAMILY-PAST" } "Familienrechtlicher Zahlungsanspruch für die Vergangenheit.",
  claimCase claimLand "Gegenleistung für ein bezeichnetes Grundstücksrecht.",
  claimCase claimIntention "Schadensersatz wegen vorsätzlicher Verletzung allein der sexuellen Selbstbestimmung.",
  claimCase { Claim.synthetic "L-RECOVERY" with
    recovery := .known .inheritance2018, creation := .known originDay, absoluteCapsApplicable := .no }
    "Herausgabeanspruch gemäß § 2018 als gesetzte Prämisse.",
  claimCase (claimTitle "L-JUDGMENT" .judgment) "Rechtskraft 2020, Entstehung erst 2022.",
  claimCase (claimTitle "L-SETTLEMENT" .settlement) "Vollstreckbarer Vergleich als Titelgrund.",
  claimCase (claimTitle "L-DOCUMENT" .document) "Vollstreckbare Urkunde als Titelgrund.",
  claimCase (claimTitle "L-INSOLVENCY" .insolvency) "Vollstreckbarkeit durch insolvenzrechtliche Feststellung.",
  claimCase claimCosts "Kostenerstattung der Zwangsvollstreckung trotz vorgegebener künftiger wiederkehrender Teilbeträge.",
  claimCase claimFuture "Künftig fällige regelmäßig wiederkehrende Leistung. Jahresbeginn nach § 199 Abs. 1 als Modellannahme.",
  claimCase { claimFuture with id := "L-TITLE-FUTURE-BOUND", futureTitleStart := .known .titleBound }
    "Gleiche Leistung und Tatsachen. § 201 als Beginn unter vorgegebenem Alternativprofil.",
  claimCase { claimFuture with id := "L-TITLE-FUTURE-OPEN", futureTitleStart := .unknown }
    "Die regelmäßige Dauer ist belegt. Die Behandlung des Beginns gegenüber § 201 bleibt offen.",
  claimCase claimOldRecurring "Bereits fällige regelmäßig wiederkehrende Leistung aus rechtskräftiger Feststellung.",
  claimCase claimPersonal "Körperverletzung. Ereignistag belegt, Entstehung und Kenntnis offen.",
  claimCase (claimOtherDamage "L-DAMAGE-10-EARLIER" (day 2012 6 1)) "Sonstiger Schaden. Die Zehnjahresgrenze endet zuerst.",
  claimCase (claimOtherDamage "L-DAMAGE-30-EARLIER" (day 1990 6 1)) "Spätschaden. Die ereignisbezogene Dreißigjahresgrenze endet zuerst.",
  claimCase { claimRegular with id := "L-INHERITANCE", inheritanceCause := .yes }
    "Anspruch beruht auf Erbfall. Entstehung steht fest.",
  claimCase { claimRegular with id := "L-TESTAMENT", testamentKnowledgeNeeded := .yes }
    "Geltendmachung setzt Kenntnis einer Verfügung von Todes wegen voraus.",
  claimCase claimOmission "Unterlassungsanspruch. Zuwiderhandlung 2022 nach vorheriger rechtlicher Entstehung.",
  claimCase claimSpecialOmission "Besonderer Unterlassungsanspruch als Hilfsanspruch zur Herausgabe. Zuwiderhandlung 2022.",
  claimCase claimTitledOmission "Titulierter Unterlassungsanspruch. Maßgebliche Zuwiderhandlung 2024.",
  claimCase claimSpecialStart "§ 196 ist einschlägig. Abweichender gesetzlicher Beginn 1.1.2024 ist vorgegeben.",
  claimCase { claimRegular with id := "L-OTHER-DURATION", otherDuration := .yes }
    "Eine außerhalb des Pakets liegende spezielle Fristdauer ist vorgegeben.",
  claimCase { claimRegular with id := "L-HISTORY-OPEN", history := .needsReview }
    "Rechnerischer Ausgangspunkt bekannt. Einfluss späterer Fristgeschichte bleibt offen.",
  successorCase "L-SUCCESSOR" "Besitz der Sache gelangt durch Rechtsnachfolge von P zu N." successor,
  successorCase "L-SUCCESSOR-WRONG-THING" "Rechtsnachfolge betrifft eine andere Sache."
    { successor with sameThing := .no },
  agreementCase "L-EASING-INTENT" "Im Voraus vereinbarte Erleichterung der Verjährung bei vorsätzlicher Haftung." agreementBase,
  agreementCase "L-EASING-LATER" "Erleichterung bei vorsätzlicher Haftung erst nachträglich." { agreementBase with advance := .no },
  agreementCase "L-BURDEN-EXCEEDS" "Vereinbarung reicht bei gesetzlichem Beginn 1.1.2020 über dreißig Jahre hinaus." agreementExcess,
  agreementCase "L-BURDEN-AT-LIMIT" "Vereinbarter letzter Tag entspricht der rechnerischen Dreißigjahresgrenze." agreementAtLimit,
  agreementCase "L-BURDEN-OPEN" "Gesetzlicher Verjährungsbeginn bleibt offen."
    { agreementExcess with statutoryBeginning := .unknown } ]⟩

private def yearsFound (claim : Claim) : List Nat :=
  ((durationBranches claim).filter (·.supported)).map (·.outcome.years)

private def capDay? (claim : Claim) (id : String) : Option Date := do
  let branch ← (capBranches claim).find? fun branch => branch.id == id && branch.supported
  branch.outcome.lastDay.value?

theorem scopeCasesChecked :
    (subjectToLimitation claimRegular).established = true ∧
    yearsFound { claimRegular with fromUnprescriptibleCrime := .yes } = [] ∧
    yearsFound { claimRegular with familyFutureState := .yes } = [] ∧
    yearsFound { claimRegular with familyGeneticConsent := .yes } = [] ∧
    (subjectToLimitation { claimRegular with fromUnprescriptibleCrime := .unknown }).established = false := by decide

theorem standardDurationCasesChecked :
    yearsFound claimRegular = [3] ∧
    [Land.ownershipTransfer, .rightCreation, .rightTransfer, .rightTermination, .rightContent, .consideration].all
      (fun variant => decide (yearsFound { claimLand with land := .known variant } = [10])) = true ∧
    yearsFound { claimRegular with otherDuration := .yes } = [] := by decide

theorem thirtyYearCategoriesChecked :
    yearsFound claimIntention = [30] ∧
    [Recovery.ownership, .otherPropertyRight, .inheritance2018, .inheritance2130, .inheritance2362, .service].all
      (fun recovery => decide (yearsFound { Claim.synthetic "H" with recovery := .known recovery } = [30])) = true ∧
    [Title.judgment, .settlement, .document, .insolvency, .enforcementCosts].all
      (fun title => decide (yearsFound (claimTitle "T" title) = [30])) = true := by decide

theorem futurePeriodicDurationChecked :
    yearsFound claimFuture = [3] ∧ yearsFound claimOldRecurring = [30] ∧ yearsFound claimCosts = [30] ∧
    yearsFound { claimFuture with recurring := .unknown } = [] ∧
    yearsFound { claimFuture with otherDuration := .yes } = [] ∧
    (startFor { claimFuture with futureTitleStart := .unknown } (.futureTitle .judgment)).date.value? = none ∧
    (termEnd claimFuture ⟨3, .futureTitle .judgment, ""⟩).value? = some (day 2025 12 31) ∧
    (termEnd { claimFuture with futureTitleStart := .known .titleBound }
      ⟨3, .futureTitle .judgment, ""⟩).value? = some (day 2025 4 7) :=
  by decide

theorem successorCasesChecked :
    (successorCredit successor).supported = true ∧ (successorCredit successor).subject = "N" ∧
    (successorCredit { successor with sameThing := .no }).supported = false := by decide

theorem annualKnowledgeCasesChecked :
    (annualStart claimRegular).value? = some (.atDayStart (day 2022 1 1)) ∧
    (annualStart claimNegligent).value? = some (.atDayStart (day 2022 1 1)) ∧
    (annualStart { claimRegular with knowledge := .unknown }).value? = none ∧
    (unmodifiedLastDay claimRegular).value? = some (day 2024 12 31) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have term : uniqueSupported (durationBranches claimRegular) = some ⟨3, .regular, "Regelmäßig 3 Jahre"⟩ := rfl
  have cap : selectedCap claimRegular =
      some ⟨"10 Jahre ab maßgeblicher Entstehung für sonstige Ansprüche", .known (day 2030 5 4), true⟩ := rfl
  unfold unmodifiedLastDay
  rw [term, cap]
  rfl

theorem distinctDamageCategoriesChecked :
    capDay? claimPersonal "limitation-cap-personal" = some (day 2050 5 4) ∧
    damage197 claimIntention = .yes ∧ personal199 claimIntention = .no ∧
    capDay? claimIntention "limitation-cap-personal" = none := by decide

theorem earlierDamageCapsChecked :
    capDay? (claimOtherDamage "D10" (day 2012 6 1)) "limitation-cap-damage-minimum" = some (day 2025 6 1) ∧
    capDay? (claimOtherDamage "D30" (day 1990 6 1)) "limitation-cap-damage-minimum" = some (day 2020 6 1) ∧
    (damageCapMinimum (.known (day 2015 6 1)) .unknown).value? = none := by decide

theorem inheritanceAndResidualCapsChecked :
    capDay? { claimRegular with inheritanceCause := .yes } "limitation-cap-inheritance" = some (day 2050 5 4) ∧
    capDay? { claimRegular with testamentKnowledgeNeeded := .yes } "limitation-cap-inheritance" =
      some (day 2050 5 4) ∧
    capDay? { claimRegular with inheritanceCause := .yes } "limitation-cap-other" = none ∧
    capDay? claimRegular "limitation-cap-other" = some (day 2030 5 4) := by decide

theorem omissionCasesChecked :
    (effectiveCreation claimOmission).value? = some titleCreation ∧
    (unmodifiedLastDay claimOmission).value? = some (day 2025 12 31) ∧
    (startFor claimSpecialOmission .special).date.value? = some (.event titleCreation) ∧
    (startFor claimTitledOmission (.title .judgment)).date.value? = some (.event (day 2024 4 7)) := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  have term : uniqueSupported (durationBranches claimOmission) = some ⟨3, .regular, "Regelmäßig 3 Jahre"⟩ := rfl
  have cap : selectedCap claimOmission =
      some ⟨"10 Jahre ab maßgeblicher Entstehung für sonstige Ansprüche", .known (day 2032 4 7), true⟩ := rfl
  unfold unmodifiedLastDay
  rw [term, cap]
  rfl

theorem exceptionalStartsChecked :
    (establishedTitleStart (claimTitle "T" .judgment)).value? = some (.event titleCreation) ∧
    (startFor claimLand .special).date.value? = some (.event landDay) ∧
    (startFor claimSpecialStart .special).date.value? = some (.atDayStart (day 2024 1 1)) ∧
    (unmodifiedLastDay claimSpecialStart).value? = some (day 2033 12 31) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have term : uniqueSupported (durationBranches claimSpecialStart) = some ⟨10, .special, "10 Jahre für § 196"⟩ := rfl
  unfold unmodifiedLastDay
  rw [term]
  rfl

theorem agreementCasesChecked :
    (agreementBranches agreementBase).map (·.supported) = [true, false] ∧
    (agreementBranches { agreementBase with advance := .no }).map (·.supported) = [false, false] ∧
    (agreementBranches agreementExcess).map (·.supported) = [false, true] ∧
    exceedsThirty agreementAtLimit = .no ∧
    exceedsThirty { agreementExcess with statutoryBeginning := .unknown } = .unknown := by decide

theorem calendarDoesNotAssumeHistory :
    (unmodifiedLastDay { claimRegular with history := .needsReview }).value? = none ∧
    (unmodifiedLastDay { claimRegular with history := .disputed }).value? = none ∧
    (pendingTopics claimRegular).contains .defense214 = true ∧
    (pendingTopics { claimRegular with history := .needsReview }).contains .restart = true := by decide

end GermanLegalLean.BGB.Limitation
