import GermanLegalLean.Statutes.BGB.Limitation

namespace GermanLegalLean.BGB.LimitationSuspension

open Limitation (Date Finding earlier later)

abbrev DayFact := Finding Date

def negotiationSource := "bgb.203.1.negotiations"
def negotiationFloorSource := "bgb.203.2.three-month-minimum"
def disputeSource := "bgb.204.1.4.notice-of-request"
def publicDisputeSource := "bgb.204.1.4a.recognized-body"
def agreedDisputeSource := "bgb.204.1.4b.agreed-body"
def disputePromptSource := "bgb.204.1.4.prompt-announcement"
def modelOrderSource := "bgb.204.1.6a.model-order"
def interimSource := "bgb.204.1.9.interim-protection"
def interimFallbackSource := "bgb.204.1.9.interim-filing-fallback"
def staySource := "bgb.204.1.10a.enforcement-stay"
def agencySource := "bgb.204.1.12.prior-agency-decision"
def agencyExtensionSource := "bgb.204.1.12.corresponding-applications"
def venueSource := "bgb.204.1.13.court-selection"
def aidSource := "bgb.204.1.14.first-aid-notice"
def aidPromptSource := "bgb.204.1.14.prompt-notice-initiation"
def followUpSource := "bgb.204.2.1.six-month-follow-up"
def dormancySource := "bgb.204.2.2.procedural-dormancy"
def resumptionSource := "bgb.204.2.3.resumption"
def correspondingSource := "bgb.204.3.1.corresponding-time-rules"
def consumerInterimSource := "bgb.204a.1.1.consumer-interim"
def consumerInterimFallbackSource := "bgb.204a.1.2.consumer-interim-filing"
def consumerInjunctionSource := "bgb.204a.1.2.consumer-injunction"
def consumerModelSource := "bgb.204a.1.3.consumer-model"
def consumerRedressSource := "bgb.204a.1.4.consumer-redress"
def euInjunctionSource := "bgb.204a.2.1.eu-injunction"
def euRedressSource := "bgb.204a.2.2.eu-redress"
def consumerFollowUpSource := "bgb.204a.3.1.six-month-follow-up"
def participationEndSource := "bgb.204a.3.2.participation-end"
def equivalentTraderSource := "bgb.204a.4.1.equivalent-trader"
def refusalRightSource := "bgb.205.1.agreed-refusal-right"
def forceSource := "bgb.206.1.force-majeure"
def preservationSource := "bgb.207.2.1.preserves-section-208"
def autonomyAgeSource := "bgb.208.1.age-twenty-one"
def autonomyHouseholdSource := "bgb.208.2.household-at-start"
def countingSource := "bgb.209.1.excludes-suspension-time"

structure Scope where
  claim : String
  proceedingClaim : String
  personalAndMaterialReach : Evidence := .unknown
  normativeAndTemporalApplicability : Evidence := .unknown
  deriving Repr

def Scope.guard (scope : Scope) : Guard := .all [
  .check "Derselbe bezeichnete Anspruch" (scope.claim == scope.proceedingClaim),
  .fact "Persönlicher und sachlicher Bezug des Hemmungstatbestands" scope.personalAndMaterialReach,
  .fact "Zeitliche und normative Anwendbarkeit" scope.normativeAndTemporalApplicability]

private def makeBranch {α : Type} (id : String) (sources : List String) (claim : String)
    (outcome : α) (guard : Guard) : Branch α := ⟨id, sources, claim, outcome, guard, none⟩

private def dateGuard (label : String) (date : DayFact) (sources : List String) : Guard :=
  .fact label date.evidence sources

private def startFinding (scope : Scope) (id : String) (sources : List String)
    (date : DayFact) (prerequisites : List Guard := []) : Branch DayFact :=
  makeBranch id sources scope.claim date
    (.all (scope.guard :: dateGuard "Maßgebliches Ereignis und sein Kalendertag festgestellt" date sources :: prerequisites))

def monthBoundary (event : DayFact) (months : Nat) : DayFact :=
  match event with
  | .known date => match Deadlines.periodEnd date .event (.months months) with
    | .ok result => .known (result.lastDay.addDays 1)
    | .error _ => .unknown
  | .absent => .absent
  | .unknown => .unknown
  | .disputed => .disputed

structure ProcedureWindow where
  anchor : DayFact
  followUp : DayFact
  correspondingRulesResolved : Evidence := .unknown
  adjustedBoundary : DayFact := .absent
  deriving Repr

/-- Positive Datumsberechnung, sofern die für dieses Fenster relevanten
    Sonderregeln nach §§ 204 Abs. 3, 206, 210, 211 und 193 geklärt sind. -/
def withinMonths (window : ProcedureWindow) (months : Nat) : Evidence :=
  if window.followUp.evidence = .no then .no else
  match window.correspondingRulesResolved with
  | .disputed => .disputed
  | .unknown | .no => .unknown
  | .yes =>
    let boundary := match window.adjustedBoundary with
      | .absent => monthBoundary window.anchor months
      | actual => actual
    match window.anchor, boundary, window.followUp with
    | .known anchor, .known boundary, .known followUp =>
      if compare followUp anchor != .lt && compare followUp boundary == .lt then .yes else .no
    | .disputed, _, _ | _, .disputed, _ | _, _, .disputed => .disputed
    | _, _, .absent => .no
    | _, _, _ => .unknown

inductive Direct204 where
  | performanceSuit | declaratorySuit | enforcementClauseSuit | enforcementJudgment
  | simplifiedMaintenance | nationalPaymentOrder | europeanPaymentOrder
  | litigationOffset | thirdPartyNotice | independentEvidence | agreedExpertise
  | insolvencyRegistration | shippingRegistration | arbitration
  deriving Repr, DecidableEq

def Direct204.source : Direct204 → String
  | .performanceSuit | .declaratorySuit | .enforcementClauseSuit | .enforcementJudgment =>
    "bgb.204.1.1.suit"
  | .simplifiedMaintenance => "bgb.204.1.2.child-support-application"
  | .nationalPaymentOrder | .europeanPaymentOrder => "bgb.204.1.3.payment-order"
  | .litigationOffset => "bgb.204.1.5.litigation-offset"
  | .thirdPartyNotice => "bgb.204.1.6.third-party-notice"
  | .independentEvidence => "bgb.204.1.7.independent-evidence"
  | .agreedExpertise => "bgb.204.1.8.agreed-expertise"
  | .insolvencyRegistration | .shippingRegistration => "bgb.204.1.10.registered-claim"
  | .arbitration => "bgb.204.1.11.arbitration"

inductive DisputeBody where
  | publicOrRecognized | other
  deriving Repr, DecidableEq

inductive InterimKind where
  | attachment | injunction | interimOrder
  deriving Repr, DecidableEq

inductive AgencyFollowUp where
  | suit | courtApplication | qualifiedDisputeApplication
  deriving Repr, DecidableEq

inductive VenueFollowUp where
  | suit | application
  deriving Repr, DecidableEq

inductive AidKind where
  | litigation | proceedings
  deriving Repr, DecidableEq

inductive Pursuit204 where
  | direct (activity : Direct204) (date : DayFact)
  | dispute (body : DisputeBody) (agreement : Evidence) (noticeInitiated received : DayFact)
      (promptAnnouncement : Evidence)
  | modelOrder (publication : DayFact) (sameFacts timelyRegistration : Evidence)
  | interimServed (kind : InterimKind) (service : DayFact)
  | interimFiled (kind : InterimKind) (filing : DayFact) (applicationUnserved : Evidence)
      (orderService : ProcedureWindow)
  | enforcementStay (order : DayFact) (blocksThisCreditor : Evidence)
  | agency (filing : DayFact) (dependsOnPriorDecision : Evidence) (followUp : AgencyFollowUp)
      (window : ProcedureWindow)
  | courtSelection (filing : DayFact) (higherCourtDeterminesVenue : Evidence) (followUp : VenueFollowUp)
      (window : ProcedureWindow)
  | aid (kind : AidKind) (firstApplication : Evidence) (noticeInitiated filing : DayFact)
      (promptInitiation : Evidence)
  deriving Repr

def starts204 (scope : Scope) : Pursuit204 → List (Branch DayFact)
  | .direct activity date => [startFinding scope "204-direct" [activity.source] date]
  | .dispute body agreement notice received prompt =>
    let (bodySource, bodyGuard) := match body with
      | .publicOrRecognized => (publicDisputeSource, Guard.top)
      | .other => (agreedDisputeSource,
          .fact "Verfahren wird im Einvernehmen mit dem Antragsgegner betrieben" agreement [agreedDisputeSource])
    [startFinding scope "204-dispute-notice" [disputeSource, bodySource] notice [bodyGuard],
     startFinding scope "204-dispute-receipt" [disputeSource, bodySource, disputePromptSource] received
      [bodyGuard, .fact "Bekanntgabe des Antrags demnächst" prompt [disputePromptSource]]]
  | .modelOrder publication sameFacts registration =>
    [startFinding scope "204-model-order" [modelOrderSource, correspondingSource] publication
      [.fact "Derselbe Lebenssachverhalt" sameFacts [modelOrderSource],
       .fact "Wirksame fristgerechte Anmeldung zum Musterverfahren" registration
         [modelOrderSource, correspondingSource]]]
  | .interimServed _ date => [startFinding scope "204-interim-service" [interimSource] date]
  | .interimFiled _ date unserved window =>
    [startFinding scope "204-interim-filing" [interimSource, interimFallbackSource, correspondingSource] date
      [.fact "Antrag wurde nicht zugestellt" unserved [interimFallbackSource],
       .fact "Anordnung binnen eines Monats dem Schuldner zugestellt" (withinMonths window 1)
         [interimFallbackSource, correspondingSource]]]
  | .enforcementStay date blocks =>
    [startFinding scope "204-enforcement-stay" [staySource] date
      [.fact "StaRUG-Sperre hindert die Vollstreckung dieses Gläubigers für diesen Anspruch" blocks [staySource]]]
  | .agency date depends followUp window =>
    let extra := match followUp with
      | .suit => []
      | .courtApplication | .qualifiedDisputeApplication => [agencyExtensionSource]
    [startFinding scope "204-agency" ([agencySource, correspondingSource] ++ extra) date
      [.fact "Zulässigkeit hängt von der Vorentscheidung der Behörde ab" depends [agencySource],
       .fact "Bezeichneter Folgeschritt innerhalb von drei Monaten" (withinMonths window 3)
         (agencySource :: correspondingSource :: extra)]]
  | .courtSelection date determines _ window =>
    [startFinding scope "204-court-selection" [venueSource, correspondingSource] date
      [.fact "Höheres Gericht bestimmt das zuständige Gericht" determines [venueSource],
       .fact "Klage oder bezeichneter Antrag innerhalb von drei Monaten" (withinMonths window 3)
         [venueSource, correspondingSource]]]
  | .aid _ first notice filing prompt =>
    let firstGuard := .fact "Erstmaliger Antrag auf Kostenhilfe" first [aidSource]
    [startFinding scope "204-aid-notice" [aidSource] notice [firstGuard],
     startFinding scope "204-aid-filing" [aidSource, aidPromptSource] filing
       [firstGuard, dateGuard "Bekanntgabe veranlasst" notice [aidSource],
        .fact "Veranlassung der Bekanntgabe demnächst nach Einreichung" prompt [aidPromptSource]]]

structure ConsumerScope where
  scope : Scope
  consumer : Evidence := .unknown
  entrepreneurAsDefendant : Evidence := .unknown
  equivalentTrader : Evidence := .unknown
  deriving Repr

def ConsumerScope.guard (scope : ConsumerScope) (allowEquivalent : Bool) : Guard :=
  let consumer := .fact "Anspruch eines Verbrauchers" scope.consumer
  let consumer := if allowEquivalent then .any [consumer,
    .fact "Unternehmer ist Verbraucher gemäß § 1 Abs. 2 VDuG gleichgestellt"
      scope.equivalentTrader [equivalentTraderSource]] else consumer
  .all [consumer, .fact "Anspruch gegen Unternehmer" scope.entrepreneurAsDefendant]

inductive InjunctionGround where
  | uklaG1 | uklaG2 | uklaG2a | uwg8
  deriving Repr, DecidableEq

inductive Pursuit204a where
  | interimService (legalGround : InjunctionGround) (service : DayFact) (qualified sameViolation : Evidence)
  | interimFiling (legalGround : InjunctionGround) (filing : DayFact) (qualified sameViolation unserved : Evidence)
      (window : ProcedureWindow)
  | injunction (legalGround : InjunctionGround) (suit : DayFact) (qualified sameViolation : Evidence)
  | domesticModel (suit : DayFact) (sameFacts registerEntry : Evidence)
  | domesticRedress (suit : DayFact) (coveredClaims registerEntry : Evidence)
  | euInjunction (pending : DayFact) (otherMemberState qualified directiveViolation sameViolation : Evidence)
  | euRedress (pending : DayFact) (otherMemberState qualified directiveViolation coveredClaims participation : Evidence)
  deriving Repr

def Pursuit204a.participationEnds : Pursuit204a → Bool
  | .domesticModel .. | .domesticRedress .. | .euRedress .. => true
  | _ => false

private def domesticInjunctionGuard (source : String) (qualified sameViolation : Evidence) : List Guard := [
  .fact "Antrag oder Klage durch Stelle nach § 3 Abs. 1 Satz 1 UKlaG" qualified [source],
  .fact "Verbraucheranspruch aus derselben Zuwiderhandlung" sameViolation [source]]

private def euScope (source : String) (otherMemberState qualified directiveViolation : Evidence) : List Guard := [
  .fact "Anhängig bei Gericht oder Behörde eines anderen EU-Mitgliedstaats" otherMemberState [source],
  .fact "Einreichung durch eine qualifizierte Einrichtung" qualified [source],
  .fact "Zuwiderhandlung gegen erfasste Verbraucherschutzgesetze" directiveViolation [source]]

def starts204a (scope : ConsumerScope) (activity : Pursuit204a) : List (Branch DayFact) :=
  let general := scope.guard false
  let extended := scope.guard true
  let basis := scope.scope
  let noSpecial := match activity with
    | .interimService _ date qualified violation =>
      startFinding basis "204a-interim-service" [consumerInterimSource] date
        (general :: domesticInjunctionGuard consumerInterimSource qualified violation)
    | .interimFiling _ date qualified violation unserved window =>
      startFinding basis "204a-interim-filing" [consumerInterimSource, consumerInterimFallbackSource] date
        (general :: .fact "Antrag wurde Antragsgegner nicht zugestellt" unserved [consumerInterimFallbackSource] ::
         .fact "Verfügung binnen eines Monats dem Antragsgegner zugestellt" (withinMonths window 1)
           [consumerInterimFallbackSource] :: domesticInjunctionGuard consumerInterimSource qualified violation)
    | .injunction _ date qualified violation =>
      startFinding basis "204a-domestic-injunction" [consumerInjunctionSource] date
        (general :: domesticInjunctionGuard consumerInjunctionSource qualified violation)
    | .domesticModel date facts entry =>
      startFinding basis "204a-domestic-model" [consumerModelSource, equivalentTraderSource] date
        [extended, .fact "Derselbe Lebenssachverhalt wie Feststellungsziele" facts [consumerModelSource],
         .fact "Anspruch zum Verbandsklageregister angemeldet" entry [consumerModelSource]]
    | .domesticRedress date covered entry =>
      startFinding basis "204a-domestic-redress" [consumerRedressSource, equivalentTraderSource] date
        [extended, .fact "Anspruch Gegenstand der Abhilfeklage" covered [consumerRedressSource],
         .fact "Anspruch zum Verbandsklageregister angemeldet" entry [consumerRedressSource]]
    | .euInjunction date other qualified directive same =>
      startFinding basis "204a-eu-injunction" [euInjunctionSource] date
        (general :: .fact "Anspruch aus derselben Zuwiderhandlung" same [euInjunctionSource] ::
          euScope euInjunctionSource other qualified directive)
    | .euRedress date other qualified directive covered takesPart =>
      startFinding basis "204a-eu-redress" [euRedressSource] date
        (general :: .fact "Anspruch ist Gegenstand der Klage und beruht auf der bezeichneten Zuwiderhandlung"
          covered [euRedressSource] :: .fact "Verbraucher nimmt an der Klage teil" takesPart [euRedressSource] ::
          euScope euRedressSource other qualified directive)
  [noSpecial]

structure Closing where
  boundary : DayFact
  observedUntil : Option Date := none
  sources : List String := []
  deriving Repr

inductive ProceduralEnd where
  | finalDecision (date : DayFact)
  | otherConclusion (date : DayFact)
  | dormancy (lastAction : DayFact) (causedByInactiveParties : Evidence)
  | ongoing (observedUntil : Option Date)
  | unknown | disputed
  deriving Repr

private def onlyIf (condition : Evidence) (value : DayFact) : DayFact :=
  match condition with
  | .yes => value
  | .no | .unknown => .unknown
  | .disputed => .disputed

def closes204 : ProceduralEnd → Closing
  | .finalDecision date | .otherConclusion date => ⟨monthBoundary date 6, none, [followUpSource]⟩
  | .dormancy lastAction inactivity =>
    ⟨onlyIf inactivity (monthBoundary lastAction 6), none, [followUpSource, dormancySource]⟩
  | .ongoing untilDate => ⟨.absent, untilDate, [followUpSource]⟩
  | .unknown => ⟨.unknown, none, [followUpSource]⟩
  | .disputed => ⟨.disputed, none, [followUpSource]⟩

private def procedureEnd204a : ProceduralEnd → Closing
  | .finalDecision date | .otherConclusion date => ⟨monthBoundary date 6, none, [consumerFollowUpSource]⟩
  | .ongoing untilDate => ⟨.absent, untilDate, [consumerFollowUpSource]⟩
  | .disputed => ⟨.disputed, none, [consumerFollowUpSource]⟩
  | .dormancy .. | .unknown => ⟨.unknown, none, [consumerFollowUpSource]⟩

private def earliestExit : DayFact → DayFact → DayFact
  | .known one, .known two => .known (earlier one two)
  | .known date, .absent | .absent, .known date => .known date
  | .absent, .absent => .absent
  | .disputed, _ | _, .disputed => .disputed
  | _, _ => .unknown

def closes204a (activity : Pursuit204a) (ending : ProceduralEnd) (participationEnded : DayFact) : Closing :=
  let close := procedureEnd204a ending
  if activity.participationEnds then
    let participation := monthBoundary participationEnded 6
    { close with
      boundary := earliestExit close.boundary participation
      observedUntil := if participationEnded.evidence = .no then close.observedUntil else none
      sources := close.sources ++ [participationEndSource] }
  else close

structure Episode where
  start : Branch DayFact
  closing : Closing
  floor : Option DayFact := none
  deriving Repr

structure Resumption where
  date : DayFact
  partyContinued : Evidence
  ending : ProceduralEnd
  deriving Repr

private def notBefore (prior newer : DayFact) : Evidence :=
  match prior, newer with
  | .known first, .known second => if compare second first = .lt then .no else .yes
  | .disputed, _ | _, .disputed => .disputed
  | .absent, _ | _, .absent => .no
  | _, _ => .unknown

private def resumesDormant (ending : ProceduralEnd) (date : DayFact) : Guard :=
  match ending with
  | .dormancy last inactivity => .all [
    .fact "Voriger Abschnitt geriet durch Nichtbetreiben in Stillstand" inactivity [dormancySource],
    .fact "Fortsetzung liegt zeitlich nach der letzten Verfahrenshandlung" (notBefore last date) [resumptionSource]]
  | .finalDecision _ | .otherConclusion _ => .check "Das beendete Verfahren ruht nicht" false
  | .disputed => .fact "Vorheriger Stillstand" .disputed [dormancySource]
  | .ongoing _ | .unknown => .fact "Vorheriger Stillstand" .unknown [dormancySource]

def episodes204 (scope : Scope) (activity : Pursuit204) (ending : ProceduralEnd)
    (resumptions : List Resumption := []) : List Episode :=
  let starts := starts204 scope activity
  let original := starts.map fun start => ⟨start, closes204 ending, none⟩
  let (_, _, resumed) := resumptions.foldl (fun (previous, previousStarts, found) resume =>
    let chronological := previousStarts.map fun start => .all [start.guard,
      .fact "Fortsetzung liegt nicht vor dem Beginn des vorigen Abschnitts"
        (notBefore start.outcome resume.date) [resumptionSource]]
    let start := startFinding scope s!"204-resumed-{found.length + 1}" [resumptionSource] resume.date
      [.any chronological, resumesDormant previous resume.date,
       .fact "Partei betreibt dasselbe eingeleitete Verfahren weiter" resume.partyContinued [resumptionSource]]
    (resume.ending, [start], ⟨start, closes204 resume.ending, none⟩ :: found)) (ending, starts, [])
  original ++ resumed.reverse

def episodes204a (scope : ConsumerScope) (activity : Pursuit204a) (ending : ProceduralEnd)
    (participationEnded : DayFact := .unknown) : List Episode :=
  (starts204a scope activity).map fun start => ⟨start, closes204a activity ending participationEnded, none⟩

def negotiation (scope : Scope) (beginning : DayFact) (negotiating : Evidence)
    (refusalEvent endBoundary : DayFact) : Episode :=
  let start := startFinding scope "203-negotiations" [negotiationSource] beginning
    [.fact "Verhandlungen zwischen Gläubiger und Schuldner über Anspruch oder anspruchsbegründende Umstände"
      negotiating [negotiationSource]]
  let closure := onlyIf refusalEvent.evidence endBoundary
  ⟨start, ⟨closure, none, [negotiationSource]⟩, some (monthBoundary refusalEvent 3)⟩

def agreedRefusal (scope : Scope) (beginning ending : DayFact) (agreedTemporaryRight : Evidence) : Episode :=
  ⟨startFinding scope "205-agreed-refusal" [refusalRightSource] beginning
    [.fact "Gläubigervereinbarung verleiht Schuldner vorübergehendes Leistungsverweigerungsrecht"
      agreedTemporaryRight [refusalRightSource]], ⟨ending, none, [refusalRightSource]⟩, none⟩

private def laterBound : DayFact → DayFact → DayFact
  | .known a, .known b => .known (later a b)
  | .disputed, _ | _, .disputed => .disputed
  | .absent, _ | _, .absent => .absent
  | _, _ => .unknown

/-- Der rechtlich ermittelte Eintritt in das letzte Sechsmonatsfenster wird
    vorausgesetzt. Auch ein über das rechnerische Fristende andauerndes
    Hindernis kann weiter hemmen. -/
def forceMajeure (scope : Scope) (obstructionStart obstructionEnd lastSixBegin : DayFact)
    (preventedByForce entersWindow : Evidence) : Episode :=
  let start := laterBound obstructionStart lastSixBegin
  ⟨startFinding scope "206-force-majeure" [forceSource] start
    [.fact "Höhere Gewalt hindert Gläubiger an der Rechtsverfolgung" preventedByForce [forceSource],
     .fact "Hindernis reicht in das rechtlich maßgebliche letzte Sechsmonatsfenster hinein" entersWindow
       [forceSource]], ⟨obstructionEnd, none, [forceSource]⟩, none⟩

inductive Relation207 where
  | spouses | lifePartners | childAndParent | childAndParentPartner | guardianAndWard
  | custodianAndCaredPerson | curatorAndCareRecipient | childAgainstAssistant
  deriving Repr, DecidableEq

def Relation207.source : Relation207 → String
  | .spouses => "bgb.207.1.1.spouses"
  | .lifePartners => "bgb.207.1.2.1.life-partners"
  | .childAndParent => "bgb.207.1.2.2a.child-parent"
  | .childAndParentPartner => "bgb.207.1.2.2b.child-parent-partner"
  | .guardianAndWard => "bgb.207.1.2.3.guardian-ward"
  | .custodianAndCaredPerson => "bgb.207.1.2.4.custodian"
  | .curatorAndCareRecipient => "bgb.207.1.2.5.curator"
  | .childAgainstAssistant => "bgb.207.1.3.child-assistant"

def ageTwentyOne (birthday : DayFact) : DayFact :=
  match birthday with
  | .known date => match (Deadlines.evaluate .statute (.age date 21)).firstAfter? with
    | some boundary => .known boundary
    | none => .unknown
  | .unknown => .unknown
  | .disputed => .disputed
  | .absent => .absent

private def emptyIfAlreadyOver (start finish : DayFact) : DayFact :=
  match start, finish with
  | .known first, .known last => .known (later first last)
  | _, _ => finish

private def beforeThreshold (start threshold : DayFact) : Evidence :=
  match start, threshold with
  | .known first, .known last => if compare first last = .lt then .yes else .no
  | .disputed, _ | _, .disputed => .disputed
  | .absent, _ | _, .absent => .no
  | _, _ => .unknown

def family (scope : Scope) (relation : Relation207) (first last birthday : DayFact)
    (duringRelationship : Evidence) : Episode :=
  let source := relation.source
  let (boundary, ageGuard) := match relation with
    | .childAndParent | .childAndParentPartner =>
      let threshold := ageTwentyOne birthday
      (emptyIfAlreadyOver first (earliestExit last threshold),
        Guard.fact "21. Lebensjahr des Kindes zu Beginn noch nicht vollendet"
          (beforeThreshold first threshold) [source])
    | _ => (last, Guard.top)
  ⟨startFinding scope "207-family" [source] first
    [ageGuard, .fact "Parteien und Anspruchsrichtung entsprechen dem bezeichneten Verhältnis" duringRelationship [source]],
    ⟨boundary, none, [source]⟩, none⟩

def autonomy (scope : Scope) (limitationStart birthday householdEnd : DayFact)
    (autonomyClaim commonAtStart : Evidence) : List Episode :=
  let basis := .fact "Anspruch wegen Verletzung der sexuellen Selbstbestimmung" autonomyClaim
    [autonomyAgeSource, autonomyHouseholdSource]
  let threshold := ageTwentyOne birthday
  [⟨startFinding scope "208-autonomy-age" [autonomyAgeSource, preservationSource] limitationStart
      [basis, .fact "21. Lebensjahr bei Verjährungsbeginn noch nicht vollendet"
        (beforeThreshold limitationStart threshold) [autonomyAgeSource]],
    ⟨emptyIfAlreadyOver limitationStart threshold, none, [autonomyAgeSource]⟩, none⟩,
   ⟨startFinding scope "208-autonomy-household" [autonomyHouseholdSource, preservationSource] limitationStart
      [basis, .fact "Häusliche Gemeinschaft mit dem Schuldner bei Verjährungsbeginn" commonAtStart [autonomyHouseholdSource]],
    ⟨householdEnd, none, [autonomyHouseholdSource]⟩, none⟩]

structure DayInterval where
  first : Nat
  afterLast : Nat
  deriving DecidableEq, Repr

def DayInterval.contains (interval : DayInterval) (day : Nat) : Bool :=
  interval.first ≤ day && day < interval.afterLast

def excluded (intervals : List DayInterval) (day : Nat) : Bool :=
  intervals.any (·.contains day)

def Paused (intervals : List DayInterval) (day : Nat) : Prop :=
  ∃ interval ∈ intervals, interval.first ≤ day ∧ day < interval.afterLast

theorem excludedIffPaused (intervals : List DayInterval) (day : Nat) :
    excluded intervals day = true ↔ Paused intervals day := by
  simp [excluded, Paused, DayInterval.contains, List.any_eq_true]

def runningDays (intervals : List DayInterval) (first days : Nat) : Nat :=
  ((List.range days).filter fun offset => !excluded intervals (first + offset)).length

theorem duplicateIntervalDoesNotChangeCount (interval : DayInterval) (rest : List DayInterval)
    (first days : Nat) : runningDays (interval :: interval :: rest) first days =
      runningDays (interval :: rest) first days := by
  unfold runningDays
  congr 2
  funext offset
  cases interval.contains (first + offset) <;> simp [excluded, *]

structure UnresolvedBand where
  first : Nat
  afterLast : Option Nat
  label : String
  deriving Repr

private def UnresolvedBand.couldCover (band : UnresolvedBand) (day : Nat) : Bool :=
  band.first ≤ day && band.afterLast.all (fun after => day < after)

inductive ClockIssue where
  | baseline | historyUnknown | historyDisputed
  | reversed (branchId : String)
  | pending (branchId : String)
  | horizon | floorUnknown | floorInteraction
  deriving DecidableEq, Repr

structure ClockInput where
  claim : String
  first : Date
  unmodifiedAfter : Date
  historyComplete : Evidence := .unknown
  maxDays : Nat := 15000
  deriving Repr

private def dayNumber (date : Date) : Int := date.toDaysSinceUNIXEpoch.toInt

def relativeDay (first date : Date) : Nat := (dayNumber date - dayNumber first).toNat

private structure Bands where
  certain : List DayInterval := []
  possible : List UnresolvedBand := []

private def episodeBands (input : ClockInput) (episode : Episode) : Except ClockIssue Bands := do
  if episode.start.subject != input.claim || episode.start.guard.established false then return {}
  let first := episode.start.outcome.value?.map (relativeDay input.first)
  let ending := episode.closing.boundary.value?.map (relativeDay input.first)
  if let (.known start, .known finish) := (episode.start.outcome, episode.closing.boundary) then
    if compare finish start = .lt then throw (.reversed episode.start.id)
  if episode.start.supported then
    if let some start := first then
      if let some finish := ending then return ⟨[⟨start, finish⟩], []⟩
      if let some observedDate := episode.closing.observedUntil then
        let observed := max start (relativeDay input.first observedDate)
        return ⟨[⟨start, observed⟩], [⟨observed, none, episode.start.id⟩]⟩
  return ⟨[], [⟨first.getD 0, ending, episode.start.id⟩]⟩

inductive ScanResult where
  | complete (offset : Nat)
  | openScan (issue : ClockIssue) (offset : Nat)
  deriving DecidableEq, Repr

/-- Jede verbrauchte Stufe untersucht einen Kalendertag. Sicher belegte
    Hemmung überspringt den Tag ohne Verbrauch eines Fristtags. -/
def scanDays (confirmed : List DayInterval) (pending : List UnresolvedBand) (offset remaining : Nat) :
    Nat → ScanResult
  | 0 => if remaining = 0 then .complete offset else .openScan .horizon offset
  | fuel + 1 =>
    if remaining = 0 then .complete offset
    else if excluded confirmed offset then scanDays confirmed pending (offset + 1) remaining fuel
    else match pending.find? (·.couldCover offset) with
      | some band => .openScan (.pending band.label) offset
      | none => scanDays confirmed pending (offset + 1) (remaining - 1) fuel

inductive ClockRun (intervals : List DayInterval) : Nat → Nat → Nat → Prop where
  | finished (offset : Nat) : ClockRun intervals offset 0 offset
  | paused {offset remaining stop : Nat} (covered : Paused intervals offset)
      (later : ClockRun intervals (offset + 1) (remaining + 1) stop) :
      ClockRun intervals offset (remaining + 1) stop
  | counted {offset remaining stop : Nat} (available : ¬ Paused intervals offset)
      (later : ClockRun intervals (offset + 1) remaining stop) :
      ClockRun intervals offset (remaining + 1) stop

theorem scanDaysSound (confirmed : List DayInterval) (pending : List UnresolvedBand)
    (offset remaining limit stop : Nat) (found : scanDays confirmed pending offset remaining limit = .complete stop) :
    ClockRun confirmed offset remaining stop ∧ stop ≤ offset + limit := by
  induction limit generalizing offset remaining with
  | zero =>
    cases remaining with
    | zero =>
      simp [scanDays] at found
      subst stop
      exact ⟨.finished _, by omega⟩
    | succ remaining => simp [scanDays] at found
  | succ limit ih =>
    cases remaining with
    | zero =>
      simp [scanDays] at found
      subst stop
      exact ⟨.finished _, by omega⟩
    | succ remaining =>
      cases suspended : excluded confirmed offset with
      | true =>
        simp [scanDays, suspended] at found
        obtain ⟨next, bounded⟩ := ih (offset + 1) (remaining + 1) found
        exact ⟨.paused ((excludedIffPaused confirmed offset).mp suspended) next, by omega⟩
      | false =>
        cases possible : pending.find? (·.couldCover offset) with
        | some band => simp [scanDays, suspended, possible] at found
        | none =>
          simp [scanDays, suspended, possible] at found
          obtain ⟨next, bounded⟩ := ih (offset + 1) remaining found
          have available : ¬ Paused confirmed offset := by
            intro paused
            have covered := (excludedIffPaused confirmed offset).mpr paused
            simp [suspended] at covered
          exact ⟨.counted available next, by omega⟩

private theorem runNotBackward {intervals : List DayInterval} {offset remaining stop : Nat}
    (run : ClockRun intervals offset remaining stop) : offset ≤ stop := by
  induction run with
  | finished offset => exact Nat.le_refl offset
  | paused _ _ ih | counted _ _ ih => omega

theorem scanDaysCompleteForClosedIntervals {intervals : List DayInterval} {offset remaining stop : Nat}
    (run : ClockRun intervals offset remaining stop) (limit : Nat) (bounded : stop ≤ offset + limit) :
    scanDays intervals [] offset remaining limit = .complete stop := by
  induction run generalizing limit with
  | finished offset => cases limit <;> simp [scanDays]
  | paused covered later ih =>
    have ordered := runNotBackward later
    cases limit with
    | zero => omega
    | succ limit =>
      have suspended := (excludedIffPaused _ _).mpr covered
      simpa [scanDays, suspended] using ih limit (by omega)
  | counted available later ih =>
    rename_i current daysLeft endpoint
    have ordered := runNotBackward later
    cases limit with
    | zero => omega
    | succ limit =>
      have running : excluded intervals current = false := by
        apply Bool.eq_false_iff.mpr
        intro covered
        exact available ((excludedIffPaused _ _).mp covered)
      simpa [scanDays, running, List.find?] using ih limit (by omega)

inductive ClockResult where
  | closed (afterCount afterFloor : Date)
  | openClock (issue : ClockIssue) (lastExamined : Option Date)
  deriving DecidableEq, Repr

private def shiftFloor (input : ClockInput) (episodes : List Episode) (afterCount : Nat) :
    Except ClockIssue Nat := do
  let mut minimum := afterCount
  for episode in episodes do
    if episode.start.subject == input.claim && !episode.start.guard.established false then
      if let some floor := episode.floor then
        let start := (episode.start.outcome.value?.map (relativeDay input.first)).getD 0
        if start < afterCount then
          match floor with
          | .known date =>
            let threshold := relativeDay input.first date
            if threshold > afterCount && !episode.start.supported then throw .floorUnknown
            minimum := max minimum threshold
          | _ => throw .floorUnknown
  return minimum

private def floorInteractions (bands : Bands) (afterCount afterFloor : Nat) : Bool :=
  if afterCount = afterFloor then false else
  let overlaps (first afterLast : Nat) := decide (first < afterLast ∧ first ≤ afterFloor ∧ afterCount < afterLast)
  bands.certain.any (fun band => overlaps band.first band.afterLast) ||
    bands.possible.any (fun band => overlaps band.first (band.afterLast.getD (afterFloor + 1)))

/-- Ausgangsfrist als Kalendergrenzen; der Beschluss über Geltung, Normalisierung
    untertägiger Ereignisse und Vollständigkeit des Fristlaufs bleibt gesondert. -/
def computeClock (input : ClockInput) (episodes : List Episode) : ClockResult := Id.run do
  let required := relativeDay input.first input.unmodifiedAfter
  if required = 0 then return .openClock .baseline none
  if input.historyComplete = .disputed then return .openClock .historyDisputed none
  unless input.historyComplete = .yes do return .openClock .historyUnknown none
  let mut bands : Bands := {}
  for episode in episodes do
    match episodeBands input episode with
    | .error issue => return .openClock issue none
    | .ok extra => bands := ⟨bands.certain ++ extra.certain, bands.possible ++ extra.possible⟩
  let dateAt (offset : Nat) := input.first.addDays (Std.Time.Day.Offset.ofNat offset)
  match scanDays bands.certain bands.possible 0 required input.maxDays with
  | .openScan issue offset => return .openClock issue (some (dateAt offset))
  | .complete count => match shiftFloor input episodes count with
    | .error issue => return .openClock issue (some (dateAt count))
    | .ok floor =>
      if floorInteractions bands count floor then return .openClock .floorInteraction (some (dateAt count))
      if floor > input.maxDays then return .openClock .horizon (some (dateAt input.maxDays))
      return .closed (dateAt count) (dateAt floor)

private def showDate : DayFact → String
  | .known date => Deadlines.dateText date
  | .absent => "bis zum gegebenen Stand nicht eingetreten"
  | .unknown => "offen"
  | .disputed => "widersprüchlich"

private def issueText : ClockIssue → String
  | .baseline => "Ausgangsgrenzen bilden keine positive Fristspanne."
  | .historyUnknown => "Vollständigkeit der Hemmungsgeschichte offen."
  | .historyDisputed => "Widersprüchliche Angaben zur Vollständigkeit der Hemmungsgeschichte."
  | .reversed branchId => s!"Ende vor Beginn in {branchId}."
  | .pending branchId => s!"Der nächste Fristtag hängt von {branchId} ab."
  | .horizon => "Endliche Reichweite der Kalenderprüfung ausgeschöpft."
  | .floorUnknown => "Reichweite der zusätzlichen Untergrenze nach § 203 bleibt offen."
  | .floorInteraction => "Eine weitere Hemmung liegt im Bereich der zusätzlichen Untergrenze nach § 203."

private def episodeFindings (episode : Episode) : List (Branch String) :=
  let start := episode.start
  let endDate := episode.closing.boundary
  let sources := episode.closing.sources
  let close := makeBranch (start.id ++ "-closing") sources start.subject
    s!"Exklusive Endgrenze der Hemmung {showDate endDate}"
    (.all [start.guard, dateGuard "Endgrenze der Hemmung bestimmt" endDate sources])
  let floor := episode.floor.toList.map fun date =>
    makeBranch (start.id ++ "-minimum") [negotiationFloorSource] start.subject
      s!"Eigenständige Untergrenze für den Verjährungseintritt {showDate date}"
      (.all [start.guard, dateGuard "Dreimonatsgrenze bestimmt" date [negotiationFloorSource]])
  [start.map (fun date => s!"Beginn der Hemmung am bezeichneten Anspruch {showDate date}"), close] ++ floor

def episodeCase (id description : String) (episodes : List Episode) : PackageCase :=
  ⟨id, description, episodes.flatMap episodeFindings, none, [],
    ["Rechtlich erhebliche Verfahrensereignisse und ihre Zeitgrenzen sind als Fallprämissen gesetzt."]⟩

def clockCase (id description : String) (input : ClockInput) (episodes : List Episode) : PackageCase :=
  let (clock, issues) := match computeClock input episodes with
    | .closed counted final =>
      let raw := makeBranch "209-counted-boundary" [countingSource] input.claim
        s!"Erste Grenze nach Verbrauch der laufenden Fristtage {Deadlines.dateText counted}" .top
      let floor := if final = counted then [] else
        [makeBranch "203-minimum-boundary" [negotiationFloorSource] input.claim
          s!"Spätere Untergrenze der Verjährung {Deadlines.dateText final}" .top]
      (raw :: floor, [])
    | .openClock issue last =>
      let message := issueText issue ++ last.elim "" (fun date => s!" Bezugsdatum {Deadlines.dateText date}.")
      ([makeBranch "209-open" [countingSource] input.claim message (.fact message .unknown [countingSource])], [message])
  let existing := episodeCase id description episodes
  { existing with
    findings := existing.findings ++ clock
    premises := [⟨s!"Erster Fristtag {Deadlines.dateText input.first}", .yes, .casePremise, []⟩,
      ⟨s!"Ablaufgrenze ohne Hemmung {Deadlines.dateText input.unmodifiedAfter}", .yes, .casePremise, []⟩,
      ⟨"Hemmungsgeschichte vollständig", input.historyComplete, .casePremise, [countingSource]⟩]
    issues := existing.issues ++ issues ++ ["Weitere Wirkungen der Verjährung sind gesondert zu prüfen."] }

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal)
    (valid : year.Valid month date := by decide) : Date := ⟨year, month, date, valid⟩

private def considered : Scope := ⟨"Forderung A", "Forderung A", .yes, .yes⟩
private def consumer : ConsumerScope := ⟨considered, .yes, .yes, .no⟩
private def equivalent : ConsumerScope := ⟨considered, .no, .yes, .yes⟩
private def jan1 := day 2024 1 1
private def jan2 := day 2024 1 2
private def jan3 := day 2024 1 3
private def jan5 := day 2024 1 5
private def jan6 := day 2024 1 6
private def jan8 := day 2024 1 8
private def jan10 := day 2024 1 10
private def jan11 := day 2024 1 11
private def jan12 := day 2024 1 12
private def jan31 := day 2024 1 31
private def feb29 := day 2024 2 29
private def mar1 := day 2024 3 1
private def apr10 := day 2024 4 10
private def mar18 := day 2024 3 18
private def ended := ProceduralEnd.finalDecision (.known mar18)
private def oneMonth : ProcedureWindow := ⟨.known jan31, .known feb29, .yes, .absent⟩
private def threeMonths : ProcedureWindow := ⟨.known jan10, .known apr10, .yes, .absent⟩
private def overlapRights : Episode := agreedRefusal considered (.known jan3) (.known jan8) .yes
private def overlapMarriage : Episode := family considered .spouses (.known jan6) (.known jan10) .unknown .yes
private def overlapInput : ClockInput := ⟨considered.claim, jan1, jan11, .yes, 30⟩
private def floorInput : ClockInput := { overlapInput with maxDays := 120 }
private def negotiations : Episode := negotiation considered (.known jan2) .yes (.known jan5) (.known jan5)
private def rightsUnknown : Episode := agreedRefusal considered (.known jan3) .unknown .yes
private def participationModel := Pursuit204a.domesticModel (.known jan1) .yes .yes
private def participationRedress := Pursuit204a.domesticRedress (.known jan1) .yes .yes
private def euRedress := Pursuit204a.euRedress (.known jan1) .yes .yes .yes .yes .yes
private def euInjunction := Pursuit204a.euInjunction (.known jan1) .yes .yes .yes .yes
private def familyBirthday := day 2003 2 20
private def priorBirthday := day 1990 1 1
private def afterHousehold := day 2024 7 1
private def continued : Resumption := ⟨.known (day 2024 8 1), .yes, .otherConclusion (.known (day 2024 9 2))⟩
private def dormant : ProceduralEnd := .dormancy (.known jan12) .yes
private def familyAutonomyOverlap := overlapMarriage ::
  autonomy considered (.known jan1) (.known priorBirthday) (.known jan8) .yes .yes

private def directExamples : List (String × String × Direct204) := [
  ("H-KLAGE-LEISTUNG", "Erhebung einer Leistungsklage.", .performanceSuit),
  ("H-KLAGE-FESTSTELLUNG", "Erhebung einer Feststellungsklage über den Anspruch.", .declaratorySuit),
  ("H-KLAGE-KLAUSEL", "Klage auf Erteilung der Vollstreckungsklausel.", .enforcementClauseSuit),
  ("H-KLAGE-VOLLSTRECKUNGSURTEIL", "Klage auf Erlass des Vollstreckungsurteils.", .enforcementJudgment),
  ("H-UNTERHALT", "Zustellung des Antrags im vereinfachten Verfahren über Minderjährigenunterhalt.", .simplifiedMaintenance),
  ("H-MAHNBESCHEID", "Zustellung eines Mahnbescheids.", .nationalPaymentOrder),
  ("H-EU-ZAHLUNGSBEFEHL", "Zustellung eines Europäischen Zahlungsbefehls.", .europeanPaymentOrder),
  ("H-AUFRECHNUNG", "Geltendmachung der Aufrechnung im Prozess.", .litigationOffset),
  ("H-STREITVERKUENDUNG", "Zustellung der Streitverkündung.", .thirdPartyNotice),
  ("H-BEWEIS", "Zustellung des Antrags auf ein selbständiges Beweisverfahren.", .independentEvidence),
  ("H-BEGUTACHTUNG", "Beginn eines vereinbarten Begutachtungsverfahrens.", .agreedExpertise),
  ("H-INSOLVENZ", "Anmeldung im Insolvenzverfahren.", .insolvencyRegistration),
  ("H-SCHIFFFAHRT", "Anmeldung im schifffahrtsrechtlichen Verteilungsverfahren.", .shippingRegistration),
  ("H-SCHIEDSVERFAHREN", "Beginn des schiedsrichterlichen Verfahrens.", .arbitration)]

private def pursuitCase (id description : String) (pursuit : Pursuit204) : PackageCase :=
  episodeCase id description (episodes204 considered pursuit ended)

private def collectiveCase (id description : String) (scope : ConsumerScope) (pursuit : Pursuit204a)
    (participationEnd : DayFact := .absent) : PackageCase :=
  episodeCase id description (episodes204a scope pursuit (.otherConclusion (.known (day 2024 9 1))) participationEnd)

private def familyExamples : List (String × String × Relation207) := [
  ("H-EHE", "Anspruch zwischen Ehegatten während der Ehe.", .spouses),
  ("H-LEBENSPARTNERSCHAFT", "Anspruch während bestehender Lebenspartnerschaft.", .lifePartners),
  ("H-KIND-ELTERN", "Anspruch zwischen Kind und Elternteil vor Vollendung von 21 Jahren.", .childAndParent),
  ("H-KIND-ELTERNPARTNER", "Anspruch zwischen Kind und Ehe- oder Lebenspartner eines Elternteils.", .childAndParentPartner),
  ("H-VORMUND", "Anspruch im Vormundschaftsverhältnis.", .guardianAndWard),
  ("H-BETREUUNG", "Anspruch im Betreuungsverhältnis.", .custodianAndCaredPerson),
  ("H-PFLEGSCHAFT", "Anspruch im Pflegschaftsverhältnis.", .curatorAndCareRecipient),
  ("H-BEISTAND", "Anspruch des Kindes gegen seinen Beistand.", .childAgainstAssistant)]

def package : Package := ⟨"limitation-suspension", "Hemmung der Verjährung (§§ 203–209 BGB)",
  (directExamples.map fun (id, description, kind) => pursuitCase id description (.direct kind (.known jan1))) ++ [
    clockCase "H-VERHANDLUNG" "Verhandlungen bis zur Verweigerung. Die Dreimonatsgrenze wird gesondert geprüft."
      floorInput [negotiations],
    episodeCase "H-VERHANDLUNG-OFFEN" "Fortsetzung der Verhandlungen und mögliche Verweigerung sind offen."
      [negotiation considered (.known jan2) .yes .unknown .unknown],
    pursuitCase "H-SCHLICHTUNG-STAATLICH" "Antrag bei staatlicher oder staatlich anerkannter Stelle wird demnächst bekannt gegeben."
      (.dispute .publicOrRecognized .no (.known jan5) (.known jan1) .yes),
    pursuitCase "H-SCHLICHTUNG-EINVERNEHMEN" "Andere Stelle mit Einvernehmen. Bekanntgabe wird veranlasst."
      (.dispute .other .yes (.known jan5) (.known jan1) .no),
    pursuitCase "H-SCHLICHTUNG-OHNE-EINVERNEHMEN" "Andere Stelle. Das erforderliche Einvernehmen ist verneint."
      (.dispute .other .no (.known jan5) (.known jan1) .yes),
    pursuitCase "H-VORLAGEBESCHLUSS" "Öffentliche Bekanntmachung bei gleicher Tatsachengrundlage und wirksamer Anmeldung."
      (.modelOrder (.known jan1) .yes .yes),
    pursuitCase "H-ARREST-ZUSTELLUNG" "Zustellung eines Arrestantrags."
      (.interimServed .attachment (.known jan1)),
    pursuitCase "H-ANORDNUNG-ZUSTELLUNG" "Zustellung eines Antrags auf einstweilige Anordnung."
      (.interimServed .interimOrder (.known jan1)),
    pursuitCase "H-EINSTWEILIGE-EINREICHUNG" "Antrag nicht zugestellt. Erlassene Verfügung im Monatsfenster zugestellt."
      (.interimFiled .injunction (.known jan1) .yes oneMonth),
    pursuitCase "H-EINSTWEILIGE-VERSPAETET" "Erlassene Verfügung nach dem Monatsfenster zugestellt."
      (.interimFiled .injunction (.known jan1) .yes { oneMonth with followUp := .known mar1 }),
    pursuitCase "H-VOLLSTRECKUNGSSPERRE" "StaRUG-Sperre hindert Einleitung der Vollstreckung dieses Gläubigers."
      (.enforcementStay (.known jan1) .yes),
    pursuitCase "H-VORENTSCHEIDUNG-KLAGE" "Behördliche Vorentscheidung erforderlich. Die Klage wird rechtzeitig erhoben."
      (.agency (.known jan1) .yes .suit threeMonths),
    pursuitCase "H-VORENTSCHEIDUNG-GERICHT" "Rechtzeitige Antragstellung bei Gericht nach erforderlicher Vorentscheidung."
      (.agency (.known jan1) .yes .courtApplication threeMonths),
    pursuitCase "H-VORENTSCHEIDUNG-STELLE" "Rechtzeitiger Antrag bei bezeichneter Streitbeilegungsstelle."
      (.agency (.known jan1) .yes .qualifiedDisputeApplication threeMonths),
    pursuitCase "H-GERICHTSBESTIMMUNG" "Bestimmung durch höheres Gericht. Bezeichneter Antrag rechtzeitig gestellt."
      (.courtSelection (.known jan1) .yes .application threeMonths),
    pursuitCase "H-GERICHTSBESTIMMUNG-KLAGE" "Bestimmung durch höheres Gericht. Klage rechtzeitig erhoben."
      (.courtSelection (.known jan1) .yes .suit threeMonths),
    pursuitCase "H-FENSTER-OFFEN" "Dreimonatsfenster mit ungeklärter Wirkung der Anschlussnormen."
      (.agency (.known jan1) .yes .suit { threeMonths with correspondingRulesResolved := .unknown }),
    pursuitCase "H-PKH" "Erstmaliger Prozesskostenhilfeantrag mit demnächst veranlasster Bekanntgabe."
      (.aid .litigation .yes (.known jan5) (.known jan1) .yes),
    pursuitCase "H-VKH" "Erstmaliger Verfahrenskostenhilfeantrag mit veranlasster Bekanntgabe."
      (.aid .proceedings .yes (.known jan5) (.known jan1) .no),
    pursuitCase "H-PKH-WIEDERHOLT" "Wiederholter Antrag."
      (.aid .litigation .no (.known jan5) (.known jan1) .yes),
    episodeCase "H-STILLSTAND-FORTSETZUNG" "Stillstand wegen Nichtbetreibens der Parteien. Letzte Handlung des Gerichts am 12.1.2024. Fortsetzung im August."
      (episodes204 considered (.direct .performanceSuit (.known jan1)) dormant [continued]),
    episodeCase "H-FORTSETZUNG-NACH-ABSCHLUSS" "Bei dieser rechtskräftigen Beendigung ist kein Parteistillstand belegt."
      (episodes204 considered (.direct .performanceSuit (.known jan1)) ended [continued]),
    episodeCase "H-FORTSETZUNG-ZU-FRUEH" "Die als Fortsetzung gemeldete Handlung liegt vor der ursprünglichen Klage."
      (episodes204 considered (.direct .performanceSuit (.known jan10)) dormant [{ continued with date := .known jan2 }]),
    collectiveCase "H-VERBRAUCHER-VERFUEGUNG" "Antrag einer qualifizierten Stelle wird zugestellt und betrifft dieselbe Zuwiderhandlung."
      consumer (.interimService .uklaG2 (.known jan1) .yes .yes),
    collectiveCase "H-VERBRAUCHER-EINREICHUNG" "Nicht zugestellter Antrag einer qualifizierten Stelle. Verfügung rechtzeitig zugestellt."
      consumer (.interimFiling .uwg8 (.known jan1) .yes .yes .yes oneMonth),
    collectiveCase "H-VERBRAUCHER-UNTERLASSUNG" "Unterlassungsklage einer qualifizierten Stelle wegen derselben Zuwiderhandlung."
      consumer (.injunction .uklaG1 (.known jan1) .yes .yes),
    collectiveCase "H-VERBRAUCHER-MUSTER" "Musterfeststellungsklage mit Registeranmeldung und späterem Teilnahmeende."
      consumer participationModel (.known mar1),
    collectiveCase "H-VERBRAUCHER-ABHILFE" "Abhilfeklage über den angemeldeten Anspruch."
      consumer participationRedress,
    collectiveCase "H-EU-UNTERLASSUNG" "Anhängige qualifizierte Unterlassungsverbandsklage im anderen EU-Mitgliedstaat."
      consumer euInjunction,
    collectiveCase "H-EU-ABHILFE" "Anhängige qualifizierte Abhilfeverbandsklage mit Teilnahme und späterem Ausscheiden."
      consumer euRedress (.known mar1),
    collectiveCase "H-GLEICHGESTELLT-MUSTER" "Musterfeststellungsklage für einen Verbrauchern gleichgestellten Unternehmer."
      equivalent participationModel,
    collectiveCase "H-GLEICHGESTELLT-ABHILFE" "Abhilfeklage für einen Verbrauchern gleichgestellten Unternehmer."
      equivalent participationRedress,
    collectiveCase "H-GLEICHGESTELLT-EU" "Gleichstellung ist für diese ausländische Abhilfeklage kein Anwendungsgrund."
      equivalent euRedress,
    episodeCase "H-VERBRAUCHER-STILLSTAND" "Bei der Verbandsklage ist nur Parteistillstand belegt."
      (episodes204a consumer participationModel dormant .absent),
    episodeCase "H-HOEHERE-GEWALT" "Rechtsverfolgung vor und während des rechtlich bestimmten letzten Sechsmonatsfensters verhindert."
      [forceMajeure considered (.known mar1) (.known (day 2024 8 5)) (.known afterHousehold) .yes .yes],
    episodeCase "H-HOEHERE-GEWALT-AUSSERHALB" "Hindernis reicht ausdrücklich nicht in das für den Fall bestimmte letzte Fenster hinein."
      [forceMajeure considered (.known jan1) (.known mar1) (.known afterHousehold) .yes .no],
    episodeCase "H-AUTONOMIE-HAUSHALT" "Anspruch wegen Verletzung der sexuellen Selbstbestimmung. Häusliche Gemeinschaft besteht schon bei Verjährungsbeginn."
      (autonomy considered (.known jan1) (.known familyBirthday) (.known afterHousehold) .yes .yes),
    episodeCase "H-AUTONOMIE-SPAETERER-HAUSHALT" "Häusliche Gemeinschaft beginnt erst nach dem maßgeblichen Verjährungsbeginn."
      (autonomy considered (.known jan1) (.known familyBirthday) (.known afterHousehold) .yes .no),
    episodeCase "H-AUTONOMIE-UEBER-21" "Gläubiger älter als 21. Gemeinschaft besteht bereits bei Verjährungsbeginn."
      (autonomy considered (.known jan1) (.known priorBirthday) (.known afterHousehold) .yes .yes),
    clockCase "H-DOPPELHEMMUNG" "Vereinbartes Leistungsverweigerungsrecht und Ehezeit überlappen sich."
      overlapInput [overlapRights, overlapMarriage],
    clockCase "H-207-208-DOPPEL" "Die Ehe beginnt während der bereits bei Fristbeginn bestehenden häuslichen Gemeinschaft."
      overlapInput familyAutonomyOverlap,
    clockCase "H-ENDE-OFFEN" "Für das vereinbarte Leistungsverweigerungsrecht fehlt die Endgrenze."
      overlapInput [rightsUnknown],
    clockCase "H-FALSCHE-FORDERUNG" "Ein belegtes Verfahren betrifft einen anderen Anspruch."
      overlapInput (episodes204 { considered with proceedingClaim := "Forderung B" }
        (.direct .performanceSuit (.known jan1)) ended),
    clockCase "H-SUCHGRENZE" "Kalenderprüfung bei überlappender Hemmung bis zu zwölf Tagen."
      { overlapInput with maxDays := 12 } [overlapRights, overlapMarriage]] ++
  familyExamples.map (fun (id, description, relation) =>
    episodeCase id description [family considered relation (.known jan1) (.known (day 2024 9 1))
      (.known familyBirthday) .yes]) ⟩

private def supports (branches : List (Branch α)) : List Bool := branches.map (·.supported)

theorem directPursuitsChecked :
    directExamples.all (fun (_, _, kind) =>
      decide (supports (starts204 considered (.direct kind (.known jan1))) = [true])) = true ∧
    supports (starts204 { considered with proceedingClaim := "B" } (.direct .performanceSuit (.known jan1))) = [false] :=
  by decide

theorem disputeRoutesChecked :
    supports (starts204 considered (.dispute .publicOrRecognized .no (.known jan5) (.known jan1) .yes)) =
      [true, true] ∧
    supports (starts204 considered (.dispute .other .yes (.known jan5) (.known jan1) .no)) = [true, false] ∧
    supports (starts204 considered (.dispute .other .no (.known jan5) (.known jan1) .yes)) = [false, false] :=
  by decide

theorem deadlineWindowsChecked :
    withinMonths oneMonth 1 = .yes ∧ withinMonths { oneMonth with followUp := .known mar1 } 1 = .no ∧
    withinMonths threeMonths 3 = .yes ∧
    withinMonths { threeMonths with correspondingRulesResolved := .unknown } 3 = .unknown ∧
    withinMonths { oneMonth with followUp := .known mar1, adjustedBoundary := .known (day 2024 3 2) } 1 = .yes ∧
    supports (starts204 considered (.interimFiled .injunction (.known jan1) .yes oneMonth)) = [true] ∧
    supports (starts204 considered (.interimFiled .injunction (.known jan1) .no oneMonth)) = [false] :=
  by decide

theorem conditionedPursuitsChecked :
    supports (starts204 considered (.modelOrder (.known jan1) .yes .yes)) = [true] ∧
    supports (starts204 considered (.modelOrder (.known jan1) .yes .no)) = [false] ∧
    supports (starts204 considered (.enforcementStay (.known jan1) .yes)) = [true] ∧
    supports (starts204 considered (.enforcementStay (.known jan1) .no)) = [false] ∧
    supports (starts204 considered (.agency (.known jan1) .yes .qualifiedDisputeApplication threeMonths)) = [true] ∧
    supports (starts204 considered (.agency (.known jan1) .no .courtApplication threeMonths)) = [false] ∧
    supports (starts204 considered (.courtSelection (.known jan1) .yes .application threeMonths)) = [true] :=
  by decide

theorem aidRoutesChecked :
    supports (starts204 considered (.aid .litigation .yes (.known jan5) (.known jan1) .yes)) = [true, true] ∧
    supports (starts204 considered (.aid .proceedings .yes (.known jan5) (.known jan1) .no)) = [true, false] ∧
    supports (starts204 considered (.aid .litigation .no (.known jan5) (.known jan1) .yes)) = [false, false] :=
  by decide

theorem proceduralEndsChecked :
    (closes204 ended).boundary.value? = some (day 2024 9 19) ∧
    (closes204 dormant).boundary.value? = some (day 2024 7 13) ∧
    (episodes204 considered (.direct .performanceSuit (.known jan1)) dormant [continued]).map
      (fun episode => episode.start.outcome.value?) = [some jan1, some (day 2024 8 1)] ∧
    (episodes204 considered (.direct .performanceSuit (.known jan1)) dormant [continued]).map
      (fun episode => episode.closing.boundary.value?) = [some (day 2024 7 13), some (day 2025 3 3)] ∧
    (episodes204 considered (.direct .performanceSuit (.known jan1)) dormant [continued]).map
      (fun episode => episode.start.supported) = [true, true] ∧
    (episodes204 considered (.direct .performanceSuit (.known jan1)) ended [continued]).map
      (fun episode => episode.start.supported) = [true, false] ∧
    (episodes204 considered (.direct .performanceSuit (.known jan10)) dormant [{ continued with date := .known jan2 }]).map
      (fun episode => episode.start.supported) = [true, false] :=
  by decide

theorem consumerRoutesChecked :
    [Pursuit204a.interimService .uklaG2 (.known jan1) .yes .yes,
      .interimFiling .uwg8 (.known jan1) .yes .yes .yes oneMonth,
      .injunction .uklaG1 (.known jan1) .yes .yes, participationModel, participationRedress, euInjunction, euRedress].all
      (fun activity => decide (supports (starts204a consumer activity) = [true])) = true ∧
    supports (starts204a consumer (.euRedress (.known jan1) .yes .yes .yes .yes .no)) = [false] ∧
    supports (starts204a equivalent participationModel) = [true] ∧
    supports (starts204a equivalent participationRedress) = [true] ∧
    supports (starts204a equivalent euRedress) = [false] := by decide

theorem consumerFollowUpChecked :
    (closes204a participationModel dormant .absent).boundary.value? = none ∧
    (closes204a participationModel (.otherConclusion (.known (day 2024 9 1))) (.known mar1)).boundary.value? =
      some (day 2024 9 2) ∧
    (closes204a euRedress (.otherConclusion (.known (day 2024 9 1))) (.known mar1)).boundary.value? =
      some (day 2024 9 2) ∧
    (closes204a euInjunction (.otherConclusion (.known (day 2024 9 1))) (.known mar1)).boundary.value? =
      some (day 2025 3 2) := by decide

theorem familyAndForceCasesChecked :
    familyExamples.all (fun (_, _, relation) =>
      (family considered relation (.known jan1) (.known afterHousehold) (.known familyBirthday) .yes).start.supported) = true ∧
    (family considered .childAgainstAssistant (.known jan1) (.known afterHousehold) .unknown .no).start.supported = false ∧
    (family considered .childAndParent (.known jan1) (.known afterHousehold) (.known familyBirthday) .yes).closing.boundary.value? =
      some (day 2024 2 20) ∧
    (forceMajeure considered (.known mar1) (.known (day 2024 8 5)) (.known afterHousehold) .yes .yes).start.outcome.value? =
      some afterHousehold ∧
    (forceMajeure considered (.known jan1) (.known mar1) (.known afterHousehold) .yes .no).start.supported = false :=
  by decide

theorem autonomyRoutesChecked :
    (autonomy considered (.known jan1) (.known familyBirthday) (.known afterHousehold) .yes .yes).map
      (fun episode => episode.closing.boundary.value?) = [some (day 2024 2 20), some afterHousehold] ∧
    (autonomy considered (.known jan1) (.known familyBirthday) (.known afterHousehold) .yes .no).map
      (fun episode => episode.start.supported) = [true, false] ∧
    (autonomy considered (.known jan1) (.known priorBirthday) (.known afterHousehold) .yes .yes).map
      (fun episode => episode.closing.boundary.value?) = [some jan1, some afterHousehold] ∧
    (autonomy considered (.known jan1) (.known priorBirthday) (.known afterHousehold) .yes .yes).map
      (fun episode => episode.start.supported) = [false, true] := by decide

theorem unionCountingCasesChecked :
    runningDays [⟨2, 7⟩, ⟨5, 9⟩] 0 10 = 3 ∧
    scanDays [⟨2, 7⟩, ⟨5, 9⟩] [] 0 10 30 = .complete 17 ∧
    scanDays [⟨2, 7⟩, ⟨5, 9⟩] [] 0 10 12 = .openScan .horizon 12 ∧
    scanDays [⟨2, 7⟩] [⟨2, none, "open"⟩] 0 10 30 = .openScan (.pending "open") 7 :=
  by decide

theorem clockEpisodesChecked :
    computeClock overlapInput [overlapRights, overlapMarriage] = .closed (day 2024 1 18) (day 2024 1 18) ∧
    computeClock overlapInput [rightsUnknown] = .openClock (.pending "205-agreed-refusal") (some jan3) ∧
    computeClock overlapInput (episodes204 { considered with proceedingClaim := "Forderung B" }
      (.direct .performanceSuit (.known jan1)) ended) = .closed jan11 jan11 := by decide

theorem familyAutonomyOverlapChecked :
    computeClock overlapInput familyAutonomyOverlap = .closed (day 2024 1 20) (day 2024 1 20) := by decide

theorem negotiationMinimumChecked :
    negotiations.closing.boundary.value? = some jan5 ∧
    negotiations.floor = some (.known (day 2024 4 6)) ∧
    episodeBands floorInput negotiations = .ok ⟨[⟨1, 4⟩], []⟩ ∧
    scanDays [⟨1, 4⟩] [] 0 10 120 = .complete 13 ∧
    shiftFloor floorInput [negotiations] 13 = .ok 96 ∧
    floorInput.first.addDays 13 = day 2024 1 14 ∧ floorInput.first.addDays 96 = day 2024 4 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end GermanLegalLean.BGB.LimitationSuspension
