import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.JustificationAndSelfHelp

open PerformanceBreach (Occurrence Record)

abbrev abuseSource := "bgb.226.1.exclusively-harmful-exercise"
abbrev defenseEffectSource := "bgb.227.1.1.defensive-justification"
abbrev defenseElementsSource := "bgb.227.2.1.defense-against-present-unlawful-attack"
abbrev emergencySource := "bgb.228.1.damage-to-dangerous-thing"
abbrev responsibilitySource := "bgb.228.2.compensation-for-culpably-caused-danger"
abbrev takingSource := "bgb.229.1.eligible-actions-on-things"
abbrev custodySource := "bgb.229.1.eligible-custody-of-fleeing-debtor"
abbrev resistanceSource := "bgb.229.1.eligible-action-on-resistance"
abbrev selfHelpSource := "bgb.229.1.urgency-and-official-assistance"
abbrev extentSource := "bgb.230.1.1.maximum-necessary-extent"
abbrev propertyArrestSource := "bgb.230.2.1.application-for-property-arrest"
abbrev personalArrestSource := "bgb.230.3.1.application-for-personal-arrest"
abbrev presentationSource := "bgb.230.3.1.immediate-presentation"
abbrev restorationSource := "bgb.230.4.1.immediate-restoration"
abbrev errorSource := "bgb.231.1.compensation-for-mistaken-self-help"

structure Act where
  event : Occurrence
  actor : String
  affectedParty : String
  asOf : Tick
  deriving Repr

def Act.scope (f : Act) (source : String) : Guard := .all [
  .check "Handlung, handelnde Person und betroffene Gegenpartei bestimmt"
    (!f.event.name.isEmpty && !f.actor.isEmpty && !f.affectedParty.isEmpty && f.actor != f.affectedParty),
  f.event.observed f.asOf "Bezeichnete Handlung zum festgestellten Zeitpunkt" [source]]

def Act.subject (f : Act) : String := s!"{f.event.name} – {f.actor} gegenüber {f.affectedParty}"

structure ExerciseCase where
  act : Act
  right : String
  exerciseOfThisRight : Evidence := .unknown
  objectivelyCanOnlyCauseOtherHarm : Evidence := .unknown
  deriving Repr

structure DefenseCase where
  act : Act
  attack : String
  protectedPerson : String
  defenseAgainstThisAttack : Evidence := .unknown
  presentAtTheAct : Evidence := .unknown
  attackUnlawful : Evidence := .unknown
  necessaryToAvertAttack : Evidence := .unknown
  legalLimitsObserved : Evidence := .unknown
  deriving Repr

def DefenseCase.elements (f : DefenseCase) : Guard := .all [f.act.scope defenseElementsSource,
  .check "Angriff und zu schützende Person bezeichnet" (!f.attack.isEmpty && !f.protectedPerson.isEmpty),
  .fact "Handlung dient der Abwehr gerade dieses Angriffs auf diese Person" f.defenseAgainstThisAttack [defenseElementsSource],
  .fact "Angriff ist zur Handlungszeit gegenwärtig" f.presentAtTheAct [defenseElementsSource],
  .fact "Angriff ist rechtswidrig" f.attackUnlawful [defenseElementsSource],
  .fact "Verteidigung ist für diese Abwehr erforderlich" f.necessaryToAvertAttack [defenseElementsSource]]

structure EmergencyCase where
  act : Act
  thing : String
  protectedPerson : String
  damageOrDestructionOfForeignThing : Evidence := .unknown
  dangerFromThisThing : Evidence := .unknown
  actAvertsDangerForProtectedPerson : Evidence := .unknown
  necessaryToAvertDanger : Evidence := .unknown
  disproportionateDamage : Evidence := .unknown
  actorCulpablyCausedDanger : Evidence := .unknown
  deriving Repr

def EmergencyCase.elements (f : EmergencyCase) : Guard := .all [f.act.scope emergencySource,
  .check "Gefahrquelle und zu schützende Person bezeichnet" (!f.thing.isEmpty && !f.protectedPerson.isEmpty),
  .fact "Gerade diese fremde Sache wird beschädigt oder zerstört" f.damageOrDestructionOfForeignThing [emergencySource],
  .fact "Abzuwehrende Gefahr droht von genau dieser Sache" f.dangerFromThisThing [emergencySource],
  .fact "Abwehrhandlung richtet sich gegen diese Gefahr für die bezeichnete Person" f.actAvertsDangerForProtectedPerson [emergencySource],
  .fact "Beschädigung oder Zerstörung für diese Gefahrenabwehr erforderlich" f.necessaryToAvertDanger [emergencySource],
  .deny (.fact "Schaden steht außer Verhältnis zur Gefahr" f.disproportionateDamage [emergencySource])]

inductive Measure where
  | taking (thing : String) | propertyDamage (thing : String) | propertyDestruction (thing : String)
  | personalCustody (person : String) | removalOfResistance (person conduct : String)
  | other | unknown | disputed
  deriving Repr

inductive ArrestType where
  | property | personal
  deriving Repr, BEq

structure FollowUp where
  event : Occurrence
  actId : String
  claim : String
  kind : ArrestType
  deriving Repr

structure SelfHelpCase where
  act : Act
  claim : String
  measure : Measure
  debtor : String
  aimedAtRealizingThisClaim : Evidence := .unknown
  existingClaimForActorAgainstDebtor : Evidence := .unknown
  personSuspectedOfFlight : Evidence := .unknown
  personResistsActionTheyMustPermit : Evidence := .unknown
  officialHelpUnavailableInTime : Evidence := .unknown
  claimWouldBeFrustrated : Evidence := .unknown
  claimWouldBeSubstantiallyImpeded : Evidence := .unknown
  withinNecessaryExtent : Evidence := .unknown
  enforcementObtained : Record FollowUp := {}
  returnedOrReleased : Record FollowUp := {}
  applicationFiled : Record FollowUp := {}
  applicationDelayed : Record FollowUp := {}
  applicationDenied : Record FollowUp := {}
  custodyDistrict : Option String := none
  believedQualifyingCircumstances : Evidence := .unknown
  legalDamageToOtherParty : Evidence := .unknown
  negligentError : Evidence := .unknown
  deriving Repr

def SelfHelpCase.context (f : SelfHelpCase) : Guard := .all [f.act.scope selfHelpSource,
  .check "Anspruch und als Schuldner in Bezug genommene Person bezeichnet"
    (!f.claim.isEmpty && !f.debtor.isEmpty && f.act.actor != f.debtor),
  .fact "Handlung ist als Selbsthilfe auf die Verwirklichung dieses Anspruchs gerichtet"
    f.aimedAtRealizingThisClaim [selfHelpSource]]

def SelfHelpCase.variant (f : SelfHelpCase) (strict : Bool) : Guard :=
  match f.measure with
  | .taking thing | .propertyDamage thing | .propertyDestruction thing =>
      .fact "Gesetzlich bezeichneter Sachbezug der als Selbsthilfe vorgenommenen Handlung"
        (if thing.isEmpty then .no else .yes) [takingSource]
  | .personalCustody person => .all [
      .check "Erfasste Person ist die konkret von der Handlung betroffene Person"
        (!person.isEmpty && person == f.act.affectedParty),
      if strict then .all [.check "Betroffene Person ist der bezeichnete Schuldner" (person == f.debtor),
        .fact "Der bezeichnete Verpflichtete ist zur Handlungszeit der Flucht verdächtig"
          f.personSuspectedOfFlight [custodySource]] else .top]
  | .removalOfResistance person conduct => .all [
      .check "Betroffene Person und zugrunde liegende Handlung bezeichnet"
        (!person.isEmpty && person == f.act.affectedParty && !conduct.isEmpty),
      if strict then .all [.check "Betroffene Person ist der bezeichnete Schuldner" (person == f.debtor),
        .fact "Dieser Verpflichtete widersteht gerade der Handlung, die er zu dulden verpflichtet ist"
          f.personResistsActionTheyMustPermit [resistanceSource]] else .top]
  | .other => .bottom
  | .unknown => .fact "Gesetzlich bezeichnete Handlungsart" .unknown [selfHelpSource]
  | .disputed => .fact "Gesetzlich bezeichnete Handlungsart" .disputed [selfHelpSource]

def SelfHelpCase.necessary (f : SelfHelpCase) : Guard :=
  .fact "Der Umfang dieses Handelns ist zur Abwendung der konkreten Vereitelungs- oder Erschwerungsgefahr erforderlich"
    f.withinNecessaryExtent [extentSource]

def SelfHelpCase.conditions (f : SelfHelpCase) : Guard := .all [f.context, f.variant true,
  .fact "Konkreter Anspruch des Handelnden gegen den Schuldner bestand zur Handlungszeit"
    f.existingClaimForActorAgainstDebtor [selfHelpSource],
  .fact "Obrigkeitliche Hilfe war für diesen Anspruch zur Handlungszeit nicht rechtzeitig zu erlangen"
    f.officialHelpUnavailableInTime [selfHelpSource],
  .any [.fact "Ohne sofortiges Handeln drohte die Vereitelung gerade dieses Anspruchs"
      f.claimWouldBeFrustrated [selfHelpSource],
    .fact "Ohne sofortiges Handeln drohte die wesentliche Erschwerung gerade dieses Anspruchs"
      f.claimWouldBeSubstantiallyImpeded [selfHelpSource]], f.necessary]

def SelfHelpCase.followUp (f : SelfHelpCase) (kind : ArrestType) (record : Record FollowUp)
    (source label : String) : Guard :=
  record.guard label [source] fun a => .all [
    .check "Verfahrensakte betrifft dieselbe Handlung, denselben Anspruch und dieselbe Arrestform"
      (a.actId == f.act.event.name && a.claim == f.claim && a.kind == kind),
    .check "Verfahrensstand bezieht sich zeitlich auf oder folgt der bezeichneten Handlung" (f.act.event.atTime ≤ a.event.atTime),
    a.event.observed f.act.asOf label [source]]

def SelfHelpCase.continuing (f : SelfHelpCase) (kind : ArrestType) (source : String) : Guard := .all [
  f.context, f.variant false,
  .check "Nachpflicht betrifft die hiervon erfasste Art der Maßnahme"
    (match f.measure, kind with
    | .taking _, .property | .personalCustody _, .personal => true
    | _, _ => false),
  .deny (f.followUp kind f.returnedOrReleased source "Rückgabe oder Freilassung für diese Maßnahme")]

def SelfHelpCase.district (f : SelfHelpCase) : Guard :=
  match f.custodyDistrict with
  | some district => .check s!"Amtsgerichtsbezirk der Maßnahme {district}" (!district.isEmpty)
  | none => .fact "Amtsgerichtsbezirk des Ortes der Maßnahme" .unknown [personalArrestSource, presentationSource]

def SelfHelpCase.restoration (f : SelfHelpCase) (kind : ArrestType) : Guard :=
  .all [f.continuing kind restorationSource,
    .any [f.followUp kind f.applicationDelayed restorationSource "Arrestantrag verzögert",
      f.followUp kind f.applicationDenied restorationSource "Arrestantrag abgelehnt"]]

def SelfHelpCase.arrestPending (f : SelfHelpCase) (kind : ArrestType) (source : String) : Guard :=
  .all [f.continuing kind source, .deny (f.restoration kind),
    .deny (f.followUp kind f.applicationFiled source "Passender Antrag wurde bereits gestellt")]

inductive Effect where
  | abusiveExercise | defenseDefinition | defenseJustified | emergencyJustified | liabilityForDanger
  | selfHelpJustified | excessProhibited | propertyArrestRequired | personalArrestRequired
  | immediatePresentation | venue (district : String) | immediateReturn | immediateRelease | liabilityForMistake
  deriving Repr, DecidableEq

def Effect.label : Effect → String
  | .abusiveExercise => "Die bezeichnete Rechtsausübung ist als Schikane unzulässig."
  | .defenseDefinition => "Der bezeichnete Sachverhalt erfüllt die Merkmale der Notwehrdefinition."
  | .defenseJustified => "Für diese durch Notwehr gebotene Handlung entfällt die Widerrechtlichkeit nach § 227."
  | .emergencyJustified => "Für diese bezeichnete Gefahrenabwehr an der gefahrverursachenden fremden Sache entfällt die Widerrechtlichkeit nach § 228 Satz 1."
  | .liabilityForDanger => "Die schuldhafte Herbeiführung gerade dieser Gefahr begründet die besondere Ersatzpflicht nach § 228 Satz 2."
  | .selfHelpJustified => "Die bezeichnete Maßnahme im festgestellten Umfang ist nach § 229 in Verbindung mit § 230 Abs. 1 gerechtfertigt."
  | .excessProhibited => "Die Maßnahme überschreitet den nach § 230 Abs. 1 zulässigen Umfang."
  | .propertyArrestRequired => "Für die bezeichnete Maßnahme ist dinglicher Arrest zu beantragen."
  | .personalArrestRequired => "Persönlicher Sicherheitsarrest ist beim Amtsgericht zu beantragen, in dessen Bezirk die Maßnahme erfolgt ist."
  | .immediatePresentation => "Die unverzügliche Vorführung beim zuständigen Amtsgericht ist geschuldet."
  | .venue district => s!"Das zuständige Amtsgericht für beide Nachpflichten liegt im Bezirk {district}."
  | .immediateReturn => "Die unverzügliche Rückgabe der von dieser Maßnahme betroffenen Sache ist geschuldet."
  | .immediateRelease => "Die unverzügliche Freilassung der von dieser Maßnahme betroffenen Person ist geschuldet."
  | .liabilityForMistake => "Der handelnde Teil ist dem anderen Teil nach § 231 zum Ersatz des durch die irrtümliche Maßnahme verursachten Schadens verpflichtet."

def exerciseRules (f : ExerciseCase) : List (Branch Effect) :=
  [⟨"sham-exercise", [abuseSource], s!"{f.act.subject}, Recht {f.right}", .abusiveExercise, .all [f.act.scope abuseSource,
      .check "Konkret ausgeübtes Recht bezeichnet" (!f.right.isEmpty),
      .fact "Handlung ist Ausübung genau dieses Rechts" f.exerciseOfThisRight [abuseSource],
      .fact "Diese Ausübung kann objektiv nur den Zweck der Schädigung eines anderen haben"
        f.objectivelyCanOnlyCauseOtherHarm [abuseSource]], some f.act.event.atTime⟩]

def defenseRules (f : DefenseCase) : List (Branch Effect) :=
  [⟨"defense-elements", [defenseElementsSource], f.act.subject, .defenseDefinition,
      f.elements, some f.act.event.atTime⟩,
   ⟨"defense-justified", [defenseEffectSource, defenseElementsSource], f.act.subject, .defenseJustified,
      .all [f.elements, .fact "Etwaige eigenständige normative Grenzen der Gebotenheit sind beachtet"
        f.legalLimitsObserved [defenseEffectSource]], some f.act.event.atTime⟩]

def emergencyRules (f : EmergencyCase) : List (Branch Effect) :=
  let subject := s!"{f.act.subject}, gefährdende Sache {f.thing}"
  [⟨"damage-to-dangerous-thing-justified", [emergencySource], subject, .emergencyJustified,
      f.elements, some f.act.event.atTime⟩,
   ⟨"liability-for-causing-danger", [emergencySource, responsibilitySource], subject, .liabilityForDanger,
      .all [f.elements, .fact "Handelnder hat gerade die abgewehrte Gefahr verschuldet"
        f.actorCulpablyCausedDanger [responsibilitySource]], some f.act.event.atTime⟩]

def selfHelpRules (f : SelfHelpCase) : List (Branch Effect) :=
  let subject := s!"{f.act.subject}, Anspruch {f.claim}"
  [⟨"self-help-justified", [takingSource, custodySource, resistanceSource, selfHelpSource, extentSource], subject,
      .selfHelpJustified, f.conditions, some f.act.event.atTime⟩,
   ⟨"self-help-excess", [extentSource], subject, .excessProhibited,
      .all [f.context, f.variant false, .deny f.necessary], some f.act.event.atTime⟩,
   ⟨"property-arrest-required", [propertyArrestSource], subject, .propertyArrestRequired,
      .all [f.arrestPending .property propertyArrestSource,
        .deny (f.followUp .property f.enforcementObtained propertyArrestSource "Zwangsvollstreckung erwirkt")], none⟩,
   ⟨"personal-arrest-required", [personalArrestSource], subject, .personalArrestRequired,
      f.arrestPending .personal personalArrestSource, none⟩,
   ⟨"immediate-presentation", [presentationSource], subject, .immediatePresentation,
      .all [f.continuing .personal presentationSource, .deny (f.restoration .personal)], none⟩,
   ⟨"personal-arrest-venue", [personalArrestSource, presentationSource], subject,
      .venue (f.custodyDistrict.getD "offen"),
      .all [f.continuing .personal personalArrestSource, .deny (f.restoration .personal), f.district], none⟩,
   ⟨"immediate-return", [restorationSource], subject, .immediateReturn, f.restoration .property, none⟩,
   ⟨"immediate-release", [restorationSource], subject, .immediateRelease, f.restoration .personal, none⟩,
   ⟨"liability-for-mistaken-self-help", [errorSource, selfHelpSource], subject, .liabilityForMistake, .all [
      f.context, f.variant false, .deny f.conditions,
      .fact "Bei dieser Maßnahme hat der Handelnde das Vorliegen der Rechtfertigungsvoraussetzungen tatsächlich angenommen"
        f.believedQualifyingCircumstances [errorSource],
      .fact "Beim anderen Teil ist ein zuordenbarer ersatzfähiger Schaden durch diese Handlung entstanden"
        f.legalDamageToOtherParty [errorSource]], some f.act.event.atTime⟩]

def sampleAct : Act := ⟨⟨"Handlung H", 20, .yes⟩, "P", "G", 40⟩

def sampleExercise : ExerciseCase := ⟨sampleAct, "Recht R", .yes, .yes⟩

def sampleDefense : DefenseCase := {
  act := sampleAct, attack := "Angriff A", protectedPerson := "D",
  defenseAgainstThisAttack := .yes, presentAtTheAct := .yes, attackUnlawful := .yes,
  necessaryToAvertAttack := .yes, legalLimitsObserved := .yes }

def sampleEmergency : EmergencyCase := {
  act := sampleAct, thing := "fremde Sache S", protectedPerson := "P",
  damageOrDestructionOfForeignThing := .yes, dangerFromThisThing := .yes, actAvertsDangerForProtectedPerson := .yes,
  necessaryToAvertDanger := .yes, disproportionateDamage := .no, actorCulpablyCausedDanger := .yes }

def sampleSelfHelp : SelfHelpCase := {
  act := sampleAct, claim := "Anspruch A", measure := .taking "Sache S", debtor := "G",
  aimedAtRealizingThisClaim := .yes, existingClaimForActorAgainstDebtor := .yes,
  officialHelpUnavailableInTime := .yes, claimWouldBeFrustrated := .no, claimWouldBeSubstantiallyImpeded := .yes,
  withinNecessaryExtent := .yes, enforcementObtained := ⟨none, .yes⟩,
  returnedOrReleased := ⟨none, .yes⟩, applicationFiled := ⟨none, .yes⟩,
  applicationDelayed := ⟨none, .yes⟩, applicationDenied := ⟨none, .yes⟩,
  believedQualifyingCircumstances := .yes, legalDamageToOtherParty := .yes, negligentError := .no }

def samplePersonal : SelfHelpCase := { sampleSelfHelp with
  measure := .personalCustody "G",
  personSuspectedOfFlight := .yes, custodyDistrict := some "Bezirk B" }

def sampleResistance : SelfHelpCase := { sampleSelfHelp with
  measure := .removalOfResistance "G" "Handlung R",
  personResistsActionTheyMustPermit := .yes }

def followUp (name : String) (time : Tick) (kind : ArrestType) : Record FollowUp :=
  ⟨some ⟨⟨name, time, .yes⟩, sampleAct.event.name, sampleSelfHelp.claim, kind⟩, .yes⟩

def status (branches : List (Branch Effect)) (id : String) : Option Evidence :=
  (branches.find? (fun b => b.id == id)).map fun b =>
    if b.supported then .yes else if b.guard.established false then .no else
    if b.guard.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

theorem abusiveExerciseRequiresOnlyPurposeOfHarm :
    status (exerciseRules sampleExercise) "sham-exercise" = some .yes ∧
    status (exerciseRules { sampleExercise with objectivelyCanOnlyCauseOtherHarm := .no }) "sham-exercise" = some .no ∧
    status (exerciseRules { sampleExercise with objectivelyCanOnlyCauseOtherHarm := .unknown }) "sham-exercise" = some .unknown := by decide

theorem defenseForThirdPartyRequiresPresentUnlawfulAttackAndLegalLimits :
    status (defenseRules sampleDefense) "defense-justified" = some .yes ∧
    status (defenseRules { sampleDefense with presentAtTheAct := .no }) "defense-justified" = some .no ∧
    status (defenseRules { sampleDefense with legalLimitsObserved := .unknown }) "defense-elements" = some .yes ∧
    status (defenseRules { sampleDefense with legalLimitsObserved := .unknown }) "defense-justified" = some .unknown := by decide

theorem emergencyJustificationCanCoexistWithFaultBasedCompensation :
    status (emergencyRules sampleEmergency) "damage-to-dangerous-thing-justified" = some .yes ∧
    status (emergencyRules sampleEmergency) "liability-for-causing-danger" = some .yes ∧
    status (emergencyRules { sampleEmergency with actorCulpablyCausedDanger := .no })
      "damage-to-dangerous-thing-justified" = some .yes ∧
    status (emergencyRules { sampleEmergency with actorCulpablyCausedDanger := .no })
      "liability-for-causing-danger" = some .no ∧
    status (emergencyRules { sampleEmergency with dangerFromThisThing := .no })
      "damage-to-dangerous-thing-justified" = some .no ∧
    status (emergencyRules { sampleEmergency with disproportionateDamage := .yes })
      "damage-to-dangerous-thing-justified" = some .no := by decide

theorem selfHelpRequiresUrgencyAuthorizedKindAndNecessaryExtent :
    status (selfHelpRules sampleSelfHelp) "self-help-justified" = some .yes ∧
    status (selfHelpRules { sampleSelfHelp with claimWouldBeSubstantiallyImpeded := .no }) "self-help-justified" = some .no ∧
    status (selfHelpRules { sampleSelfHelp with officialHelpUnavailableInTime := .no }) "self-help-justified" = some .no ∧
    status (selfHelpRules { sampleSelfHelp with withinNecessaryExtent := .no }) "self-help-justified" = some .no ∧
    status (selfHelpRules { sampleSelfHelp with withinNecessaryExtent := .no }) "self-help-excess" = some .yes ∧
    status (selfHelpRules { sampleSelfHelp with measure := .other }) "self-help-excess" = some .no := by decide

theorem selfHelpPersonalKindsRequireTheirOwnFacts :
    status (selfHelpRules samplePersonal) "self-help-justified" = some .yes ∧
    status (selfHelpRules { samplePersonal with personSuspectedOfFlight := .no }) "self-help-justified" = some .no ∧
    status (selfHelpRules { samplePersonal with debtor := "Dritter" }) "self-help-justified" = some .no ∧
    status (selfHelpRules sampleResistance) "self-help-justified" = some .yes ∧
    status (selfHelpRules { sampleResistance with personResistsActionTheyMustPermit := .no })
      "self-help-justified" = some .no := by decide

theorem propertyArrestDependsOnCorrectPriorEnforcement :
    status (selfHelpRules sampleSelfHelp) "property-arrest-required" = some .yes ∧
    status (selfHelpRules { sampleSelfHelp with enforcementObtained := followUp "Vollstreckung" 25 .property })
      "property-arrest-required" = some .no ∧
    status (selfHelpRules { sampleSelfHelp with enforcementObtained := followUp "Vollstreckung" 41 .property })
      "property-arrest-required" = some .yes ∧
    status (selfHelpRules { sampleSelfHelp with enforcementObtained := followUp "fremdes Verfahren" 25 .personal })
      "property-arrest-required" = some .yes := by decide

theorem personalDutiesAriseIndependentlyOfIdentifiedVenueAndCeaseOnRelease :
    status (selfHelpRules samplePersonal) "personal-arrest-venue" = some .yes ∧
    status (selfHelpRules { samplePersonal with custodyDistrict := none }) "personal-arrest-required" = some .yes ∧
    status (selfHelpRules { samplePersonal with custodyDistrict := none }) "immediate-presentation" = some .yes ∧
    status (selfHelpRules { samplePersonal with custodyDistrict := none }) "personal-arrest-venue" = some .unknown ∧
    status (selfHelpRules { samplePersonal with returnedOrReleased := followUp "Freilassung" 32 .personal })
      "personal-arrest-required" = some .no ∧
    status (selfHelpRules { samplePersonal with returnedOrReleased := followUp "Freilassung" 32 .personal })
      "immediate-presentation" = some .no := by decide

theorem delayOrRefusalIndependentlyTriggersMatchedRestoration :
    status (selfHelpRules { sampleSelfHelp with applicationDelayed := followUp "Verzögerung" 30 .property })
      "immediate-return" = some .yes ∧
    status (selfHelpRules { sampleSelfHelp with applicationDenied := followUp "Ablehnung" 30 .personal })
      "immediate-return" = some .no ∧
    status (selfHelpRules { samplePersonal with applicationDenied := followUp "Ablehnung" 30 .personal })
      "immediate-release" = some .yes ∧
    status (selfHelpRules { samplePersonal with applicationDenied := followUp "Ablehnung" 41 .personal })
      "immediate-release" = some .no := by decide

theorem completedApplicationsAndRestorationChangeOnlyTheRelevantDuties :
    status (selfHelpRules { samplePersonal with applicationFiled := followUp "Antrag" 30 .personal })
      "personal-arrest-required" = some .no ∧
    status (selfHelpRules { samplePersonal with applicationFiled := followUp "Antrag" 30 .personal })
      "immediate-presentation" = some .yes ∧
    status (selfHelpRules { samplePersonal with applicationDenied := followUp "Ablehnung" 30 .personal })
      "personal-arrest-required" = some .no ∧
    status (selfHelpRules { samplePersonal with applicationDenied := followUp "Ablehnung" 30 .personal })
      "immediate-presentation" = some .no ∧
    status (selfHelpRules { sampleSelfHelp with applicationDelayed := followUp "Verzögerung" 30 .property })
      "property-arrest-required" = some .no := by decide

theorem mistakeRequiresActualFailureAndPositiveBeliefEvenWithoutNegligence :
    status (selfHelpRules { sampleSelfHelp with officialHelpUnavailableInTime := .no })
      "liability-for-mistaken-self-help" = some .yes ∧
    status (selfHelpRules { sampleSelfHelp with officialHelpUnavailableInTime := .unknown })
      "liability-for-mistaken-self-help" = some .unknown ∧
    status (selfHelpRules { sampleSelfHelp with officialHelpUnavailableInTime := .no, believedQualifyingCircumstances := .no })
      "liability-for-mistaken-self-help" = some .no ∧
    status (selfHelpRules sampleSelfHelp) "liability-for-mistaken-self-help" = some .no := by decide

theorem negligentErrorIsNotAConditionOfSection231 (f : SelfHelpCase) (finding : Evidence) :
    status (selfHelpRules { f with negligentError := finding }) "liability-for-mistaken-self-help" =
      status (selfHelpRules f) "liability-for-mistaken-self-help" := by rfl

private def sample (id description : String) (f : Act) (branches : List (Branch Effect))
    (premises : List Premise := []) : PackageCase :=
  ⟨"jsh-" ++ id, description, branches.map (Branch.map Effect.label), some f.asOf, premises, []⟩

private def selfHelpSample (id description : String) (f : SelfHelpCase) : PackageCase :=
  sample id description f.act (selfHelpRules f)
    [⟨"Fahrlässigkeit des Irrtums, sofern belegt", f.negligentError, .casePremise, [errorSource]⟩]

def cases : List PackageCase := [
  sample "sole-harm" "Objektiv kann die konkrete Rechtsausübung nur der Schädigung dienen." sampleAct (exerciseRules sampleExercise),
  sample "other-purpose" "Die konkrete Rechtsausübung kann einem weiteren, rechtlich festgestellten Zweck dienen." sampleAct
    (exerciseRules { sampleExercise with objectivelyCanOnlyCauseOtherHarm := .no }),
  sample "purpose-open" "Ein ausschließlich schädigender Zweck ist weder festgestellt noch ausgeschlossen." sampleAct
    (exerciseRules { sampleExercise with objectivelyCanOnlyCauseOtherHarm := .unknown }),
  sample "third-party-defense" "Synthetische Abwehrakte für eine dritte Person, alle Merkmale einschließlich der Gebotenheit sind belegt."
    sampleAct (defenseRules sampleDefense),
  sample "former-attack" "Die Fallakte verneint einen zur Handlungszeit gegenwärtigen Angriff."
    sampleAct (defenseRules { sampleDefense with presentAtTheAct := .no }),
  sample "defense-limit-open" "Die Definition ist erfüllt. Eine eigenständige Grenze der Gebotenheit ist offen."
    sampleAct (defenseRules { sampleDefense with legalLimitsObserved := .unknown }),
  sample "danger-with-fault" "Die erforderliche und verhältnismäßige Abwehr richtet sich gegen eine fremde Sache. Der Handelnde hat die von ihr ausgehende Gefahr verschuldet."
    sampleAct (emergencyRules sampleEmergency),
  sample "danger-no-fault" "Die Gefahr von der betroffenen Sache ist belegt. Eigenes Verschulden an dieser Gefahr ist verneint."
    sampleAct (emergencyRules { sampleEmergency with actorCulpablyCausedDanger := .no }),
  sample "wrong-danger-source" "Die nachgewiesene Gefahr stammt aus einem anderen Gegenstand als der betroffenen Sache."
    sampleAct (emergencyRules { sampleEmergency with dangerFromThisThing := .no }),
  sample "disproportionate" "Der Schaden steht nach rechtlichem Befund außer Verhältnis zur Gefahr."
    sampleAct (emergencyRules { sampleEmergency with disproportionateDamage := .yes }),
  selfHelpSample "property" "Synthetische, nach Anspruch und Zeit vollständig beschriebene Sachmaßnahme." sampleSelfHelp,
  selfHelpSample "official-help" "Amtliche Hilfe ist rechtzeitig verfügbar. Eine fehlerhafte private Einschätzung ist als unvermeidbar vorgegeben."
    { sampleSelfHelp with officialHelpUnavailableInTime := .no },
  selfHelpSample "help-open" "Ob rechtzeitige amtliche Hilfe verfügbar war, ist ungeklärt."
    { sampleSelfHelp with officialHelpUnavailableInTime := .unknown },
  selfHelpSample "not-mistaken" "Hilfe war verfügbar. Ein tatsächlicher Irrtum des Handelnden ist ausdrücklich ausgeschlossen."
    { sampleSelfHelp with officialHelpUnavailableInTime := .no, believedQualifyingCircumstances := .no },
  selfHelpSample "no-urgency" "Ohne sofortige Handlung drohen für den konkreten Anspruch weder Vereitelung noch wesentliche Erschwerung."
    { sampleSelfHelp with claimWouldBeSubstantiallyImpeded := .no },
  selfHelpSample "excess" "Die Art der Sachmaßnahme ist erfasst. Ihr Umfang überschreitet das Erforderliche."
    { sampleSelfHelp with withinNecessaryExtent := .no },
  selfHelpSample "other-measure" "Die Handlung gehört keiner der genannten Maßnahmekategorien an."
    { sampleSelfHelp with measure := .other },
  selfHelpSample "custody" "Die synthetische Akte enthält eine konkrete Personenmaßnahme zum bezeichneten Anspruch und die bestätigte Voraussetzung des Fluchtverdachts."
    samplePersonal,
  selfHelpSample "no-flight-suspicion" "Die Personenmaßnahme ist belegt. Die sachliche Sondervoraussetzung des Fluchtverdachts fehlt ausdrücklich."
    { samplePersonal with personSuspectedOfFlight := .no },
  selfHelpSample "wrong-person" "Die betroffene Person ist eine andere als der Verpflichtete aus dem Anspruch."
    { samplePersonal with debtor := "Dritter" },
  selfHelpSample "resistance" "Die Akte stellt den Widerstand des Verpflichteten gegen eine von ihm zu duldende Handlung fest."
    sampleResistance,
  selfHelpSample "no-duty-to-permit" "Eine Duldungspflicht des Verpflichteten ist für die konkrete Handlung verneint."
    { sampleResistance with personResistsActionTheyMustPermit := .no },
  selfHelpSample "enforcement" "Zwangsvollstreckung wurde nach der Sachmaßnahme und vor dem Bewertungszeitpunkt erwirkt."
    { sampleSelfHelp with enforcementObtained := followUp "Vollstreckung" 25 .property },
  selfHelpSample "enforcement-future" "Nur nach dem Bewertungszeitpunkt wurde Zwangsvollstreckung erwirkt."
    { sampleSelfHelp with enforcementObtained := followUp "Vollstreckung" 41 .property },
  selfHelpSample "venue-open" "Die konkrete gerichtliche Zuständigkeit nach Ort der Maßnahme bleibt offen."
    { samplePersonal with custodyDistrict := none },
  selfHelpSample "personal-application-filed" "Der richtige Antrag wurde bereits gestellt. Die Vorführung bleibt eine eigenständige Pflicht."
    { samplePersonal with applicationFiled := followUp "Antrag" 30 .personal },
  selfHelpSample "released" "Der Verpflichtete ist vor der Bewertung bereits freigelassen worden."
    { samplePersonal with returnedOrReleased := followUp "Freilassung" 32 .personal },
  selfHelpSample "delayed-property-application" "Die Verzögerung des Arrestantrags zur konkreten Sachmaßnahme ist belegt."
    { sampleSelfHelp with applicationDelayed := followUp "Verzögerung" 30 .property },
  selfHelpSample "denied-personal-application" "Der zuständige Arrestantrag zur konkreten Personenmaßnahme wurde vor der Bewertung abgelehnt."
    { samplePersonal with applicationDenied := followUp "Ablehnung" 30 .personal },
  selfHelpSample "other-denial" "Die nachgewiesene Ablehnung betrifft eine andere Arrestform."
    { sampleSelfHelp with applicationDenied := followUp "Ablehnung" 30 .personal },
  selfHelpSample "later-denial" "Erst nach dem ausgewerteten Zeitpunkt wurde der konkrete Antrag abgelehnt."
    { samplePersonal with applicationDenied := followUp "Ablehnung" 41 .personal }]

def package : Package := ⟨"justification-and-self-help",
  "Schikaneverbot, Rechtfertigung und Selbsthilfe (§§ 226–231 BGB)", cases⟩

end GermanLegalLean.BGB.JustificationAndSelfHelp
