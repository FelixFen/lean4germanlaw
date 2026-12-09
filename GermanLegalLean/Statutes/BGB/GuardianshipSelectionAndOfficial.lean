import GermanLegalLean.Statutes.BGB.GuardianshipAppointment

namespace GermanLegalLean.BGB.GuardianshipSelectionAndOfficial

open GuardianshipAppointment
open KinshipAndParentage (Event ParentageOrigin Capacity ContestFacts finalContestFinding)

private def nominateId := "bgb.1782.1.1.parental-testamentary-nomination"
private def excludeId := "bgb.1782.1.1.parental-testamentary-exclusion"
private def prenatalWillId := "bgb.1782.1.2.prenatal-testamentary-direction"
private def laterParentId := "bgb.1782.2.1.conflict-last-deceased-parent-controls"
private def passOverId := "bgb.1783.1.1.nominated-person-may-be-passed-over"
private def disabilityGroundId := "bgb.1783.1.1.1.disqualification-grounds"
private def welfareGroundId := "bgb.1783.1.1.2.appointment-contrary-to-welfare"
private def appointmentObjectionId := "bgb.1783.1.1.3.ward-objection-to-nominee-from-fourteen"
private def inhibitionGroundId := "bgb.1783.1.1.4.legal-or-factual-impediment"
private def noReadinessId := "bgb.1783.1.1.5.four-week-readiness-deadline"
private def replacementId := "bgb.1783.2.1.replacement-for-temporarily-prevented-nominee"
private def replacementDeadlineId := "bgb.1783.2.1.1.six-month-replacement-deadline"
private def replacementWelfareId := "bgb.1783.2.1.2.no-welfare-obstacle-to-dismissing-incumbent"
private def dismissalObjectionId := "bgb.1783.2.1.3.no-ward-objection-to-dismissing-incumbent"
private def incapacityId := "bgb.1784.1.1.incapacity-absolutely-disqualifies"
private def ordinaryExclusionId := "bgb.1784.2.1.ordinary-ineligibility-distinct-from-absolute"
private def minorCandidateId := "bgb.1784.2.1.1.minor-candidate"
private def careMeasureId := "bgb.1784.2.1.2.relevant-court-care-or-consent-reservation"
private def parentalExclusionId := "bgb.1784.2.1.3.effective-parental-exclusion"
private def facilityId := "bgb.1784.2.1.4.dependence-or-close-relation-to-wards-facility"
private def obligationId := "bgb.1785.1.1.reasonable-duty-to-accept"
private def readinessId := "bgb.1785.2.1.prior-readiness-required"
private def associationConsentId := "bgb.1785.3.1.appointment-requires-association-consent"
private def ordinaryBirthId := "bgb.1786.1.official-guardianship-at-birth"
private def existingGuardianId := "bgb.1786.2.prenatal-appointment-blocks-ordinary-birth-guardianship"
private def contestEntryId := "bgb.1786.3.official-guardianship-at-contest-finality"
private def confidentialBirthId := "bgb.1787.1.official-guardianship-at-confidential-birth"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

private def identified (c : WardCase) : Guard :=
  .check "Gerichtlicher oder gesetzlicher Zuordnungsfall und betroffenes Kind sind eindeutig bezeichnet"
    (!c.docket.isEmpty && !c.ward.isEmpty)

private def sameWardCase (a b : WardCase) : Guard :=
  .check "Kind und Fallakte stimmen überein" (a.ward == b.ward && a.docket == b.docket)

private def named (source label expected actual : String) : Guard :=
  if expected.isEmpty || actual.isEmpty then fact source (label ++ " · Zuordnung offen") .unknown
  else .check label (expected == actual)

private def ordered (earlier later : Event) (source label : String) (strict : Bool := true) : Guard :=
  match earlier.time, later.time with
  | some a, some b =>
    if a > b then fact source (label ++ " · widersprüchliche Reihenfolge") .disputed
    else if strict && a == b then fact source (label ++ " · gleiche Zeitmarke") .unknown
    else .top
  | _, _ => fact source (label ++ " · Zeitpunkt offen") .unknown

private def distinctEarlier (earlier later : Event) (source label : String) : Guard :=
  match earlier.time, later.time with
  | some a, some b =>
    if a == b then fact source (label ++ " · gleiche Zeitmarke") .unknown else .check label (a < b)
  | _, _ => fact source (label ++ " · Zeitpunkt offen") .unknown

private def knownTime (value : Option Tick) (t : Tick) (source label : String) : Guard :=
  match value with
  | some atTime => .check label (atTime == t)
  | none => fact source (label ++ " · Zeitpunkt offen") .unknown

private def ageAtLeast (years : Option Nat) (least : Nat) (source label : String) : Guard :=
  match years with
  | some age => .check s!"{label} ({age} ≥ {least})" (age ≥ least)
  | none => fact source label .unknown

/-- A legally relevant act of, or addressed to, a particular person or institution. -/
structure AddressedAct where
  actor : String := ""
  concerns : String := ""
  act : CaseAct := {}
  deriving Repr

def AddressedAct.matches (f : AddressedAct) (actor target source : String) : Guard :=
  .all [named source "Vorgang gehört zur bezeichneten Person oder Stelle" actor f.actor,
    named source "Vorgang betrifft genau den bezeichneten Gegenstand" target f.concerns]

def AddressedAct.by (f : AddressedAct) (c : WardCase) (actor target source label : String) (t : Tick) : Guard :=
  .all [f.matches actor target source, f.act.by c source label t]

inductive TestatorDirection where
  | nomination | exclusion | unknown | disputed
  deriving BEq, Repr

inductive WillSubjects where
  | individual (person : String)
  | spouses (first second : String)
  | unknown | disputed
  deriving Repr

inductive TestamentStage where
  | afterBirth | beforeBirth | unknown | disputed
  deriving Repr

structure ParentWill where
  case : WardCase
  id : String := ""
  parent : String := ""
  direction : TestatorDirection := .unknown
  subjects : WillSubjects := .unknown
  firstNaturalPerson : Evidence := .unknown
  secondNaturalPerson : Evidence := .unknown
  designatedCoupleLegallyMarried : Evidence := .unknown
  declaration : AddressedAct := {}
  death : AddressedAct := {}
  childBirth : CaseAct := {}
  stageAtDeclaration : TestamentStage := .unknown
  isParentOrWouldBeForThisChild : Evidence := .unknown
  dispositionValidAndStandingAtDeath : Evidence := .unknown
  hadPersonalCustodyAtDeath : Evidence := .unknown
  hadPropertyCustodyAtDeath : Evidence := .unknown
  wouldHavePersonalCustodyIfBornBeforeDeath : Evidence := .unknown
  wouldHavePropertyCustodyIfBornBeforeDeath : Evidence := .unknown
  deriving Repr

private def directionIs (f : ParentWill) (d : TestatorDirection) (source : String) : Guard :=
  fact source "Letztwilliger Inhalt ist Benennung beziehungsweise Ausschluss im bezeichneten Umfang"
    (match f.direction with
    | .unknown => .unknown | .disputed => .disputed
    | known => if known == d then .yes else .no)

private def permittedSubjects (f : ParentWill) (source : String) : Guard :=
  .all [fact source "Erste bezeichnete Person ist eine natürliche Person" f.firstNaturalPerson,
    match f.subjects with
    | .individual p => .check "Bezeichnete natürliche Person ist eindeutig identifiziert" !p.isEmpty
    | .spouses a b => .all [.check "Bezeichnete Ehegatten sind zwei verschiedene bestimmte Personen"
        (!a.isEmpty && !b.isEmpty && a != b),
        fact source "Zweite bezeichnete Person ist eine natürliche Person" f.secondNaturalPerson,
        fact source "Beide bezeichnete Personen waren für diese gemeinschaftliche Benennung oder diesen Ausschluss rechtlich Ehegatten"
          f.designatedCoupleLegallyMarried]
    | .unknown => fact source "Einzelperson oder gemeinschaftlich bezeichnete Ehegatten sind bestimmt" .unknown
    | .disputed => fact source "Bezeichnete Personen sind widersprüchlich eingegeben" .disputed]

def willIncludes (f : ParentWill) (person source : String) : Guard :=
  match f.subjects with
  | .individual namedPerson => named source "Einzelverfügung umfasst genau diese Person" namedPerson person
  | .spouses a b =>
    .any [named source "Gemeinschaftliche Verfügung umfasst den ersten bezeichneten Ehegatten" a person,
      named source "Gemeinschaftliche Verfügung umfasst den zweiten bezeichneten Ehegatten" b person]
  | .unknown => fact source "Personenkreis der Verfügung ist bestimmt" .unknown
  | .disputed => fact source "Personenkreis der Verfügung ist widersprüchlich" .disputed

private def willDeclaration (f : ParentWill) (source : String) : Guard :=
  .all [identified f.case, .check "Testator und Verfügung sind bestimmt und vom Kind unterscheidbar"
      (!f.id.isEmpty && !f.parent.isEmpty && f.parent != f.case.ward),
    f.declaration.by f.case f.parent f.id source "Die bezeichnete letztwillige Verfügung wurde persönlich errichtet" f.case.asOf,
    permittedSubjects f source,
    .any [directionIs f .nomination source, directionIs f .exclusion source],
    fact source "Der bezeichnete Testator ist rechtlich Elternteil oder würde es bei früherer Geburt dieses Kindes sein"
      f.isParentOrWouldBeForThisChild]

private def hypotheticalParentalCustody (f : ParentWill) : Guard :=
  .all [fact prenatalWillId "Bei Geburt des Kindes vor dem Tod hätte der Testator die Personensorge"
      f.wouldHavePersonalCustodyIfBornBeforeDeath,
    fact prenatalWillId "Bei Geburt des Kindes vor dem Tod hätte der Testator die Vermögenssorge"
      f.wouldHavePropertyCustodyIfBornBeforeDeath]

private def prenatalChronology (f : ParentWill) : Guard :=
  match f.childBirth.event.occurred with
  | .yes => .all [f.childBirth.matches f.case prenatalWillId,
      fact prenatalWillId "Feststehende Geburtsangabe gehört zum genauen rechtlichen Sachverhalt" f.childBirth.verifiedForMatter,
      ordered f.declaration.act.event f.childBirth.event prenatalWillId "Errichtung geschah vor Geburt des bezeichneten Kindes"]
  | .no => if f.childBirth.event.time.isSome then
      fact prenatalWillId "Eingetragener Geburtszeitpunkt widerspricht einer ausdrücklich noch nicht erfolgten Geburt" .disputed
    else .top
  | .unknown => .top
  | .disputed => fact prenatalWillId "Geburtschronologie des bezeichneten Kindes ist widersprüchlich" .disputed

def prenatalWillQualifies (f : ParentWill) : Guard :=
  .all [willDeclaration f prenatalWillId,
    match f.stageAtDeclaration with
    | .beforeBirth =>
      .all [fact prenatalWillId "Das bezeichnete Kind war bei der Errichtung noch nicht geboren" .yes,
        hypotheticalParentalCustody f, prenatalChronology f]
    | .afterBirth => fact prenatalWillId "Das bezeichnete Kind war bei der Errichtung noch nicht geboren" .no
    | .unknown => fact prenatalWillId "Geburtsstatus im Errichtungszeitpunkt ist bestimmt" .unknown
    | .disputed => fact prenatalWillId "Geburtsstatus im Errichtungszeitpunkt ist widersprüchlich" .disputed]

private def actualParentalCustody (f : ParentWill) (source : String) : Guard :=
  .all [fact source "Rechtliche Personensorge des Testators für dieses Kind bestand beim Tod" f.hadPersonalCustodyAtDeath,
    fact source "Rechtliche Vermögenssorge des Testators für dieses Kind bestand beim Tod" f.hadPropertyCustodyAtDeath]

private def custodyForWillAtDeath (f : ParentWill) (source : String) : Guard :=
  match f.stageAtDeclaration with
  | .afterBirth =>
    .all [f.childBirth.by f.case source "Kind war bei Errichtung der konkreten Verfügung geboren" f.case.asOf,
      ordered f.childBirth.event f.declaration.act.event source "Errichtung folgt der Geburt" false,
      actualParentalCustody f source]
  | .beforeBirth =>
    .all [prenatalChronology f,
      match f.childBirth.event.occurred, f.childBirth.event.time, f.death.act.event.time with
      | .yes, some birth, some death =>
        .all [f.childBirth.matches f.case source,
          if birth < death then actualParentalCustody f source else
          if death < birth then hypotheticalParentalCustody f else
          fact prenatalWillId "Geburt und Tod haben dieselbe unaufgelöste Zeitmarke" .unknown]
      | .no, _, _ => hypotheticalParentalCustody f
      | .disputed, _, _ => fact prenatalWillId "Die Geburtsfeststellung ist widersprüchlich" .disputed
      | _, _, _ => fact prenatalWillId "Bezug von Geburt und Tod ist bestimmt" .unknown]
  | .unknown => fact source "Kindesstatus bei Errichtung der Verfügung ist bestimmt" .unknown
  | .disputed => fact source "Kindesstatus bei Errichtung ist widersprüchlich" .disputed

def effectiveParentWill (f : ParentWill) (source : String) : Guard :=
  .all [willDeclaration f source,
    f.death.by f.case f.parent f.parent source "Tod dieses Testators ist eingetreten" f.case.asOf,
    ordered f.declaration.act.event f.death.act.event source "Errichtung ging dem Tod des Testators voraus",
    fact source "Form, Bestand und rechtliche Geltung der Einzelverfügung beim Tod sind für dieses Kind festgestellt"
      f.dispositionValidAndStandingAtDeath,
    custodyForWillAtDeath f source]

structure WillStanding where
  primary : ParentWill
  opposing : Option ParentWill := none
  competingValidContradiction : Evidence := .unknown
  deriving Repr

private def directlyOppositeDirections (f : WillStanding) : Guard :=
  match f.opposing with
  | some other =>
    let subjectMatches := match f.primary.subjects, other.subjects with
      | .individual p, .individual q => p == q
      | .spouses a b, .spouses c d => (a == c && b == d) || (a == d && b == c)
      | _, _ => false
    .all [sameWardCase f.primary.case other.case,
      .check "Gegensätzliche Verfügungen derselben Auswahl stammen von verschiedenen Elternteilen"
        (f.primary.parent != other.parent && f.primary.id != other.id && f.primary.case.asOf == other.case.asOf),
      .check "Die wirklichen Verfügungsgegenstände sind identisch" subjectMatches,
      .any [.all [directionIs f.primary .nomination laterParentId, directionIs other .exclusion laterParentId],
        .all [directionIs f.primary .exclusion laterParentId, directionIs other .nomination laterParentId]],
      effectiveParentWill f.primary laterParentId, effectiveParentWill other laterParentId]
  | none => .bottom

private def contradictoryWillPosition (f : WillStanding) : Guard :=
  let contrary := directlyOppositeDirections f
  let label := "Zwei bestimmte geltende Verfügungen widersprechen sich im selben Auswahlgegenstand"
  match f.competingValidContradiction with
  | .no => fact laterParentId label (if contrary.established then .disputed else .no)
  | .unknown => .any [contrary, fact laterParentId label .unknown]
  | known => fact laterParentId label known

def laterDeceasedParentsWill (f : WillStanding) : Guard :=
  .all [effectiveParentWill f.primary laterParentId,
    contradictoryWillPosition f,
    match f.opposing with
    | some other =>
      .all [sameWardCase f.primary.case other.case,
        .check "Widersprüchliche Verfügungen stammen von zwei verschiedenen Elternteilen und sind verschiedene Akte"
          (f.primary.parent != other.parent && f.primary.id != other.id),
        .check "Beide Verfügungen sind für denselben Bewertungszeitpunkt geprüft" (f.primary.case.asOf == other.case.asOf),
        effectiveParentWill other laterParentId,
        distinctEarlier other.death.act.event f.primary.death.act.event laterParentId
          "Der Testator der hier geprüften Verfügung ist von beiden zuletzt verstorben"]
    | none => fact laterParentId "Zweite bezeichnete Verfügung liegt für den Vergleich vor" .unknown]

def parentalWillControls (f : WillStanding) (d : TestatorDirection) (source : String) : Guard :=
  .all [effectiveParentWill f.primary source, directionIs f.primary d source,
    .any [.deny (contradictoryWillPosition f), laterDeceasedParentsWill f]]

def parentNominationFor (f : WillStanding) (person : String) : Guard :=
  .all [parentalWillControls f .nomination nominateId, willIncludes f.primary person nominateId]

def parentExclusionFor (f : WillStanding) (person : String) : Guard :=
  .all [parentalWillControls f .exclusion excludeId, willIncludes f.primary person excludeId]

structure CourtCareFacts where
  affectedCandidate : String := ""
  courtCareInForce : Evidence := .unknown
  essentialGuardianshipMattersCovered : Evidence := .unknown
  consentReservationUnder1825InForce : Evidence := .unknown
  deriving Repr

structure FacilityRelation where
  wardsFacility : String := ""
  candidateFacility : String := ""
  childLivesInWardsFacility : Evidence := .unknown
  candidateDependentOnFacility : Evidence := .unknown
  candidateOtherwiseCloselyRelatedToFacility : Evidence := .unknown
  deriving Repr

structure RestrictionFacts where
  case : WardCase
  candidate : Candidate
  capacity : Capacity := .unknown
  completedAge : Option Nat := none
  courtCare : CourtCareFacts := {}
  exclusion : Option WillStanding := none
  noEffectiveParentalExclusion : Evidence := .unknown
  facility : FacilityRelation := {}
  departuresFromOrdinaryRestrictionJustified : Evidence := .unknown
  deriving Repr

private def individualCandidate (c : WardCase) (candidate : Candidate) (source : String) : Guard :=
  .all [identified c, .check "Bezeichnete Person ist eindeutig bestimmt" !candidate.id.isEmpty,
    fact source "Es handelt sich um eine natürliche Person" candidate.naturalPerson]

def cannotAppointBecauseIncapable (f : RestrictionFacts) : Guard :=
  .all [individualCandidate f.case f.candidate incapacityId,
    fact incapacityId "Geschäftsunfähigkeit der bezeichneten Person ist im Bestellungszeitpunkt festgestellt"
      (match f.capacity with
      | .incapable => .yes | .capable | .limited => .no | .unknown => .unknown | .disputed => .disputed)]

def minorityOrdinaryGround (f : RestrictionFacts) : Guard :=
  .all [individualCandidate f.case f.candidate minorCandidateId,
    .deny (ageAtLeast f.completedAge 18 minorCandidateId "Volljährigkeit beim geprüften Bestellungszeitpunkt")]

def courtCareOrdinaryGround (f : RestrictionFacts) : Guard :=
  .all [individualCandidate f.case f.candidate careMeasureId,
    named careMeasureId "Rechtlicher Beleg über Betreuung oder Vorbehalt betrifft genau diese Person"
      f.candidate.id f.courtCare.affectedCandidate,
    .any [.all [fact careMeasureId "Gerichtliche Betreuung ist beim Bestellungszeitpunkt wirksam" f.courtCare.courtCareInForce,
        fact careMeasureId "Betreuungsumfang betrifft wesentliche Angelegenheiten dieser Vormundschaft"
          f.courtCare.essentialGuardianshipMattersCovered],
      fact careMeasureId "Einwilligungsvorbehalt nach § 1825 ist für die Person wirksam angeordnet"
        f.courtCare.consentReservationUnder1825InForce]]

def parentalDirectionOrdinaryGround (f : RestrictionFacts) : Guard :=
  .all [individualCandidate f.case f.candidate parentalExclusionId,
    match f.exclusion with
    | some will =>
      .all [sameWardCase f.case will.primary.case,
        .check "Der geprüfte Ausschluss gilt im Zeitpunkt der Auswahl" (f.case.asOf == will.primary.case.asOf),
        parentExclusionFor will f.candidate.id]
    | none => .deny (fact parentalExclusionId "Rechtlich steht fest, dass kein konkreter wirksamer Ausschluss durch die Eltern vorliegt"
        f.noEffectiveParentalExclusion)]

def facilityOrdinaryGround (f : RestrictionFacts) : Guard :=
  .all [individualCandidate f.case f.candidate facilityId,
    named facilityId "Einrichtung der Bezugsperson ist dieselbe wie die Einrichtung des Kindes"
      f.facility.wardsFacility f.facility.candidateFacility,
    fact facilityId "Das Kind lebt bei der geprüften Auswahl in der bezeichneten Einrichtung"
      f.facility.childLivesInWardsFacility,
    .any [fact facilityId "Diese Person steht in einem Abhängigkeitsverhältnis zu der Einrichtung"
        f.facility.candidateDependentOnFacility,
      fact facilityId "Diese Person steht in einer anderen engen Beziehung zu der Einrichtung"
        f.facility.candidateOtherwiseCloselyRelatedToFacility]]

def ordinaryAppointmentRestriction (f : RestrictionFacts) : Guard :=
  .any [minorityOrdinaryGround f, courtCareOrdinaryGround f, parentalDirectionOrdinaryGround f, facilityOrdinaryGround f]

def disqualificationGroundForBypass (f : RestrictionFacts) : Guard :=
  .any [cannotAppointBecauseIncapable f, .all [ordinaryAppointmentRestriction f,
    absent ordinaryExclusionId "Rechtlich begründetes Abweichen von der Sollregel liegt vor"
      f.departuresFromOrdinaryRestrictionJustified]]

inductive ReadinessRecord where
  | submitted (declaration : AddressedAct) (earliestLegallyRelevant : Evidence)
  | noneVerified
  | unknown
  | disputed
  deriving Repr

structure DemandForReadiness where
  requestId : String := ""
  request : AddressedAct := {}
  deadline : LegalLimit := {}
  earliestReadiness : ReadinessRecord := .unknown
  selectionId : String := ""
  deriving Repr

private def limitFor (f : LegalLimit) (origin : Event) (source : String) : Guard :=
  .all [fact source "Erste ausgeschlossene Zeit ist nach den Fristvorschriften rechtlich bestimmt" f.legallyDetermined,
    match f.anchoredTo, f.firstExcluded, origin.time with
    | some start, some cutoff, some relevant =>
      if start == relevant && start < cutoff then .top else
        fact source "Fristanfang oder Fristgrenze ist dem maßgeblichen Vorgang widersprüchlich zugeordnet" .disputed
    | _, _, _ => fact source "Fristbeginn, Fristende und anspruchsbegründender Vorgang sind zeitlich bestimmt" .unknown]

private def inWindow (f : LegalLimit) (observed : Event) (source : String) : Guard :=
  match f.anchoredTo, f.firstExcluded, observed.time with
  | some start, some cutoff, some atTime =>
    .check s!"Ereignis liegt ab t={start} vor erster ausgeschlossener Markierung t={cutoff}" (start ≤ atTime && atTime < cutoff)
  | _, _, _ => fact source "Ereignis ist mit der gesetzlich bestimmten Frist vergleichbar" .unknown

private def demandStart (f : DemandForReadiness) (c : WardCase) (candidate : String) : Guard :=
  .all [f.request.by c candidate f.requestId noReadinessId
      "Rechtlich einschlägige Aufforderung des Familiengerichts zur Übernahme ist für den Benannten wirksam" c.asOf,
    limitFor f.deadline f.request.act.event noReadinessId]

def readinessWithinFourWeeks (f : DemandForReadiness) (c : WardCase) (candidate : String) : Guard :=
  .all [demandStart f c candidate,
    match f.earliestReadiness with
    | .submitted act earliest =>
      .all [act.by c candidate f.requestId noReadinessId "Rechtlich einschlägige Bereitschaftserklärung des Benannten liegt vor" c.asOf,
        fact noReadinessId "Dies ist die früheste rechtlich einschlägige Bereitschaft zur konkreten gerichtlichen Aufforderung" earliest,
        inWindow f.deadline act.act.event noReadinessId]
    | .noneVerified => .bottom
    | .unknown => fact noReadinessId "Vollständiger Beleg zur fristgerechten früheren Bereitschaftserklärung fehlt" .unknown
    | .disputed => fact noReadinessId "Erklärungsbelege zur konkreten Aufforderung sind widersprüchlich" .disputed]

def noReadinessAfterFourWeeks (f : DemandForReadiness) (c : WardCase) (candidate : String) : Guard :=
  .all [demandStart f c candidate,
    match f.deadline.firstExcluded with
    | some cutoff => .check s!"Vierwochenfrist ist rechtlich abgelaufen (Bewertung t={c.asOf}, erster Ausschluss t={cutoff})"
        (cutoff ≤ c.asOf)
    | none => fact noReadinessId "Rechtliches vierwöchiges Fristende ist bestimmt" .unknown,
    match f.earliestReadiness with
    | .submitted act earliest =>
      .all [act.by c candidate f.requestId noReadinessId "Dieselbe Akte weist eine rechtlich zugeordnete Bereitschaft aus" c.asOf,
        fact noReadinessId "Aktenprüfung belegt, dass dies die früheste einschlägige Erklärung war" earliest,
        match f.deadline.firstExcluded, act.act.event.time with
        | some cutoff, some arrived => .check "Die früheste rechtlich einschlägige Erklärung ist verspätet" (cutoff ≤ arrived)
        | _, _ => fact noReadinessId "Erste Bereitschaftserklärung und rechtliche Grenze sind vergleichbar" .unknown]
    | .noneVerified => .top
    | .unknown => fact noReadinessId "Das Fehlen einer rechtzeitigen Bereitschaft muss bestätigt sein" .unknown
    | .disputed => fact noReadinessId "Die Aktenlage zu Bereitschaftserklärungen ist widersprüchlich" .disputed]

structure BypassFacts where
  nominated : WillStanding
  restrictions : RestrictionFacts
  selectionId : String := ""
  consentToBePassedOver : AddressedAct := {}
  appointmentContraryToWelfare : Evidence := .unknown
  completedWardAgeAtReview : Option Nat := none
  wardsObjection : AddressedAct := {}
  wardsObjectionSelection : String := ""
  impededForLegalReasons : Evidence := .unknown
  impededForFactualReasons : Evidence := .unknown
  demand : DemandForReadiness := {}
  deriving Repr

private def nomineeInThisSelection (f : BypassFacts) : Guard :=
  .all [sameWardCase f.nominated.primary.case f.restrictions.case,
    .check "Benennung und Auswahl sind zum selben Zeitpunkt geprüft"
      (f.nominated.primary.case.asOf == f.restrictions.case.asOf),
    .check "Bezeichnetes Auswahlverfahren ist bestimmt" !f.selectionId.isEmpty,
    parentNominationFor f.nominated f.restrictions.candidate.id]

def agreedToBePassedOver (f : BypassFacts) : Guard :=
  .all [nomineeInThisSelection f,
    f.consentToBePassedOver.by f.restrictions.case f.restrictions.candidate.id f.selectionId passOverId
      "Genau die benannte Person hat für diese konkrete Auswahl dem Übergehen zugestimmt" f.restrictions.case.asOf]

def disabilityGround (f : BypassFacts) : Guard :=
  .all [nomineeInThisSelection f, disqualificationGroundForBypass f.restrictions]

def welfareGround (f : BypassFacts) : Guard :=
  .all [nomineeInThisSelection f, fact welfareGroundId "Bestellung gerade dieses Benannten widerspricht dem Wohl des Mündels"
    f.appointmentContraryToWelfare]

def appointmentObjectionGround (f : BypassFacts) : Guard :=
  let c := f.restrictions.case
  .all [nomineeInThisSelection f, ageAtLeast f.completedWardAgeAtReview 14 appointmentObjectionId "Rechtlich bestimmtes Alter des Mündels",
    named appointmentObjectionId "Kindeswiderspruch gehört zur bezeichneten Auswahl" f.selectionId f.wardsObjectionSelection,
    f.wardsObjection.by c c.ward f.restrictions.candidate.id appointmentObjectionId
      "Mündel hat der Bestellung dieser benannten Person im bezeichneten Auswahlverfahren widersprochen" c.asOf]

def individualImpedimentGround (f : BypassFacts) : Guard :=
  .all [nomineeInThisSelection f,
    .any [fact inhibitionGroundId "Ein rechtlicher Grund hindert diese benannte Person an der Übernahme" f.impededForLegalReasons,
      fact inhibitionGroundId "Ein tatsächlicher Grund hindert diese benannte Person an der Übernahme" f.impededForFactualReasons]]

def fourWeekGround (f : BypassFacts) : Guard :=
  .all [nomineeInThisSelection f,
    named noReadinessId "Gerichtliche Aufforderung betrifft genau die geprüfte Auswahl" f.selectionId f.demand.selectionId,
    noReadinessAfterFourWeeks f.demand f.restrictions.case f.restrictions.candidate.id]

def groundsForBypassWithoutConsent (f : BypassFacts) : Guard :=
  .any [disabilityGround f, welfareGround f, appointmentObjectionGround f, individualImpedimentGround f, fourWeekGround f]

def mayBePassedOver (f : BypassFacts) : Guard :=
  .any [agreedToBePassedOver f, groundsForBypassWithoutConsent f]

inductive RecordedBypassGround where
  | temporaryLegalOrActualImpediment | other | unknown | disputed
  deriving Repr

structure ReplacementFacts where
  nominated : WillStanding
  candidate : String
  incumbent : Appointment
  bypass : AddressedAct := {}
  bypassGround : RecordedBypassGround := .unknown
  initialImpedimentRemedied : Evidence := .unknown
  replacementRequest : AddressedAct := {}
  incumbentFristAppointment : CaseAct := {}
  incumbentFristAppointmentId : String := ""
  deadline : LegalLimit := {}
  removingIncumbentContraryToWelfare : Evidence := .unknown
  completedWardAgeAtReview : Option Nat := none
  dismissalObjection : AddressedAct := {}
  dismissalObjectionHistoryComplete : Evidence := .unknown
  deriving Repr

private def recordedTemporaryBypass (f : ReplacementFacts) : Guard :=
  let c := f.nominated.primary.case
  .all [parentNominationFor f.nominated f.candidate, sameWardCase c f.incumbent.case,
    .check "Benannter und konkret bestellter bisheriger Vormund sind verschieden"
      (!f.candidate.isEmpty && f.candidate != f.incumbent.candidate.id),
    effectiveDefinitiveAppointment f.incumbent c.asOf,
    f.bypass.by c f.candidate f.incumbent.id replacementId
      "Benannter wurde bei dieser Bestellung des bisherigen Vormunds rechtswirksam übergangen" c.asOf,
    fact replacementId "Das damalige Übergehen war auf eine vorübergehende Verhinderung nach Absatz 1 Nummer 4 gestützt"
      (match f.bypassGround with
      | .temporaryLegalOrActualImpediment => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    fact replacementId "Dieses anfängliche Hindernis ist inzwischen rechtlich oder tatsächlich entfallen" f.initialImpedimentRemedied,
    ordered f.bypass.act.event f.incumbent.pronounced.event replacementId "Übergehen geschah bei oder vor Erlass des Ersatzbeschlusses" false]

private def deadlineOfReplacement (f : ReplacementFacts) : Guard :=
  let c := f.nominated.primary.case
  .all [sameWardCase c f.incumbent.case, effectiveDefinitiveAppointment f.incumbent c.asOf,
    named replacementDeadlineId "Fristauslösender Vorgang gehört genau zum Beschluss des bisherigen Vormunds"
      f.incumbent.id f.incumbentFristAppointmentId,
    f.incumbentFristAppointment.by c replacementDeadlineId
      "Rechtlich fristauslösende Bestellung des bisherigen Vormunds ist bestimmt" c.asOf,
    ordered f.incumbent.pronounced.event f.incumbentFristAppointment.event replacementDeadlineId
      "Fristauslösung liegt frühestens beim Erlass der zugeordneten Bestellung" false,
    match definitiveEffectTime f.incumbent with
    | some effectiveAt =>
      ordered f.incumbentFristAppointment.event (Event.known effectiveAt) replacementDeadlineId
        "Fristauslösung liegt nicht nach dem Wirksamwerden der zugeordneten Bestellung" false
    | none => fact replacementDeadlineId "Wirksamkeitszeitpunkt der zugeordneten Bestellung ist festgestellt" .unknown,
    limitFor f.deadline f.incumbentFristAppointment.event replacementDeadlineId]

def replacementRequestFiledWithinSixMonths (f : ReplacementFacts) : Guard :=
  let c := f.nominated.primary.case
  .all [deadlineOfReplacement f, parentNominationFor f.nominated f.candidate,
    f.replacementRequest.by c f.candidate f.incumbent.id replacementDeadlineId
      "Konkret benannter Kandidat beantragt seine Bestellung anstelle dieses bisherigen Vormunds" c.asOf,
    ordered f.bypass.act.event f.replacementRequest.act.event replacementDeadlineId
      "Ersatzantrag folgt dem tatsächlichen Übergehen",
    inWindow f.deadline f.replacementRequest.act.event replacementDeadlineId]

def replacingIncumbentWelfareCondition (f : ReplacementFacts) : Guard :=
  .all [recordedTemporaryBypass f, absent replacementWelfareId
    "Die konkrete Entlassung des bisherigen Vormunds widerspricht dem Wohl dieses Mündels" f.removingIncumbentContraryToWelfare]

def noQualifyingDismissalObjection (f : ReplacementFacts) : Guard :=
  let c := f.nominated.primary.case
  let objection := f.dismissalObjection.by c c.ward f.incumbent.id dismissalObjectionId
    "Mündel widerspricht gerade der Entlassung des bezeichneten bisherigen Vormunds" c.asOf
  .all [recordedTemporaryBypass f, .any [
    .deny (ageAtLeast f.completedWardAgeAtReview 14 dismissalObjectionId "Vollendetes vierzehntes Lebensjahr im Entscheidungszeitpunkt"),
    .all [fact dismissalObjectionId "Die Aktenlage zu entgegenstehenden Erklärungen des Kindes im geprüften Entscheidungszeitpunkt ist vollständig"
        f.dismissalObjectionHistoryComplete, .deny objection]]]

def replacementAppointmentRequired (f : ReplacementFacts) : Guard :=
  .all [recordedTemporaryBypass f, replacementRequestFiledWithinSixMonths f,
    replacingIncumbentWelfareCondition f, noQualifyingDismissalObjection f]

structure SelectionCommitment where
  case : WardCase
  candidate : Candidate
  selectionId : String := ""
  selected : AddressedAct := {}
  familyCircumstancesConsidered : Evidence := .unknown
  professionalCircumstancesConsidered : Evidence := .unknown
  otherCircumstancesConsidered : Evidence := .unknown
  takingOfficeIsReasonable : Evidence := .unknown
  readiness : AddressedAct := {}
  consentOfAssociation : AddressedAct := {}
  deriving Repr

private def courtSelectionAt (f : SelectionCommitment) (source : String) (t : Tick) : Guard :=
  .all [identified f.case,
    f.selected.by f.case f.candidate.id f.selectionId source
      "Familiengericht hat genau diese Person oder Stelle für die bezeichnete Vormundschaft ausgewählt" t]

def reasonableDutyToAccept (f : SelectionCommitment) : Guard :=
  .all [individualCandidate f.case f.candidate obligationId, courtSelectionAt f obligationId f.case.asOf,
    fact obligationId "Familiäre Verhältnisse sind konkret berücksichtigt" f.familyCircumstancesConsidered,
    fact obligationId "Berufliche Verhältnisse sind konkret berücksichtigt" f.professionalCircumstancesConsidered,
    fact obligationId "Sonstige Verhältnisse sind konkret berücksichtigt" f.otherCircumstancesConsidered,
    fact obligationId "Übernahme der konkret ausgewählten Vormundschaft ist dieser Person rechtlich zumutbar"
      f.takingOfficeIsReasonable]

def readinessRequirementApplies (f : SelectionCommitment) : Guard :=
  .all [individualCandidate f.case f.candidate readinessId, courtSelectionAt f readinessId f.case.asOf]

private def readinessBy (f : SelectionCommitment) (t : Tick) : Guard :=
  f.readiness.by f.case f.candidate.id f.selectionId readinessId "Ausgewählte Person hat ihre konkrete Bereitschaft zur Übernahme erklärt" t

def selectedPersonDeclaredReadiness (f : SelectionCommitment) : Guard :=
  .all [readinessRequirementApplies f, readinessBy f f.case.asOf]

private def associationRequired (f : SelectionCommitment) (t : Tick) : Guard :=
  .all [courtSelectionAt f associationConsentId t,
    .any [associationInterimCategory f.candidate, associationEmployeeCategory f.candidate]]

def associationConsentRequired (f : SelectionCommitment) : Guard :=
  associationRequired f f.case.asOf

private def designatingAssociation (f : SelectionCommitment) : String :=
  if f.candidate.kind == .recognizedAssociation then f.candidate.id else f.candidate.associatedOrganization

private def associationConsentBy (f : SelectionCommitment) (t : Tick) : Guard :=
  f.consentOfAssociation.by f.case (designatingAssociation f) f.candidate.id associationConsentId
    "Der konkret bezeichnete Verein hat vorab der Bestellung seiner selbst oder dieser ihm zugeordneten Person zugestimmt" t

def relevantAssociationConsent (f : SelectionCommitment) : Guard :=
  .all [associationConsentRequired f, associationConsentBy f f.case.asOf]

def courtOrderAfterReadinessAndConsent (f : SelectionCommitment) (order : Appointment) : Guard :=
  .all [sameWardCase f.case order.case, .check "Bestellung betrifft denselben geregelten Kandidaten"
      (order.candidate.id == f.candidate.id && order.candidate.kind == f.candidate.kind),
    match order.pronounced.event.time with
    | some pronouncedAt =>
      .all [courtSelectionAt f readinessId pronouncedAt,
        .any [
          .all [individualCandidate f.case f.candidate readinessId, readinessBy f pronouncedAt,
            ordered f.readiness.act.event order.pronounced.event readinessId "Bereitschaft wurde vor der konkreten Bestellung erklärt",
            .any [.all [associationEmployeeCategory f.candidate, associationConsentBy f pronouncedAt,
                    ordered f.consentOfAssociation.act.event order.pronounced.event associationConsentId
                      "Vereinseinwilligung lag vor dem Bestellungsbeschluss vor"],
              .deny (candidateKind f.candidate .associationEmployee associationConsentId "Der Kandidat ist Vereinsvormund")],
            effectiveDefinitiveAppointment order f.case.asOf],
          .all [associationInterimCategory f.candidate, associationConsentBy f pronouncedAt,
            ordered f.consentOfAssociation.act.event order.pronounced.event associationConsentId
              "Einwilligung des Vereins lag vor dem vorläufigen Bestellungsbeschluss vor",
            effectiveInterimAppointment order f.case.asOf]]]
    | none => fact readinessId "Gesonderter Zeitpunkt des gerichtlichen Bestellungsbeschlusses steht fest" .unknown]

inductive OfficialTrigger where
  | ordinaryBirth | paternityContest | confidentialBirth | unknown | disputed
  deriving BEq, Repr

structure OfficeAtTrigger where
  authority : Candidate := {}
  ward : String := ""
  dossier : String := ""
  route : OfficialTrigger := .unknown
  competentAt : Option Tick := none
  deriving Repr

def officeEntitledAt (f : OfficeAtTrigger) (c : WardCase) (route : OfficialTrigger) (event : Event) (source : String) : Guard :=
  .all [(if f.authority.id.isEmpty then fact source "Örtlich zuständiges Jugendamt ist bezeichnet" .unknown
      else youthOfficeCategory f.authority source),
    named source "Ortszuständigkeitsbeleg dieses Amts gehört zu demselben Kind" c.ward f.ward,
    named source "Ortszuständigkeitsbeleg gehört zu diesem Eintrittsvorgang" c.docket f.dossier,
    fact source "Das bezeichnete Jugendamt ist für genau diese gesetzliche Eintrittsart bestimmt"
      (match f.route with
      | .unknown => .unknown | .disputed => .disputed | known => if known == route then .yes else .no),
    match event.time with
    | some t => knownTime f.competentAt t source "Ortszuständigkeit ist zum gesetzlichen Ereigniszeitpunkt bestimmt"
    | none => fact source "Datum, auf das die Ortszuständigkeit festgelegt wurde, ist bekannt" .unknown]

private def needAt (f : GuardianshipNeed) (c : WardCase) (event : Event) (source : String) : Guard :=
  .all [sameWardCase c f.case, knownTime event.time f.case.asOf source
      "Vormundschaftsbedarf ist genau zum gesetzlichen Eintrittsereignis festgestellt",
    guardianshipRequired f]

structure BirthOfficialFacts where
  case : WardCase
  birth : CaseAct := {}
  needAtBirth : GuardianshipNeed
  parentMarriageAtBirth : Evidence := .unknown
  domesticHabitualResidenceOfChildAtBirth : Evidence := .unknown
  recordedPrenatalAppointment : Option Appointment := none
  anyOtherPrenatalGuardianExcluded : Evidence := .unknown
  recordedAppointmentLegallySufficientBeforeBirth : Evidence := .unknown
  office : OfficeAtTrigger := {}
  deriving Repr

def ordinaryBirthBasis (f : BirthOfficialFacts) : Guard :=
  .all [identified f.case,
    f.birth.by f.case ordinaryBirthId "Geburt genau dieses Kindes ist eingetreten" f.case.asOf,
    needAt f.needAtBirth f.case f.birth.event ordinaryBirthId,
    absent ordinaryBirthId "Die Eltern dieses Kindes sind zum Geburtszeitpunkt miteinander verheiratet" f.parentMarriageAtBirth,
    fact ordinaryBirthId "Dieses Kind hat im Geburtszeitpunkt seinen gewöhnlichen Aufenthalt im Inland"
      f.domesticHabitualResidenceOfChildAtBirth]

def alreadyAppointedBeforeBirth (f : BirthOfficialFacts) : Guard :=
  .all [f.birth.by f.case existingGuardianId "Zeitpunkt der Geburt genau dieses Kindes ist festgestellt" f.case.asOf,
    match f.recordedPrenatalAppointment with
    | some order =>
      .all [sameWardCase f.case order.case,
        orderClass order .prenatal existingGuardianId "Die bezeichnete gerichtliche Bestellung ist vorgeburtlich",
        .check "Gerichtlicher Bestellungsbeschluss und bestellter Vormund sind genau bestimmt"
          (!order.id.isEmpty && !order.candidate.id.isEmpty),
        order.pronounced.by f.case existingGuardianId "Der bezeichnete Beschluss für dieses Kind wurde erlassen" f.case.asOf,
        ordered order.pronounced.event f.birth.event existingGuardianId "Der konkrete Bestellungsbeschluss ging der Geburt voraus",
        match f.birth.event.time with
        | some birthAt =>
          .any [
            .all [knownTime order.birthOfThisWard.event.time birthAt existingGuardianId
                "Der Geburtsbeleg des Beschlusses bezeichnet dieselbe Geburt",
              effectivePrenatalAppointment order birthAt],
            fact existingGuardianId "Rechtlich steht fest, dass genau dieser frühere Beschluss eine Bestellung im Sinne des Satzes 2 ist"
              f.recordedAppointmentLegallySufficientBeforeBirth]
        | none => fact existingGuardianId "Geburtstermin ist in beiden Zuordnungen bestimmt" .unknown]
    | none =>
      .deny (fact existingGuardianId "Vollständige Feststellung belegt, dass kein vorgeburtlich bestellter Vormund vorhanden ist"
        f.anyOtherPrenatalGuardianExcluded)]

def officialGuardianshipAtBirth (f : BirthOfficialFacts) : Guard :=
  .all [ordinaryBirthBasis f, .deny (alreadyAppointedBeforeBirth f),
    fact existingGuardianId "Weitere vorgeburtlich bestellte Vormünder für dieses Kind sind ausgeschlossen"
      f.anyOtherPrenatalGuardianExcluded]

def namedYouthOfficeAtBirth (f : BirthOfficialFacts) : Guard :=
  .all [officialGuardianshipAtBirth f,
    officeEntitledAt f.office f.case .ordinaryBirth f.birth.event ordinaryBirthId]

structure ContestOfficialFacts where
  case : WardCase
  paternityDossier : WardCase
  earlierFather : String := ""
  origin : ParentageOrigin := .unknown
  originIsPaternityOfSameChild : Evidence := .unknown
  decisionId : String := ""
  decision : AddressedAct := {}
  finality : AddressedAct := {}
  finding : ContestFacts := {}
  needAtFinality : GuardianshipNeed
  office : OfficeAtTrigger := {}
  deriving Repr

def originEligibleFor1786 (origin : ParentageOrigin) : Guard :=
  fact contestEntryId "Durch Anfechtung beseitigte Vaterschaft beruhte gerade auf § 1592 Nummer 1 oder 2"
    (match origin with
    | .marriage | .acknowledgment => .yes
    | .formerMarriageDeath | .judicial | .none => .no
    | .unknown => .unknown | .disputed => .disputed)

def paternityEffectAtFinality (f : ContestOfficialFacts) : Guard :=
  .all [identified f.case, identified f.paternityDossier,
    named contestEntryId "Abstammungs- und Vormundschaftsakte bezeichnen dasselbe Kind" f.case.ward f.paternityDossier.ward,
    originEligibleFor1786 f.origin,
    fact contestEntryId "Ursprünglicher Vaterstatus betrifft diesen Mann und dieses Kind" f.originIsPaternityOfSameChild,
    f.decision.by f.paternityDossier f.earlierFather f.decisionId contestEntryId
      "Familiengericht hat die Vaterschaft gerade dieser zuvor zugeordneten Person durch Entscheidung beseitigt" f.case.asOf,
    f.finality.by f.paternityDossier f.earlierFather f.decisionId contestEntryId
      "Rechtskraft genau der Anfechtungsentscheidung ist zu diesem Zeitpunkt eingetreten" f.case.asOf,
    ordered f.decision.act.event f.finality.act.event contestEntryId "Rechtskraft liegt nicht vor Erlass derselben Entscheidung" false,
    finalContestFinding f.finding contestEntryId]

def officialGuardianshipAtContestFinality (f : ContestOfficialFacts) : Guard :=
  .all [paternityEffectAtFinality f, needAt f.needAtFinality f.case f.finality.act.event contestEntryId]

def namedYouthOfficeAtContestFinality (f : ContestOfficialFacts) : Guard :=
  .all [officialGuardianshipAtContestFinality f,
    officeEntitledAt f.office f.case .paternityContest f.finality.act.event contestEntryId]

structure ConfidentialBirthFacts where
  case : WardCase
  birth : CaseAct := {}
  qualifiesUnderSchkg25 : Evidence := .unknown
  office : OfficeAtTrigger := {}
  deriving Repr

def officialGuardianshipAtConfidentialBirth (f : ConfidentialBirthFacts) : Guard :=
  .all [identified f.case,
    f.birth.by f.case confidentialBirthId "Geburt genau dieses Kindes ist eingetreten" f.case.asOf,
    fact confidentialBirthId "Genau diese Geburt erfüllt § 25 Absatz 1 Satz 2 Schwangerschaftskonfliktgesetz"
      f.qualifiesUnderSchkg25]

def namedYouthOfficeAtConfidentialBirth (f : ConfidentialBirthFacts) : Guard :=
  .all [officialGuardianshipAtConfidentialBirth f,
    officeEntitledAt f.office f.case .confidentialBirth f.birth.event confidentialBirthId]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt }

def willBranches (f : WillStanding) (person : String) : List (Branch String) :=
  [branch person "parental-will-nominates-this-person" [nominateId]
      "Die maßgebliche elterliche Verfügung benennt die bezeichnete Person im angegebenen Einzel- oder Gemeinschaftsumfang."
      (parentNominationFor f person) f.primary.death.act.event.time,
    branch person "parental-will-excludes-this-person" [excludeId]
      "Die maßgebliche elterliche Verfügung schließt die bezeichnete Person im angegebenen Einzel- oder Gemeinschaftsumfang aus."
      (parentExclusionFor f person) f.primary.death.act.event.time,
    branch person "prenatal-testamentary-direction-permitted" [prenatalWillId]
      "Die Verfügung kann bei den belegten Voraussetzungen schon vor der Geburt des Kindes errichtet werden."
      (.all [prenatalWillQualifies f.primary, willIncludes f.primary person prenatalWillId]) f.primary.declaration.act.event.time,
    branch person "the-later-deceased-parents-will-controls-in-conflict" [laterParentId]
      "Maßgeblich ist in diesem konkreten Testamentswiderspruch die Verfügung genau des zuletzt verstorbenen Elternteils."
      (.all [laterDeceasedParentsWill f, willIncludes f.primary person laterParentId]) f.primary.death.act.event.time]

def restrictionBranches (f : RestrictionFacts) : List (Branch String) :=
  let person := f.candidate.id
  [branch person "statutorily-incapable-person-cannot-be-appointed" [incapacityId]
      "Die geschäftsunfähige Person darf nach Absatz 1 nicht zum Vormund bestellt werden."
      (cannotAppointBecauseIncapable f),
    branch person "a-regular-restriction-applies" [ordinaryExclusionId]
      "Die natürliche Person soll in der Regel nicht zum Vormund bestellt werden."
      (ordinaryAppointmentRestriction f),
    branch person "minority-is-an-ordinary-restriction" [minorCandidateId]
      "Die ausgewählte Person ist beim geprüften Bestellungszeitpunkt minderjährig."
      (minorityOrdinaryGround f),
    branch person "court-care-or-reservation-is-an-ordinary-restriction" [careMeasureId]
      "Eine die wesentlichen Angelegenheiten erfassende Betreuung oder ein Einwilligungsvorbehalt ist für diese Person wirksam."
      (courtCareOrdinaryGround f),
    branch person "effective-testamentary-exclusion-is-an-ordinary-restriction" [parentalExclusionId]
      "Die konkret maßgebliche letztwillige Verfügung der Eltern erfasst den Ausschluss dieser Person."
      (parentalDirectionOrdinaryGround f),
    branch person "specified-facility-dependence-or-close-relation-is-an-ordinary-restriction" [facilityId]
      "Eine Abhängigkeit oder andere enge Beziehung besteht zu genau der Einrichtung, in der das Kind lebt."
      (facilityOrdinaryGround f)]

def bypassBranches (f : BypassFacts) : List (Branch String) :=
  let person := f.restrictions.candidate.id
  [branch person "may-pass-over-nominee" [passOverId]
      "Für das Übergehen der benannten Person liegt eine zugeordnete Zustimmung oder ein gesetzlicher Übergehensgrund vor."
      (mayBePassedOver f),
    branch person "may-pass-over-on-matching-consent" [passOverId]
      "Die benannte Person hat dem Übergehen in dieser Auswahl wirksam zugestimmt."
      (agreedToBePassedOver f) f.consentToBePassedOver.act.event.time,
    branch person "may-pass-over-without-consent-on-statutory-ground" [passOverId]
      "Ein gesetzlicher Grund gestattet das Übergehen dieser benannten Person unabhängig von ihrer Zustimmung."
      (groundsForBypassWithoutConsent f),
    branch person "restriction-under-1784-justifies-bypass" [disabilityGroundId]
      "Ausschluss nach § 1784 trägt in diesem Fall das Übergehen."
      (disabilityGround f),
    branch person "appointing-nominee-would-harm-wards-welfare" [welfareGroundId]
      "Die konkrete Bestellung der benannten Person stünde dem Wohl des Kindes entgegen."
      (welfareGround f),
    branch person "ward-of-fourteen-objected-to-this-nominee" [appointmentObjectionId]
      "Das mindestens vierzehnjährige Kind hat in diesem Auswahlverfahren der Bestellung dieser Person widersprochen."
      (appointmentObjectionGround f) f.wardsObjection.act.event.time,
    branch person "nominee-legally-or-factually-prevented" [inhibitionGroundId]
      "Die benannte Person ist aus rechtlichen oder tatsächlichen Gründen an der Übernahme gehindert."
      (individualImpedimentGround f),
    branch person "nominee-failed-to-declare-ready-within-four-weeks" [noReadinessId]
      "Nach wirksamer gerichtlicher Aufforderung ist das Ausbleiben einer rechtzeitigen Bereitschaft bis zum belegten Fristablauf festgestellt."
      (fourWeekGround f) f.demand.deadline.firstExcluded]

def replacementBranches (f : ReplacementFacts) : List (Branch String) :=
  [branch f.candidate "temporarily-prevented-nominee-must-be-appointed-instead" [replacementId]
      "Die Voraussetzungen für die beantragte gerichtliche Bestellung des zuvor vorübergehend verhinderten Benannten anstelle des bisherigen Vormunds sind gestützt."
      (replacementAppointmentRequired f),
    branch f.candidate "replacement-application-filed-within-six-months" [replacementDeadlineId]
      "Der zugeordnete Ersetzungsantrag wurde innerhalb der rechtlich bestimmten Sechsmonatsfrist ab der konkreten bisherigen Bestellung gestellt."
      (replacementRequestFiledWithinSixMonths f) f.replacementRequest.act.event.time,
    branch f.incumbent.candidate.id "dismissing-incumbent-does-not-oppose-welfare" [replacementWelfareId]
      "Die Entlassung des bezeichneten bisherigen Vormunds widerspricht dem belegten Kindeswohlmaßstab nicht."
      (replacingIncumbentWelfareCondition f),
    branch f.incumbent.candidate.id "ward-raised-no-qualifying-dismissal-objection" [dismissalObjectionId]
      "Die Alters- oder Aktenlage trägt das Fehlen eines gesetzlichen Widerspruchshindernisses gegen die bezeichnete Entlassung."
      (noQualifyingDismissalObjection f)]

def commitmentBranches (f : SelectionCommitment) (order : Option Appointment := none) : List (Branch String) :=
  let person := f.candidate.id
  [branch person "reasonable-selection-imposes-duty-to-accept" [obligationId]
      "Die vom Familiengericht ausgewählte natürliche Person ist bei konkret zumutbarer Übernahme zur Übernahme verpflichtet."
      (reasonableDutyToAccept f),
    branch person "prior-readiness-must-be-declared" [readinessId]
      "Für die gerichtliche Bestellung der ausgewählten natürlichen Person ist ihre vorherige Bereitschaftserklärung erforderlich."
      (readinessRequirementApplies f),
    branch person "chosen-person-declared-readiness" [readinessId]
      "Die konkret ausgewählte Person hat ihre Bereitschaft im bezeichneten Auswahlverfahren erklärt."
      (selectedPersonDeclaredReadiness f) f.readiness.act.event.time,
    branch person "association-consent-mandatory" [associationConsentId]
      "Die Bestellung dieses Vereins oder dieses Vereinsvormunds setzt die Einwilligung des konkret zugeordneten Vereins voraus."
      (associationConsentRequired f),
    branch person "proper-association-consented-in-scope" [associationConsentId]
      "Der zugeordnete Verein hat der Bestellung seiner selbst oder dieser konkreten Person wirksam zugestimmt."
      (relevantAssociationConsent f) f.consentOfAssociation.act.event.time] ++
    match order with
    | none => []
    | some a =>
      let sources := match f.candidate.kind with
        | .associationEmployee => [readinessId, associationConsentId]
        | .recognizedAssociation => [associationConsentId]
        | _ => [readinessId]
      [branch person "separate-court-appointment-after-declarations" sources
        "Die gesondert belegte gerichtliche Bestellung ist nach den hier einschlägigen vorherigen Erklärungen wirksam geworden."
        (courtOrderAfterReadinessAndConsent f a) (definitiveEffectTime a)]

def birthOfficialBranches (f : BirthOfficialFacts) : List (Branch String) :=
  [branch f.case.ward "ordinary-birth-conditions-before-exception" [ordinaryBirthId]
      "Geburt, Vormundschaftsbedarf, fehlende Ehe der Eltern und gewöhnlicher Aufenthalt im Inland sind gestützt. Eine vorgeburtliche Bestellung ist getrennt zu prüfen."
      (ordinaryBirthBasis f) f.birth.event.time,
    branch f.case.ward "valid-prenatal-appointment-prevents-ordinary-automatic-entry" [existingGuardianId]
      "Für dieses Kind ist vor der Geburt bereits ein Vormund bestellt. Der Geburtstatbestand aus Satz 1 führt deshalb nicht zur Amtsvormundschaft."
      (.all [ordinaryBirthBasis f, alreadyAppointedBeforeBirth f]) f.birth.event.time,
    branch f.case.ward "youth-office-enters-by-operation-of-law-at-birth" [ordinaryBirthId, existingGuardianId]
      "Mit Geburt des Kindes tritt die gesetzliche Amtsvormundschaft nach Satz 1 ein."
      (officialGuardianshipAtBirth f) f.birth.event.time,
    branch f.office.authority.id "named-youth-office-enters-by-law-at-birth" [ordinaryBirthId]
      "Das für diesen gesetzlichen Eintritt und Zeitpunkt örtlich bestimmte Jugendamt ist Vormund geworden."
      (namedYouthOfficeAtBirth f) f.birth.event.time]

def contestOfficialBranches (f : ContestOfficialFacts) : List (Branch String) :=
  [branch f.case.ward "youth-office-enters-at-paternity-challenge-finality" [contestEntryId]
      "Bei dem zu diesem Zeitpunkt bestehenden Bedarf tritt Amtsvormundschaft mit Rechtskraft der bezeichneten Anfechtungsentscheidung ein."
      (officialGuardianshipAtContestFinality f) f.finality.act.event.time,
    branch f.office.authority.id "named-youth-office-at-challenge-finality" [contestEntryId]
      "Das bei Rechtskraft für diesen gesetzlichen Eintritt örtlich zuständige Jugendamt ist Vormund geworden."
      (namedYouthOfficeAtContestFinality f) f.finality.act.event.time]

def confidentialOfficialBranches (f : ConfidentialBirthFacts) : List (Branch String) :=
  [branch f.case.ward "youth-office-enters-by-law-at-confidential-birth" [confidentialBirthId]
      "Bei dieser rechtlich festgestellten vertraulichen Geburt tritt die gesetzliche Amtsvormundschaft unmittelbar mit der Geburt ein."
      (officialGuardianshipAtConfidentialBirth f) f.birth.event.time,
    branch f.office.authority.id "named-youth-office-at-confidential-birth" [confidentialBirthId]
      "Das für den Geburtsort zuständige, für diesen Eintritt bestätigte Jugendamt ist Vormund geworden."
      (namedYouthOfficeAtConfidentialBirth f) f.birth.event.time]

private def ward : WardCase := ⟨"Fam-104", "K", 60⟩
private def caseActIn (c : WardCase) (t : Tick) : CaseAct := ⟨c.docket, c.ward, Event.known t, .yes⟩
private def caseAct (t : Tick) : CaseAct := caseActIn ward t

private def addressedIn (c : WardCase) (actor target : String) (t : Tick) : AddressedAct :=
  ⟨actor, target, caseActIn c t⟩

private def act (actor target : String) (t : Tick) : AddressedAct := addressedIn ward actor target t

private def noAct (actor target : String) : AddressedAct :=
  ⟨actor, target, ⟨ward.docket, ward.ward, { occurred := .no }, .no⟩⟩

private def widowWill : ParentWill := {
  case := ward, id := "Test-A", parent := "A", direction := .nomination, subjects := .individual "V", firstNaturalPerson := .yes,
  declaration := act "A" "Test-A" 20, death := act "A" "A" 24, childBirth := caseAct 10,
  stageAtDeclaration := .afterBirth, isParentOrWouldBeForThisChild := .yes,
  dispositionValidAndStandingAtDeath := .yes, hadPersonalCustodyAtDeath := .yes, hadPropertyCustodyAtDeath := .yes }

private def laterExclusion : ParentWill := {
  widowWill with
  id := "Test-B", parent := "B", direction := .exclusion,
  declaration := act "B" "Test-B" 17, death := act "B" "B" 35 }

private def nominated : WillStanding := { primary := widowWill, competingValidContradiction := .no }

private def decisiveExclusion : WillStanding := { primary := laterExclusion, opposing := some widowWill }

private def prenatalWill : ParentWill := {
  widowWill with
  declaration := act "A" "Test-A" 4, death := act "A" "A" 8, stageAtDeclaration := .beforeBirth,
  hadPersonalCustodyAtDeath := .no, hadPropertyCustodyAtDeath := .no,
  wouldHavePersonalCustodyIfBornBeforeDeath := .yes, wouldHavePropertyCustodyIfBornBeforeDeath := .yes }

private def volunteer : Candidate := {
  id := "V", kind := .volunteer, naturalPerson := .yes, actingVoluntarily := .yes }

private def professional : Candidate := {
  id := "P", kind := .selfEmployed, naturalPerson := .yes, selfEmployedProfessional := .yes }

private def staff : Candidate := {
  id := "M", kind := .associationEmployee, naturalPerson := .yes, associatedOrganization := "Verein",
  recognizedBySupraLocalYouthAuthority := .yes, isEmployeeOfThisOrganization := .yes, worksExclusivelyOrPartlyAsGuardian := .yes }

private def association : Candidate := {
  id := "Verein", kind := .recognizedAssociation, recognizedBySupraLocalYouthAuthority := .yes }

private def youth : Candidate := { id := "Jugendamt A", kind := .youthOffice, competentYouthOffice := .yes }

private def noRestrictions : RestrictionFacts := {
  case := ward, candidate := volunteer, capacity := .capable, completedAge := some 32,
  courtCare := ⟨"V", .no, .no, .no⟩, noEffectiveParentalExclusion := .yes,
  facility := ⟨"Heim H", "Heim H", .no, .no, .no⟩, departuresFromOrdinaryRestrictionJustified := .no }

private def minorCandidate : RestrictionFacts := { noRestrictions with completedAge := some 17, capacity := .limited }

private def ordinaryFacilityGround : RestrictionFacts :=
  { noRestrictions with facility := ⟨"Heim H", "Heim H", .yes, .no, .yes⟩ }

private def ordinaryCourtCareGround : RestrictionFacts :=
  { noRestrictions with courtCare := ⟨"V", .yes, .yes, .no⟩ }

private def ordinaryReservationGround : RestrictionFacts :=
  { noRestrictions with courtCare := ⟨"V", .no, .no, .yes⟩ }

private def officialWindow (start cutoff : Tick) : LegalLimit := ⟨some start, some cutoff, .yes⟩

private def courtDemand : DemandForReadiness := {
  requestId := "Aufruf-V", request := act "V" "Aufruf-V" 26,
  deadline := officialWindow 26 48, earliestReadiness := .noneVerified, selectionId := "Auswahl-V" }

private def bypassFacts : BypassFacts := {
  nominated, restrictions := noRestrictions, selectionId := "Auswahl-V",
  consentToBePassedOver := noAct "V" "Auswahl-V", appointmentContraryToWelfare := .no, completedWardAgeAtReview := some 14,
  wardsObjection := noAct "K" "V", wardsObjectionSelection := "Auswahl-V",
  impededForLegalReasons := .no, impededForFactualReasons := .no, demand := courtDemand }

private def approvedOrder (id : String) (c : Candidate) (kind : OrderKind) (made announced : Tick) : Appointment := {
  case := ward, candidate := c, id, kind, pronounced := caseAct made, legallyIssuedInThisFormAndScope := .yes,
  notificationMode := .announcementToGuardian, notice := caseAct announced,
  noticeConcernsThisDecision := .yes, noticeDecision := id, noticeRecipient := c.id }

private def incumbent : Appointment := approvedOrder "V-P" professional .regular 30 32

private def replacement : ReplacementFacts := {
  nominated, candidate := "V", incumbent, bypass := act "V" "V-P" 30,
  bypassGround := .temporaryLegalOrActualImpediment, initialImpedimentRemedied := .yes,
  replacementRequest := act "V" "V-P" 50, incumbentFristAppointment := caseAct 32, incumbentFristAppointmentId := "V-P",
  deadline := officialWindow 32 52, removingIncumbentContraryToWelfare := .no, completedWardAgeAtReview := some 14,
  dismissalObjection := noAct "K" "V-P", dismissalObjectionHistoryComplete := .yes }

private def volunteerCommitment : SelectionCommitment := {
  case := ward, candidate := volunteer, selectionId := "Auswahl-V", selected := act "V" "Auswahl-V" 21,
  familyCircumstancesConsidered := .yes, professionalCircumstancesConsidered := .yes, otherCircumstancesConsidered := .yes,
  takingOfficeIsReasonable := .yes, readiness := act "V" "Auswahl-V" 22 }

private def employeeCommitment : SelectionCommitment := {
  volunteerCommitment with
  candidate := staff, selectionId := "Auswahl-M", selected := act "M" "Auswahl-M" 21,
  readiness := act "M" "Auswahl-M" 22, consentOfAssociation := act "Verein" "M" 23 }

private def associationCommitment : SelectionCommitment := {
  volunteerCommitment with
  candidate := association, selectionId := "Auswahl-Verein", selected := act "Verein" "Auswahl-Verein" 21,
  consentOfAssociation := act "Verein" "Verein" 23 }

private def need (t : Tick) : GuardianshipNeed := {
  case := { ward with asOf := t }, bornMinor := .yes, parentalCustodyExists := .no, priorToBirthAtReview := .no }

private def youthFor (route : OfficialTrigger) (t : Tick) : OfficeAtTrigger :=
  ⟨youth, ward.ward, ward.docket, route, some t⟩

private def born : BirthOfficialFacts := {
  case := ward, birth := caseAct 10, needAtBirth := need 10, parentMarriageAtBirth := .no,
  domesticHabitualResidenceOfChildAtBirth := .yes, anyOtherPrenatalGuardianExcluded := .yes,
  office := youthFor .ordinaryBirth 10 }

private def prenatalOrder : Appointment :=
  { approvedOrder "V-V" volunteer .prenatal 4 6 with birthOfThisWard := caseAct 10 }

private def paternityDossier : WardCase := ⟨"Abst-55", ward.ward, ward.asOf⟩

private def contest : ContestOfficialFacts := {
  case := ward, paternityDossier, earlierFather := "C", origin := .acknowledgment, originIsPaternityOfSameChild := .yes,
  decisionId := "Vaterschaft-1", decision := addressedIn paternityDossier "C" "Vaterschaft-1" 40,
  finality := addressedIn paternityDossier "C" "Vaterschaft-1" 43,
  finding := ⟨.yes, .yes, .yes⟩, needAtFinality := need 43, office := youthFor .paternityContest 43 }

private def confidential : ConfidentialBirthFacts := {
  case := ward, birth := caseAct 10, qualifiesUnderSchkg25 := .yes, office := youthFor .confidentialBirth 10 }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) :=
  inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem testamentaryAuthorityDependsOnChildAndBothCustodyBranches :
    yes (parentNominationFor nominated "V") ∧ no (parentNominationFor nominated "W") ∧
    no (parentNominationFor { nominated with primary := { widowWill with hadPropertyCustodyAtDeath := .no } } "V") ∧
    yes (prenatalWillQualifies prenatalWill) ∧
    yes (parentNominationFor { nominated with primary := prenatalWill } "V") ∧
    no (prenatalWillQualifies { prenatalWill with wouldHavePropertyCustodyIfBornBeforeDeath := .no }) ∧
    openBy (prenatalWillQualifies { prenatalWill with childBirth := caseAct 3 }) ∧
    yes (parentNominationFor { nominated with primary := {
      widowWill with subjects := .spouses "V" "E", secondNaturalPerson := .yes, designatedCoupleLegallyMarried := .yes } } "E") := by decide

theorem preferenceUsesWhichParentDiedLastAndKeepsUnresolvedSequenceOpen :
    yes (laterDeceasedParentsWill decisiveExclusion) ∧ yes (parentExclusionFor decisiveExclusion "V") ∧
    no (parentNominationFor { primary := widowWill, opposing := some laterExclusion } "V") ∧
    openBy (parentExclusionFor { decisiveExclusion with primary := { laterExclusion with death := act "B" "B" 24 } } "V") ∧
    openBy (parentExclusionFor { decisiveExclusion with competingValidContradiction := .no } "V") ∧
    no (laterDeceasedParentsWill { decisiveExclusion with competingValidContradiction := .yes, opposing := some {
      widowWill with case := { ward with ward := "Anderes Kind" } } }) := by decide

theorem soleIncapacityGoesBeyondTheOrdinaryRestrictions :
    no (cannotAppointBecauseIncapable minorCandidate) ∧ yes (minorityOrdinaryGround minorCandidate) ∧
    yes (ordinaryAppointmentRestriction minorCandidate) ∧
    no (disqualificationGroundForBypass { minorCandidate with departuresFromOrdinaryRestrictionJustified := .yes }) ∧
    openBy (disqualificationGroundForBypass { minorCandidate with departuresFromOrdinaryRestrictionJustified := .unknown }) ∧
    yes (disqualificationGroundForBypass { minorCandidate with capacity := .incapable, departuresFromOrdinaryRestrictionJustified := .yes }) ∧
    yes (courtCareOrdinaryGround ordinaryCourtCareGround) ∧ yes (courtCareOrdinaryGround ordinaryReservationGround) ∧
    no (courtCareOrdinaryGround { ordinaryCourtCareGround with courtCare := ⟨"V", .yes, .no, .no⟩ }) ∧
    yes (parentalDirectionOrdinaryGround { noRestrictions with exclusion := some decisiveExclusion }) ∧
    yes (facilityOrdinaryGround ordinaryFacilityGround) ∧
    no (facilityOrdinaryGround { ordinaryFacilityGround with facility := ⟨"Heim H", "Heim G", .yes, .no, .yes⟩ }) := by decide

theorem passOverBranchesReachActualNomineeAndQualifiedObjection :
    yes (mayBePassedOver bypassFacts) ∧ yes (fourWeekGround bypassFacts) ∧
    yes (agreedToBePassedOver { bypassFacts with consentToBePassedOver := act "V" "Auswahl-V" 27 }) ∧
    no (agreedToBePassedOver { bypassFacts with consentToBePassedOver := act "P" "Auswahl-V" 27 }) ∧
    yes (disabilityGround { bypassFacts with restrictions := minorCandidate }) ∧
    yes (welfareGround { bypassFacts with appointmentContraryToWelfare := .yes }) ∧
    yes (individualImpedimentGround { bypassFacts with impededForLegalReasons := .yes }) ∧
    yes (individualImpedimentGround { bypassFacts with impededForFactualReasons := .yes }) ∧
    yes (appointmentObjectionGround { bypassFacts with wardsObjection := act "K" "V" 28 }) ∧
    no (appointmentObjectionGround { bypassFacts with wardsObjection := act "K" "V" 28, completedWardAgeAtReview := some 13 }) ∧
    no (appointmentObjectionGround { bypassFacts with wardsObjection := act "K" "P" 28 }) := by decide

theorem fourWeekLimitRequiresAffirmativeEvidenceOfNoTimelyReadiness :
    yes (noReadinessAfterFourWeeks courtDemand ward "V") ∧
    no (fourWeekGround { bypassFacts with demand := { courtDemand with selectionId := "Andere Auswahl für V" } }) ∧
    no (noReadinessAfterFourWeeks courtDemand { ward with asOf := 47 } "V") ∧
    openBy (noReadinessAfterFourWeeks { courtDemand with earliestReadiness := .unknown } ward "V") ∧
    openBy (noReadinessAfterFourWeeks { courtDemand with deadline := officialWindow 25 48 } ward "V") ∧
    no (noReadinessAfterFourWeeks { courtDemand with request := act "P" "Aufruf-V" 26 } ward "V") ∧
    yes (readinessWithinFourWeeks { courtDemand with earliestReadiness := .submitted (act "V" "Aufruf-V" 47) .yes } ward "V") ∧
    no (noReadinessAfterFourWeeks { courtDemand with earliestReadiness := .submitted (act "V" "Aufruf-V" 47) .yes } ward "V") ∧
    yes (noReadinessAfterFourWeeks { courtDemand with earliestReadiness := .submitted (act "V" "Aufruf-V" 48) .yes } ward "V") := by decide

theorem replacementBindsEarlierBypassOfficeTimeAndChildObjection :
    yes (replacementAppointmentRequired replacement) ∧
    no (replacementAppointmentRequired { replacement with bypassGround := .other }) ∧
    no (replacementAppointmentRequired { replacement with replacementRequest := act "V" "V-P" 52 }) ∧
    no (replacementAppointmentRequired { replacement with removingIncumbentContraryToWelfare := .yes }) ∧
    no (replacementAppointmentRequired { replacement with dismissalObjection := act "K" "V-P" 51 }) ∧
    yes (replacementAppointmentRequired { replacement with
      dismissalObjection := act "K" "V-P" 51, completedWardAgeAtReview := some 13 }) ∧
    openBy (replacementAppointmentRequired { replacement with
      dismissalObjection := act "K" "V-V" 51, dismissalObjectionHistoryComplete := .unknown }) ∧
    no (replacementAppointmentRequired { replacement with incumbentFristAppointmentId := "Andere Bestellung" }) := by decide

theorem dutyReadinessConsentAndActualAppointmentAreDifferent :
    yes (reasonableDutyToAccept volunteerCommitment) ∧
    no (reasonableDutyToAccept { volunteerCommitment with takingOfficeIsReasonable := .no }) ∧
    yes (readinessRequirementApplies { volunteerCommitment with readiness := noAct "V" "Auswahl-V" }) ∧
    no (selectedPersonDeclaredReadiness { volunteerCommitment with readiness := noAct "V" "Auswahl-V" }) ∧
    yes (selectedPersonDeclaredReadiness volunteerCommitment) ∧
    yes (relevantAssociationConsent employeeCommitment) ∧ yes (relevantAssociationConsent associationCommitment) ∧
    no (relevantAssociationConsent { employeeCommitment with consentOfAssociation := act "Fremder Verein" "M" 23 }) ∧
    yes (courtOrderAfterReadinessAndConsent employeeCommitment (approvedOrder "V-M" staff .regular 30 31)) ∧
    yes (courtOrderAfterReadinessAndConsent associationCommitment (approvedOrder "V-Verein" association .interim 30 31)) ∧
    openBy (courtOrderAfterReadinessAndConsent { employeeCommitment with consentOfAssociation := act "Verein" "M" 30 }
      (approvedOrder "V-M" staff .regular 30 31)) := by decide

theorem automaticOrdinaryBirthEntryUsesSameChildEventAndException :
    yes (ordinaryBirthBasis born) ∧ yes (officialGuardianshipAtBirth born) ∧
    yes (namedYouthOfficeAtBirth born) ∧
    yes (officialGuardianshipAtBirth { born with office := {} }) ∧ openBy (namedYouthOfficeAtBirth { born with office := {} }) ∧
    no (officialGuardianshipAtBirth { born with parentMarriageAtBirth := .yes }) ∧
    no (officialGuardianshipAtBirth { born with domesticHabitualResidenceOfChildAtBirth := .no }) ∧
    openBy (officialGuardianshipAtBirth { born with anyOtherPrenatalGuardianExcluded := .unknown }) ∧
    yes (alreadyAppointedBeforeBirth { born with recordedPrenatalAppointment := some prenatalOrder }) ∧
    no (officialGuardianshipAtBirth { born with recordedPrenatalAppointment := some prenatalOrder }) ∧
    yes (officialGuardianshipAtBirth { born with recordedPrenatalAppointment := some {
      prenatalOrder with case := { ward with ward := "Anderes Kind" } } }) := by decide

theorem paternityContestTitleUsesFinalityAndOnlyTwoPaternityOrigins :
    yes (officialGuardianshipAtContestFinality contest) ∧ yes (namedYouthOfficeAtContestFinality contest) ∧
    yes (officialGuardianshipAtContestFinality { contest with origin := .marriage }) ∧
    no (officialGuardianshipAtContestFinality { contest with origin := .formerMarriageDeath }) ∧
    no (officialGuardianshipAtContestFinality { contest with origin := .judicial }) ∧
    no (officialGuardianshipAtContestFinality { contest with case := { ward with asOf := 42 } }) ∧
    no (officialGuardianshipAtContestFinality { contest with finality := addressedIn paternityDossier "C" "Anderer Beschluss" 43 }) ∧
    no (officialGuardianshipAtContestFinality { contest with needAtFinality := need 10 }) ∧
    openBy (paternityEffectAtFinality { contest with finality := addressedIn paternityDossier "C" "Vaterschaft-1" 39 }) := by decide

theorem confidentialBirthUsesItsOwnConditionsAndCompetenceAtBirth :
    yes (officialGuardianshipAtConfidentialBirth confidential) ∧ yes (namedYouthOfficeAtConfidentialBirth confidential) ∧
    no (officialGuardianshipAtConfidentialBirth { confidential with qualifiesUnderSchkg25 := .no }) ∧
    openBy (officialGuardianshipAtConfidentialBirth { confidential with qualifiesUnderSchkg25 := .unknown }) ∧
    yes (officialGuardianshipAtConfidentialBirth { confidential with office := youthFor .ordinaryBirth 10 }) ∧
    no (namedYouthOfficeAtConfidentialBirth { confidential with office := youthFor .ordinaryBirth 10 }) ∧
    no (namedYouthOfficeAtConfidentialBirth { confidential with office := youthFor .confidentialBirth 11 }) := by decide

private def demo (id description : String) (asOf : Tick) (findings : List (Branch String)) : PackageCase :=
  { id := "VORMUNDWAHL-" ++ id, description, findings, asOf := some asOf }

def cases : List PackageCase := [
  demo "WILL-NOMINATION" "A errichtet die Verfügung über V t20 und stirbt t24. Zu diesem Zeitpunkt hat A Personen- und Vermögenssorge für K." 60
    (willBranches nominated "V"),
  demo "WILL-PARTIAL-CUSTODY" "A hat beim Tod nur die Personensorge. Vermögenssorge fehlt ausdrücklich." 60
    (willBranches { nominated with primary := { widowWill with hadPropertyCustodyAtDeath := .no } } "V"),
  demo "WILL-SPOUSES" "A benennt beide Ehegatten V und E gemeinsam. Natürliche Personen, Ehe und beide Sorgebereiche sind belegt." 60
    (willBranches { nominated with primary := {
      widowWill with subjects := .spouses "V" "E", secondNaturalPerson := .yes, designatedCoupleLegallyMarried := .yes } } "E"),
  demo "WILL-PRENATAL" "Errichtung t4, Tod t8, Geburt t10. A hätte bei einer Geburt vor dem Tod beide Sorgebereiche gehabt." 60
    (willBranches { nominated with primary := prenatalWill } "V"),
  demo "WILL-PRENATAL-HYPOTHETICAL-OPEN" "Vor Geburt erklärte Verfügung. Nur die hypothetische Personensorge bei früherer Geburt ist festgestellt." 60
    (willBranches { nominated with primary := { prenatalWill with wouldHavePropertyCustodyIfBornBeforeDeath := .unknown } } "V"),
  demo "WILL-EXCLUSION-LATER-DEATH" "A benennt V und stirbt t24. B hat die ältere Verfügung zum Ausschluss von V errichtet, stirbt aber erst t35." 60
    (willBranches decisiveExclusion "V"),
  demo "WILL-NOMINATION-EARLIER-DEATH" "Die Benennung des früher verstorbenen A weicht dem Ausschluss desselben V durch den später verstorbenen B." 60
    (willBranches { primary := widowWill, opposing := some laterExclusion } "V"),
  demo "WILL-SAME-DEATH-MARKER" "Entgegengesetzte Verfügungen derselben Eltern zu V. Beide Todeszeitpunkte fallen in t24. Ihre Reihenfolge ist offen." 60
    (willBranches { decisiveExclusion with primary := { laterExclusion with death := act "B" "B" 24 } } "V"),
  demo "WILL-CONTRADICTION-DISPUTED" "Ausdrücklich entgegengesetzte, wirksame Verfügungen zu V. Ein weiterer Aktenvermerk bestreitet den Widerspruch." 60
    (willBranches { decisiveExclusion with competingValidContradiction := .no } "V"),
  demo "RESTRICTION-INCAPABLE" "V ist rechtlich geschäftsunfähig. Weitere gewöhnliche Ausschlussgründe sind für diesen Befund entbehrlich." 60
    (restrictionBranches { noRestrictions with capacity := .incapable }),
  demo "RESTRICTION-MINOR" "V ist siebzehn und beschränkt geschäftsfähig." 60
    (restrictionBranches minorCandidate),
  demo "RESTRICTION-WESENTLICHE-BETREUUNG" "Die wirksame Betreuung von V erstreckt sich auf die für genau diese Vormundschaft wesentlichen Aufgaben." 60
    (restrictionBranches ordinaryCourtCareGround),
  demo "RESTRICTION-BETREUUNG-ANDERE-SACHEN" "Die Betreuung ist wirksam, ihr Umfang erfasst aber keine wesentlichen Vormundschaftsangelegenheiten. Kein Vorbehalt ist angeordnet." 60
    (restrictionBranches { ordinaryCourtCareGround with courtCare := ⟨"V", .yes, .no, .no⟩ }),
  demo "RESTRICTION-CONSENT-RESERVATION" "Für V besteht ein rechtswirksamer Einwilligungsvorbehalt nach § 1825 BGB." 60
    (restrictionBranches ordinaryReservationGround),
  demo "RESTRICTION-PARENTAL-EXCLUSION" "B hat V wirksam von der Vormundschaft für K ausgeschlossen." 60
    (restrictionBranches { noRestrictions with exclusion := some decisiveExclusion }),
  demo "RESTRICTION-CLOSE-FACILITY" "K lebt im Heim H. Eine enge Beziehung von V besteht zu genau dieser Einrichtung." 60
    (restrictionBranches ordinaryFacilityGround),
  demo "RESTRICTION-DIFFERENT-FACILITY" "K lebt im Heim H. Abhängigkeit von V ist nur gegenüber Heim G festgestellt." 60
    (restrictionBranches { ordinaryFacilityGround with facility := ⟨"Heim H", "Heim G", .yes, .yes, .no⟩ }),
  demo "BYPASS-CONSENT" "V ist testamentarisch benannt und erklärt t27 seine Zustimmung zum Übergehen in dieser Auswahl." 60
    (bypassBranches { bypassFacts with
      consentToBePassedOver := act "V" "Auswahl-V" 27, demand := {} }),
  demo "BYPASS-1784" "V ist siebzehn. Die Akte bestätigt, dass ein gesetzlicher Anlass zum Abweichen von der Sollregel fehlt." 60
    (bypassBranches { bypassFacts with restrictions := minorCandidate, demand := {} }),
  demo "BYPASS-1784-EXCEPTION" "V ist siebzehn. Eine im Fall rechtlich begründete Ausnahme von der Sollregel ist belegt." 60
    (bypassBranches { bypassFacts with
      restrictions := { minorCandidate with departuresFromOrdinaryRestrictionJustified := .yes }, demand := {} }),
  demo "BYPASS-WELFARE" "Die Bestellung von V würde dem Kindeswohl entgegenstehen. Die gesetzliche Kindeswohlwertung ist als Fallbefund gesetzt." 60
    (bypassBranches { bypassFacts with appointmentContraryToWelfare := .yes, demand := {} }),
  demo "BYPASS-OBJECTION-14" "K widerspricht mit vierzehn Jahren in der bezeichneten Auswahl gerade der Bestellung von V." 60
    (bypassBranches { bypassFacts with wardsObjection := act "K" "V" 28, demand := {} }),
  demo "BYPASS-OBJECTION-13" "Der ausdrückliche Widerspruch von K betrifft V. K ist bei der Auswahl erst dreizehn." 60
    (bypassBranches { bypassFacts with wardsObjection := act "K" "V" 28, completedWardAgeAtReview := some 13, demand := {} }),
  demo "BYPASS-OBJECTION-OTHER-CANDIDATE" "Der vierzehnjährige K widerspricht in derselben Akte der Bestellung von P. Geprüft ist die Bestellung von V." 60
    (bypassBranches { bypassFacts with wardsObjection := act "K" "P" 28, demand := {} }),
  demo "BYPASS-LEGAL-IMPEDIMENT" "Ein bezeichneter rechtlicher Grund hindert V an der Übernahme." 60
    (bypassBranches { bypassFacts with impededForLegalReasons := .yes, demand := {} }),
  demo "BYPASS-FACTUAL-IMPEDIMENT" "Die Übernahme durch V ist tatsächlich vorübergehend unmöglich. Die Feststellung ist fallbezogen vorgegeben." 60
    (bypassBranches { bypassFacts with impededForFactualReasons := .yes, demand := {} }),
  demo "BYPASS-FOUR-WEEKS-NONE" "Gerichtliche Aufforderung an V t26. Ab der rechtlich bestimmten Grenze t48 belegt die vollständige Akte das Ausbleiben einer rechtzeitigen Bereitschaft." 60
    (bypassBranches bypassFacts),
  demo "BYPASS-FOUR-WEEKS-UNKNOWN" "Die zu V gehörige Aufforderung und ihr Fristablauf sind belegt. Zur früheren Bereitschaftserklärung bleibt die Akte unvollständig." 60
    (bypassBranches { bypassFacts with demand := { courtDemand with earliestReadiness := .unknown } }),
  demo "BYPASS-FOUR-WEEKS-WRONG-SELECTION" "Die Aufforderung und die versäumte Frist stammen aus derselben Akte, gehören aber zu einer früheren anderen Auswahl für V." 60
    (bypassBranches { bypassFacts with demand := { courtDemand with selectionId := "Andere Auswahl für V" } }),
  demo "BYPASS-FOUR-WEEKS-IN-TIME" "V hat t47 die früheste einschlägige Erklärung abgegeben, unmittelbar vor der rechtlich ersten ausgeschlossenen Marke t48." 60
    (bypassBranches { bypassFacts with demand := {
      courtDemand with earliestReadiness := .submitted (act "V" "Aufruf-V" 47) .yes } }),
  demo "BYPASS-FOUR-WEEKS-LATE" "V hat t48 die erste einschlägige Erklärung abgegeben. t48 ist die rechtlich erste ausgeschlossene Marke." 60
    (bypassBranches { bypassFacts with demand := {
      courtDemand with earliestReadiness := .submitted (act "V" "Aufruf-V" 48) .yes } }),
  demo "REPLACEMENT-QUALIFIED" "V wurde wegen vorübergehender Verhinderung t30 übergangen. Die Bestellung von P ist t32 wirksam. V beantragt nach Entfallen des Hindernisses t50 seine Bestellung. Die vollständige Akte belegt keinen Widerspruch." 60
    (replacementBranches replacement),
  demo "REPLACEMENT-OTHER-GROUND" "Die Frist wäre eingehalten. V wurde aufgrund eines anderen gesetzlichen Grundes übergangen." 60
    (replacementBranches { replacement with bypassGround := .other }),
  demo "REPLACEMENT-DEADLINE" "V beantragt die Bestellung t52. t52 ist die rechtlich erste ausgeschlossene Markierung für den konkreten Beschluss." 60
    (replacementBranches { replacement with replacementRequest := act "V" "V-P" 52 }),
  demo "REPLACEMENT-WELFARE" "Die Entlassung des bisherigen Vormunds P stünde dem Wohl von K entgegen." 60
    (replacementBranches { replacement with removingIncumbentContraryToWelfare := .yes }),
  demo "REPLACEMENT-OBJECTION" "Der vierzehnjährige K widerspricht gerade der Entlassung des bisherigen Vormunds aus dem bezeichneten Beschluss." 60
    (replacementBranches { replacement with dismissalObjection := act "K" "V-P" 51 }),
  demo "REPLACEMENT-OBJECTION-OTHER-ORDER-OPEN" "Der vierzehnjährige K widerspricht einer anderen Vormundsentlassung. Zu der hier geprüften Entlassung bleibt die Akte unvollständig." 60
    (replacementBranches { replacement with
      dismissalObjection := act "K" "V-V" 51, dismissalObjectionHistoryComplete := .unknown }),
  demo "REPLACEMENT-OBJECTION-13" "K widerspricht der Entlassung von P und ist dreizehn. Der Kindeswohlbefund zur Entlassung bleibt unabhängig belegt." 60
    (replacementBranches { replacement with dismissalObjection := act "K" "V-P" 51, completedWardAgeAtReview := some 13 }),
  demo "COMMITMENT-DUTY-READINESS" "V ist gerichtlich ausgewählt. Die Übernahme ist zumutbar. V erklärte die Bereitschaft t22. Der gesonderte gerichtlich bestellte Vormund wird t31 wirksam eingesetzt." 60
    (commitmentBranches volunteerCommitment (some (approvedOrder "V-V" volunteer .regular 30 31))),
  demo "COMMITMENT-UNREASONABLE" "Die Auswahl steht fest. Trotz abgegebener Bereitschaft ist die zumutbare Übernahme ausdrücklich verneint." 60
    (commitmentBranches { volunteerCommitment with takingOfficeIsReasonable := .no }),
  demo "COMMITMENT-NO-READINESS" "V ist ausgewählt und hat die Bereitschaft zur Übernahme ausdrücklich noch nicht erklärt." 60
    (commitmentBranches { volunteerCommitment with readiness := noAct "V" "Auswahl-V" }),
  demo "COMMITMENT-ASSOCIATION-EMPLOYEE" "Der konkrete Vereinsmitarbeiter M erklärt Bereitschaft t22, sein Verein willigt t23 ein, und er wird t31 aufgrund eines eigenen Beschlusses wirksam bestellt." 60
    (commitmentBranches employeeCommitment (some (approvedOrder "V-M" staff .regular 30 31))),
  demo "COMMITMENT-ASSOCIATION-INTERIM" "Der anerkannte Verein erklärt t23 die Einwilligung in die eigene vorläufige Bestellung. Der gesonderte Beschluss wird t31 wirksam." 60
    (commitmentBranches associationCommitment (some (approvedOrder "V-Verein" association .interim 30 31))),
  demo "COMMITMENT-OTHER-ASSOCIATION" "Für Vereinsmitarbeiter M liegt nur die Einwilligung eines anderen Vereins vor." 60
    (commitmentBranches { employeeCommitment with consentOfAssociation := act "Fremder Verein" "M" 23 }),
  demo "COMMITMENT-SAME-MARKER" "Einwilligung des Vereins und Bestellungsbeschluss fallen in dieselbe Zeitmarke t30. Eine frühere Einwilligung bleibt offen." 60
    (commitmentBranches { employeeCommitment with consentOfAssociation := act "Verein" "M" 30 }
      (some (approvedOrder "V-M" staff .regular 30 31))),
  demo "OFFICIAL-BIRTH" "Unverheiratete Eltern, gewöhnlicher Aufenthalt von K im Inland und Vormundschaftsbedarf bei Geburt t10 sind belegt. Eine vorgeburtliche Bestellung ist ausgeschlossen." 60
    (birthOfficialBranches born),
  demo "OFFICIAL-BIRTH-BEFORE" "Der feststehende gesetzliche Eintrittstatbestand ist erst der später liegende Geburtszeitpunkt t10." 9
    (birthOfficialBranches { born with case := { ward with asOf := 9 } }),
  demo "OFFICIAL-BIRTH-PARENTS-MARRIED" "Der Vormundschaftsbedarf besteht bei der Geburt, aber die Eltern sind miteinander verheiratet." 60
    (birthOfficialBranches { born with parentMarriageAtBirth := .yes }),
  demo "OFFICIAL-BIRTH-RESIDENCE-OPEN" "Eltern sind unverheiratet und K benötigt einen Vormund. Sein gewöhnlicher Aufenthalt beim gesetzlichen Eintritt bleibt offen." 60
    (birthOfficialBranches { born with domesticHabitualResidenceOfChildAtBirth := .unknown }),
  demo "OFFICIAL-BIRTH-PRIOR-APPOINTMENT" "Für K erfolgt vor Geburt t10 eine wirksame vorgeburtliche Bestellung aufgrund eines t4 erlassenen und t6 bekanntgegebenen Beschlusses." 60
    (birthOfficialBranches { born with recordedPrenatalAppointment := some prenatalOrder }),
  demo "OFFICIAL-BIRTH-PRIOR-APPOINTMENT-OPEN" "Der bekannte vorgeburtliche Beschluss ist dem richtigen Kind zugeordnet. Seine erste Bekanntgabe liegt nach Geburt. Der Ausnahmebefund bleibt offen." 60
    (birthOfficialBranches { born with recordedPrenatalAppointment := some { prenatalOrder with notice := caseAct 12 } }),
  demo "OFFICIAL-BIRTH-OTHER-WARD-ORDER" "Der vorgeburtliche Beschluss betrifft ein anderes Kind. Die vollständige Akte von K schließt eine vorgeburtliche Bestellung für K aus." 60
    (birthOfficialBranches { born with recordedPrenatalAppointment := some {
      prenatalOrder with case := { ward with ward := "Anderes Kind" } } }),
  demo "OFFICIAL-BIRTH-OFFICE-UNNAMED" "Die gesetzliche Amtsvormundschaft bei Geburt wird getragen. Welches Jugendamt örtlich zuständig ist, bleibt offen." 60
    (birthOfficialBranches { born with office := {} }),
  demo "OFFICIAL-CONTEST-FINAL" "Die auf Anerkennung beruhende Vaterschaft für K entfällt durch rechtskräftige Anfechtungsentscheidung. Beschluss t40, Rechtskraft t43 und Bedarf genau t43." 43
    (contestOfficialBranches { contest with case := { ward with asOf := 43 } }),
  demo "OFFICIAL-CONTEST-BEFORE-FINAL" "Die Entscheidung über die Vaterschaft ist ergangen. Ihre Rechtskraft liegt mit t43 erst nach dem Bewertungszeitpunkt." 42
    (contestOfficialBranches { contest with case := { ward with asOf := 42 } }),
  demo "OFFICIAL-CONTEST-MARRIAGE" "Die beseitigte frühere Vaterschaft beruht auf Ehe nach § 1592 Nummer 1. Rechtskraft und Bedarf stehen t43 fest." 60
    (contestOfficialBranches { contest with origin := .marriage }),
  demo "OFFICIAL-CONTEST-1593" "Die beseitigte Statusposition beruht nur auf früherer Ehe nach § 1593. § 1786 Satz 3 setzt § 1592 Nummer 1 oder 2 voraus." 60
    (contestOfficialBranches { contest with origin := .formerMarriageDeath }),
  demo "OFFICIAL-CONTEST-WRONG-FINALITY" "Die verzeichnete Rechtskraft betrifft einen anderen familiengerichtlichen Beschluss. Für den verfolgten Beschluss ist sie nicht bestätigt." 60
    (contestOfficialBranches { contest with finality := addressedIn paternityDossier "C" "Anderer Beschluss" 43 }),
  demo "OFFICIAL-CONTEST-NEED-WRONG-DATE" "Ein Bedarf bei Geburt t10 steht fest. Der behauptete gesetzliche Eintritt erfolgt erst bei Rechtskraft t43, für die der Bedarf gesondert geprüft werden muss." 60
    (contestOfficialBranches { contest with needAtFinality := need 10 }),
  demo "OFFICIAL-CONFIDENTIAL" "Die Geburt t10 von K erfüllt den ausdrücklich belegten gesetzlichen Begriff der vertraulichen Geburt." 10
    (confidentialOfficialBranches { confidential with case := { ward with asOf := 10 } }),
  demo "OFFICIAL-CONFIDENTIAL-UNCLASSIFIED" "Zur feststehenden Geburt fehlt der Beleg ihrer rechtlichen Einordnung nach dem Schwangerschaftskonfliktgesetz." 60
    (confidentialOfficialBranches { confidential with qualifiesUnderSchkg25 := .unknown }),
  demo "OFFICIAL-CONFIDENTIAL-WRONG-OFFICE" "Die vertrauliche Geburt ist belegt. Das benannte Jugendamt ist nur für die andere Eintrittsart nach § 1786 Satz 1 bestätigt." 60
    (confidentialOfficialBranches { confidential with office := youthFor .ordinaryBirth 10 })
]

def package : Package := {
  id := "guardianship-selection-and-official"
  title := "Benennung, Ausschlüsse und gesetzliche Amtsvormundschaft nach §§ 1782–1787 BGB"
  cases
}

end GermanLegalLean.BGB.GuardianshipSelectionAndOfficial
