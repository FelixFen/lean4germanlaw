import GermanLegalLean.Statutes.BGB.KinshipAndParentage
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.PaternityProceedings

open Std.Time

abbrev Date := Deadlines.Date
abbrev Origin := KinshipAndParentage.ParentageOrigin
abbrev Capacity := KinshipAndParentage.Capacity

private def standingId := "bgb.1600.1.1.standing"
private def legalFatherId := "bgb.1600.1.1.1.current-legal-father"
private def otherManId := "bgb.1600.1.1.2.sworn-attestation"
private def motherId := "bgb.1600.1.1.3.mother"
private def childId := "bgb.1600.1.1.4.child"
private def biologicalId := "bgb.1600.1.2.biological-father"
private def adultOppositionId := "bgb.1600.2.1.adult-child-opposition"
private def incumbentRelationId := "bgb.1600.3.1.protected-incumbent-relationship"
private def exceptionsId := "bgb.1600.3.2.exceptions"
private def concurrentId := "bgb.1600.3.2.1.concurrent-relationship"
private def pastId := "bgb.1600.3.2.2.past-relationship"
private def effortId := "bgb.1600.3.2.3.serious-efforts"
private def unfairId := "bgb.1600.3.2.4.gross-unfairness"
private def retentionId := "bgb.1600.3.3.required-incumbent-status"
private def reopeningId := "bgb.1600.4.1.restored-proceeding-bar"
private def responsibilityId := "bgb.1600.5.1.actual-responsibility"
private def householdId := "bgb.1600.5.2.common-household"
private def recentId := "bgb.1600.5.3.recent-incumbent-status"
private def fatherBarId := "bgb.1600.6.1.father-knowledge-or-consent"
private def motherBarId := "bgb.1600.6.2.mother-knowledge-or-consent"
private def motherRepresentationBarId := "bgb.1600.6.3.mother-representation-bar"
private def noProxyId := "bgb.1600a.1.1.no-appointed-proxy"
private def caredPersonalId := "bgb.1600a.2.1.capable-person-under-care"
private def youngerRepresentativeId := "bgb.1600a.3.1.incapacity-or-under-fourteen"
private def olderPersonalId := "bgb.1600a.4.1.limited-capacity-personal"
private def noRepresentativeConsentId := "bgb.1600a.4.2.no-representative-consent"
private def representativeWelfareId := "bgb.1600a.5.1.welfare-of-represented-person"
private def twoYearsId := "bgb.1600b.1.1.two-year-judicial-period"
private def knowledgeStartId := "bgb.1600b.1.2.knowledge-start"
private def socialNoSuspensionId := "bgb.1600b.1.2.social-relationship-no-suspension"
private def birthAndRecognitionId := "bgb.1600b.2.1.birth-and-recognition"
private def minorStartId := "bgb.1600b.2.2.majority-and-own-knowledge"
private def age21Id := "bgb.1600b.2.3.age-twenty-one"
private def minorRepresentativeClockId := "bgb.1600b.2.4.minor-representative-exception"
private def recoveredRightId := "bgb.1600b.3.1.right-after-recovery"
private def recoveredStartId := "bgb.1600b.3.2.recovery-and-own-knowledge"
private def procedureSuspensionId := "bgb.1600b.4.1.proceeding-suspends"
private def continuation204Id := "bgb.1600b.4.1.section204-paragraph-two"
private def threatSuspensionId := "bgb.1600b.4.2.unlawful-threat"
private def otherSuspensionsId := "bgb.1600b.4.3.other-suspensions"
private def childRestartId := "bgb.1600b.5.1.child-restart"
private def contestPresumptionId := "bgb.1600c.1.1.incumbent-presumption"
private def defectPresumptionId := "bgb.1600c.2.1.acknowledgment-defect"
private def correspondingDeterminationId := "bgb.1600c.2.1.presumption-corresponds"
private def routeToCourtId := "bgb.1600d.1.1.judicial-determination"
private def determinationPresumptionId := "bgb.1600d.2.1.conception-presumption"
private def seriousDoubtsId := "bgb.1600d.2.2.serious-doubts"
private def ordinaryWindowId := "bgb.1600d.3.1.conception-window"
private def deviatingWindowId := "bgb.1600d.3.2.deviating-window"
private def protectedDonorId := "bgb.1600d.4.1.protected-donor"
private def claimEffectsId := "bgb.1600d.5.1.effects-after-determination"

private def fact (source label : String) (evidence : Evidence) : Guard :=
  .fact label evidence [source]

inductive Role where
  | currentFather | claimedBiologicalFather | mother | child | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

def roleGuard (role expected : Role) (source label : String) : Guard :=
  fact source label (match role with
    | .unknown => .unknown
    | .disputed => .disputed
    | _ => if role == expected then .yes else .no)

structure SocialRelation where
  actualResponsibility : Evidence := .unknown
  sharedHouseholdForLongPeriod : Evidence := .unknown
  ordinaryInferenceOfResponsibilityApplies : Evidence := .unknown
  paternityEstablishedLessThanYear : Evidence := .unknown
  ordinaryNegativeInferenceAfterAssessment : Evidence := .unknown
  deriving Repr

def ordinaryHouseholdInference (r : SocialRelation) : Guard :=
  .all [fact householdId "Längeres Zusammenleben in häuslicher Gemeinschaft festgestellt"
      r.sharedHouseholdForLongPeriod,
    fact householdId "Regelannahme tatsächlicher Verantwortung trägt im konkreten Fall"
      r.ordinaryInferenceOfResponsibilityApplies]

def recentPaternityInference (r : SocialRelation) : Guard :=
  .all [fact recentId "Die maßgebliche Vaterschaft wurde vor weniger als einem Jahr begründet"
      r.paternityEstablishedLessThanYear,
    fact recentId "Die Regelannahme fehlender sozial-familiärer Beziehung ist nach Einzelfallprüfung einschlägig"
      r.ordinaryNegativeInferenceAfterAssessment]

def socialRelationEvidence (r : SocialRelation) (incumbentUnderThreeOne : Bool) : Evidence :=
  let positive := r.actualResponsibility == .yes || (ordinaryHouseholdInference r).established
  let negative := r.actualResponsibility == .no ||
    (incumbentUnderThreeOne && (recentPaternityInference r).established)
  if r.actualResponsibility == .disputed || (positive && negative) then .disputed
  else if positive then .yes else if negative then .no else .unknown

def socialRelation (r : SocialRelation) (incumbentUnderThreeOne : Bool) (source label : String) : Guard :=
  .atom {
    label, basis := .comparison,
    evidence := socialRelationEvidence r incumbentUnderThreeOne,
    sources := if incumbentUnderThreeOne then [source, responsibilityId, householdId, recentId]
      else [source, responsibilityId, householdId] }

structure RelationExceptions where
  challengerRelation : SocialRelation := {}
  priorChallengerRelationExisted : Evidence := .unknown
  priorChallengerRelationEnded : Evidence := .unknown
  priorEndNotAttributableToChallenger : Evidence := .unknown
  seriousEfforts : Evidence := .unknown
  effortsFailed : Evidence := .unknown
  failureNotAttributableToChallenger : Evidence := .unknown
  reasonsOutsideOtherExceptions : Evidence := .unknown
  otherReasonsNotAttributableToChallenger : Evidence := .unknown
  grossUnfairness : Evidence := .unknown
  deriving Repr

def concurrentRelation (f : RelationExceptions) : Guard :=
  socialRelation f.challengerRelation false concurrentId "Sozial-familiäre Beziehung auch zum Anfechtenden"

def pastRelationEnded (f : RelationExceptions) : Guard :=
  .all [fact pastId "Frühere sozial-familiäre Beziehung des Anfechtenden zum Kind bestand"
      f.priorChallengerRelationExisted,
    fact pastId "Diese frühere Beziehung dauert nicht mehr an" f.priorChallengerRelationEnded,
    fact pastId "Der Anfechtende hat die Beendigung nicht zu vertreten" f.priorEndNotAttributableToChallenger]

def unsuccessfulEfforts (f : RelationExceptions) : Guard :=
  .all [fact effortId "Der Anfechtende bemühte sich ernsthaft um eine sozial-familiäre Beziehung"
      f.seriousEfforts,
    fact effortId "Die Bemühungen waren erfolglos" f.effortsFailed,
    fact effortId "Der Anfechtende hat den fehlenden Erfolg nicht zu vertreten"
      f.failureNotAttributableToChallenger]

def grosslyUnfairExclusion (f : RelationExceptions) : Guard :=
  .all [fact unfairId "Es liegen andere Gründe als in den drei vorstehenden Alternativen vor"
      f.reasonsOutsideOtherExceptions,
    fact unfairId "Der Anfechtende hat diese Gründe nicht zu vertreten" f.otherReasonsNotAttributableToChallenger,
    fact unfairId "Der Ausschluss wäre deswegen grob unbillig" f.grossUnfairness]

def anyRelationshipException (f : RelationExceptions) : Guard :=
  .any [concurrentRelation f, pastRelationEnded f, unsuccessfulEfforts f, grosslyUnfairExclusion f]

structure StandingFacts where
  role : Role := .unknown
  familyRolesConfirmed : Evidence := .unknown
  affectedFatherOrigin : Origin := .unknown
  swornAttestationOfUnionInConceptionPeriod : Evidence := .unknown
  challengerBiologicalFather : Evidence := .unknown
  childAdult : Evidence := .unknown
  childEffectiveOpposition : Evidence := .unknown
  incumbentRelation : SocialRelation := {}
  alternatives : RelationExceptions := {}
  welfareRequiresCurrentFatherAfterBalancing : Evidence := .unknown
  restoredBy185a : Evidence := .unknown
  previousIncumbentRelationshipEnded : Evidence := .unknown
  legallyDesignatedDonorSituation : Evidence := .unknown
  motherConsentedToDonorSituation : Evidence := .unknown
  affectedFatherConsentedToDonorSituation : Evidence := .unknown
  fatherKnewNonDescentAtRecognition : Evidence := .unknown
  motherKnewNonDescentAtConsent : Evidence := .unknown
  deriving Repr

def eligibleFatherOrigin (origin : Origin) (source : String) : Guard :=
  KinshipAndParentage.eligibleNonJudicialOrigin origin source
    "Bestehende rechtliche Vaterschaft beruht auf § 1592 Nummer 1 oder 2 oder § 1593"

def initialStanding (f : StandingFacts) : Guard :=
  .all [fact standingId "Rollen und Identität der betroffenen Personen sind rechtlich festgestellt"
      f.familyRolesConfirmed,
    .any [.all [roleGuard f.role .currentFather legalFatherId "Der bisherige Vater ficht an",
        eligibleFatherOrigin f.affectedFatherOrigin legalFatherId],
      .all [roleGuard f.role .claimedBiologicalFather otherManId "Der mutmaßliche leibliche Vater ficht die bestehende Zuordnung an",
        fact otherManId "Für die Empfängniszeit ist die gesetzlich vorgesehene eidesstattliche Versicherung abgegeben"
          f.swornAttestationOfUnionInConceptionPeriod,
        fact biologicalId "Der andere Anfechtende ist als leiblicher Vater festgestellt"
          f.challengerBiologicalFather],
      roleGuard f.role .mother motherId "Die Mutter ficht an",
      roleGuard f.role .child childId "Das Kind ficht an"]]

def adultChildOppositionBar (f : StandingFacts) : Guard :=
  .all [roleGuard f.role .claimedBiologicalFather adultOppositionId "Anfechtung nach Absatz 1 Satz 1 Nummer 2",
    fact adultOppositionId "Das Kind ist volljährig" f.childAdult,
    fact adultOppositionId "Das Kind widerspricht der Anfechtung" f.childEffectiveOpposition]

def protectiveIncumbentContext (f : StandingFacts) : Guard :=
  .all [roleGuard f.role .claimedBiologicalFather incumbentRelationId "Anfechtung nach Absatz 1 Satz 1 Nummer 2",
    .deny (fact incumbentRelationId "Das Kind ist volljährig" f.childAdult),
    eligibleFatherOrigin f.affectedFatherOrigin incumbentRelationId,
    socialRelation f.incumbentRelation true incumbentRelationId
      "Sozial-familiäre Beziehung zum bisherigen Vater rechtlich festgestellt"]

def childWelfareRequiresCurrentStatus (f : StandingFacts) (source : String) : Guard :=
  fact source "Der Fortbestand der Vaterschaft ist nach Abwägung berechtigter Interessen für das Kindeswohl erforderlich"
    f.welfareRequiresCurrentFatherAfterBalancing

def minoritySocialBar (f : StandingFacts) : Guard :=
  .all [protectiveIncumbentContext f,
    .any [.deny (anyRelationshipException f.alternatives), childWelfareRequiresCurrentStatus f retentionId]]

def socialExceptionUnblocked (f : StandingFacts) : Guard :=
  .all [protectiveIncumbentContext f, anyRelationshipException f.alternatives,
    .deny (childWelfareRequiresCurrentStatus f retentionId)]

def socialExceptionDefeated (f : StandingFacts) : Guard :=
  .all [protectiveIncumbentContext f, anyRelationshipException f.alternatives,
    childWelfareRequiresCurrentStatus f retentionId]

theorem unblockedExceptionRemovesMinorityBar (f : StandingFacts) :
    (socialExceptionUnblocked f).Holds true → (minoritySocialBar f).Holds false := by
  intro support
  exact Or.inr support.2

theorem childWelfareReinstatesMinorityBar (f : StandingFacts) :
    (socialExceptionDefeated f).Holds true → (minoritySocialBar f).Holds true := by
  intro support
  exact ⟨support.1, Or.inr support.2.2⟩

def reopeningBar (f : StandingFacts) : Guard :=
  .all [fact reopeningId "Verfahren aufgrund eines Restitutionsantrags nach § 185a FamFG wiederaufgenommen"
      f.restoredBy185a,
    .deny (fact reopeningId "Das Kind ist volljährig" f.childAdult),
    eligibleFatherOrigin f.affectedFatherOrigin reopeningId,
    fact reopeningId "Die frühere sozial-familiäre Beziehung zum bisherigen Vater ist beendet"
      f.previousIncumbentRelationshipEnded,
    childWelfareRequiresCurrentStatus f reopeningId]

def donorConsentBarBasis (f : StandingFacts) (source : String) : Guard :=
  .all [fact source "Die gesetzlich bezeichnete Drittspendenkonstellation ist festgestellt"
      f.legallyDesignatedDonorSituation,
    fact source "Die Mutter hatte eingewilligt" f.motherConsentedToDonorSituation,
    fact source "Der bisherige Vater hatte eingewilligt" f.affectedFatherConsentedToDonorSituation]

private def acknowledgedFather (origin : Origin) (source : String) : Guard :=
  fact source "Die bestehende Vaterschaft beruht auf der bezeichneten Anerkennung" (match origin with
    | .acknowledgment => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)

def fatherPersonalBar (f : StandingFacts) : Guard :=
  .all [roleGuard f.role .currentFather fatherBarId "Der bisherige Vater ficht an",
    eligibleFatherOrigin f.affectedFatherOrigin fatherBarId,
    .any [.all [acknowledgedFather f.affectedFatherOrigin fatherBarId,
      fact fatherBarId "Der Mann kannte bei der Anerkennung die fehlende leibliche Abstammung"
        f.fatherKnewNonDescentAtRecognition], donorConsentBarBasis f fatherBarId]]

def motherOwnBarBasis (f : StandingFacts) : Guard :=
  .any [.all [acknowledgedFather f.affectedFatherOrigin motherBarId,
    fact motherBarId "Die Mutter kannte bei ihrer Zustimmung zur Anerkennung die fehlende Abstammung vom Anerkennenden"
      f.motherKnewNonDescentAtConsent], donorConsentBarBasis f motherBarId]

def motherPersonalBar (f : StandingFacts) : Guard :=
  .all [roleGuard f.role .mother motherBarId "Die Mutter ficht an", motherOwnBarBasis f]

def challengePermittedUnder1600 (f : StandingFacts) : Guard :=
  .all [initialStanding f, eligibleFatherOrigin f.affectedFatherOrigin standingId,
    .deny (.any [adultChildOppositionBar f, minoritySocialBar f, reopeningBar f,
      fatherPersonalBar f, motherPersonalBar f])]

inductive Mode where
  | personal | legalRepresentative | appointedProxy | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure DeclarationFacts where
  mode : Mode := .unknown
  capacity : Capacity := .unknown
  completedAge : Option Nat := none
  capablePersonUnderCare : Evidence := .unknown
  legalRepresentativeCanAct : Evidence := .unknown
  legalRepresentativeIsMother : Evidence := .unknown
  welfareOfRepresentedPerson : Evidence := .unknown
  deriving Repr

def modeGuard (f : DeclarationFacts) (expected : Mode) (source label : String) : Guard :=
  fact source label (match f.mode with
    | .unknown => .unknown
    | .disputed => .disputed
    | actual => if actual == expected then .yes else .no)

def youngerThanFourteen (f : DeclarationFacts) : Guard :=
  match f.completedAge with
  | none => fact youngerRepresentativeId "Vollendete Lebensjahre sind festgestellt" .unknown
  | some age => .check s!"14. Lebensjahr noch nicht vollendet ({age})" (age < 14)

def incapable (f : DeclarationFacts) : Guard :=
  KinshipAndParentage.capacityIs youngerRepresentativeId "Anfechtungsberechtigter ist geschäftsunfähig"
    f.capacity [.incapable]

def mustBeRepresented (f : DeclarationFacts) : Guard := .any [incapable f, youngerThanFourteen f]

def limitedOlderPersonal (f : DeclarationFacts) : Guard :=
  .all [.deny (youngerThanFourteen f),
    KinshipAndParentage.capacityIs olderPersonalId "Anfechtungsberechtigter ist beschränkt geschäftsfähig"
      f.capacity [.limited], modeGuard f .personal olderPersonalId "Ältere beschränkt geschäftsfähige Person erklärt selbst"]

def motherCannotRepresentChild (standing : StandingFacts) (f : DeclarationFacts) : Guard :=
  .all [roleGuard standing.role .child motherRepresentationBarId "Das Kind ist Anfechtungsberechtigter",
    modeGuard f .legalRepresentative motherRepresentationBarId "Es handelt eine gesetzliche Vertretungsperson",
    fact motherRepresentationBarId "Die Mutter will das Kind vertreten" f.legalRepresentativeIsMother,
    motherOwnBarBasis standing]

def personalDeclaration (f : DeclarationFacts) : Guard :=
  .any [limitedOlderPersonal f, .all [.deny (youngerThanFourteen f),
    KinshipAndParentage.capacityIs caredPersonalId "Anfechtungsberechtigter ist geschäftsfähig" f.capacity [.capable],
    modeGuard f .personal caredPersonalId "Geschäftsfähiger Anfechtungsberechtigter erklärt selbst"]]

def representativeDeclaration (standing : StandingFacts) (f : DeclarationFacts) : Guard :=
  .all [mustBeRepresented f, modeGuard f .legalRepresentative youngerRepresentativeId "Gesetzlicher Vertreter erklärt",
    fact youngerRepresentativeId "Gesetzlicher Vertreter ist zur Erklärung befugt" f.legalRepresentativeCanAct,
    fact representativeWelfareId "Die Anfechtung dient dem Wohl des Vertretenen" f.welfareOfRepresentedPerson,
    .deny (motherCannotRepresentChild standing f)]

def statutoryDeclarationMode (standing : StandingFacts) (f : DeclarationFacts) : Guard :=
  .any [personalDeclaration f, representativeDeclaration standing f]

inductive DateEvidence where
  | known (date : Date) | notYetOccurred | unknown | disputed
  deriving Repr

inductive MinorClock where
  | ordinary | minorPersonal | minorRepresentative | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ClockOrigin where
  | ordinary | recoveryOfCapacity | newKnowledgeOfChild | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive DeadlineEndpoint where
  | ordinaryEndVerifiedApplicable | verifiedAdjustedLastDay (date : Date) | unknown | disputed
  deriving Repr

structure DeadlineFacts where
  birthOfChild : DateEvidence := .unknown
  originOfPaternity : Origin := .unknown
  effectiveRecognition : DateEvidence := .unknown
  legallyRelevantKnowledgeDate : DateEvidence := .unknown
  applicableMinorClock : MinorClock := .unknown
  claimantBirthday : DateEvidence := .unknown
  claimantOwnKnowledgeDate : DateEvidence := .unknown
  selectedClockOrigin : ClockOrigin := .unknown
  previouslyIncapable : Evidence := .unknown
  statutoryRepresentativeMissedDeadline : Evidence := .unknown
  capacityRestored : DateEvidence := .unknown
  childIsChallenger : Evidence := .unknown
  newlyKnownCircumstancesMakeConsequencesUnbearable : Evidence := .unknown
  newlyKnownUnbearablePaternityConsequences : DateEvidence := .unknown
  judicialFilingDate : DateEvidence := .unknown
  judicialFilingEffective : Evidence := .unknown
  endpoint : DeadlineEndpoint := .unknown
  deriving Repr

inductive ClockIssue where
  | eventMissing (label : String) | eventDisputed (label : String) | notYetStarted (label : String)
  | scopeMissing (label : String) | incompatibleDates (label : String)
  deriving Repr

private def requireDate (label : String) : DateEvidence → Except ClockIssue Date
  | .known date => .ok date
  | .notYetOccurred => .error (.notYetStarted label)
  | .unknown => .error (.eventMissing label)
  | .disputed => .error (.eventDisputed label)

private def noLaterThan (a b : Date) : Bool :=
  a.toDaysSinceUNIXEpoch.toInt ≤ b.toDaysSinceUNIXEpoch.toInt

private def later (a b : Date) : Date := if noLaterThan a b then b else a

private def laterOptional (a : Date) : Option Date → Date
  | some b => later a b
  | none => a

private def ageBoundary (birthday : Date) (years : Nat) : Except ClockIssue Deadlines.CalendarEnd :=
  (Deadlines.ageEnd birthday years).mapError fun _ => .incompatibleDates "Altersgrenze"

def clockKnowledgeStart (f : DeadlineFacts) : Except ClockIssue Date := do
  match f.selectedClockOrigin with
  | .ordinary =>
    requireDate "Maßgebliche Kenntnis der gegen die Vaterschaft sprechenden Umstände" f.legallyRelevantKnowledgeDate
  | .recoveryOfCapacity =>
    if f.previouslyIncapable != .yes || f.statutoryRepresentativeMissedDeadline != .yes then
      throw (.scopeMissing "Früherer Verlust der Geschäftsfähigkeit und nicht rechtzeitige Vertreteranfechtung")
    else
      let restored ← requireDate "Wegfall der Geschäftsunfähigkeit" f.capacityRestored
      let ownKnowledge ← requireDate "Eigene Kenntnis der gegen die Vaterschaft sprechenden Umstände"
        f.claimantOwnKnowledgeDate
      return later restored ownKnowledge
  | .newKnowledgeOfChild =>
    if f.childIsChallenger != .yes || f.newlyKnownCircumstancesMakeConsequencesUnbearable != .yes then
      throw (.scopeMissing "Das Kind ficht an und neue Umstände machen die Folgen der Vaterschaft unzumutbar")
    else
      requireDate "Kenntnis von Umständen, durch die die Folgen der Vaterschaft unzumutbar werden"
        f.newlyKnownUnbearablePaternityConsequences
  | .unknown => throw (.scopeMissing "Anwendbare Grundlage des Fristbeginns")
  | .disputed => throw (.eventDisputed "Anwendbare Grundlage des Fristbeginns")

private def recognitionFloor (origin : Origin) (f : DeadlineFacts) : Except ClockIssue (Option Date) := do
  match origin with
  | .acknowledgment => return some (← requireDate "Wirksamwerden der Anerkennung" f.effectiveRecognition)
  | .marriage | .formerMarriageDeath => return none
  | .disputed => throw (.eventDisputed "Anfechtbarer Vaterschaftsgrund")
  | _ => throw (.scopeMissing "Anfechtbarer Vaterschaftsgrund")

def clockStart (f : DeadlineFacts) : Except ClockIssue Date := do
  let born ← requireDate "Geburt des Kindes" f.birthOfChild
  let recognized ← recognitionFloor f.originOfPaternity f
  let knew ← clockKnowledgeStart f
  let minimum := laterOptional (later born knew) recognized
  match f.applicableMinorClock with
  | .ordinary | .minorRepresentative => return minimum
  | .minorPersonal =>
    let birthday ← requireDate "Geburt des minderjährig Anfechtungsberechtigten" f.claimantBirthday
    let maturity := (← ageBoundary birthday 18).lastDay.addDays 1
    let ownKnowledge ← requireDate "Eigene Kenntnis des Anfechtungsberechtigten" f.claimantOwnKnowledgeDate
    return later (later minimum maturity) ownKnowledge
  | .unknown => throw (.scopeMissing "Minderjährigkeitsschutz oder Vertreterausnahme")
  | .disputed => throw (.eventDisputed "Minderjährigkeitsschutz oder Vertreterausnahme")

def calendarBaseline (f : DeadlineFacts) : Except ClockIssue (Date × Date) := do
  let start ← clockStart f
  let ordinary ← (Deadlines.periodEnd start .event (.years 2)).mapError fun _ =>
    .incompatibleDates "Zweijährige Grundfrist"
  match f.applicableMinorClock with
  | .ordinary => return (start, ordinary.lastDay)
  | .minorPersonal | .minorRepresentative =>
    let born ← requireDate "Geburt des für die Mindestgrenze maßgeblichen Anfechtenden" f.claimantBirthday
    let floor ← ageBoundary born 21
    return (start, later ordinary.lastDay floor.lastDay)
  | .unknown => throw (.scopeMissing "Mindestgrenze der Minderjährigenfrist")
  | .disputed => throw (.eventDisputed "Mindestgrenze der Minderjährigenfrist")

def legallyFinalDeadline (f : DeadlineFacts) : Except ClockIssue (Date × Date) := do
  let (start, baseline) ← calendarBaseline f
  match f.endpoint with
  | .ordinaryEndVerifiedApplicable => return (start, baseline)
  | .verifiedAdjustedLastDay last =>
    if noLaterThan baseline last then return (start, last)
    else throw (.incompatibleDates "Festgestelltes Fristende liegt vor dem geschützten kalendarischen Mindestende")
  | .unknown => throw (.scopeMissing "Hemmung, Nachlauf und sonstige Verschiebung des Fristendes")
  | .disputed => throw (.eventDisputed "Maßgebliches Fristende")

private def clockProblem (source : String) : ClockIssue → Guard
  | .eventMissing label => fact source (label ++ " · Feststellung fehlt") .unknown
  | .eventDisputed label => fact source (label ++ " · Belege widersprechen sich") .disputed
  | .notYetStarted label => fact source (label ++ " · Ereignis ist noch nicht eingetreten") .unknown
  | .scopeMissing label => fact source (label ++ " · Voraussetzungen noch offen") .unknown
  | .incompatibleDates label => fact source (label ++ " · Datumsangaben sind unvereinbar") .disputed

def timelyJudicialFiling (f : DeadlineFacts) : Guard :=
  .all [fact twoYearsId "Gerichtliche Anfechtung wirksam angebracht" f.judicialFilingEffective,
    match legallyFinalDeadline f, requireDate "Gerichtliche Anfechtung" f.judicialFilingDate with
    | .ok (_, last), .ok actual => .check s!"Anfechtung am {Deadlines.dateText actual} bis einschließlich {Deadlines.dateText last}"
        (noLaterThan actual last)
    | .error problem, _ | _, .error problem => clockProblem twoYearsId problem]

structure SuspensionFacts where
  socialRelationshipUnder1600ThreeOne : Evidence := .unknown
  proceedingUnder1598aTwoInitiated : Evidence := .unknown
  challengeProceedingInitiated : Evidence := .unknown
  section204TwoAfterPeriodOrResumptionApplies : Evidence := .unknown
  unlawfulThreatPreventsChallenge : Evidence := .unknown
  noticeOfDisputeResolution204Four : Evidence := .unknown
  agreedExpertProceeding204Eight : Evidence := .unknown
  jurisdictionApplication204Thirteen : Evidence := .unknown
  legalAidCommunication204Fourteen : Evidence := .unknown
  forceMajeure206 : Evidence := .unknown
  representationGap210 : Evidence := .unknown
  deriving Repr

def specialProcedureSuspension (s : SuspensionFacts) : Guard :=
  .any [fact procedureSuspensionId "Verfahren nach § 1598a Absatz 2 eingeleitet"
      s.proceedingUnder1598aTwoInitiated,
    fact procedureSuspensionId "Anfechtungsverfahren nach § 1600 eingeleitet" s.challengeProceedingInitiated]

def correspondingProcedureSuspensions (s : SuspensionFacts) : Guard :=
  .any [fact otherSuspensionsId "Entsprechende Voraussetzungen nach § 204 Absatz 1 Nummer 4 liegen vor"
      s.noticeOfDisputeResolution204Four,
    fact otherSuspensionsId "Entsprechende Voraussetzungen nach § 204 Absatz 1 Nummer 8 liegen vor"
      s.agreedExpertProceeding204Eight,
    fact otherSuspensionsId "Entsprechende Voraussetzungen nach § 204 Absatz 1 Nummer 13 liegen vor"
      s.jurisdictionApplication204Thirteen,
    fact otherSuspensionsId "Entsprechende Voraussetzungen nach § 204 Absatz 1 Nummer 14 liegen vor"
      s.legalAidCommunication204Fourteen]

def correspondingOtherSuspensions (s : SuspensionFacts) : Guard :=
  .any [correspondingProcedureSuspensions s,
    fact otherSuspensionsId "Entsprechende Voraussetzungen einer Hemmung durch höhere Gewalt liegen vor"
      s.forceMajeure206,
    fact otherSuspensionsId "Entsprechende Voraussetzungen einer Ablaufhemmung nach § 210 liegen vor"
      s.representationGap210]

def unlawfulThreatSuspension (s : SuspensionFacts) : Guard :=
  fact threatSuspensionId "Widerrechtliche Drohung hindert die Anfechtung gegenwärtig" s.unlawfulThreatPreventsChallenge

def anySuspensionBasis (s : SuspensionFacts) : Guard :=
  .any [specialProcedureSuspension s, unlawfulThreatSuspension s, correspondingOtherSuspensions s]

theorem socialRelationshipDoesNotAlterSuspension (s : SuspensionFacts) (e : Evidence) :
    anySuspensionBasis { s with socialRelationshipUnder1600ThreeOne := e } = anySuspensionBasis s := by
  rfl

def section204Continuation (s : SuspensionFacts) : Guard :=
  .all [.any [specialProcedureSuspension s, correspondingProcedureSuspensions s],
    fact continuation204Id "Nachlauf, Stillstand oder Wiederaufnahme nach § 204 Absatz 2 sind im Einzelfall belegt"
      s.section204TwoAfterPeriodOrResumptionApplies]

inductive ConceptionPeriod where
  | statutoryWindow | deviatingWindow (minimumDaysBeforeBirth maximumDaysBeforeBirth : Nat)
  | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure DeterminationFacts where
  existingFatherOrigin : Origin := .unknown
  proceedingForJudicialDetermination : Evidence := .unknown
  legallyRelevantUnionWithMother : Evidence := .unknown
  unionDaysBeforeBirth : Option Nat := none
  conceptionPeriod : ConceptionPeriod := .unknown
  seriousPaternityDoubts : Evidence := .unknown
  designatedDonor : Evidence := .unknown
  legallyDesignatedAssistedSituation : Evidence := .unknown
  qualifyingMedicalFacility : Evidence := .unknown
  materialSuppliedToQualifyingCollectionFacility : Evidence := .unknown
  judgmentEffectiveAt : KinshipAndParentage.Event := {}
  effectsOtherwiseRegulated : Evidence := .unknown
  deriving Repr

def validDeviatingBounds (minDays maxDays : Nat) : Bool :=
  decide (0 < minDays ∧ minDays ≤ maxDays ∧ (maxDays < 181 ∨ 300 < minDays))

def conceptionWindowBounds : ConceptionPeriod → Option (Nat × Nat)
  | .statutoryWindow => some (181, 300)
  | .deviatingWindow a b => if validDeviatingBounds a b then some (a, b) else none
  | .unknown | .disputed => none

def unionDuringConception (f : DeterminationFacts) : Guard :=
  let time := match conceptionWindowBounds f.conceptionPeriod with
    | some (minDays, maxDays) =>
      match f.unionDaysBeforeBirth with
      | some days => .check s!"Festgestellte zeitliche Zuordnung ({minDays} ≤ {days} ≤ {maxDays})"
          (minDays ≤ days && days ≤ maxDays)
      | none => fact ordinaryWindowId "Tage zwischen Beiwohnen und Geburt sind festgestellt" .unknown
    | none => fact ordinaryWindowId "Maßgebliche Empfängniszeit ist festgestellt" (match f.conceptionPeriod with
        | .disputed | .deviatingWindow .. => .disputed
        | _ => .unknown)
  .all [fact determinationPresumptionId "Das gesetzlich bezeichnete Beiwohnen ist festgestellt"
      f.legallyRelevantUnionWithMother, time]

def determinationRoute (f : DeterminationFacts) : Guard :=
  fact routeToCourtId "Keine vorhandene Vaterschaft, für die das gerichtliche Feststellungsverfahren entfällt"
    (match f.existingFatherOrigin with
    | .none => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)

def protectedDonorExcluded (f : DeterminationFacts) : Guard :=
  .all [fact protectedDonorId "Die betrachtete Person ist der in § 1600d Absatz 4 bezeichnete Spender"
      f.designatedDonor,
    fact protectedDonorId "Die gesetzlich bezeichnete Befruchtungskonstellation ist extern festgestellt"
      f.legallyDesignatedAssistedSituation,
    fact protectedDonorId "Die Einrichtung erfüllt § 1a Nummer 13 des Transplantationsgesetzes"
      f.qualifyingMedicalFacility,
    fact protectedDonorId "Die Abgabe an die Entnahmeeinrichtung nach § 2 Absatz 1 Satz 1 SaRegG ist festgestellt"
      f.materialSuppliedToQualifyingCollectionFacility]

def determinationPresumption (f : DeterminationFacts) : Guard :=
  .all [fact determinationPresumptionId "Gerichtliches Feststellungsverfahren zum Fall anhängig"
      f.proceedingForJudicialDetermination, determinationRoute f, unionDuringConception f,
    .deny (fact seriousDoubtsId "Schwerwiegende Zweifel an der Vaterschaft" f.seriousPaternityDoubts)]

def judgmentEffectsClaimable (f : DeterminationFacts) (t : Tick) : Guard :=
  .all [f.judgmentEffectiveAt.byCutoff claimEffectsId "Vaterschaft ist gerichtlich festgestellt"
      t,
    .deny (fact claimEffectsId "Anderer Geltendmachungszeitpunkt kraft Gesetzes vorgesehen"
      f.effectsOtherwiseRegulated)]

structure ContestPresumptionFacts where
  procedurePending : Evidence := .unknown
  incumbentOrigin : Origin := .unknown
  acknowledgerChallenges : Evidence := .unknown
  actualDefectUnder119One : Evidence := .unknown
  actualDefectUnder123 : Evidence := .unknown
  correspondingPresumption : DeterminationFacts := {}
  deriving Repr

def acknowledgmentErrorException (f : ContestPresumptionFacts) : Guard :=
  .all [fact defectPresumptionId "Anfechtungsverfahren anhängig" f.procedurePending,
    acknowledgedFather f.incumbentOrigin defectPresumptionId,
    fact defectPresumptionId "Gerade der Anerkennende ficht die Vaterschaft an" f.acknowledgerChallenges,
    .any [fact defectPresumptionId "Anerkennung leidet unter einem Willensmangel nach § 119 Absatz 1"
        f.actualDefectUnder119One,
      fact defectPresumptionId "Anerkennung leidet unter einem Willensmangel nach § 123"
        f.actualDefectUnder123]]

def incumbentPresumption (f : ContestPresumptionFacts) : Guard :=
  .all [fact contestPresumptionId "Gerichtliches Anfechtungsverfahren anhängig" f.procedurePending,
    eligibleFatherOrigin f.incumbentOrigin contestPresumptionId, .deny (acknowledgmentErrorException f)]

def contestCorrespondingPresumption (f : ContestPresumptionFacts) : Guard :=
  .all [acknowledgmentErrorException f, unionDuringConception f.correspondingPresumption,
    .deny (fact seriousDoubtsId "Schwerwiegende Zweifel an der Vaterschaft" f.correspondingPresumption.seriousPaternityDoubts)]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) :
    Branch String := { id, sources, subject, outcome, guard }

def standingBranches (subject : String) (f : StandingFacts) : List (Branch String) :=
  let standingSources := match f.role with
    | .currentFather => [standingId, legalFatherId]
    | .claimedBiologicalFather => [standingId, otherManId, biologicalId]
    | .mother => [standingId, motherId]
    | .child => [standingId, childId]
    | _ => [standingId]
  let relation := socialRelation f.incumbentRelation true incumbentRelationId
    "Sozial-familiäre Beziehung zum bisherigen Vater rechtlich festgestellt"
  [branch subject "p-standing" standingSources "Die bezeichnete Person gehört zu den Anfechtungsberechtigten"
      (initialStanding f),
    branch subject "p-under-1600" (standingSources ++ [adultOppositionId, incumbentRelationId,
      exceptionsId, retentionId, reopeningId, fatherBarId, motherBarId])
      "Anfechtung steht der Person nach dem geprüften Ausschnitt des § 1600 offen"
      (challengePermittedUnder1600 f),
    branch subject "p-adult-opposition" [adultOppositionId] "Widerspruch des volljährigen Kindes schließt diese Anfechtung aus"
      (adultChildOppositionBar f),
    branch subject "p-social-relationship" [responsibilityId, householdId, recentId]
      "Tatsächliche Verantwortung begründet die sozial-familiäre Beziehung"
      relation,
    branch subject "p-household-inference" [householdId, responsibilityId]
      "Längeres Zusammenleben trägt hier die Regelannahme tatsächlicher Verantwortung"
      (ordinaryHouseholdInference f.incumbentRelation),
    branch subject "p-recent-paternity-inference" [recentId]
      "Die Einzelfallfeststellung bestätigt die Regelannahme bei vor weniger als einem Jahr begründeter Vaterschaft"
      (recentPaternityInference f.incumbentRelation),
    branch subject "p-minor-social-bar" [incumbentRelationId, exceptionsId, retentionId]
      "Sozial-familiäre Beziehung zum bisherigen Vater sperrt diese Anfechtung"
      (minoritySocialBar f),
    branch subject "p-concurrent-relation" [concurrentId, exceptionsId]
      "Sozial-familiäre Beziehung auch zum Anfechtenden begründet den bezeichneten Ausnahmegrund"
      (.all [protectiveIncumbentContext f, concurrentRelation f.alternatives]),
    branch subject "p-past-relation" [pastId, exceptionsId]
      "Die nicht zu vertretende Beendigung der früheren Beziehung begründet den bezeichneten Ausnahmegrund"
      (.all [protectiveIncumbentContext f, pastRelationEnded f.alternatives]),
    branch subject "p-serious-efforts" [effortId, exceptionsId]
      "Ernsthafte aus nicht zu vertretenden Gründen vergebliche Bemühungen begründen den Ausnahmegrund"
      (.all [protectiveIncumbentContext f, unsuccessfulEfforts f.alternatives]),
    branch subject "p-gross-unfairness" [unfairId, exceptionsId]
      "Grobe Unbilligkeit aus anderen nicht zu vertretenden Gründen begründet den Ausnahmegrund"
      (.all [protectiveIncumbentContext f, grosslyUnfairExclusion f.alternatives]),
    branch subject "p-social-exception" [incumbentRelationId, exceptionsId, retentionId]
      "Die Ausnahme überwindet die Schutzregel zur sozial-familiären Beziehung"
      (socialExceptionUnblocked f),
    branch subject "p-social-exception-defeated" [exceptionsId, retentionId]
      "Der erforderliche Fortbestand für das Kindeswohl verdrängt die Ausnahme"
      (socialExceptionDefeated f),
    branch subject "p-reopening-bar" [reopeningId]
      "Das Kindeswohl schließt die Anfechtung im wiederaufgenommenen Verfahren aus"
      (reopeningBar f),
    branch subject "p-father-bar" [fatherBarId] "Eigene Anfechtung des bisherigen Vaters ist ausgeschlossen"
      (fatherPersonalBar f),
    branch subject "p-mother-bar" [motherBarId] "Eigene Anfechtung der Mutter ist ausgeschlossen"
      (motherPersonalBar f)]

def declarationBranches (subject : String) (standing : StandingFacts) (f : DeclarationFacts) : List (Branch String) :=
  [branch subject "p-proxy-bar" [noProxyId] "Ein Bevollmächtigter kann die Anfechtung nicht erklären"
      (modeGuard f .appointedProxy noProxyId "Ein Bevollmächtigter handelt"),
    branch subject "p-care-personal" [caredPersonalId]
      "Der geschäftsfähige Betreute muss die Anfechtung persönlich erklären"
      (.all [fact caredPersonalId "Eine Betreuung ist für die Person festgestellt" f.capablePersonUnderCare,
        KinshipAndParentage.capacityIs caredPersonalId "Die betreute Person ist geschäftsfähig" f.capacity [.capable]]),
    branch subject "p-representative-required" [youngerRepresentativeId]
      "Geschäftsunfähigkeit oder das noch nicht vollendete 14. Lebensjahr erfordert den gesetzlichen Vertreter"
      (mustBeRepresented f),
    branch subject "p-older-limited-personal" [olderPersonalId, noRepresentativeConsentId]
      "Die ältere beschränkt geschäftsfähige Person erklärt selbst ohne Zustimmung des gesetzlichen Vertreters"
      (limitedOlderPersonal f),
    branch subject "p-mother-representation-bar" [motherRepresentationBarId, motherBarId]
      "Die nach § 1600 Absatz 6 Satz 2 ausgeschlossene Mutter kann das Kind hierbei nicht vertreten"
      (motherCannotRepresentChild standing f),
    branch subject "p-mode-legal-representative" [youngerRepresentativeId, representativeWelfareId, motherRepresentationBarId]
      "Erklärung durch befugten gesetzlichen Vertreter dient dem Wohl des Vertretenen und ist im Vertretungsausschnitt zulässig"
      (representativeDeclaration standing f),
    branch subject "p-mode-complies" [noProxyId, caredPersonalId, youngerRepresentativeId,
      olderPersonalId, noRepresentativeConsentId, representativeWelfareId, motherRepresentationBarId]
      "Die Anfechtungserklärung erfüllt die Regeln zur Abgabeperson"
      (statutoryDeclarationMode standing f)]

private def dateObserved (label source : String) (d : DateEvidence) : Guard :=
  match d with
  | .known date => fact source (label ++ s!" · {Deadlines.dateText date}") .yes
  | .notYetOccurred => fact source label .no
  | .unknown => fact source label .unknown
  | .disputed => fact source label .disputed

private def proofOfCalculation (source label : String) (result : Except ClockIssue Date) : Guard :=
  match result with
  | .ok d => fact source (label ++ s!" · {Deadlines.dateText d}") .yes
  | .error (.notYetStarted _) => fact source label .no
  | .error problem => clockProblem source problem

def deadlineBranches (subject : String) (f : DeadlineFacts) : List (Branch String) :=
  let t := proofOfCalculation knowledgeStartId "Anfechtungsfristbeginn rechtlich bestimmt" (clockStart f)
  let final := proofOfCalculation twoYearsId "Maßgebliches Ende der Anfechtungsfrist rechtlich bestimmt"
    ((legallyFinalDeadline f).map (·.2))
  let minorTiming := .check "Der Schutz des minderjährig Anfechtungsberechtigten knüpft an eigene Anfechtung an"
    (f.applicableMinorClock == .minorPersonal)
  let representativeTiming := .check "Der gesetzliche Vertreter des minderjährigen Berechtigten ficht an"
    (f.applicableMinorClock == .minorRepresentative)
  let recoveryBasis := .all [.check "Fristgrundlage nach Wegfall der Geschäftsunfähigkeit ausgewählt"
      (f.selectedClockOrigin == .recoveryOfCapacity),
    fact recoveredRightId "Der Berechtigte war geschäftsunfähig" f.previouslyIncapable,
    fact recoveredRightId "Der gesetzliche Vertreter hat die Frist nicht gewahrt" f.statutoryRepresentativeMissedDeadline,
    dateObserved "Wegfall der Geschäftsunfähigkeit festgestellt" recoveredRightId f.capacityRestored]
  let restartBasis := .all [.check "Fristneubeginn des Kindes ausgewählt" (f.selectedClockOrigin == .newKnowledgeOfChild),
    fact childRestartId "Das Kind ist Anfechtungsberechtigter" f.childIsChallenger,
    fact childRestartId "Die neu bekannten Umstände machen die Folgen der Vaterschaft unzumutbar"
      f.newlyKnownCircumstancesMakeConsequencesUnbearable,
    dateObserved "Kenntnis von diesen Umständen festgestellt" childRestartId f.newlyKnownUnbearablePaternityConsequences]
  [branch subject "p-clock-start" [knowledgeStartId, birthAndRecognitionId]
      "Der maßgebliche Fristbeginn ist nach Berücksichtigung der gesetzlichen Startgrenzen bestimmt" t,
    branch subject "p-clock-minor-own" [minorStartId, birthAndRecognitionId]
      "Minderjährigenschutz koppelt den Fristbeginn an Volljährigkeit und eigene Kenntnis"
      (.all [minorTiming, t]),
    branch subject "p-clock-minor-representative" [minorRepresentativeClockId]
      "Bei gesetzlicher Vertreteranfechtung gilt die zusätzliche Startgrenze des Satzes 2 nicht"
      representativeTiming,
    branch subject "p-clock-age-21" [age21Id]
      "Das Fristende wird im Minderjährigenschutz an der geschützten Altersgrenze ausgerichtet"
      (.all [.any [minorTiming, representativeTiming],
        proofOfCalculation age21Id "Mindestende und Grundfrist kalendarisch bestimmt" ((calendarBaseline f).map (·.2))]),
    branch subject "p-clock-recovered" [recoveredRightId]
      "Eigenes Anfechtungsrecht kann nach Wegfall der Geschäftsunfähigkeit ausgeübt werden"
      recoveryBasis,
    branch subject "p-clock-recovered-start" [recoveredStartId, recoveredRightId]
      "Fristbeginn nach Wegfall der Geschäftsunfähigkeit und eigener Kenntnis bestimmt"
      (.all [recoveryBasis, t]),
    branch subject "p-clock-child-restart" [childRestartId]
      "Die eigene Kenntnis des Kindes von unzumutbar gewordenen Folgen begründet einen Fristneubeginn"
      (.all [restartBasis, t]),
    branch subject "p-clock-last-day" [twoYearsId, knowledgeStartId, age21Id]
      "Das überprüfte kalendarische Ende der Zweijahresfrist ist bestimmt" final,
    branch subject "p-clock-timely" [twoYearsId]
      "Die gerichtliche Anfechtung ist im geprüften Fristausschnitt rechtzeitig" (timelyJudicialFiling f)]

def suspensionBranches (subject : String) (s : SuspensionFacts) : List (Branch String) :=
  [branch subject "p-social-no-suspension" [socialNoSuspensionId]
      "Die sozial-familiäre Beziehung hindert für sich genommen den Fristlauf nicht"
      (fact socialNoSuspensionId "Sozial-familiäre Beziehung im Sinne des § 1600 Absatz 3 Satz 1 liegt vor"
        s.socialRelationshipUnder1600ThreeOne),
    branch subject "p-procedure-suspends" [procedureSuspensionId]
      "Die qualifizierte Verfahrenseinleitung begründet einen Hemmungstatbestand"
      (specialProcedureSuspension s),
    branch subject "p-procedure-continuation" [continuation204Id]
      "Nachlauf, Stillstand oder Wiederaufnahme nach § 204 Absatz 2 sind entsprechend berücksichtigt"
      (section204Continuation s),
    branch subject "p-threat-suspends" [threatSuspensionId]
      "Unrechtmäßige Drohung hemmt die Anfechtungsfrist solange sie die Anfechtung verhindert"
      (unlawfulThreatSuspension s),
    branch subject "p-other-suspensions" [otherSuspensionsId]
      "Einer der entsprechend anwendbaren weiteren Hemmungsgründe ist belegt"
      (correspondingOtherSuspensions s),
    branch subject "p-suspension" [procedureSuspensionId, threatSuspensionId, otherSuspensionsId]
      "Ein berücksichtigter Hemmungs- oder Ablaufhemmungstatbestand ist belegt"
      (anySuspensionBasis s)]

private def regularWindowGuard (f : DeterminationFacts) : Guard :=
  fact ordinaryWindowId "Der gesetzliche Zeitraum vom 300. bis zum 181. Tag ist maßgeblich"
    (match f.conceptionPeriod with
      | .statutoryWindow => .yes | .deviatingWindow .. => .no | .unknown => .unknown | .disputed => .disputed)

private def alternateWindowGuard (f : DeterminationFacts) : Guard :=
  match f.conceptionPeriod with
  | .deviatingWindow a b => .check s!"Ein feststehender abweichender Zeitraum liegt außerhalb des gesetzlichen Fensters ({a} bis {b} Tage)"
      (validDeviatingBounds a b)
  | .statutoryWindow => fact deviatingWindowId "Ein feststehender Zeitraum außerhalb des Grundfensters liegt vor" .no
  | .unknown => fact deviatingWindowId "Ein feststehender Zeitraum außerhalb des Grundfensters liegt vor" .unknown
  | .disputed => fact deviatingWindowId "Ein feststehender Zeitraum außerhalb des Grundfensters liegt vor" .disputed

def determinationBranches (subject : String) (f : DeterminationFacts) (t : Tick) : List (Branch String) :=
  [branch subject "p-determination-route" [routeToCourtId]
      "Für die fehlende rechtliche Vaterschaft ist der gerichtliche Feststellungsweg maßgeblich"
      (determinationRoute f),
    branch subject "p-ordinary-conception-window" [ordinaryWindowId]
      "Gesetzlicher Zeitraum von 181 bis 300 Tagen vor Geburt einschließlich beider Grenzen"
      (regularWindowGuard f),
    branch subject "p-alternate-conception-window" [deviatingWindowId]
      "Der feststehende abweichende Empfängniszeitraum ist maßgeblich" (alternateWindowGuard f),
    branch subject "p-determination-presumption" [determinationPresumptionId, seriousDoubtsId,
      ordinaryWindowId, deviatingWindowId]
      "Die gesetzliche Vaterschaftsvermutung greift im Feststellungsverfahren" (determinationPresumption f),
    branch subject "p-determination-serious-doubts" [seriousDoubtsId, determinationPresumptionId]
      "Schwerwiegende Zweifel schließen die Vaterschaftsvermutung aus"
      (.all [fact determinationPresumptionId "Gerichtliches Feststellungsverfahren anhängig"
          f.proceedingForJudicialDetermination, determinationRoute f, unionDuringConception f,
        fact seriousDoubtsId "Schwerwiegende Zweifel an der Vaterschaft liegen vor" f.seriousPaternityDoubts]),
    branch subject "p-protected-donor" [protectedDonorId]
      "Die gesetzlich geschützte Spenderkonstellation schließt die gerichtliche Vaterschaftsfeststellung für diesen Spender aus"
      (protectedDonorExcluded f),
    branch subject "p-determined-effects" [claimEffectsId]
      "Wirkungen der festgestellten Vaterschaft können zum Bezugszeitpunkt geltend gemacht werden"
      (judgmentEffectsClaimable f t)]

def contestPresumptionBranches (subject : String) (f : ContestPresumptionFacts) : List (Branch String) :=
  [branch subject "p-contest-incumbent-presumption" [contestPresumptionId, defectPresumptionId]
      "Im Anfechtungsverfahren bleibt die Abstammung vom bisherigen Vater vermutet"
      (incumbentPresumption f),
    branch subject "p-contest-defect-exception" [defectPresumptionId]
      "Willensmangel der Anerkennung schließt im bezeichneten Fall die Regelvermutung aus"
      (acknowledgmentErrorException f),
    branch subject "p-contest-corresponding-route" [correspondingDeterminationId, defectPresumptionId]
      "Die Vermutungs- und Zeitraumregeln des § 1600d Absätze 2 und 3 sind entsprechend anzuwenden"
      (acknowledgmentErrorException f),
    branch subject "p-contest-corresponding-presumption" [correspondingDeterminationId,
      determinationPresumptionId, seriousDoubtsId, ordinaryWindowId, deviatingWindowId]
      "Die entsprechend anwendbare Vaterschaftsvermutung greift im ausgewählten Anfechtungsverfahren"
      (contestCorrespondingPresumption f)]

def consistentChallengeContext (s : StandingFacts) (d : DeclarationFacts) (f : DeadlineFacts) : Guard :=
  let origin := fact standingId "Berechtigung und Frist beziehen sich auf denselben Vaterschaftsgrund"
    (match s.affectedFatherOrigin, f.originOfPaternity with
      | .disputed, _ | _, .disputed => .disputed
      | .unknown, _ | _, .unknown => .unknown
      | a, b => if a == b then .yes else .disputed)
  let minorMode := match f.applicableMinorClock with
    | .minorPersonal => modeGuard d .personal minorStartId "Eigene Anfechtung der vormals minderjährigen Person"
    | .minorRepresentative => modeGuard d .legalRepresentative minorRepresentativeClockId
        "Der gesetzliche Vertreter des Minderjährigen ficht an"
    | .ordinary => .all []
    | .unknown => fact minorStartId "Anwendbare Regel des Minderjährigenschutzes" .unknown
    | .disputed => fact minorStartId "Anwendbare Regel des Minderjährigenschutzes" .disputed
  let clock := match f.selectedClockOrigin with
    | .newKnowledgeOfChild => roleGuard s.role .child childRestartId "Das Kind ficht an"
    | .recoveryOfCapacity => modeGuard d .personal recoveredRightId "Nach Wegfall der Geschäftsunfähigkeit ficht die Person selbst an"
    | .ordinary => .all []
    | .unknown => fact knowledgeStartId "Ausgewählter Grund des Fristbeginns" .unknown
    | .disputed => fact knowledgeStartId "Ausgewählter Grund des Fristbeginns" .disputed
  .all [origin, minorMode, clock]

def challengeUnderSelectedSections (s : StandingFacts) (d : DeclarationFacts) (f : DeadlineFacts) : Guard :=
  .all [consistentChallengeContext s d f, challengePermittedUnder1600 s,
    statutoryDeclarationMode s d, timelyJudicialFiling f]

private def noRelation : SocialRelation := {
  actualResponsibility := .no, sharedHouseholdForLongPeriod := .no,
  ordinaryInferenceOfResponsibilityApplies := .no, paternityEstablishedLessThanYear := .no,
  ordinaryNegativeInferenceAfterAssessment := .no }

private def actualRelation : SocialRelation := { noRelation with actualResponsibility := .yes }

private def noExceptions : RelationExceptions := {
  challengerRelation := noRelation, priorChallengerRelationExisted := .no,
  priorChallengerRelationEnded := .no, priorEndNotAttributableToChallenger := .no,
  seriousEfforts := .no, effortsFailed := .no, failureNotAttributableToChallenger := .no,
  reasonsOutsideOtherExceptions := .no, otherReasonsNotAttributableToChallenger := .no, grossUnfairness := .no }

private def openAdultChild : StandingFacts := {
  role := .claimedBiologicalFather, familyRolesConfirmed := .yes, affectedFatherOrigin := .acknowledgment,
  swornAttestationOfUnionInConceptionPeriod := .yes, challengerBiologicalFather := .yes,
  childAdult := .yes, childEffectiveOpposition := .no, incumbentRelation := noRelation,
  alternatives := noExceptions, welfareRequiresCurrentFatherAfterBalancing := .no,
  restoredBy185a := .no, previousIncumbentRelationshipEnded := .no,
  legallyDesignatedDonorSituation := .no, motherConsentedToDonorSituation := .no,
  affectedFatherConsentedToDonorSituation := .no, fatherKnewNonDescentAtRecognition := .no,
  motherKnewNonDescentAtConsent := .no }

private def adultOpposes : StandingFacts := { openAdultChild with childEffectiveOpposition := .yes }

private def claimedFatherNotBiological : StandingFacts := { openAdultChild with challengerBiologicalFather := .no }

private def minorProtected : StandingFacts := { openAdultChild with childAdult := .no, incumbentRelation := actualRelation }

private def concurrent : StandingFacts := {
  minorProtected with alternatives := { noExceptions with challengerRelation := actualRelation } }

private def earlierRelation : StandingFacts := {
  minorProtected with alternatives := { noExceptions with
    priorChallengerRelationExisted := .yes, priorChallengerRelationEnded := .yes,
    priorEndNotAttributableToChallenger := .yes } }

private def efforts : StandingFacts := {
  minorProtected with alternatives := { noExceptions with
    seriousEfforts := .yes, effortsFailed := .yes, failureNotAttributableToChallenger := .yes } }

private def effortsWereAtFault : StandingFacts := {
  efforts with alternatives := { efforts.alternatives with failureNotAttributableToChallenger := .no } }

private def unfair : StandingFacts := {
  minorProtected with alternatives := { noExceptions with
    reasonsOutsideOtherExceptions := .yes, otherReasonsNotAttributableToChallenger := .yes, grossUnfairness := .yes } }

private def retentionControls : StandingFacts := { concurrent with welfareRequiresCurrentFatherAfterBalancing := .yes }

private def reopenedBar : StandingFacts := {
  minorProtected with
  restoredBy185a := .yes, previousIncumbentRelationshipEnded := .yes, incumbentRelation := noRelation,
  welfareRequiresCurrentFatherAfterBalancing := .yes }

private def habitualHousehold : StandingFacts := {
  minorProtected with incumbentRelation := { noRelation with
    actualResponsibility := .unknown, sharedHouseholdForLongPeriod := .yes, ordinaryInferenceOfResponsibilityApplies := .yes } }

private def newLegalPaternity : StandingFacts := {
  minorProtected with incumbentRelation := { noRelation with
    actualResponsibility := .unknown, paternityEstablishedLessThanYear := .yes, ordinaryNegativeInferenceAfterAssessment := .yes } }

private def contradictoryRelation : StandingFacts := {
  minorProtected with incumbentRelation := { newLegalPaternity.incumbentRelation with actualResponsibility := .yes } }

private def motherStanding : StandingFacts := { openAdultChild with role := .mother }

private def motherKnows : StandingFacts := { motherStanding with motherKnewNonDescentAtConsent := .yes }

private def fatherStanding : StandingFacts := { openAdultChild with role := .currentFather }

private def fatherKnows : StandingFacts := { fatherStanding with fatherKnewNonDescentAtRecognition := .yes }

private def fatherConsented : StandingFacts := { fatherStanding with
  legallyDesignatedDonorSituation := .yes, motherConsentedToDonorSituation := .yes,
  affectedFatherConsentedToDonorSituation := .yes }

private def childStanding : StandingFacts := { minorProtected with role := .child }

private def childOfIneligibleRepresentative : StandingFacts := { childStanding with motherKnewNonDescentAtConsent := .yes }

private def capableUnderCare : DeclarationFacts := {
  mode := .personal, capacity := .capable, completedAge := some 34, capablePersonUnderCare := .yes,
  legalRepresentativeCanAct := .no, legalRepresentativeIsMother := .no, welfareOfRepresentedPerson := .no }

private def byProxy : DeclarationFacts := { capableUnderCare with mode := .appointedProxy }

private def capableCareThroughRepresentative : DeclarationFacts := { capableUnderCare with mode := .legalRepresentative }

private def youngerRepresentative : DeclarationFacts := {
  mode := .legalRepresentative, capacity := .limited, completedAge := some 13, capablePersonUnderCare := .no,
  legalRepresentativeCanAct := .yes, legalRepresentativeIsMother := .no, welfareOfRepresentedPerson := .yes }

private def incapableRepresentative : DeclarationFacts := {
  youngerRepresentative with capacity := .incapable, completedAge := some 26 }

private def youngerUnbeneficial : DeclarationFacts := { youngerRepresentative with welfareOfRepresentedPerson := .no }

private def byExcludedMother : DeclarationFacts := { youngerRepresentative with legalRepresentativeIsMother := .yes }

private def olderPersonal : DeclarationFacts := {
  youngerRepresentative with mode := .personal, completedAge := some 14, legalRepresentativeCanAct := .no }

private def olderIncorrectRepresentative : DeclarationFacts := { olderPersonal with mode := .legalRepresentative }

private def day (year : Year.Offset) (month : Month.Ordinal) (date : Day.Ordinal) : Date :=
  PlainDate.ofYearMonthDayClip year month date

private def known (year : Year.Offset) (month : Month.Ordinal) (date : Day.Ordinal) : DateEvidence :=
  .known (day year month date)

private def ordinaryDeadline : DeadlineFacts := {
  birthOfChild := known 2022 1 1, originOfPaternity := .acknowledgment, effectiveRecognition := known 2022 1 3,
  legallyRelevantKnowledgeDate := known 2021 12 1, applicableMinorClock := .ordinary,
  selectedClockOrigin := .ordinary, judicialFilingDate := known 2024 1 3, judicialFilingEffective := .yes,
  endpoint := .ordinaryEndVerifiedApplicable }

private def lateDeadline : DeadlineFacts := { ordinaryDeadline with judicialFilingDate := known 2024 1 4 }

private def recognitionNotYetEffective : DeadlineFacts := { ordinaryDeadline with effectiveRecognition := .notYetOccurred }

private def minorityPersonal : DeadlineFacts := {
  ordinaryDeadline with
  applicableMinorClock := .minorPersonal, birthOfChild := known 2008 7 14,
  claimantBirthday := known 2008 7 14, claimantOwnKnowledgeDate := known 2026 1 4,
  judicialFilingDate := known 2029 7 13 }

private def minorityRepresentative : DeadlineFacts := {
  minorityPersonal with
  applicableMinorClock := .minorRepresentative, claimantOwnKnowledgeDate := .unknown,
  judicialFilingDate := known 2024 1 3 }

private def recoveredDeadline : DeadlineFacts := {
  ordinaryDeadline with
  selectedClockOrigin := .recoveryOfCapacity, previouslyIncapable := .yes,
  statutoryRepresentativeMissedDeadline := .yes, capacityRestored := known 2023 2 1,
  claimantOwnKnowledgeDate := known 2023 2 3, judicialFilingDate := known 2025 2 3 }

private def childRestart : DeadlineFacts := {
  ordinaryDeadline with
  selectedClockOrigin := .newKnowledgeOfChild, childIsChallenger := .yes,
  newlyKnownCircumstancesMakeConsequencesUnbearable := .yes,
  newlyKnownUnbearablePaternityConsequences := known 2025 4 7, judicialFilingDate := known 2027 4 7 }

private def adjustedDeadline : DeadlineFacts := {
  lateDeadline with endpoint := .verifiedAdjustedLastDay (day 2024 3 1) }

private def deadlineAdjustmentOpen : DeadlineFacts := { lateDeadline with endpoint := .unknown }

private def impermissibleShortening : DeadlineFacts := {
  ordinaryDeadline with endpoint := .verifiedAdjustedLastDay (day 2024 1 2) }

private def closedSuspension : SuspensionFacts := {
  socialRelationshipUnder1600ThreeOne := .no, proceedingUnder1598aTwoInitiated := .no,
  challengeProceedingInitiated := .no, section204TwoAfterPeriodOrResumptionApplies := .no,
  unlawfulThreatPreventsChallenge := .no, noticeOfDisputeResolution204Four := .no,
  agreedExpertProceeding204Eight := .no, jurisdictionApplication204Thirteen := .no,
  legalAidCommunication204Fourteen := .no, forceMajeure206 := .no, representationGap210 := .no }

private def clarificationSuspension : SuspensionFacts := {
  closedSuspension with proceedingUnder1598aTwoInitiated := .yes, section204TwoAfterPeriodOrResumptionApplies := .yes }

private def challengeSuspension : SuspensionFacts := { closedSuspension with challengeProceedingInitiated := .yes }

private def alternativeSuspension : SuspensionFacts := {
  closedSuspension with
  noticeOfDisputeResolution204Four := .yes, agreedExpertProceeding204Eight := .yes,
  jurisdictionApplication204Thirteen := .yes, legalAidCommunication204Fourteen := .yes,
  section204TwoAfterPeriodOrResumptionApplies := .yes }

private def nonProceduralSuspension : SuspensionFacts := {
  closedSuspension with
  forceMajeure206 := .yes, representationGap210 := .yes,
  section204TwoAfterPeriodOrResumptionApplies := .yes }

private def socialOnly : SuspensionFacts := { closedSuspension with socialRelationshipUnder1600ThreeOne := .yes }

private def threatOnly : SuspensionFacts := { closedSuspension with unlawfulThreatPreventsChallenge := .yes }

private def courtDetermination : DeterminationFacts := {
  existingFatherOrigin := .none, proceedingForJudicialDetermination := .yes,
  legallyRelevantUnionWithMother := .yes, unionDaysBeforeBirth := some 181, conceptionPeriod := .statutoryWindow,
  seriousPaternityDoubts := .no, designatedDonor := .no, legallyDesignatedAssistedSituation := .no,
  qualifyingMedicalFacility := .no, materialSuppliedToQualifyingCollectionFacility := .no,
  judgmentEffectiveAt := { occurred := .no }, effectsOtherwiseRegulated := .no }

private def upperBoundary : DeterminationFacts := { courtDetermination with unionDaysBeforeBirth := some 300 }

private def outsideWindow : DeterminationFacts := { courtDetermination with unionDaysBeforeBirth := some 301 }

private def outsideWindowEarly : DeterminationFacts := { courtDetermination with unionDaysBeforeBirth := some 180 }

private def deviatingWindow : DeterminationFacts := {
  outsideWindow with
  unionDaysBeforeBirth := some 312, conceptionPeriod := .deviatingWindow 310 320 }

private def unclarifiedWindow : DeterminationFacts := { deviatingWindow with conceptionPeriod := .unknown }

private def graveDoubts : DeterminationFacts := { courtDetermination with seriousPaternityDoubts := .yes }

private def existingFather : DeterminationFacts := { courtDetermination with existingFatherOrigin := .marriage }

private def qualifiedDonor : DeterminationFacts := {
  courtDetermination with
  legallyRelevantUnionWithMother := .no, unionDaysBeforeBirth := none,
  designatedDonor := .yes, legallyDesignatedAssistedSituation := .yes, qualifyingMedicalFacility := .yes,
  materialSuppliedToQualifyingCollectionFacility := .yes }

private def otherDonor : DeterminationFacts := { qualifiedDonor with materialSuppliedToQualifyingCollectionFacility := .no }

private def judgment : DeterminationFacts := {
  courtDetermination with judgmentEffectiveAt := KinshipAndParentage.Event.known 12 }

private def standardContestPresumption : ContestPresumptionFacts := {
  procedurePending := .yes, incumbentOrigin := .marriage, acknowledgerChallenges := .no,
  actualDefectUnder119One := .no, actualDefectUnder123 := .no, correspondingPresumption := courtDetermination }

private def errorUnder119 : ContestPresumptionFacts := {
  standardContestPresumption with
  incumbentOrigin := .acknowledgment, acknowledgerChallenges := .yes, actualDefectUnder119One := .yes }

private def errorUnder123 : ContestPresumptionFacts := {
  errorUnder119 with
  actualDefectUnder119One := .no, actualDefectUnder123 := .yes,
  correspondingPresumption := graveDoubts }

private def acknowledgmentNoException : ContestPresumptionFacts := {
  errorUnder119 with acknowledgerChallenges := .no }

private def unresolved (g : Guard) : Bool := !g.established true && !g.established false

theorem standingAndAdultCases :
    (challengePermittedUnder1600 openAdultChild).established = true ∧
    (adultChildOppositionBar adultOpposes).established = true ∧
    (challengePermittedUnder1600 adultOpposes).established = false ∧
    (initialStanding claimedFatherNotBiological).established = false ∧
    (initialStanding motherStanding).established = true ∧ (initialStanding childStanding).established = true ∧
    (initialStanding fatherStanding).established = true := by decide

theorem minorityAndReopeningCases :
    (minoritySocialBar minorProtected).established = true ∧
    (socialExceptionUnblocked concurrent).established = true ∧
    (socialExceptionUnblocked earlierRelation).established = true ∧
    (socialExceptionUnblocked efforts).established = true ∧
    (minoritySocialBar effortsWereAtFault).established = true ∧
    (socialExceptionUnblocked unfair).established = true ∧
    (socialExceptionDefeated retentionControls).established = true ∧
    (minoritySocialBar reopenedBar).established = false ∧ (reopeningBar reopenedBar).established = true := by decide

theorem rebuttableRelationshipCases :
    socialRelationEvidence habitualHousehold.incumbentRelation true = .yes ∧
    socialRelationEvidence newLegalPaternity.incumbentRelation true = .no ∧
    (minoritySocialBar newLegalPaternity).established = false ∧
    socialRelationEvidence contradictoryRelation.incumbentRelation true = .disputed ∧
    unresolved (challengePermittedUnder1600 contradictoryRelation) = true := by decide

theorem parentalConsentAndKnowledgeCases :
    (fatherPersonalBar fatherKnows).established = true ∧ (fatherPersonalBar fatherConsented).established = true ∧
    (motherPersonalBar motherKnows).established = true ∧
    (challengePermittedUnder1600 childOfIneligibleRepresentative).established = true ∧
    (motherCannotRepresentChild childOfIneligibleRepresentative byExcludedMother).established = true ∧
    (representativeDeclaration childOfIneligibleRepresentative byExcludedMother).established = false := by decide

theorem declarationModeCases :
    (statutoryDeclarationMode childStanding youngerRepresentative).established = true ∧
    (statutoryDeclarationMode motherStanding incapableRepresentative).established = true ∧
    (statutoryDeclarationMode childStanding youngerUnbeneficial).established = false ∧
    (statutoryDeclarationMode childStanding olderPersonal).established = true ∧
    (statutoryDeclarationMode childStanding olderIncorrectRepresentative).established = false ∧
    (statutoryDeclarationMode motherStanding capableUnderCare).established = true ∧
    (statutoryDeclarationMode motherStanding capableCareThroughRepresentative).established = false ∧
    (statutoryDeclarationMode motherStanding byProxy).established = false := by decide

theorem calendarAndAgeCases :
    (clockStart ordinaryDeadline).toOption = some (day 2022 1 3) ∧
    (timelyJudicialFiling ordinaryDeadline).established = true ∧
    (timelyJudicialFiling lateDeadline).established = false ∧
    unresolved (timelyJudicialFiling recognitionNotYetEffective) = true ∧
    (clockStart minorityPersonal).toOption = some (day 2026 7 14) ∧
    (clockStart minorityRepresentative).toOption = some (day 2022 1 3) ∧
    ((calendarBaseline minorityRepresentative).map (·.2)).toOption = some (day 2029 7 13) ∧
    (timelyJudicialFiling minorityPersonal).established = true := by decide

theorem renewedAndAdjustedClockCases :
    (clockStart recoveredDeadline).toOption = some (day 2023 2 3) ∧
    (clockStart childRestart).toOption = some (day 2025 4 7) ∧
    (timelyJudicialFiling childRestart).established = true ∧
    (timelyJudicialFiling adjustedDeadline).established = true ∧
    unresolved (timelyJudicialFiling deadlineAdjustmentOpen) = true ∧
    unresolved (timelyJudicialFiling impermissibleShortening) = true := by decide

theorem suspensionCases :
    (specialProcedureSuspension clarificationSuspension).established = true ∧
    (specialProcedureSuspension challengeSuspension).established = true ∧
    (section204Continuation clarificationSuspension).established = true ∧
    (section204Continuation alternativeSuspension).established = true ∧
    (correspondingOtherSuspensions nonProceduralSuspension).established = true ∧
    (section204Continuation nonProceduralSuspension).established = false ∧
    (anySuspensionBasis socialOnly).established false = true ∧
    (unlawfulThreatSuspension threatOnly).established = true ∧
    (anySuspensionBasis threatOnly).established = true := by decide

theorem presumptionAndWindowCases :
    (determinationPresumption courtDetermination).established = true ∧
    (determinationPresumption upperBoundary).established = true ∧
    (determinationPresumption outsideWindow).established = false ∧
    (determinationPresumption outsideWindowEarly).established = false ∧
    (determinationPresumption deviatingWindow).established = true ∧
    unresolved (determinationPresumption unclarifiedWindow) = true ∧
    (determinationPresumption graveDoubts).established = false ∧
    (determinationRoute existingFather).established = false := by decide

theorem contestPresumptionCases :
    (incumbentPresumption standardContestPresumption).established = true ∧
    (incumbentPresumption errorUnder119).established = false ∧
    (contestCorrespondingPresumption errorUnder119).established = true ∧
    (acknowledgmentErrorException errorUnder123).established = true ∧
    (contestCorrespondingPresumption errorUnder123).established = false ∧
    (incumbentPresumption acknowledgmentNoException).established = true := by decide

theorem protectionAndEffectCases :
    (protectedDonorExcluded qualifiedDonor).established = true ∧
    (determinationPresumption qualifiedDonor).established false = true ∧
    (protectedDonorExcluded otherDonor).established = false ∧
    (judgmentEffectsClaimable judgment 10).established = false ∧
    (judgmentEffectsClaimable judgment 14).established = true := by decide

theorem integratedChallengeCase :
    (challengeUnderSelectedSections motherStanding capableUnderCare ordinaryDeadline).established = true ∧
    (challengeUnderSelectedSections motherStanding byProxy ordinaryDeadline).established = false ∧
    (challengeUnderSelectedSections motherStanding capableUnderCare lateDeadline).established = false ∧
    unresolved (consistentChallengeContext motherStanding capableUnderCare
      { ordinaryDeadline with originOfPaternity := .marriage }) = true ∧
    (challengeUnderSelectedSections motherStanding capableUnderCare childRestart).established = false := by decide

private def demo (id description : String) (bs : List (Branch String))
    (issues : List String := []) : PackageCase := { id, description, findings := bs, issues }

private def standingCase (id text : String) (f : StandingFacts) : PackageCase :=
  demo id text (standingBranches "Anfechtung der Vaterschaft für Kind K" f)

private def modeCase (id text : String) (s : StandingFacts) (f : DeclarationFacts) : PackageCase :=
  demo id text (declarationBranches "Anfechtungserklärung" s f)

private def timingCase (id text : String) (f : DeadlineFacts) : PackageCase :=
  demo id text (deadlineBranches "Gerichtliche Anfechtung" f)

private def suspensionCase (id text : String) (f : SuspensionFacts) : PackageCase :=
  demo id text (suspensionBranches "Anfechtungsfrist" f)

private def judicialCase (id text : String) (f : DeterminationFacts) (t : Tick := 20) : PackageCase :=
  { (demo id text (determinationBranches "Vaterschaft zu Kind K" f t)) with asOf := some t }

private def presumptionCase (id text : String) (f : ContestPresumptionFacts) : PackageCase :=
  demo id text (contestPresumptionBranches "Anfechtungsverfahren zu Kind K" f)

def package : Package := {
  id := "paternity-proceedings", title := "Anfechtung und gerichtliche Feststellung der Vaterschaft nach §§ 1600–1600d BGB", cases := [
    standingCase "PAT-ADULT-NO-OPPOSITION" "Der leibliche Vater hat die erforderliche Versicherung abgegeben. Das volljährige Kind widerspricht ausdrücklich nicht." openAdultChild,
    standingCase "PAT-ADULT-OPPOSES" "Das volljährige Kind widerspricht der Anfechtung des leiblichen Vaters." adultOpposes,
    standingCase "PAT-OATH-NOT-SUFFICIENT" "Die eidesstattliche Versicherung ist abgegeben. Der Anfechtende ist ausdrücklich nicht leiblicher Vater." claimedFatherNotBiological,
    standingCase "PAT-MINOR-SOCIAL-BAR" "Das minderjährige Kind und der bisherige Vater haben eine sozial-familiäre Beziehung. Keine der vier Rückausnahmen greift." minorProtected,
    standingCase "PAT-MINOR-CONCURRENT" "Zum leiblichen Anfechtenden besteht ebenfalls eine sozial-familiäre Beziehung. Die Kindeswohl-Gegenausnahme greift nicht." concurrent,
    standingCase "PAT-MINOR-PRIOR-RELATION" "Eine frühere Beziehung zum leiblichen Anfechtenden ist aus von ihm nicht zu vertretenden Gründen beendet." earlierRelation,
    standingCase "PAT-MINOR-EFFORTS" "Ernsthafte Bemühungen blieben aus vom leiblichen Anfechtenden nicht zu vertretenden Gründen erfolglos." efforts,
    standingCase "PAT-MINOR-EFFORTS-AT-FAULT" "Der leibliche Anfechtende hat den Misserfolg seiner Bemühungen zu vertreten." effortsWereAtFault,
    standingCase "PAT-MINOR-UNFAIR" "Der Ausschluss wäre aus anderen, vom Anfechtenden nicht zu vertretenden Gründen grob unbillig." unfair,
    standingCase "PAT-MINOR-RETENTION" "Die gleichzeitige Beziehung zum leiblichen Vater ist belegt. Nach Abwägung ist der Fortbestand der bisherigen Vaterschaft für das Kindeswohl erforderlich." retentionControls,
    standingCase "PAT-REOPENED-BAR" "Nach Wiederaufnahme gemäß § 185a FamFG ist die frühere Beziehung beendet. Das Kindeswohl erfordert die bisherige Vaterschaft weiterhin." reopenedBar,
    standingCase "PAT-HOUSEHOLD" "Die Regelannahme tatsächlicher Verantwortung durch längeres Zusammenleben trägt im Fall." habitualHousehold,
    standingCase "PAT-RECENT" "Die erst vor weniger als einem Jahr begründete Vaterschaft erfüllt nach Einzelfallprüfung die negative Regelannahme zum Schutz der Beziehung." newLegalPaternity,
    standingCase "PAT-CONFLICT-RELATION" "Festgestellte Verantwortung und angeblich zugleich tragfähige negative Regelannahme stehen im Widerspruch." contradictoryRelation,
    standingCase "PAT-STANDING-MOTHER" "Die Mutter gehört als solche zum Kreis der Anfechtungsberechtigten." motherStanding,
    standingCase "PAT-STANDING-CHILD" "Das Kind gehört zum Kreis der Anfechtungsberechtigten." childStanding,
    standingCase "PAT-STANDING-FATHER" "Der bisherige Vater nach § 1592 Nummer 2 ficht an." fatherStanding,
    standingCase "PAT-FATHER-KNEW" "Bei der Anerkennung kannte der inzwischen rechtliche Vater die fehlende leibliche Abstammung." fatherKnows,
    standingCase "PAT-FATHER-DONOR-CONSENT" "Die gesetzliche Drittspendenkonstellation und beide Einwilligungen sind als rechtliche Tatsachen festgestellt." fatherConsented,
    standingCase "PAT-MOTHER-KNEW" "Die Mutter wusste bei ihrer Zustimmung, dass das Kind nicht vom Anerkennenden abstammt." motherKnows,
    modeCase "PAT-MOTHER-CANNOT-REPRESENT" "Die wegen eigener Kenntnis ausgeschlossene Mutter will das Kind in der Anfechtung vertreten." childOfIneligibleRepresentative byExcludedMother,
    modeCase "PAT-NO-PROXY" "Nur ein rechtsgeschäftlich Bevollmächtigter erklärt für die Anfechtungsberechtigte." motherStanding byProxy,
    modeCase "PAT-CARE-SELF" "Eine geschäftsfähige betreute Person erklärt persönlich." motherStanding capableUnderCare,
    modeCase "PAT-CARE-REPRESENTED" "Für die geschäftsfähige betreute Person will ein Vertreter erklären." motherStanding capableCareThroughRepresentative,
    modeCase "PAT-UNDER-FOURTEEN" "Für das dreizehnjährige Kind erklärt der gesetzliche Vertreter zu dessen Wohl." childStanding youngerRepresentative,
    modeCase "PAT-INCAPABLE-REPRESENTED" "Für die geschäftsunfähige Anfechtungsberechtigte erklärt ihr befugter Vertreter zu ihrem Wohl." motherStanding incapableRepresentative,
    modeCase "PAT-REPRESENTED-WELFARE-NO" "Für das jüngere Kind erklärt der Vertreter eine ausdrücklich nicht seinem Wohl dienende Anfechtung." childStanding youngerUnbeneficial,
    modeCase "PAT-OLDER-PERSONAL" "Das beschränkt geschäftsfähige vierzehnjährige Kind erklärt selbst." childStanding olderPersonal,
    modeCase "PAT-OLDER-WRONG-REPRESENTATIVE" "Für das beschränkt geschäftsfähige vierzehnjährige Kind erklärt nur der gesetzliche Vertreter." childStanding olderIncorrectRepresentative,
    timingCase "PAT-CLOCK-ORDINARY-LAST-DAY" "Frühere Kenntnis wird durch Geburt und wirksame Anerkennung zeitlich begrenzt. Die gerichtliche Anfechtung liegt am geprüften letzten Tag." ordinaryDeadline,
    timingCase "PAT-CLOCK-LATE" "Gerichtliche Anfechtung einen Tag nach dem geprüften letzten Tag." lateDeadline,
    timingCase "PAT-CLOCK-RECOGNITION-PENDING" "Die Anerkennung ist noch nicht wirksam geworden." recognitionNotYetEffective,
    timingCase "PAT-CLOCK-MINOR-SELF" "Das Kind erfuhr die Umstände als Minderjähriger. Maßgeblich sind Eintritt der Volljährigkeit, eigene Kenntnis und Mindestende bei 21." minorityPersonal,
    timingCase "PAT-CLOCK-MINOR-REPRESENTATIVE" "Für das minderjährige Kind hat sein gesetzlicher Vertreter gerichtlich angefochten. Die besondere Startgrenze nach Satz 2 ist aufgehoben." minorityRepresentative,
    timingCase "PAT-CLOCK-RECOVERY" "Der gesetzliche Vertreter focht für die geschäftsunfähige Person nicht rechtzeitig an. Nach dem Wegfall erlangte sie selbst die maßgebliche Kenntnis." recoveredDeadline,
    timingCase "PAT-CLOCK-CHILD-RESTART" "Das Kind erlangte später eigene Kenntnis von Umständen, die die Folgen der Vaterschaft für es unzumutbar machen." childRestart,
    timingCase "PAT-CLOCK-EXTENDED" "Ein späteres rechtliches Ende ist unter Berücksichtigung der anwendbaren Hemmungen festgestellt." adjustedDeadline,
    timingCase "PAT-CLOCK-END-OPEN" "Der kalendarische Ausgangspunkt ist belegt, das rechtlich angepasste Ende noch nicht." deadlineAdjustmentOpen,
    timingCase "PAT-CLOCK-INCONSISTENT" "Das behauptete angepasste Fristende liegt vor dem geschützten kalendarischen Ausgangsende." impermissibleShortening,
    suspensionCase "PAT-SUSPENSION-CLARIFICATION" "Das Verfahren nach § 1598a Absatz 2 wurde eingeleitet. Die entsprechende § 204 Absatz 2-Anwendung ist festgestellt." clarificationSuspension,
    suspensionCase "PAT-SUSPENSION-CONTEST" "Das gerichtliche Anfechtungsverfahren wurde als gesetzlich bezeichneter Hemmungsgrund eingeleitet." challengeSuspension,
    suspensionCase "PAT-SUSPENSION-SOCIAL-NO" "Nur die sozial-familiäre Beziehung liegt vor. Sie begründet keine Hemmung." socialOnly,
    suspensionCase "PAT-SUSPENSION-THREAT" "Eine widerrechtliche Drohung hindert die Person an der Anfechtung." threatOnly,
    suspensionCase "PAT-SUSPENSION-ALTERNATIVE" "Die entsprechend anwendbaren Verfahrensgründe nach § 204 sind fachlich festgestellt." alternativeSuspension,
    suspensionCase "PAT-SUSPENSION-NONPROCEDURAL" "Höhere Gewalt und eine Vertretungslücke wirken nach den entsprechenden Vorschriften. Daraus allein folgt kein Nachlauf nach § 204 Absatz 2." nonProceduralSuspension,
    judicialCase "PAT-DETERMINATION-181" "Keine bestehende Vaterschaft. Das rechtlich bezeichnete Beiwohnen ist am 181. Tag vor Geburt und ohne schwerwiegende Zweifel festgestellt." courtDetermination,
    judicialCase "PAT-DETERMINATION-300" "Das rechtlich bezeichnete Beiwohnen ist am 300. Tag vor Geburt festgestellt." upperBoundary,
    judicialCase "PAT-DETERMINATION-301" "Am 301. Tag liegt das festgestellte Beiwohnen außerhalb des gewöhnlichen Empfängniszeitraums." outsideWindow,
    judicialCase "PAT-DETERMINATION-180" "Am 180. Tag liegt das festgestellte Beiwohnen außerhalb des gewöhnlichen Empfängniszeitraums." outsideWindowEarly,
    judicialCase "PAT-DETERMINATION-DEVIATING" "Der abweichende Zeitraum und das Beiwohnen gerade in ihm sind belegt." deviatingWindow,
    judicialCase "PAT-DETERMINATION-WINDOW-OPEN" "Die für den konkreten Fall maßgebliche Empfängniszeit bleibt ungeklärt." unclarifiedWindow,
    judicialCase "PAT-DETERMINATION-DOUBTS" "Innerhalb des Zeitraums ist das Beiwohnen festgestellt. Es bestehen schwerwiegende Zweifel an der Vaterschaft." graveDoubts,
    judicialCase "PAT-DETERMINATION-OTHER-FATHER" "Ein rechtlicher Vater ist bereits nach der Ehe bei Geburt zugeordnet." existingFather,
    judicialCase "PAT-DETERMINATION-PROTECTED-DONOR" "Alle Merkmale der gesetzlich eingegrenzten Spenderkonstellation sind extern festgestellt. Ein Beiwohnen wird ausdrücklich verneint." qualifiedDonor,
    judicialCase "PAT-DETERMINATION-NONQUALIFYING-DONOR" "Die gesetzlich bezeichnete Abgabe an eine entsprechende Einrichtung fehlt ausdrücklich." otherDonor,
    judicialCase "PAT-JUDGMENT-EFFECT-AFTER" "Die rechtlich wirksame Feststellung liegt zum Beurteilungszeitpunkt bereits vor." judgment 14,
    judicialCase "PAT-JUDGMENT-EFFECT-BEFORE" "Die rechtlich wirksame Feststellung wird erst nach dem Beurteilungszeitpunkt eintreten." judgment 10,
    presumptionCase "PAT-CONTEST-PRESUMPTION" "Bei Anfechtung der nach Ehe bestehenden Vaterschaft bleibt die gesetzliche Vermutung bestehen." standardContestPresumption,
    presumptionCase "PAT-CONTEST-119" "Der Anerkennende ficht selbst an. Ein festgestellter Willensmangel nach § 119 Absatz 1 führt zur entsprechenden Vermutung nach § 1600d." errorUnder119,
    presumptionCase "PAT-CONTEST-123-DOUBTS" "Der Anerkennende ficht bei einem festgestellten Willensmangel nach § 123 an. Für die entsprechend zu prüfende Vermutung bestehen schwerwiegende Zweifel." errorUnder123,
    presumptionCase "PAT-CONTEST-OTHER-CHALLENGER" "Obwohl ein Willensmangel feststeht, ficht ausdrücklich nicht der Anerkennende an." acknowledgmentNoException,
    demo "PAT-INTEGRATED" "Die Mutter ist anfechtungsberechtigt, erklärt persönlich und hat die gerichtliche Frist gewahrt."
      (standingBranches "Vaterschaft zu Kind K" motherStanding ++
        declarationBranches "Anfechtungserklärung" motherStanding capableUnderCare ++
        deadlineBranches "Gerichtliche Anfechtung" ordinaryDeadline ++
        [branch "Gerichtliche Anfechtung" "p-integrated" [standingId, motherId, caredPersonalId, twoYearsId]
          "Die geprüften Voraussetzungen zur Berechtigung, Abgabeperson und Frist sind vereinbar erfüllt"
          (challengeUnderSelectedSections motherStanding capableUnderCare ordinaryDeadline)])] }

end GermanLegalLean.BGB.PaternityProceedings
