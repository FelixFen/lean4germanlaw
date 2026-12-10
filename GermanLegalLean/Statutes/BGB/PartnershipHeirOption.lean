import GermanLegalLean.Statutes.BGB.PartnershipMemberExit
import GermanLegalLean.Statutes.BGB.PartnershipStatusChangeLiability
import GermanLegalLean.Statutes.BGB.PartnershipSharesAndRights

namespace GermanLegalLean.BGB.PartnershipHeirOption

open PartnershipMembershipTermination (MemberKey Notice)
open PartnershipMemberExit (Review ReviewedSpecialNotice)
open PartnershipPartnerLiability (Matter MemberAt Debt)
open PartnershipFormationAndSeat (Members distinctPeople)
open PartnershipSharesAndRights (DeathShare)
open PaidBusinessManagement (fact gap ordered chronology)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat)

abbrev proposalSource := "bgb.724.1.1.heir-may-request-limited-partner-position-with-his-inherited-share"
abbrev specialNoticeSource := "bgb.724.2.1.rejection-or-impossibility-permits-immediate-notice"
abbrev threeMonthSource := "bgb.724.3.1.three-month-window-starts-with-knowledge-of-the-inheritance"
abbrev representationSource := "bgb.724.3.2.apply-section-210-to-the-running-period"
abbrev disclaimerSource := "bgb.724.3.3.open-disclaimer-window-extends-the-option-period"
abbrev limitedLiabilitySource := "bgb.724.4.1.timely-exit-dissolution-or-limited-role-enables-estate-liability"

structure HeirKey where
  membership : MemberKey
  deceased : String
  inheritedInterest : String
  successionEvent : String
  deriving BEq, Repr

structure HeirCase where
  key : HeirKey
  passed : DeathShare
  noApplicableVariationOfStatutoryOption : Evidence := .unknown
  actualContinuationWithThisHeir : Evidence := .unknown
  deriving Repr

def HeirCase.succession (h : HeirCase) (m : Matter) : Guard :=
  let k := h.key
  .all [k.membership.inSociety m,
    .check "Erblasser, bestimmter Gesellschaftsanteil, gesetzlicher oder gewillkürter Nachfolger und Todesereignis sind genau zugeordnet"
      (h.passed.ref == k.membership.society && h.passed.deceased == k.deceased &&
        h.passed.death.name == k.successionEvent && h.passed.interest == k.inheritedInterest),
    h.passed.successor m.company k.membership.member,
    fact proposalSource "Die Gesellschaft wurde mit genau dieser erblich begründeten Mitgliedschaft tatsächlich fortgesetzt"
      h.actualContinuationWithThisHeir,
    fact proposalSource "Die konkret anwendbare gesellschaftsvertragliche Regel belässt dieses gesetzliche Wahlrecht"
      h.noApplicableVariationOfStatutoryOption]

def HeirCase.withInterest (h : HeirCase) (m : Matter) (next : Rat → Guard) : Guard :=
  let who := h.key.membership.member
  .all [h.succession m,
    fact proposalSource "Kreis der rechtlich erfassten Nachfolger an genau diesem Anteil ist vollständig bestimmt"
      h.passed.completeEligibleHeirsForClause,
    match h.passed.heirs with
    | [_] => h.passed.shareHeldAtDeath.checked "Rechtlich bestimmter Anteil des Erblassers im Todeszeitpunkt" [proposalSource] fun q =>
        .all [.check "Zugeteilter Anteil ist positiv und höchstens der volle Gesellschaftsanteil" (0 < q && q ≤ 1),next q]
    | _ => h.passed.withAllocatedHeirQuota m.company who next]

inductive CommercialEligibility where
  | nonCommercialTrade (activity : String) (withinSection107NotSection1II : Evidence)
  | ownProperty (activity : String) (managesOwnPropertyOnly : Evidence)
  | sharedProfession (profession : String) (exercisedJointlyByMembers : Evidence)
      (professionalLawAllowsThisRegistration : Evidence)
  | excluded (reason : String) (outsideSection107I : Evidence)
  | unknown | disputed
  deriving Repr

def CommercialEligibility.permitted (route : CommercialEligibility) : Guard :=
  let description (purpose : String) :=
    Guard.check "Die für diese Gesellschaft und diesen Zeitpunkt beurteilte Betätigung ist konkret bezeichnet" !purpose.isEmpty
  match route with
  | .nonCommercialTrade purpose e =>
    .all [description purpose,fact proposalSource "Bestimmter Betrieb ist Gewerbe im Sinne des § 107 Abs. 1 HGB ohne Handelsgewerbe nach § 1 Abs. 2 HGB" e]
  | .ownProperty purpose e =>
    .all [description purpose,fact proposalSource "Der Gesellschaftszweck ist auf Verwaltung eigenen Vermögens beschränkt" e]
  | .sharedProfession purpose joint allowed =>
    .all [description purpose,fact proposalSource "Die Mitglieder üben die konkret bezeichneten Freien Berufe gemeinsam aus" joint,
      fact proposalSource "Gerade das anwendbare Berufsrecht gestattet die Eintragung für die konkrete gemeinsam ausgeübte Tätigkeit" allowed]
  | .excluded reason e => .all [description reason,.deny (fact proposalSource "Eintragungsvoraussetzungen nach § 107 Abs. 1 HGB sind ausgeschlossen" e)]
  | .unknown => gap proposalSource "Rechtlich eingeordnete Geschäftstätigkeit und konkret anwendbares Berufsrecht"
  | .disputed => fact proposalSource "Voraussetzungen nach § 107 Abs. 1 HGB sind streitig" .disputed

structure EligibilityAt where
  key : HeirKey
  testedAt : Tick
  kind : CommercialEligibility
  deriving Repr

def EligibilityAt.permits (e : EligibilityAt) (h : HeirCase) (during : Tick) : Guard :=
  if e.key != h.key || e.testedAt != during then
    gap proposalSource "Eintragungseignung betrifft diese fortgesetzte Gesellschaft und genau den ausgeübten Wahlrechtsschritt"
  else e.kind.permitted

structure StatutoryKnowledge where
  key : HeirKey
  occurred : Occurrence
  actuallyKnewOfThisDevolution : Evidence := .unknown
  followedDeathAtSharedMarker : Evidence := .unknown
  deriving Repr

def StatutoryKnowledge.bound (k : StatutoryKnowledge) (h : HeirCase) (m : Matter) : Guard := .all [
  .check "Kenntnisakte betrifft den konkreten Erbanfall dieses verstorbenen Gesellschafters für diesen Erben"
    (k.key == h.key && !k.occurred.name.isEmpty),
  k.occurred.observed m.asOf "Tatsächlich erlangte Kenntnis des Erben von dem konkreten Erbanfall" [threeMonthSource],
  ordered threeMonthSource "Kenntnis vom erfolgten Erbanfall setzt den tatsächlichen Erbfall voraus"
    h.passed.death k.occurred k.followedDeathAtSharedMarker,
  fact threeMonthSource "Der bezeichnete Erbe hat von genau diesem Erbanfall tatsächlich Kenntnis erlangt"
    k.actuallyKnewOfThisDevolution]

inductive RepresentationEffect where
  | cleared (didNotModifyThisDeadline : Evidence)
  | adjusted (afterProtection : Tick) (legalEffectUnderSection210ForThisHeir : Evidence)
  | unknown | disputed
  deriving Repr

inductive DisclaimerAtDeadline where
  | closed (checkedNegativelyForThisOriginAndDate : Evidence)
  | stillOpen (firstExcluded : Tick) (legallyAssessedStillOpenAtRelevantDeadline : Evidence)
  | unknown | disputed
  deriving Repr

structure Window where
  key : HeirKey
  knowledge : StatutoryKnowledge
  ordinaryFirstExcluded : Tick
  legallyDeterminedThreeMonths : Evidence := .unknown
  representation : RepresentationEffect
  disclaimer : DisclaimerAtDeadline
  disclaimerReviewedAt : Tick
  deriving Repr

def Window.withRegularBoundary (w : Window) (h : HeirCase) (m : Matter) (next : Tick → Guard) : Guard :=
  .all [
    .check "Kalenderzeitraum, Ausgangswissen und Erbfall beziehen sich auf dieselbe Nachfolge"
      (w.key == h.key && w.knowledge.occurred.atTime < w.ordinaryFirstExcluded),
    w.knowledge.bound h m,
    fact threeMonthSource "Die vom zugeordneten Kenntnisereignis ausgehende gewöhnliche gesetzliche Dreimonatsgrenze ist rechtlich bestimmt"
      w.legallyDeterminedThreeMonths,
    next w.ordinaryFirstExcluded]

def Window.withAdjustedBoundary (w : Window) (h : HeirCase) (m : Matter) (next : Tick → Guard) : Guard :=
  w.withRegularBoundary h m fun regular => match w.representation with
    | .cleared noChange => .all [
      fact representationSource "Die entsprechende Anwendung des § 210 ändert die Frist für den Erben in dieser konkreten Lage nicht" noChange,
      next regular]
    | .adjusted later applied => .all [
      (if applied == .yes && later < regular then
        fact representationSource "Die als rechtliche Wirkung des § 210 belegte Vorverlegung ist mit der gewöhnlichen Grenze unvereinbar" .disputed
      else .check "Belegter §-210-Effekt kann die maßgebliche Grenze nicht vorverlegen" (regular ≤ later)),
      fact representationSource "Gerade für diesen Erben und Zeitraum ist die konkrete Wirkung des § 210 rechtlich bestimmt" applied,
      next later]
    | .unknown => gap representationSource "Vertretungs- und Fristlage nach § 210 für genau diesen Erben"
    | .disputed => fact representationSource "Berücksichtigung des § 210 für diesen Erben ist streitig" .disputed

def Window.withLastBoundary (w : Window) (h : HeirCase) (m : Matter) (next : Tick → Guard) : Guard :=
  w.withAdjustedBoundary h m fun adjusted =>
    if w.disclaimerReviewedAt != adjusted then
      gap disclaimerSource "Fortbestand des Ausschlagungsrechts ist gerade am rechtlich maßgeblichen Dreimonatsende beurteilt"
    else match w.disclaimer with
    | .closed verified => .all [
      fact disclaimerSource "Bei maßgeblichem Ablauf besteht nach der konkreten Rechtsprüfung kein noch offenes erbrechtliches Ausschlagungsrecht" verified,
      next adjusted]
    | .stillOpen last verified => .all [
      (if verified == .yes && last ≤ adjusted then
        fact disclaimerSource "Die bestätigte frühere Ausschlagungsgrenze widerspricht dem am Stichtag noch offenen Ausschlagungsrecht" .disputed
      else .check "Noch offenes Ausschlagungsrecht reicht über das maßgebliche Dreimonatsende hinaus" (adjusted < last)),
      fact disclaimerSource "Das für den bezeichneten Erbfall noch bestehende Ausschlagungsrecht und die spätere rechtliche Grenze sind bestimmt" verified,
      next last]
    | .unknown => gap disclaimerSource "Konkrete Möglichkeit und Ende der Ausschlagung zu diesem Zeitpunkt"
    | .disputed => fact disclaimerSource "Fortbestand des Ausschlagungsrechts ist streitig" .disputed

def Window.timely (w : Window) (h : HeirCase) (m : Matter) (act : Occurrence) : Guard :=
  let within := fun (boundary : Tick) =>
    Guard.check "Der konkrete Vorgang liegt vor der einschlägigen rechtlich bestimmten Ausschlussgrenze"
      (h.passed.death.atTime ≤ act.atTime && act.atTime < boundary)
  let exact := w.withLastBoundary h m within
  .all [act.observed m.asOf "Bezeichneter Vorgang der Ausübung oder tatsächlichen Änderung" [threeMonthSource],
    chronology threeMonthSource [h.passed.death,w.knowledge.occurred,act],
    if exact.premises.any (·.evidence == .disputed) then exact
    else .any [w.withRegularBoundary h m within,exact]]

structure ApplicationKey where
  heir : HeirKey
  identifier : String
  deriving BEq, Repr

structure Delivery where
  application : ApplicationKey
  recipient : String
  receipt : Occurrence
  legallyReceivedThisApplication : Evidence := .unknown
  afterIssueAtSharedMarker : Evidence := .unknown
  memberAtAccess : MemberAt
  deriving Repr

structure Application where
  key : ApplicationKey
  issued : Occurrence
  recipients : Members
  deliveries : List Delivery
  eligibility : EligibilityAt
  claimedContribution : Rat
  appliesForLimitedPartnerAndRecognitionAsContribution : Evidence := .unknown
  deriving Repr

def Application.lastReceipt (a : Application) : Tick :=
  a.deliveries.foldl (fun current delivery => max current delivery.receipt.atTime) a.issued.atTime

def Application.qualified (a : Application) (h : HeirCase) (w : Window) (m : Matter) : Guard :=
  let heir := h.key.membership.member
  let other := a.recipients.people.filter (· != heir)
  .all [h.withInterest m fun own =>
      .check "Die beantragte Kommanditeinlage entspricht genau dem individuell erbrechtlich übernommenen Gesellschaftsanteil"
        (a.claimedContribution == own),
    .check "Wahlbegehren wurde vom konkret bezeichneten Erben für dessen Mitgliedschaft und Anteil abgegeben"
      (a.key.heir == h.key && !a.key.identifier.isEmpty && !a.issued.name.isEmpty && a.recipients.people.contains heir),
    a.recipients.matches m.company.formation a.issued.atTime proposalSource,
    a.issued.observed m.asOf "Konkreter Antrag auf die Stellung als Kommanditist ist erklärt" [proposalSource],
    ordered proposalSource "Ausübung des Antragsrechts setzt den festgestellten Erbanfall dieses Gesellschaftsanteils voraus"
      h.passed.death a.issued .unknown,
    a.eligibility.permits h a.lastReceipt,
    chronology proposalSource (a.issued :: h.passed.death :: a.deliveries.map (·.receipt)),
    fact proposalSource "Antrag benennt Stellung als Kommanditist und Anerkennung des genau übernommenen Anteils als Einlage"
      a.appliesForLimitedPartnerAndRecognitionAsContribution,
    .check "Vollständig festgestellter Kreis aller anderen Gesellschafter empfängt den Antrag"
      ((a.deliveries.map (·.recipient)).length == other.length && distinctPeople (a.deliveries.map (·.recipient)) &&
        a.deliveries.all (fun d => other.contains d.recipient)),
    .all (a.deliveries.map fun d => .all [
      .check "Der konkrete Empfang bezieht sich auf diesen Antrag und einen bezeichneten anderen Gesellschafter"
        (d.application == a.key && !d.receipt.name.isEmpty),
      ordered proposalSource "Rechtlicher Empfang folgt der konkreten Antragserklärung" a.issued d.receipt d.afterIssueAtSharedMarker,
      fact proposalSource "Der konkret bezeichnete Antrag ging diesem bestimmten anderen Gesellschafter rechtlich zu"
        d.legallyReceivedThisApplication,
      d.memberAtAccess.encompasses m d.recipient d.receipt.atTime proposalSource,
      w.timely h m d.receipt])]

inductive NoticeGround where
  | applicationNotAccepted (requested : Application) (responseTo : ApplicationKey)
      (refusal : Occurrence) (legallyNotAcceptedByOtherPartners : Evidence)
  | continuationImpossible (key : HeirKey) (atTime : Tick) (reason : String)
      (cannotContinueInLimitedPartnershipForm : Evidence)
  | unknown | disputed
  deriving Repr

structure SuccessorNotice where
  exitNotice : Notice
  heirAtAccess : MemberAt
  ground : NoticeGround
  deriving Repr

def SuccessorNotice.authorized (q : SuccessorNotice) (h : HeirCase) (w : Window) (m : Matter) : Guard :=
  let s := specialNoticeSource
  .all [h.succession m,
    .check "Die fristlose Kündigung bezieht sich auf genau die erblich erworbene Mitgliedschaft"
      (q.exitNotice.key.member == h.key.membership),
    q.exitNotice.byMember q.heirAtAccess m s,
    w.timely h m q.exitNotice.received,
    match q.ground with
    | .applicationNotAccepted a response why refused => .all [
      a.qualified h w m,
      .check "Die festgestellte Nichtannahme betrifft genau diesen wirksamen Antrag" (response == a.key && !why.name.isEmpty),
      chronology s (q.exitNotice.issued :: q.exitNotice.received :: a.issued :: why :: a.deliveries.map (·.receipt)),
      why.observed m.asOf "Tatsächlich feststehende Nichtannahme des Antrags" [s],
      .all (a.deliveries.map fun d => ordered s "Nichtannahme setzt den konkreten Antrag an die anderen Gesellschafter voraus"
        d.receipt why .unknown),
      ordered s "Diese Kündigung folgte der festgestellten Nichtannahme" why q.exitNotice.received .unknown,
      fact s "Gerade die anderen Gesellschafter haben den zugeordneten Antrag rechtlich nicht angenommen" refused]
    | .continuationImpossible key assessed why impossible => .all [
      .check "Rechtlich beschriebene Unmöglichkeit betrifft diese Gesellschaft im konkreten Zeitpunkt des Kündigungszugangs"
        (key == h.key && assessed == q.exitNotice.received.atTime && !why.isEmpty),
      fact s "Fortführung gerade dieser Gesellschaft als Kommanditgesellschaft ist rechtlich nicht möglich" impossible]
    | .unknown => gap s "Festgestellte Nichtannahme des Antrags oder Unmöglichkeit der Fortführung als KG"
    | .disputed => fact s "Gesetzliche Voraussetzung des fristlosen Wahlrechts ist streitig" .disputed]

def SuccessorNotice.forExit (q : SuccessorNotice) (h : HeirCase) (w : Window) (m : Matter) :
    Option ReviewedSpecialNotice :=
  if (q.authorized h w m).established then
    some ⟨q.exitNotice,q.heirAtAccess,"§ 724 Abs. 2 BGB",q.exitNotice.received,.yes,.yes⟩
  else none

inductive TransitionToLimitedRole where
  | registered (key : HeirKey) (review : PartnershipStatusChangeLiability.PartnerReview)
      (operativelyContinuesThisInheritedMembership : Evidence)
  | independentlyEstablished (key : HeirKey) (operates : Occurrence) (document : String)
      (effectiveConferralInSameCompanyAndInterest : Evidence)
  deriving Repr

inductive ChangeOutcome where
  | actuallyDeparted (review : Review)
  | dissolution (key : HeirKey) (dissolved : Occurrence) (legalBasis : String)
      (effectiveDissolutionOfThisSociety : Evidence)
  | limitedPartner (review : TransitionToLimitedRole)
  | unknown | disputed
  deriving Repr

def ChangeOutcome.withOccurrence (c : ChangeOutcome) (h : HeirCase) (m : Matter) (next : Occurrence → Guard) : Guard :=
  let s := limitedLiabilitySource
  let confirmed (k : HeirKey) (event : Occurrence) (legal : Guard) := .all [
    .check "Die tatsächliche Änderung ist genau der erblich erlangten Mitgliedschaft in derselben Gesellschaft zugeordnet"
      (k == h.key && !event.name.isEmpty),
    event.observed m.asOf "Maßgebliche Auflösung oder Einräumung der Kommanditistenstellung ist tatsächlich wirksam" [s],
    ordered s "Die konkrete gesellschaftsrechtliche Änderung setzt den tatsächlichen Erbanfall voraus" h.passed.death event .unknown,
    legal,next event]
  match c with
  | .actuallyDeparted exit => .all [
    .check "Geprüftes Ausscheiden betrifft die konkret ererbte Mitgliedschaft" (exit.cause.membership == h.key.membership),
    exit.departs m,
    exit.cause.endpoint m fun event => .all [
      ordered s "Der Erbe scheidet nach dem konkreten Erbanfall aus" h.passed.death event .unknown,
      next event]]
  | .dissolution k event reason e => confirmed k event (.all [
      .check "Rechtsgrund der konkret beurteilten Auflösung ist bezeichnet" !reason.isEmpty,
      fact s "Die konkret bezeichnete Gesellschaft ist mit Rechtswirkung aufgelöst" e])
  | .limitedPartner (.registered k review same) =>
    confirmed k review.change.operativeTransition (.all [
      .check "Nach §§ 707c und 162 HGB geprüfter Rollenwechsel betrifft den konkreten Erben in derselben Gesellschaft"
        (review.entry.key.partner == k.membership.member && review.entry.key.statusChange.company == k.membership.society &&
          review.procedure.matter.asOf == m.asOf),
      review.memberCurrentlyRecorded,
      fact s "Eingetragener Wechsel setzt gerade diese erblich erworbene Mitgliedschaft fort" same])
  | .limitedPartner (.independentlyEstablished k event document e) => confirmed k event (.all [
      .check "Konkreter Rechtsakt zur Einräumung der Stellung ist eigens bezeichnet" !document.isEmpty,
      fact s "Der geprüfte Rechtsakt räumt dem Erben für dieselbe Mitgliedschaft tatsächlich die Stellung als Kommanditist ein" e])
  | .unknown => gap s "Tatsächliches Ausscheiden, Auflösung oder wirksame Einräumung der Kommanditistenstellung"
  | .disputed => fact s "Tatsächliches Ergebnis des Wahlrechts ist streitig" .disputed

def ChangeOutcome.occurrence : ChangeOutcome → Option Occurrence
  | .actuallyDeparted _ => none
  | .dissolution _ e .. => some e
  | .limitedPartner (.registered _ review _) => some review.change.operativeTransition
  | .limitedPartner (.independentlyEstablished _ e ..) => some e
  | .unknown | .disputed => none

structure LiabilityReview where
  outcome : ChangeOutcome
  debt : Debt
  incurredByChangeAtSameMarker : Evidence := .unknown
  deriving Repr

def LiabilityReview.limited (p : LiabilityReview) (h : HeirCase) (w : Window) (m : Matter) : Guard :=
  .all [h.succession m,p.debt.establishedFor m limitedLiabilitySource,
    p.outcome.withOccurrence h m fun changed => .all [
      chronology limitedLiabilitySource [h.passed.death,p.debt.created,changed],
      w.timely h m changed,
      .check "Die konkret erfasste Person und der Gläubiger sind verschiedene Beteiligte"
        (p.debt.key.creditor != h.key.membership.member),
      PartnershipFormationAndSeat.followsOrSameEvent limitedLiabilitySource
        "Die konkret bezeichnete Gesellschaftsschuld ist bis zur rechtlich wirksamen Änderung entstanden"
        p.debt.created changed p.incurredByChangeAtSameMarker]]

private def emit (identity source subject outcome : String) (guard : Guard) (atTime : Option Tick) : Branch String :=
  ⟨identity,[source],subject,outcome,guard,if guard.established then atTime else none⟩

def Application.finding (a : Application) (h : HeirCase) (w : Window) (m : Matter) : Branch String :=
  emit "724-heir-may-request-limited-partner-status-and-specified-contribution"
    proposalSource h.key.membership.subject
    "Der Erbe hat gegenüber den anderen Gesellschaftern die Stellung als Kommanditist und die Anerkennung gerade seines übernommenen Anteils als Einlage beantragt."
    (a.qualified h w m)
    (some a.lastReceipt)

def SuccessorNotice.finding (n : SuccessorNotice) (h : HeirCase) (w : Window) (m : Matter) : Branch String :=
  emit "724-heir-can-give-immediate-withdrawal-notice" specialNoticeSource h.key.membership.subject
    "Der Erbe durfte die konkret zugeordnete Kündigung ohne Einhaltung einer Kündigungsfrist erklären."
    (n.authorized h w m) (some n.exitNotice.received.atTime)

def Window.findings (w : Window) (h : HeirCase) (m : Matter) : List (Branch String) := [
  emit "724-option-has-a-three-month-baseline-from-actual-knowledge" threeMonthSource h.key.membership.subject
    "Die gewöhnliche Dreimonatsgrenze knüpft an die tatsächlich festgestellte Kenntnis des konkreten Erbanfalls an."
    (.all [h.succession m,w.withRegularBoundary h m (fun _ => .top)]) none,
  emit "724-ordinary-boundary-accounted-for-section-210" representationSource h.key.membership.subject
    "Die rechtliche Wirkung des § 210 auf die Dreimonatsfrist dieses Erben ist in der verglichenen Grenze berücksichtigt."
    (.all [h.succession m,w.withAdjustedBoundary h m (fun _ => .top)]) none,
  emit "724-existing-disclaimer-option-extends-the-window" disclaimerSource h.key.membership.subject
    "Das beim maßgeblichen Fristende nachgewiesene noch offene Ausschlagungsrecht führt zur konkret bestimmten späteren Grenze."
    (.all [h.succession m,w.withLastBoundary h m fun effective =>
      match w.disclaimer with
      | .stillOpen firstExcluded _ => .check "Spätere Grenze entspricht dem konkreten Ausschlagungsfenster" (effective == firstExcluded)
      | _ => .bottom]) none]

def LiabilityReview.finding (p : LiabilityReview) (h : HeirCase) (w : Window) (m : Matter) : Branch String :=
  let effect := match p.outcome with
    | .actuallyDeparted exit => exit.endedAt m
    | _ => p.outcome.occurrence
  emit "724-estate-liability-rules-apply-to-the-concrete-already-established-company-debt"
    limitedLiabilitySource (h.key.membership.subject ++ " · " ++ p.debt.key.subject)
    "Für diese bis zur konkret rechtzeitig eingetretenen Änderung entstandene Gesellschaftsverbindlichkeit haftet der Erbe nach Maßgabe der Vorschriften über Nachlassverbindlichkeiten."
    (p.limited h w m) (effect.map (·.atTime))

end GermanLegalLean.BGB.PartnershipHeirOption
