import GermanLegalLean.Statutes.BGB.PledgedClaimNotice
import GermanLegalLean.Statutes.BGB.MortgageAdditionalCollateral

namespace GermanLegalLean.BGB.PledgedClaimInterest

open AvoidanceGrounds (Moment Observation)
open FindCompletion (Deadline)
open MortgageEstablishmentAndScope (CalendarMonth permittedRentMonth followingMonthAllowed oneYearAfterDue)
open PledgesOnRightsEstablishment (RightPledgeAt RightPledgeKey)
open PledgedClaimNotice (ClaimRelationship)

abbrev extentSource := "bgb.1289.1.pledged-claim-interest-included"
abbrev analogySource := "bgb.1289.2.corresponding-application-of-sections-1123-1125"
abbrev exerciseNoticeSource := "bgb.1289.2.collection-exercise-notice-replaces-seizure"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def strictBefore (a b : Moment) : Bool := !(b.noLaterThan a)
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?

private def ordered (x y : Observation) (accept : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def matched (fits : Bool) (label : String) (refs : List String) : Guard :=
  if fits then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then t else none⟩

structure InterestKey where
  security : RightPledgeKey
  interest : String
  part : String
  deriving BEq, Repr

def InterestKey.subject (k : InterestKey) : String := k.security.subject ++ " · " ++ k.interest ++ " · " ++ k.part

structure InterestTranche where
  key : InterestKey
  underlyingInterestBearingClaim : String
  asOf : Moment
  accruesIn : CalendarMonth
  isInterestOnThisClaimInTheIdentifiedExtent : Evidence := .unknown
  attributableToThisCalendarMonth : Evidence := .unknown
  due : Observation := .unknown
  payableInAdvance : Evidence := .unknown
  deriving Repr

structure Case where
  pledgeAtCoverage : RightPledgeAt
  relationshipAtCoverage : ClaimRelationship
  tranche : InterestTranche
  deriving Repr

private def Case.scope (c : Case) (refs : List String) : Guard := .all [
  c.pledgeAtCoverage.guard refs,
  c.relationshipAtCoverage.qualified c.pledgeAtCoverage.right refs,
  matched (c.tranche.key.security == c.pledgeAtCoverage.key)
    "Zinsen und Rechtsverhältnis sind genau der festgestellten Pfandposition zugeordnet" refs,
  .check "Zinsanspruch, Zinsanteil und konkrete Stammforderung sind bezeichnet"
    (!c.tranche.key.interest.isEmpty && !c.tranche.key.part.isEmpty && !c.tranche.underlyingInterestBearingClaim.isEmpty),
  c.pledgeAtCoverage.right.time.seen c.tranche.asOf "Historischer Ausgangsbestand des Forderungspfands" refs,
  if c.tranche.underlyingInterestBearingClaim == c.pledgeAtCoverage.key.right then
    premise "Dieser Zinsanteil stammt aus der verpfändeten Forderung im bezeichneten Umfang"
      c.tranche.isInterestOnThisClaimInTheIdentifiedExtent refs
  else if c.tranche.isInterestOnThisClaimInTheIdentifiedExtent == .yes || c.tranche.isInterestOnThisClaimInTheIdentifiedExtent == .disputed then
    premise "Dem Zinsanteil sind gleichzeitig zwei verschiedene Stammforderungen zugeordnet" .disputed refs
  else .check "Zinsanteil gehört zur verpfändeten Stammforderung" false]

private def Case.calendarScope (c : Case) (refs : List String) : Guard :=
  premise "Genau der bezeichnete Zinsanteil entfällt nach geprüfter Zuordnung auf diesen Kalendermonat"
    c.tranche.attributableToThisCalendarMonth refs

def initialCoverageRule (c : Case) : Branch String :=
  emit "1289-pledge-initially-includes-interest-of-the-pledged-claim" [extentSource] c.tranche.key.subject
    "Das Forderungspfand erfasst im Ausgangsstand den bezeichneten Zinsanteil der verpfändeten Stammforderung."
    (c.scope [extentSource]) (tick c.pledgeAtCoverage.right.time)

structure ExerciseNotice where
  target : InterestKey
  id : String
  pledgee : String
  recipient : String
  received : Observation
  announcesExerciseOfCollectionPowerForThisInterest : Evidence := .unknown
  pledgeeAndDebtorAreTheIdentifiedRolesAtReceipt : Evidence := .unknown
  entitledToExerciseCollectionForThePledgedClaimOnReceipt : Evidence := .unknown
  legallySufficientReceiptForThisDebtor : Evidence := .unknown
  isEarliestEffectiveExerciseNoticeForThisPart : Evidence := .unknown
  deriving Repr

private def ExerciseNotice.qualifies (n : ExerciseNotice) (c : Case) : Guard :=
  let refs := [exerciseNoticeSource]
  .all [matched (n.target == c.tranche.key) "Anzeige betrifft dasselbe Pfand und den geprüften Wirkungsausschnitt der Zinsen" refs,
    matched (n.pledgee == c.pledgeAtCoverage.holder && n.recipient == c.relationshipAtCoverage.debtor)
      "Anzeige ist dem bezeichneten Pfandgläubiger und Schuldner der verpfändeten Forderung zugeordnet" refs,
    .check "Die Anzeige, ihr Absender und ihr Empfänger sind bezeichnet" (!n.id.isEmpty && !n.pledgee.isEmpty && !n.recipient.isEmpty),
    n.received.seen c.tranche.asOf "Anzeige ist dem Schuldner der verpfändeten Forderung zugegangen" refs,
    ordered c.pledgeAtCoverage.created n.received Moment.noLaterThan
      "Die zeitlich zugeordnete Anzeige folgt der Entstehung der Pfandposition oder fällt mit ihr zusammen" refs,
    premise "Zur Empfangszeit handeln der rechtlich festgestellte Pfandgläubiger und der Schuldner der verpfändeten Forderung"
      n.pledgeeAndDebtorAreTheIdentifiedRolesAtReceipt refs,
    premise "Die Erklärung kündigt an, das Einziehungsrecht für den geprüften Zinsanteil auszuüben"
      n.announcesExerciseOfCollectionPowerForThisInterest refs,
    premise "Der Absender hat bei Empfang ein ausübbares Einziehungsrecht an der verpfändeten Stammforderung"
      n.entitledToExerciseCollectionForThePledgedClaimOnReceipt refs,
    premise "Die Anzeige ist gegenüber genau diesem Schuldner rechtlich hinreichend empfangen"
      n.legallySufficientReceiptForThisDebtor refs]

def exerciseNoticeRule (c : Case) (n : ExerciseNotice) : Branch String :=
  emit "1289-notice-of-exercising-collection-replaces-seizure" [exerciseNoticeSource] c.tranche.key.subject
    "Diese zugegangene Anzeige des Pfandgläubigers erfüllt für den bezeichneten Zinsanteil die Stelle der Beschlagnahme."
    (.all [c.scope [exerciseNoticeSource], n.qualifies c]) (tick n.received)

structure NoticeExclusion where
  target : InterestKey
  forPledgee : String
  againstDebtor : String
  through : Moment
  noEffectiveNoticeInTheCoveredPeriod : Evidence := .unknown
  deriving Repr

inductive NoticeHistory where
  | first (event : ExerciseNotice)
  | excludedThrough (record : NoticeExclusion)
  | unknown | disputed
  deriving Repr

private def NoticeExclusion.qualifies (n : NoticeExclusion) (c : Case) (refs : List String) : Guard := .all [
  matched (n.target == c.tranche.key && n.forPledgee == c.pledgeAtCoverage.holder &&
      n.againstDebtor == c.relationshipAtCoverage.debtor)
    "Die Negativfeststellung erfasst den konkreten Zinsanteil und die zutreffenden Beteiligten" refs,
  matched (n.through.noLaterThan c.tranche.asOf) "Die geprüfte Empfangsgeschichte reicht höchstens bis zum Bewertungszeitpunkt" refs,
  premise "Vom Entstehen des Pfands an ist bis zum vermerkten Zeitpunkt jede einschlägige Anzeige ausgeschlossen"
    (if n.noEffectiveNoticeInTheCoveredPeriod == .no then .unknown else n.noEffectiveNoticeInTheCoveredPeriod) refs]

private def ExerciseNotice.withEarliest (n : ExerciseNotice) (c : Case) (refs : List String)
    (test : Moment → Guard) : Guard :=
  let earliest := if n.isEarliestEffectiveExerciseNoticeForThisPart == .no then .unknown
    else n.isEarliestEffectiveExerciseNoticeForThisPart
  let anchored := Guard.all [n.qualifies c,
    premise "Dies ist die früheste einschlägige Anzeige der Einziehung für den bezeichneten Zinsanteil" earliest refs]
  match n.received with
  | .occurred time =>
    if anchored.established then .all [anchored, test time]
    else if anchored.established false then gap "Der bezeichnete Vorgang belegt die früheste einschlägige Einziehungsanzeige nicht" refs
    else anchored
  | .disputed => premise "Zeitpunkt des Zugangs der ersten einschlägigen Anzeige ist streitig" .disputed refs
  | _ => gap "Zugang der frühesten einschlägigen Einziehungsanzeige" refs

private def NoticeHistory.beforeNotice (h : NoticeHistory) (c : Case) (atTime : Observation)
    (strict : Bool) (refs : List String) : Guard :=
  match h with
  | .first n => n.withEarliest c refs fun received =>
    match atTime with
    | .occurred time => if strict && same time received then gap "Reihenfolge der Verfügung und Anzeige innerhalb desselben Zeitstempels" refs
        else .check "Zeitgrenze liegt vor der ersten einschlägigen Einziehungsanzeige oder wird von ihr nicht unterschritten"
          (if strict then strictBefore time received else time.noLaterThan received)
    | .absent => .bottom
    | .unknown => gap "Zeitpunkt des mit der Anzeige verglichenen Vorgangs" refs
    | .disputed => premise "Zeitpunkt des mit der Anzeige verglichenen Vorgangs ist streitig" .disputed refs
  | .excludedThrough n => .all [n.qualifies c refs,
      match atTime with
      | .occurred time => matched (time.noLaterThan n.through) "Empfangsprüfung umfasst den gesamten Zeitraum bis zum Vorgang" refs
      | .absent => .bottom
      | .unknown => gap "Zeitpunkt des anhand der Empfangshistorie geprüften Vorgangs" refs
      | .disputed => premise "Zeitpunkt des anhand der Empfangshistorie geprüften Vorgangs ist streitig" .disputed refs]
  | .unknown => gap "Ob und wann eine wirksame Einziehungsanzeige für diese Zinsen zugegangen ist" refs
  | .disputed => premise "Empfangsgeschichte der Einziehungsanzeige ist streitig" .disputed refs

private def NoticeHistory.window (h : NoticeHistory) (c : Case) (refs : List String) : Guard :=
  .all [c.calendarScope refs, match h with
  | .first n => n.withEarliest c refs fun time =>
      .check "Zinsanteil entfällt spätestens auf den für diesen Empfangstag geschützten Kalendermonat"
        (c.tranche.accruesIn.notLater (permittedRentMonth time.day))
  | .excludedThrough n => .all [n.qualifies c refs,
      matched (c.tranche.accruesIn.notLater (permittedRentMonth n.through.day))
        "Zinsanteil liegt im Monatsschutz, der bereits aus dem letzten gesicherten Zeitraum folgt" refs]
  | .unknown => gap "Einschlägiger Empfangsmonat und zeitlicher Schutzumfang" refs
  | .disputed => premise "Zeitlicher Schutzumfang der Anzeige ist streitig" .disputed refs]

private def NoticeHistory.nextMonthException (h : NoticeHistory) (c : Case) (refs : List String) : Guard :=
  .all [c.calendarScope refs, match h with
  | .first n => n.withEarliest c refs fun time =>
      .check "Zugang erfolgt nach dem 15. und der Zinsanteil entfällt auf den unmittelbar folgenden Kalendermonat"
        (followingMonthAllowed time.day &&
          !(c.tranche.accruesIn.notLater (CalendarMonth.including time.day)) &&
          c.tranche.accruesIn.notLater (CalendarMonth.including (time.day.addMonthsClip 1)))
  | .excludedThrough _ => gap "Zugang im maßgeblichen späteren Kalendermonat bleibt ungeklärt" refs
  | .unknown => gap "Zugang nach dem 15. und Bezug auf den Folgemonat sind ungeklärt" refs
  | .disputed => premise "Folgemonatsausnahme ist aufgrund streitiger Zugangsdaten offen" .disputed refs]

open MortgageEstablishmentAndScope (rentMaturitySource prepaidRentSource nextMonthReleaseSource priorRentActSource
  rentAssignedSource rentThirdRankSource futureRentBarSource futureRentExceptionSource rentRetainedSource)
open MortgageAdditionalCollateral (setoffBarSource)

private def releaseConditions (c : Case) (history : NoticeHistory) : Guard × Guard × Guard :=
  let refs := [analogySource, exerciseNoticeSource, rentMaturitySource, prepaidRentSource]
  let boundary := oneYearAfterDue c.tranche.due
  let pledgeFirst := ordered c.pledgeAtCoverage.created boundary.observation Moment.noLaterThan
    "Die Jahresgrenze wird im Modell erst nach Entstehung des geprüften Forderungspfands untersucht" refs
  let threshold := Guard.all [c.scope refs,
    c.tranche.due.seen c.tranche.asOf "Die konkret bezeichneten Zinsen sind fällig" refs,
    if pledgeFirst.established false then gap "Jahresgrenze vor Pfandentstehung bedarf einer gesonderten Auslegung" refs else pledgeFirst,
    boundary.elapsed c.tranche.asOf refs, history.beforeNotice c boundary.observation false refs]
  let prepaid := premise "Die Zinsen dieser Tranche sind im Voraus zu entrichten" c.tranche.payableInAdvance refs
  let within := history.window c refs
  (.all [threshold, .any [.deny prepaid, within]],
    .all [threshold, prepaid, .deny within],
    .all [threshold, prepaid, history.nextMonthException c (nextMonthReleaseSource :: refs)])

def releaseRules (c : Case) (history : NoticeHistory) : List (Branch String) :=
  let refs := [analogySource, exerciseNoticeSource, rentMaturitySource, prepaidRentSource]
  let actualBoundary := tick (oneYearAfterDue c.tranche.due).observation
  let (released, outside, following) := releaseConditions c history
  [emit "1289-1123-interest-released-after-year-without-timely-notice" refs c.tranche.key.subject
     "Der fällige Zinsanteil ist mit Ablauf des gesetzlichen Jahres ohne frühere Einziehungsanzeige im geprüften Monatsumfang vom Pfand frei geworden."
     released actualBoundary,
   emit "1289-1123-prepaid-interest-excluded-for-later-calendar-period" refs c.tranche.key.subject
     "Der im Voraus geschuldete Zinsanteil liegt außerhalb des gesetzlichen Befreiungsumfangs."
     outside actualBoundary,
   emit "1289-1123-following-month-covered-for-prepaid-interest-after-fifteenth" (nextMonthReleaseSource :: refs)
     c.tranche.key.subject "Der im Voraus geschuldete Zinsanteil des Folgemonats fällt wegen Zugangs nach dem 15. in die Jahresbefreiung."
     following actualBoundary]

inductive DispositionKind where
  | collected
  | assignsInterest (assignee : String)
  | grantsThirdPartyRight (thirdParty right : String)
  | transfersPrincipalWithoutInterest (assignee : String) (effectiveTransferWithInterestRetained : Evidence)
  | otherwiseDisposes | unknown | disputed
  deriving Repr

structure InterestDisposition where
  target : InterestKey
  id : String
  actor : String
  atTime : Observation
  kind : DispositionKind
  actIsAttributableToCreditorOfTheClaim : Evidence := .unknown
  wouldOtherwiseBeEffectiveForThisInterestPart : Evidence := .unknown
  pledgeExtendsToThisInterestImmediatelyBeforeTheAct : Evidence := .unknown
  deriving Repr

private def InterestDisposition.principalTransfer (d : InterestDisposition) (c : Case) (refs : List String) : Guard :=
  match d.kind with
  | .transfersPrincipalWithoutInterest assignee legal => .all [
    .check "Der Erwerber der verpfändeten Stammforderung ist ein bezeichneter Dritter"
      (!assignee.isEmpty && assignee != c.relationshipAtCoverage.creditor),
    premise "Stammforderung ist wirksam ohne den konkret bezeichneten Zinsanteil übertragen und die Lage entspricht § 1124 Abs. 3" legal refs]
  | .unknown => gap "Ob die wirksame isolierte Übertragung der Stammforderung der Fallgestaltung nach § 1124 Abs. 3 entspricht" refs
  | .disputed => premise "Übertragung der Stammforderung ohne den Zinsanteil ist streitig" .disputed refs
  | _ => .bottom

private def InterestDisposition.scope (d : InterestDisposition) (c : Case) (refs : List String) : Guard := .all [
  c.scope refs,
  matched (d.target == c.tranche.key) "Vorgang und gewählter Zinsanteil sind exakt demselben Pfand zugeordnet" refs,
  .check "Konkrete Einziehung oder anderweitige Verfügung ist bezeichnet" (!d.id.isEmpty && !d.actor.isEmpty),
  d.atTime.seen c.tranche.asOf "Einziehung oder anderweitige Verfügung ist tatsächlich erfolgt" refs,
  ordered c.pledgeAtCoverage.created d.atTime Moment.noLaterThan "Vorgang betrifft ein zu dieser Zeit bereits entstandenes Pfand" refs,
  premise "Der Vorgang ist dem bezeichneten und zu dieser Zeit rechtlich verfügungsbefugten Forderungsgläubiger zuzuordnen"
    d.actIsAttributableToCreditorOfTheClaim refs,
  premise "Einziehung oder Verfügung ist im geprüften Zinsumfang abgesehen von der Wirkung gegenüber dem Pfandgläubiger wirksam"
    d.wouldOtherwiseBeEffectiveForThisInterestPart refs,
  match d.kind with
  | .collected | .otherwiseDisposes => .top
  | .assignsInterest recipient => .check "Erwerber des Zinsanteils ist ein identifizierter Dritter"
      (!recipient.isEmpty && recipient != c.relationshipAtCoverage.creditor)
  | .grantsThirdPartyRight recipient right => .check "Dritter und sein konkret betroffenes Recht sind identifiziert"
      (!recipient.isEmpty && recipient != c.relationshipAtCoverage.creditor && !right.isEmpty)
  | .transfersPrincipalWithoutInterest .. => d.principalTransfer c (rentRetainedSource :: refs)
  | .unknown => gap "Art der Einziehung oder anderweitigen Verfügung" refs
  | .disputed => premise "Art der Einziehung oder anderweitigen Verfügung ist streitig" .disputed refs]

private def InterestDisposition.activeJustBefore (d : InterestDisposition) (c : Case) (h : NoticeHistory)
    (refs : List String) : Guard :=
  let priorRelease := (releaseConditions c h).1.established &&
    (ordered (oneYearAfterDue c.tranche.due).observation d.atTime Moment.noLaterThan
      "Die Jahresbefreiung war im Zeitpunkt der Verfügung bereits eingetreten" refs).established
  if priorRelease then
    let value := if d.pledgeExtendsToThisInterestImmediatelyBeforeTheAct == .yes ||
        d.pledgeExtendsToThisInterestImmediatelyBeforeTheAct == .disputed then Evidence.disputed else Evidence.no
    premise "Der Bestandsbefund berücksichtigt die bereits eingetretene Jahresbefreiung des genau bezeichneten Zinsanteils" value refs
  else premise "Das Forderungspfand erfasst unmittelbar vor der Verfügung noch den konkret bezeichneten Zinsanteil"
    d.pledgeExtendsToThisInterestImmediatelyBeforeTheAct refs

private def InterestDisposition.beforeNotice (d : InterestDisposition) (c : Case) (h : NoticeHistory) : Guard :=
  let refs := [analogySource, exerciseNoticeSource, priorRentActSource]
  .all [d.scope c refs, d.activeJustBefore c h refs, h.beforeNotice c d.atTime true refs]

private def InterestDisposition.protectedAgainstPledgee (d : InterestDisposition) (c : Case) (h : NoticeHistory) : Guard :=
  .all [d.beforeNotice c h, h.window c [analogySource, exerciseNoticeSource, futureRentBarSource, futureRentExceptionSource]]

private def InterestDisposition.ineffectiveForLaterPeriod (d : InterestDisposition) (c : Case) (h : NoticeHistory) : Guard :=
  .all [d.beforeNotice c h, .deny (h.window c [analogySource, exerciseNoticeSource, futureRentBarSource, futureRentExceptionSource])]

def dispositionRules (c : Case) (d : InterestDisposition) (h : NoticeHistory) : List (Branch String) :=
  let base := [analogySource, exerciseNoticeSource]
  let effective := d.protectedAgainstPledgee c h
  let transfer := match d.kind with
    | .assignsInterest _ => .top
    | .transfersPrincipalWithoutInterest .. => d.principalTransfer c (rentRetainedSource :: base)
    | .unknown => gap "Zinsabtretung oder entsprechender Fall einer isolierten Übertragung der Stammforderung" base
    | .disputed => premise "Die Forderungsübertragung ist streitig" .disputed base
    | _ => .bottom
  let thirdRight := match d.kind with
    | .grantsThirdPartyRight .. => .top
    | .unknown => gap "Recht eines Dritten an diesem Zinsanteil" base
    | .disputed => premise "Recht eines Dritten an diesem Zinsanteil ist streitig" .disputed base
    | _ => .bottom
  let whenAct := tick d.atTime
  [emit "1289-1124-earlier-disposition-effective-against-pledgee" (priorRentActSource :: base) c.tranche.key.subject
     "Die frühere Einziehung oder anderweitige Verfügung wirkt im bezeichneten Monatsumfang gegenüber dem konkreten Pfandgläubiger."
     effective whenAct,
   emit "1289-1124-transfer-to-third-party-ends-security-in-the-interest" (rentAssignedSource :: base) c.tranche.key.subject
     "Die gegenüber dem Pfandgläubiger wirksame Übertragung beendet die Pfandhaftung des konkreten Zinsanteils."
     (.all [effective, transfer]) whenAct,
   emit "1289-1124-acquired-third-party-right-ranks-first" (rentThirdRankSource :: base) c.tranche.key.subject
     "Das konkrete Recht des Dritten am Zinsanteil geht im geprüften Umfang dem Pfandrecht im Rang vor."
     (.all [effective, thirdRight]) whenAct,
   emit "1289-1124-disposition-ineffective-for-a-later-period" (futureRentBarSource :: base) c.tranche.key.subject
     "Die Verfügung über den weit genug in der Zukunft liegenden Zinsanteil ist dem Pfandgläubiger gegenüber unwirksam."
     (d.ineffectiveForLaterPeriod c h) whenAct,
   emit "1289-1124-after-fifteenth-protects-following-month" (futureRentExceptionSource :: base) c.tranche.key.subject
     "Die frühere Verfügung über den Zinsanteil des Folgemonats wirkt bei einem Zugang nach dem 15. gegenüber dem Pfandgläubiger."
     (.all [effective, h.nextMonthException c (futureRentExceptionSource :: base)]) whenAct,
   emit "1289-1124-separately-transferred-principal-treated-like-assignment" (rentRetainedSource :: base) c.tranche.key.subject
     "Im fachlich zugeordneten Fall wird die wirksame isolierte Übertragung der verpfändeten Stammforderung entsprechend § 1124 Abs. 3 behandelt."
     (.all [d.scope c base, d.principalTransfer c (rentRetainedSource :: base)]) whenAct]

structure Counterclaim where
  target : InterestKey
  previousCollection : String
  id : String
  assertedBy : String
  claimAgainst : String
  assertedTo : String
  assessed : Observation
  counterclaimExistsBetweenTheseIdentifiedParties : Evidence := .unknown
  partiesAreTheIdentifiedRolesAtAssessment : Evidence := .unknown
  deriving Repr

structure ExternalCollectionReview where
  target : InterestKey
  collection : String
  pledgee : String
  atTime : Observation
  ineffectiveAgainstPledgeeInThisExtent : Evidence := .unknown
  deriving Repr

private def ExternalCollectionReview.matches (r : ExternalCollectionReview) (c : Case) (d : InterestDisposition) : Bool :=
  r.target == c.tranche.key && r.collection == d.id && r.pledgee == c.pledgeAtCoverage.holder &&
    match r.atTime, d.atTime with | .occurred a, .occurred b => same a b | _, _ => false

private def InterestDisposition.ineffectiveCollection (d : InterestDisposition) (c : Case) (h : NoticeHistory)
    (review : Option ExternalCollectionReview) (refs : List String) : Guard :=
  let outside := d.ineffectiveForLaterPeriod c h
  let effective := d.protectedAgainstPledgee c h
  let applicable := review.filter (·.matches c d)
  let other := applicable.map (·.ineffectiveAgainstPledgeeInThisExtent) |>.getD .unknown
  let additional := premise "Gesonderte Prüfung der Unwirksamkeit dieser Einziehung im selben Umfang gegenüber dem Pfandgläubiger" other refs
  if (outside.established && other == .no) || (effective.established && other == .yes) then
    premise "Wirksamkeit genau dieser Einziehung ist für den gleichen Umfang gegenüber demselben Pfandgläubiger widersprüchlich festgestellt" .disputed refs
  else if other == .disputed then additional
  else if effective.established then .bottom
  else .any [outside, additional]

def setoffBarRule (c : Case) (d : InterestDisposition) (h : NoticeHistory) (p : Counterclaim)
    (review : Option ExternalCollectionReview := none) : Branch String :=
  let refs := [analogySource, exerciseNoticeSource, setoffBarSource]
  let collection := match d.kind with
    | .collected => Guard.top
    | .unknown => gap "Ob der vorausgegangene Vorgang tatsächlich eine Einziehung darstellt" refs
    | .disputed => premise "Art des vorausgegangenen Vorgangs als Einziehung ist streitig" .disputed refs
    | _ => .bottom
  emit "1289-1125-setoff-with-a-claim-against-original-creditor-barred" refs c.tranche.key.subject
    "Der Schuldner kann in diesem Umfang gegenüber dem Pfandgläubiger nicht mit seiner Gegenforderung gegen den Forderungsgläubiger aufrechnen."
    (.all [d.scope c refs, d.activeJustBefore c h refs, collection, d.ineffectiveCollection c h review refs,
      matched (p.target == c.tranche.key && p.previousCollection == d.id)
        "Gegenforderung und Einzug gehören zum konkret geprüften Zinsanteil" refs,
      .check "Gegenforderung besteht zwischen dem bezeichneten Schuldner und Forderungsgläubiger und wird dem Pfandgläubiger entgegengehalten"
        (!p.id.isEmpty && p.assertedBy == c.relationshipAtCoverage.debtor &&
          p.claimAgainst == c.relationshipAtCoverage.creditor && p.assertedTo == c.pledgeAtCoverage.holder),
      p.assessed.seen c.tranche.asOf "Zeitpunkt, in dem die Aufrechnungslage beurteilt wird" refs,
      ordered d.atTime p.assessed Moment.noLaterThan "Berücksichtigte Einziehung liegt spätestens bei der Prüfung der Aufrechnungslage vor" refs,
      premise "Forderungsschuldner, Forderungsgläubiger und Pfandgläubiger haben zu dieser Zeit die behaupteten Rollen"
        p.partiesAreTheIdentifiedRolesAtAssessment refs,
      premise "Die konkret bezeichnete Gegenforderung steht dem Forderungsschuldner gegen den Forderungsgläubiger zu"
        p.counterclaimExistsBetweenTheseIdentifiedParties refs]) (tick p.assessed)

namespace Examples

open PledgedClaimNotice.Examples (hold partiesAtReview)

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month date, 0⟩

def at32 (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Observation := .occurred (day 2032 month date)
def periodEnd : Moment := day 2032 8 1

def juneInterest : Case := ⟨hold, partiesAtReview, {
  key := ⟨hold.key, "Zinsforderung Z20", "Kalendermonat Juni 2032"⟩
  underlyingInterestBearingClaim := hold.key.right
  asOf := periodEnd
  accruesIn := ⟨2032, 6⟩
  isInterestOnThisClaimInTheIdentifiedExtent := .yes
  attributableToThisCalendarMonth := .yes
  due := .occurred (day 2031 4 12)
  payableInAdvance := .yes }⟩

def recentlyDue := {juneInterest with tranche.due := at32 4 4}

def mayNotice (d : Std.Time.Day.Ordinal) : ExerciseNotice := {
  target := juneInterest.tranche.key
  id := "Einziehungsanzeige E20"
  pledgee := hold.holder
  recipient := partiesAtReview.debtor
  received := at32 5 d
  announcesExerciseOfCollectionPowerForThisInterest := .yes
  pledgeeAndDebtorAreTheIdentifiedRolesAtReceipt := .yes
  entitledToExerciseCollectionForThePledgedClaimOnReceipt := .yes
  legallySufficientReceiptForThisDebtor := .yes
  isEarliestEffectiveExerciseNoticeForThisPart := .yes }

def excluded : NoticeHistory :=
  .excludedThrough ⟨juneInterest.tranche.key, hold.holder, partiesAtReview.debtor, periodEnd, .yes⟩

def on15 : NoticeHistory := .first (mayNotice 15)
def on16 : NoticeHistory := .first (mayNotice 16)
def beforeYear : NoticeHistory := .first {mayNotice 16 with received := at32 4 11}
def unrelatedNotice : NoticeHistory := .first {mayNotice 16 with target.interest := "Zinsen aus einem anderen Kredit"}

def againstSecureDebt : Case := {juneInterest with tranche := {juneInterest.tranche with
  underlyingInterestBearingClaim := hold.key.claim
  isInterestOnThisClaimInTheIdentifiedExtent := .no}}

def collected : InterestDisposition :=
  ⟨juneInterest.tranche.key, "Zinseinzug T20", partiesAtReview.creditor, at32 4 17, .collected, .yes, .yes, .yes⟩

def assigned : InterestDisposition := {collected with id := "Abtretung A83", kind := .assignsInterest "Dritte Tilda"}
def grantedRight : InterestDisposition := {collected with kind := .grantsThirdPartyRight "Dritte Tilda" "Recht R83"}
def principalTransfer : InterestDisposition := {collected with kind := .transfersPrincipalWithoutInterest "Dritte Tilda" .yes}

def counterclaim : Counterclaim :=
  ⟨juneInterest.tranche.key, collected.id, "Gegenforderung G83", partiesAtReview.debtor, partiesAtReview.creditor,
    hold.holder, at32 5 24, .yes, .yes⟩

def assertedEffective : ExternalCollectionReview :=
  ⟨juneInterest.tranche.key, collected.id, hold.holder, collected.atTime, .no⟩

private def positive (rows : List (Branch String)) (id : String) : Bool := rows.any fun row => row.id == id && row.supported
private def refuted (rows : List (Branch String)) (id : String) : Bool := rows.any fun row => row.id == id && row.guard.established false
private def isOpen (rows : List (Branch String)) (id : String) : Bool := !positive rows id && !refuted rows id

theorem coverage_concerns_interest_of_the_pledged_claim_and_notice_uses_the_debtor :
    (initialCoverageRule juneInterest).supported = true ∧
    (initialCoverageRule againstSecureDebt).guard.established false = true ∧
    (exerciseNoticeRule juneInterest (mayNotice 16)).supported = true ∧
    (exerciseNoticeRule juneInterest {mayNotice 16 with recipient := partiesAtReview.creditor}).supported = false ∧
    (exerciseNoticeRule juneInterest {mayNotice 16 with announcesExerciseOfCollectionPowerForThisInterest := .no}).guard.established false = true := by decide

theorem earliest_exercise_notice_and_calendar_cutoffs_control_release :
    refuted (releaseRules juneInterest beforeYear) "1289-1123-interest-released-after-year-without-timely-notice" = true ∧
    isOpen (releaseRules juneInterest unrelatedNotice) "1289-1123-interest-released-after-year-without-timely-notice" = true ∧
    positive (releaseRules juneInterest excluded) "1289-1123-interest-released-after-year-without-timely-notice" = true ∧
    positive (releaseRules juneInterest on15) "1289-1123-prepaid-interest-excluded-for-later-calendar-period" = true ∧
    refuted (releaseRules juneInterest on15) "1289-1123-interest-released-after-year-without-timely-notice" = true ∧
    positive (releaseRules juneInterest on16) "1289-1123-interest-released-after-year-without-timely-notice" = true ∧
    positive (releaseRules juneInterest on16) "1289-1123-following-month-covered-for-prepaid-interest-after-fifteenth" = true := by decide

theorem timely_dispositions_distinguish_release_third_party_priority_and_month_window :
    positive (dispositionRules recentlyDue assigned on16) "1289-1124-transfer-to-third-party-ends-security-in-the-interest" = true ∧
    positive (dispositionRules recentlyDue grantedRight on16) "1289-1124-acquired-third-party-right-ranks-first" = true ∧
    positive (dispositionRules recentlyDue grantedRight on16) "1289-1124-after-fifteenth-protects-following-month" = true ∧
    refuted (dispositionRules recentlyDue grantedRight on16) "1289-1124-transfer-to-third-party-ends-security-in-the-interest" = true ∧
    positive (dispositionRules recentlyDue principalTransfer on16) "1289-1124-separately-transferred-principal-treated-like-assignment" = true ∧
    positive (dispositionRules recentlyDue collected on15) "1289-1124-disposition-ineffective-for-a-later-period" = true ∧
    isOpen (dispositionRules juneInterest assigned on16) "1289-1124-transfer-to-third-party-ends-security-in-the-interest" = true := by decide

theorem setoff_bar_requires_that_collection_rather_than_assignment_is_ineffective :
    (setoffBarRule recentlyDue collected on15 counterclaim).supported = true ∧
    (setoffBarRule recentlyDue collected on16 counterclaim).guard.established false = true ∧
    (setoffBarRule recentlyDue {assigned with id := collected.id} on15 counterclaim).guard.established false = true ∧
    (setoffBarRule recentlyDue collected on15 counterclaim (some assertedEffective)).supported = false ∧
    (setoffBarRule recentlyDue collected on15 counterclaim (some assertedEffective)).guard.established false = false := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"CI-" ++ id, description, rows, periodEnd.tick?, [], []⟩

def cases : List PackageCase := [
  demo "INTEREST-OF-PLEDGED-CLAIM" "Die Zinsen der verpfändeten Forderung sind in demselben Umfang und zur selben Pfandposition festgestellt."
    [initialCoverageRule juneInterest],
  demo "INTEREST-OF-SECURED-CLAIM" "Die als Prüfgegenstand bezeichneten Zinsen stammen aus der Sicherungsforderung. Diese ist von der verpfändeten Stammforderung verschieden."
    [initialCoverageRule againstSecureDebt],
  demo "EXERCISE-NOTICE-REACHES-CORRECT-DEBTOR" "Der Pfandgläubiger kündigt gegenüber dem Schuldner nachweislich an, dass er sein bestehendes Einziehungsrecht ausübt."
    [exerciseNoticeRule juneInterest (mayNotice 16)],
  demo "FORMATION-NOTICE-DOES-NOT-EXERCISE-COLLECTION" "Die Mitteilung bezeichnet die Pfandbestellung. Dass darin die Ausübung des Einziehungsrechts angekündigt wurde, ist ausdrücklich verneint."
    [exerciseNoticeRule juneInterest {mayNotice 16 with announcesExerciseOfCollectionPowerForThisInterest := .no}],
  demo "ONE-YEAR-LAPSES-WITHOUT-EXERCISE-NOTICE" "Der im Voraus geschuldete Zinsanteil war seit April 2031 fällig. Bis Anfang August 2032 ging nach geprüfter Empfangsgeschichte keine einschlägige Einziehungsanzeige zu."
    (releaseRules juneInterest excluded),
  demo "NOTICE-BEFORE-YEAR-ELAPSES" "Dem Schuldner ging die qualifizierte Anzeige zum betreffenden Zinsanteil vor Ablauf des Jahres zu."
    (releaseRules juneInterest beforeYear),
  demo "EARLIER-NOTICE-ONLY-REFERENCES-DIFFERENT-INTEREST" "Die verfügbare Anzeige bezeichnet eine andere Zinsforderung. Die Empfangsgeschichte für den geprüften Anteil ist offen."
    (releaseRules juneInterest unrelatedNotice),
  demo "NOTICE-ON-FIFTEENTH-EXCLUDES-JUNE" "Die qualifizierte Anzeige erreicht den Schuldner am 15. Mai. Der im Voraus geschuldete Juni-Zins liegt außerhalb des gesetzlichen Befreiungsumfangs."
    (releaseRules juneInterest on15),
  demo "NOTICE-AFTER-FIFTEENTH-INCLUDES-JUNE" "Die qualifizierte Anzeige erreicht den Schuldner am 16. Mai. Der bereits fällige Vorauszahlungsanteil für Juni ist vom Monatsumfang der Befreiung umfasst."
    (releaseRules juneInterest on16),
  demo "ASSIGNMENT-PROTECTED-ON-FOLLOWING-MONTH" "Der Anfang April 2032 fällige Juni-Anteil wird im April wirksam abgetreten. Die erste einschlägige Einziehungsanzeige geht am 16. Mai zu."
    (dispositionRules recentlyDue assigned on16),
  demo "THIRD-PARTY-RIGHT-HAS-PRIORITY" "Eine Dritte erhält im April ein bezeichnetes Recht am Juni-Anteil. Die erste Anzeige wird erst am 16. Mai empfangen."
    (dispositionRules recentlyDue grantedRight on16),
  demo "SEPARATE-PRINCIPAL-TRANSFER-ASSIMILATED" "Die Schuldnerbeziehung aus der Stammforderung wurde mit fachlich belegter Entsprechung zu § 1124 Absatz 3 ohne den Zinsanteil übertragen."
    (dispositionRules recentlyDue principalTransfer on16),
  demo "JUNE-INTEREST-INEFFECTIVELY-COLLECTED-FOR-SETOFF" "Der Forderungsgläubiger zieht den Juni-Zins im April ein. Zugang der Einziehungsanzeige am 15. Mai, konkrete Gegenforderung gegen den Forderungsgläubiger."
    (dispositionRules recentlyDue collected on15 ++ [setoffBarRule recentlyDue collected on15 counterclaim]),
  demo "JUNE-INTEREST-EFFECTIVELY-COLLECTED-FOR-SETOFF" "Dieselben Beteiligten und der Juni-Zins. Die erste Einziehungsanzeige geht erst am 16. Mai zu."
    [setoffBarRule recentlyDue collected on16 counterclaim],
  demo "HISTORICAL-RELEASE-AND-CURRENT-PLEDGE-CONTRADICT" "Am 13. April ist der im Voraus geschuldete Juni-Zins vom Pfand frei geworden. Eine widersprechende Bestandsakte behauptet Bestand unmittelbar vor der Abtretung am 17. April."
    (releaseRules juneInterest on16 ++ dispositionRules juneInterest assigned on16)]

end Examples

def package : Package := ⟨"pledged-claim-interest", "Zinsen verpfändeter Forderungen und die Einziehungsanzeige § 1289 BGB", Examples.cases⟩

end GermanLegalLean.BGB.PledgedClaimInterest
