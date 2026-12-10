import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence

namespace GermanLegalLean.BGB.GuestSchoolStay

open PackageTravelContracts (Trip Contract RegimeLimit fact gap)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev longSource := "bgb.651u.1.1.corresponding-application-for-qualifying-school-stays"
abbrev otherSource := "bgb.651u.1.2.short-school-or-internship-only-if-agreed"
abbrev dutySource := "bgb.651u.2.1.organiser-duties-upon-pupil-cooperation"
abbrev homeSource := "bgb.651u.2.1.1.appropriate-host-family-housing-supervision-and-care"
abbrev schoolSource := "bgb.651u.2.1.2.enable-regular-school-attendance"

inductive Activity where
  | school (professionallyAssessedFullCalendarMonths : Datum Nat) (regularSchoolAttendanceAgreed : Evidence)
  | internship (regularInternshipAgreed : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Case where
  trip : Trip
  contract : Contract
  exceptions : RegimeLimit
  pupil : String
  pupilLinkedToThisStay : Evidence := .unknown
  homeState : String
  hostState : String
  legallyDifferentHostState : Evidence := .unknown
  contractIncludesStayInHostFamily : Evidence := .unknown
  activity : Activity
  applicationAgreedForShortOrInternship : Evidence := .unknown
  lawAppliesToThisContract : Evidence := .unknown
  deriving Repr

def Case.binding (c : Case) (source : String) : Guard := .all [
  c.contract.bound c.trip source,
  .check "Gastschüler sowie Herkunfts- und Aufnahmestaat sind konkret bezeichnet"
    (!c.pupil.isEmpty && !c.homeState.isEmpty && !c.hostState.isEmpty && c.homeState != c.hostState),
  fact source "Person ist der Gastschüler dieses konkret bezeichneten Vertrags" c.pupilLinkedToThisStay,
  fact source "Aufenthalt findet nach dem Vertrag in einem anderen Staat statt" c.legallyDifferentHostState,
  fact source "Vertragsgegenstand umfasst die Unterbringung des Gastschülers bei einer Gastfamilie"
    c.contractIncludesStayInHostFamily,
  fact source "Gepinnte Vorschrift ist dem konkreten Gastschul- oder Praktikumsvertrag zeitlich und rechtlich zugeordnet"
    c.lawAppliesToThisContract,
  .deny ({c.exceptions with dayTrip.priceCents := c.contract.price}.excludes c.trip .ordinary)]

def Case.longSchool (c : Case) : Guard := .all [
  c.binding longSource,
  match c.activity with
  | .school fullMonths scheduled => .all [
    fact longSource "Vertrag verbindet den Aufenthalt mit dem geregelten Schulbesuch des Gastschülers" scheduled,
    fullMonths.checked "Rechtlich bestimmte vollendete Vertragsdauer in Kalendermonaten" [longSource] fun n =>
      .check "Der vertraglich bestimmte Gastschulaufenthalt dauert mindestens drei Monate" (3 ≤ n)]
  | .internship _ | .other => .bottom
  | .unknown => gap longSource "Vertrag soll einen Aufenthalt mit geregeltem Schulbesuch betreffen"
  | .disputed => fact longSource "Einordnung des geregelten Schulaufenthalts ist streitig" .disputed]

def Case.agreedShorterOrInternship (c : Case) : Guard := .all [
  c.binding otherSource,
  match c.activity with
  | .school fullMonths scheduled => .all [
    fact otherSource "Geregelter Schulbesuch ist Vertragsgegenstand" scheduled,
    fullMonths.checked "Rechtlich bestimmte vollendete Monate der konkret vereinbarten Aufenthaltsdauer" [otherSource]
      fun n => .check "Gastschulaufenthalt dauert weniger als drei Monate" (n < 3)]
  | .internship scheduled =>
    fact otherSource "Vertrag umfasst die geregelte Durchführung des Praktikums in Verbindung mit dieser Gastfamilie" scheduled
  | .other => .bottom
  | .unknown => gap otherSource "Kürzerer Schulaufenthalt oder geregeltes Praktikum als Vertragsgegenstand"
  | .disputed => fact otherSource "Rechtliche Einordnung des Vertragsgegenstands ist streitig" .disputed,
  fact otherSource "Parteien haben für diesen kürzeren Aufenthalt oder das Praktikum die Anwendung der Vorschriften vereinbart"
    c.applicationAgreedForShortOrInternship]

def Case.applies (c : Case) : Guard := .any [c.longSchool,c.agreedShorterOrInternship]

def Case.regularActivity (c : Case) : String :=
  match c.activity with
  | .internship _ => "geregelte Durchführung des Praktikums"
  | _ => "geregelter Schulbesuch"

inductive SubsequentTravelRule where
  | substitution | unilateralChanges | changeOffers | preDepartureWithdrawal
  | defects | limitation | cure | seriousDefectTermination | reduction | damages | defectNotice
  | liabilityLimits | assistance | protection | otherEeaProtection | returnAndPrepayment
  deriving Repr

inductive ReferredRule where
  | section651a (paragraph : Nat)
  | section651b
  | section651c
  | section651d (paragraph : Nat)
  | section651eThrough651t (rule : SubsequentTravelRule)
  deriving Repr

def ReferredRule.included : ReferredRule → Bool
  | .section651a n => n == 1 || n == 2 || n == 5
  | .section651b => true
  | .section651c => false
  | .section651d n => 1 ≤ n && n ≤ 4
  | .section651eThrough651t _ => true

def Case.corresponds (c : Case) (rule : ReferredRule) : Guard := .all [
  c.applies,.check "Die konkret bezeichnete Regel gehört zum gesetzlichen Verweis des § 651u Abs. 1" rule.included]

structure Cooperation where
  contract : String
  pupil : String
  cooperationForHostFamily : Evidence := .unknown
  cooperationForRegularAttendance : Evidence := .unknown
  deriving Repr

def Cooperation.bound (p : Cooperation) (c : Case) (source : String) : Guard := .all [
  c.applies,
  if p.contract == c.contract.id && p.pupil == c.pupil then .top
  else gap source "Mitwirkung betrifft den bezeichneten Vertrag und gerade diesen Gastschüler"]

def Cooperation.homeOwed (p : Cooperation) (c : Case) : Guard := .all [
  p.bound c dutySource,
  fact homeSource "Gastschüler wirkt an Unterkunft, Beaufsichtigung und Betreuung in der Gastfamilie mit" p.cooperationForHostFamily]

def Cooperation.schoolOwed (p : Cooperation) (c : Case) : Guard := .all [
  p.bound c dutySource,
  fact schoolSource ("Gastschüler wirkt an der vereinbarten Tätigkeit im Aufnahmeland mit. Gegenstand ist " ++ c.regularActivity)
    p.cooperationForRegularAttendance]

structure PerformancePhase where
  contract : String
  pupil : String
  begins : Datum Tick
  ends : Datum Tick
  legallyAssignedToThisDuty : Evidence := .unknown
  deriving Repr

def PerformancePhase.withBounds (p : PerformancePhase) (c : Case) (source : String)
    (test : Tick → Tick → Guard) : Guard := .all [
  if p.contract == c.contract.id && p.pupil == c.pupil then .top
  else gap source "Der zeitliche Leistungsabschnitt gehört zu diesem Gastschüler und dessen eigenem Vertrag",
  fact source "Der zeitliche Leistungsabschnitt ist rechtlich genau dieser Sachpflicht zugeordnet"
    p.legallyAssignedToThisDuty,
  p.begins.checked "Erster maßgeblicher Zeitpunkt des Aufnahme- oder Bildungsabschnitts" [source] fun first =>
    p.ends.checked "Letzter maßgeblicher Zeitpunkt des Aufnahme- oder Bildungsabschnitts" [source] fun last =>
      if last < first || first < c.contract.concluded.atTime then
        fact source "Der zugeordnete Leistungsabschnitt ist zeitlich widersprüchlich" .disputed
      else test first last]

structure HostFamilyPerformance where
  contract : String
  pupil : String
  family : String
  actuallyPlaced : Occurrence
  housingAppropriateUnderLocalConditions : Evidence := .unknown
  supervisionAppropriateUnderLocalConditions : Evidence := .unknown
  careAppropriateUnderLocalConditions : Evidence := .unknown
  phase : PerformancePhase
  deriving Repr

def HostFamilyPerformance.satisfies (f : HostFamilyPerformance) (p : Cooperation) (c : Case) : Guard := .all [
  p.homeOwed c,
  .check "Bezeichnete Familie, Unterbringungsvorgang und Gastschüler sind demselben Vertrag zugeordnet"
    (f.contract == c.contract.id && f.pupil == c.pupil && !f.family.isEmpty && !f.actuallyPlaced.name.isEmpty),
  f.actuallyPlaced.observed c.trip.asOf "Gastschüler ist tatsächlich bei der bezeichneten Familie aufgenommen" [homeSource],
  LinkedOnlineTravel.evidenceTimeline [c.contract.concluded,f.actuallyPlaced] homeSource,
  f.phase.withBounds c homeSource fun first last =>
    .check "Tatsächliche Aufnahme liegt in dem vertraglich relevanten bestätigten Aufnahmefenster"
      (first ≤ f.actuallyPlaced.atTime && f.actuallyPlaced.atTime ≤ last),
  fact homeSource "Unterkunft ist nach den Verhältnissen des Aufnahmelands angemessen" f.housingAppropriateUnderLocalConditions,
  fact homeSource "Beaufsichtigung ist nach den Verhältnissen des Aufnahmelands angemessen" f.supervisionAppropriateUnderLocalConditions,
  fact homeSource "Betreuung ist nach den Verhältnissen des Aufnahmelands angemessen" f.careAppropriateUnderLocalConditions]

structure SchoolPerformance where
  contract : String
  pupil : String
  school : String
  arrangementsMade : Occurrence
  conditionsActuallyEnableRegularAttendance : Evidence := .unknown
  phase : PerformancePhase
  deriving Repr

def SchoolPerformance.satisfies (s : SchoolPerformance) (p : Cooperation) (c : Case) : Guard := .all [
  p.schoolOwed c,
  .check "Bildungseinrichtung und geschaffene Voraussetzungen betreffen diesen Gastschüler und Vertrag"
    (s.contract == c.contract.id && s.pupil == c.pupil && !s.school.isEmpty && !s.arrangementsMade.name.isEmpty),
  s.arrangementsMade.observed c.trip.asOf "Der Veranstalter hat die organisatorischen Maßnahmen für die vereinbarte Tätigkeit getroffen" [schoolSource],
  LinkedOnlineTravel.evidenceTimeline [c.contract.concluded,s.arrangementsMade] schoolSource,
  s.phase.withBounds c schoolSource fun first _ =>
    .check "Die organisatorischen Maßnahmen sind bis zum Beginn des einschlägigen Bildungsabschnitts wirksam getroffen"
      (s.arrangementsMade.atTime ≤ first),
  fact schoolSource ("Maßnahmen schaffen die Voraussetzungen für die Tätigkeit im Aufnahmeland. Gegenstand ist " ++ c.regularActivity)
    s.conditionsActuallyEnableRegularAttendance]

end GermanLegalLean.BGB.GuestSchoolStay
