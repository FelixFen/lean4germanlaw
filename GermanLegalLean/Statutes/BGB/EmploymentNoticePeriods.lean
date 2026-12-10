import GermanLegalLean.Statutes.BGB.ServiceNoticePeriods

namespace GermanLegalLean.BGB.EmploymentNoticePeriods

open AvoidanceGrounds (Moment)
open ServiceContractDuration (Review Notice earlier fact gap dates)
open ServiceNoticePeriods (ClosingDayReview monthLast atLeast)
open Obligations (Datum)

abbrev regularSource := "bgb.622.1.1.four-weeks-to-fifteenth-or-month-end"
abbrev probationSource := "bgb.622.3.1.two-weeks-during-at-most-six-months-probation"
abbrev tariffSource := "bgb.622.4.1.tariff-derogation-from-statutory-periods"
abbrev adoptionSource := "bgb.622.4.2.contractual-adoption-for-nonbound-parties"
abbrev limitedSource := "bgb.622.5.1.shorter-individual-agreement-only-in-enumerated-cases"
abbrev temporarySource := "bgb.622.5.1.1.temporary-work-without-continuation-past-three-months"
abbrev smallSource := "bgb.622.5.1.2.small-employer-with-at-least-four-weeks-notice"
abbrev countsSource := "bgb.622.5.2.part-time-headcount-weights"
abbrev longerSource := "bgb.622.5.3.longer-individual-periods-remain-possible"
abbrev noAsymmetrySource := "bgb.622.6.1.employee-notice-period-no-longer-than-employer"

inductive SeniorityBand where
  | two | five | eight | ten | twelve | fifteen | twenty
  deriving Repr, BEq

def SeniorityBand.all : List SeniorityBand := [.two,.five,.eight,.ten,.twelve,.fifteen,.twenty]

def SeniorityBand.minimum : SeniorityBand → Nat
  | .two => 2 | .five => 5 | .eight => 8 | .ten => 10
  | .twelve => 12 | .fifteen => 15 | .twenty => 20

def SeniorityBand.upper : SeniorityBand → Option Nat
  | .two => some 5 | .five => some 8 | .eight => some 10 | .ten => some 12
  | .twelve => some 15 | .fifteen => some 20 | .twenty => none

def SeniorityBand.months : SeniorityBand → Nat
  | .two => 1 | .five => 2 | .eight => 3 | .ten => 4
  | .twelve => 5 | .fifteen => 6 | .twenty => 7

def SeniorityBand.source (b : SeniorityBand) : String :=
  let number := match b with
    | .two => 1 | .five => 2 | .eight => 3 | .ten => 4
    | .twelve => 5 | .fifteen => 6 | .twenty => 7
  s!"bgb.622.2.1.{number}.employer-notice-at-{b.minimum}-years"

def SeniorityBand.contains (b : SeniorityBand) (years : Nat) : Bool :=
  b.minimum ≤ years && (b.upper.all fun u => years < u)

structure Seniority where
  ref : ServiceContracts.ServiceRef
  noticeId : String
  employer : String
  determinedAt : Moment
  completedYears : Datum Nat := .unknown
  legallyRelevantEmploymentWithThisOperation : Evidence := .unknown
  deriving Repr

def Seniority.uses (s : Seniority) (n : Notice) (c : ClosingDayReview) (source : String) (test : Nat → Guard) : Guard :=
  if s.ref != c.ref || s.noticeId != n.id || s.employer != c.ref.recipient ||
      !(s.determinedAt.noLaterThan c.receiptAt && c.receiptAt.noLaterThan s.determinedAt) then
    gap source "Beschäftigungsdauer gehört zu diesem Betrieb, Vertrag und Zeitpunkt des Zugangs"
  else .all [
    fact source "Die Betriebszugehörigkeit umfasst den rechtlich einschlägigen Zeitraum für diese Kündigung"
      s.legallyRelevantEmploymentWithThisOperation,
    s.completedYears.checked "Rechtlich festgestellte vollendete Beschäftigungsjahre beim maßgeblichen Zugang" [source] test]

structure TrialPeriod where
  ref : ServiceContracts.ServiceRef
  starts : Moment
  firstAfterAgreedTrial : Moment
  startBasis : Deadlines.StartBasis
  contractuallyAgreedForThisEmployment : Evidence := .unknown
  legalCalendarStartDetermined : Evidence := .unknown
  deriving Repr

inductive Probation where
  | trial (t : TrialPeriod)
  | noAgreement (absenceLegallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def Probation.active (trial : Probation) (calendar : ClosingDayReview) : Guard :=
  match trial with
  | .trial t =>
    if t.ref != calendar.ref then gap probationSource "Probezeit ist genau diesem Arbeitsverhältnis zugeordnet"
    else .all [
      fact probationSource "Für dieses Arbeitsverhältnis ist die konkrete Probezeit wirksam vereinbart"
        t.contractuallyAgreedForThisEmployment,
      fact probationSource "Die kalendarische Berechnungsbasis der Höchstfrist ist rechtlich bestimmt"
        t.legalCalendarStartDetermined,
      .check "Die vereinbarte Probezeit lief zum Zugang der Kündigung rechtlich noch"
        (t.starts.noLaterThan calendar.receiptAt && earlier calendar.receiptAt t.firstAfterAgreedTrial),
      (match Deadlines.periodEnd t.starts.day t.startBasis (.months 6) with
       | .ok last => .check "Die gesetzliche Sechsmonatsgrenze ist zum Kündigungszugang noch nicht erreicht"
           ((t.startBasis != .dayStart || t.starts.second.val == 0) &&
            earlier calendar.receiptAt ⟨last.lastDay.addDays 1,0⟩)
       | .error _ => gap probationSource "Kalenderrechtlich ermittelte Probezeitgrenze")]
  | .noAgreement .yes => .bottom
  | .disputed | .noAgreement .disputed => fact probationSource "Vereinbarung oder Dauer einer Probezeit ist streitig" .disputed
  | _ => gap probationSource "Rechtlich einschlägige Probezeit zum Zeitpunkt des Kündigungszugangs"

structure StatutoryNotice where
  employment : Review
  notice : Notice
  calendar : ClosingDayReview
  probation : Probation := .unknown
  seniority : Option Seniority := none
  statutoryScheduleApplies : Evidence := .unknown
  deriving Repr

def StatutoryNotice.scope (x : StatutoryNotice) (source : String) : Guard :=
  .all [x.employment.employment source,x.calendar.scope x.employment x.notice source,
    .check "Geprüft wird eine Kündigung, nicht ein Aufhebungsvertrag" (x.notice.form == .termination)]

def StatutoryNotice.usesStatute (x : StatutoryNotice) (source : String) : Guard := .all [
  x.scope source,
  fact source "Die gesetzliche Fristenregel gilt für die konkret bezeichnete Kündigung"
    x.statutoryScheduleApplies]

def StatutoryNotice.seniorityGuard (x : StatutoryNotice) (source : String) (test : Nat → Guard) : Guard :=
  match x.seniority with
  | some seniority => seniority.uses x.notice x.calendar source test
  | none => gap source "Vollendete Beschäftigungsjahre im Betrieb oder Unternehmen zum Kündigungszugang"

def StatutoryNotice.paragraphOneControlsRole (x : StatutoryNotice) (source : String) : Guard := .all [
  .deny (x.probation.active x.calendar),
  (if x.notice.sender == x.employment.agreement.ref.provider then .top
   else x.seniorityGuard source
     (fun yrs => .check "Die Schwelle für eine längere Arbeitgeberfrist nach Absatz 2 ist noch nicht erreicht" (yrs < 2)))]

def StatutoryNotice.regular (x : StatutoryNotice) : Guard := .all [
  x.usesStatute regularSource, x.paragraphOneControlsRole regularSource,
  x.calendar.byDayEnd regularSource fun last => .all [
    .check "Beendigungsdatum liegt am 15. oder am Monatsende" (last.day.val == 15 || last == monthLast last),
    atLeast x.calendar.receiptAt.day last (.weeks 4) regularSource]]

def StatutoryNotice.forSeniority (x : StatutoryNotice) (b : SeniorityBand) : Guard :=
  let src := b.source
  .all [x.usesStatute src,.deny (x.probation.active x.calendar),
    .check "Für die verlängerte Frist kündigt der Arbeitgeber" (x.notice.sender == x.employment.agreement.ref.recipient),
    x.seniorityGuard src (fun yrs => .check s!"Beschäftigungsdauer von {yrs} Jahren fällt in die geprüfte Dauerstufe"
      (b.contains yrs)),
    x.calendar.byDayEnd src fun last => .all [
      .check "Beendigung zum Ende eines Kalendermonats" (last == monthLast last),
      atLeast x.calendar.receiptAt.day last (.months b.months) src]]

def StatutoryNotice.duringProbation (x : StatutoryNotice) : Guard := .all [
  x.usesStatute probationSource,x.probation.active x.calendar,
  x.calendar.byDayEnd probationSource fun last =>
    atLeast x.calendar.receiptAt.day last (.weeks 2) probationSource]

def StatutoryNotice.anyStatutoryRoute (x : StatutoryNotice) : Guard :=
  .any ([x.regular,x.duringProbation] ++ SeniorityBand.all.map x.forSeniority)

inductive CandidateDays where
  | anyDay | midOrLastOfMonth | lastOfMonth | aDefinedLastDay (day : Deadlines.Date)
  deriving Repr

def CandidateDays.includes (d : CandidateDays) (last : Deadlines.Date) : Bool :=
  match d with
  | .anyDay => true
  | .midOrLastOfMonth => last.day.val == 15 || last == monthLast last
  | .lastOfMonth => last == monthLast last
  | .aDefinedLastDay stated => last == stated

structure AgreedSchedule where
  period : Deadlines.Span
  endingDays : CandidateDays
  deriving Repr

def AgreedSchedule.permits (s : AgreedSchedule) (c : ClosingDayReview) (source : String) : Guard :=
  c.byDayEnd source fun last => .all [.check "Der Termin ist nach der konkret geprüften Regel zugelassen" (s.endingDays.includes last),
    atLeast c.receiptAt.day last s.period source]

structure TariffReview where
  ref : ServiceContracts.ServiceRef
  clause : String
  schedule : AgreedSchedule
  tariffProvidesDifferentRule : Evidence := .unknown
  ruleAppliesNormativelyForBothParties : Evidence := .unknown
  employeeBound : Evidence := .unknown
  employerBound : Evidence := .unknown
  employmentWithinTerritorialAndPersonalScope : Evidence := .unknown
  applicationAgreedBetweenTheseParties : Evidence := .unknown
  deriving Repr

def TariffReview.differs (t : TariffReview) (x : StatutoryNotice) (source : String) : Guard :=
  if t.ref != x.employment.agreement.ref then gap source "Tarifregel betrifft gerade dieses Arbeitsverhältnis"
  else .all [x.scope source,.check "Abweichende tarifvertragliche Bestimmung ist bezeichnet" !t.clause.isEmpty,
    fact source "Die arbeitsrechtlich wirksame tarifvertragliche Regel weicht von Absätzen 1 bis 3 ab"
      t.tariffProvidesDifferentRule]

def TariffReview.bindsByTariff (t : TariffReview) (x : StatutoryNotice) : Guard :=
  .all [t.differs x tariffSource,
    fact tariffSource "Gerade für dieses Arbeitsverhältnis gilt die Regel kraft Tarifrechts" t.ruleAppliesNormativelyForBothParties]

def TariffReview.adopted (t : TariffReview) (x : StatutoryNotice) : Guard :=
  .all [t.differs x adoptionSource,
    fact adoptionSource "Das konkrete Arbeitsverhältnis fällt in den Geltungsbereich dieses Tarifvertrags"
      t.employmentWithinTerritorialAndPersonalScope,
    .deny (fact adoptionSource "Der Arbeitnehmer ist tarifgebunden" t.employeeBound),
    .deny (fact adoptionSource "Der Arbeitgeber ist tarifgebunden" t.employerBound),
    fact adoptionSource "Beide Parteien haben die Anwendung der bezeichneten tarifvertraglichen Bestimmung vereinbart"
      t.applicationAgreedBetweenTheseParties]

def TariffReview.timing (t : TariffReview) (x : StatutoryNotice) : Guard :=
  .all [.any [t.bindsByTariff x,t.adopted x],t.schedule.permits x.calendar tariffSource]

inductive StaffRole where
  | training | worker (regularWeeklyMinutes : Nat) | unknown | disputed
  deriving Repr

def StaffRole.quarters : StaffRole → Option Nat
  | .training => some 0
  | .worker minutes =>
    some (if minutes ≤ 20 * 60 then 2 else if minutes ≤ 30 * 60 then 3 else 4)
  | _ => none

structure StaffEntry where
  employee : String
  role : StaffRole
  deriving Repr

structure EmployerSize where
  ref : ServiceContracts.ServiceRef
  ordinaryRoster : List StaffEntry
  usualWorkforceCompleteForThisEmployer : Evidence := .unknown
  deriving Repr

def EmployerSize.quarters (s : EmployerSize) (x : StatutoryNotice) : Option Nat := do
  let ids := s.ordinaryRoster.map (·.employee)
  if s.ref != x.employment.agreement.ref || s.usualWorkforceCompleteForThisEmployer != .yes ||
      ids.any (·.isEmpty) || ids.eraseDups.length != ids.length then none
  else
    let weights ← s.ordinaryRoster.mapM (·.role.quarters)
    return weights.sum

def EmployerSize.report (s : EmployerSize) (x : StatutoryNotice) (source : String) : Guard :=
  if s.usualWorkforceCompleteForThisEmployer == .disputed || s.ordinaryRoster.any (fun row =>
      match row.role with | .disputed => true | _ => false) then
    fact source "Übliche Beschäftigtenzahl oder Zuordnung einer Person ist streitig" .disputed
  else match s.quarters x with
    | some n => fact source s!"Die gesetzlich gewichtete übliche Beschäftigtenzahl beträgt {n} Viertelstellen" .yes
    | none => gap source "Vollständige übliche Beschäftigtenzahl ohne Ausbildung sowie zutreffende Teilzeitdaten"

def EmployerSize.smallEnough (s : EmployerSize) (x : StatutoryNotice) : Guard :=
  .all [s.report x countsSource,
    match s.quarters x with
    | some n => .check "Die übliche gewichtete Beschäftigtenzahl überschreitet zwanzig nicht" (n ≤ 80)
    | none => gap smallSource "Gesetzlich gewichtete Beschäftigtenzahl"]

structure TemporaryService where
  ref : ServiceContracts.ServiceRef
  hiredToAssistTemporarily : Evidence := .unknown
  continuedPastThreeMonths : Evidence := .unknown
  deriving Repr

def TemporaryService.qualifies (t : TemporaryService) (x : StatutoryNotice) : Guard :=
  if t.ref != x.employment.agreement.ref then gap temporarySource "Aushilfefall betrifft dasselbe Arbeitsverhältnis"
  else .all [fact temporarySource "Einstellung zur vorübergehenden Aushilfe" t.hiredToAssistTemporarily,
    .deny (fact temporarySource "Das Arbeitsverhältnis wird über drei Monate hinaus fortgesetzt" t.continuedPastThreeMonths)]

structure IndividualAgreement where
  ref : ServiceContracts.ServiceRef
  clause : String
  schedule : AgreedSchedule
  personallyAgreedForThisEmployment : Evidence := .unknown
  shortensSection622Paragraph1 : Evidence := .unknown
  offersAtLeastFourWeeksUnderClause : Evidence := .unknown
  longerThanApplicableStatutoryPeriods : Evidence := .unknown
  employeePeriodIsLongerForSameSituation : Evidence := .unknown
  temporary : Option TemporaryService := none
  staff : Option EmployerSize := none
  deriving Repr

def IndividualAgreement.scope (p : IndividualAgreement) (x : StatutoryNotice) (source : String) : Guard :=
  if p.ref != x.employment.agreement.ref then gap source "Einzelvertragliche Frist betrifft dieses Arbeitsverhältnis"
  else .all [x.scope source,.check "Die konkret verglichene Klausel ist benannt" !p.clause.isEmpty,
    fact source "Klausel ist für diesen Zweck zwischen den konkret bezeichneten Parteien vereinbart"
      p.personallyAgreedForThisEmployment]

def IndividualAgreement.employeeAsymmetry (p : IndividualAgreement) (x : StatutoryNotice) : Guard := .all [
  p.scope x noAsymmetrySource,
  fact noAsymmetrySource "Die für denselben Kündigungssachverhalt vereinbarte Frist des Arbeitnehmers ist länger als die des Arbeitgebers"
    p.employeePeriodIsLongerForSameSituation]

def IndividualAgreement.temporaryAllows (p : IndividualAgreement) (x : StatutoryNotice) : Guard := .all [
  p.scope x temporarySource,
  match p.temporary with
  | some t => t.qualifies x
  | none => gap temporarySource "Aushilfefall und tatsächliche Begrenzung auf drei Monate sind geprüft"]

def IndividualAgreement.clauseKeepsFourWeeks (p : IndividualAgreement) (x : StatutoryNotice) : Guard :=
  let received := x.calendar.receiptAt.day
  let mathematicalMinimum :=
    match Deadlines.periodEnd received .event p.schedule.period with
    | .ok ending => atLeast received ending.lastDay (.weeks 4) smallSource
    | .error _ => gap smallSource "Die Mindestfrist der einschlägigen Vertragsklausel ist kalendarisch bestimmbar"
  if p.offersAtLeastFourWeeksUnderClause == .yes && mathematicalMinimum.established false then
    fact smallSource "Ein Sachbefund bejaht vier Wochen, die bezeichnete Klausel erlaubt rechnerisch eine kürzere Mindestfrist" .disputed
  else .all [mathematicalMinimum,
    fact smallSource "Die rechtlich ausgelegte Klausel wahrt eine Mindestkündigungsfrist von vier Wochen"
      p.offersAtLeastFourWeeksUnderClause]

def IndividualAgreement.smallAllows (p : IndividualAgreement) (x : StatutoryNotice) : Guard := .all [
  p.scope x smallSource,
  p.clauseKeepsFourWeeks x,
  (match p.staff with
   | some roster => roster.smallEnough x
   | none => gap smallSource "Nachweis der üblichen und gesetzlich gewichteten Beschäftigtenzahl"),
  x.calendar.byDayEnd smallSource fun last => atLeast x.calendar.receiptAt.day last (.weeks 4) smallSource]

def IndividualAgreement.shorter (p : IndividualAgreement) (x : StatutoryNotice) : Guard := .all [
  p.scope x limitedSource,
  fact limitedSource "Die konkrete Klausel lockert die Kündigungsfristenregel des § 622 Abs. 1"
    p.shortensSection622Paragraph1,
  x.paragraphOneControlsRole limitedSource,
  .deny (p.employeeAsymmetry x),
  .any [p.temporaryAllows x,p.smallAllows x],
  p.schedule.permits x.calendar limitedSource]

def IndividualAgreement.longer (p : IndividualAgreement) (x : StatutoryNotice) : Guard := .all [
  p.scope x longerSource,
  fact longerSource "Die Klausel bestimmt gegenüber den einschlägigen gesetzlichen Regeln längere Kündigungsfristen"
    p.longerThanApplicableStatutoryPeriods,
  .deny (p.employeeAsymmetry x),
  p.schedule.permits x.calendar longerSource]

end GermanLegalLean.BGB.EmploymentNoticePeriods
