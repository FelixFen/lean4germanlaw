import GermanLegalLean.Statutes.BGB.PurchaseDefectRemediesAndLimitation

namespace GermanLegalLean.BGB.LoanObligations

open AvoidanceGrounds (Moment)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open PerformanceBreach (Occurrence)

abbrev fundsSource := "bgb.488.1.1.lender-provides-agreed-principal"
abbrev interestSource := "bgb.488.1.2.borrower-pays-interest-owed"
abbrev repaymentSource := "bgb.488.1.2.borrower-returns-drawn-funds-at-maturity"
abbrev annualInterestSource := "bgb.488.2.1.agreed-interest-after-each-year"
abbrev shortInterestSource := "bgb.488.2.1.agreed-interest-at-earlier-repayment"
abbrev noticeRequiredSource := "bgb.488.3.1.maturity-by-notice-if-no-repayment-date"
abbrev noticePeriodSource := "bgb.488.3.2.three-month-notice"
abbrev noInterestSource := "bgb.488.3.3.interest-free-repayment-without-notice"

structure Money where
  quantity : Nat
  unit : String
  deriving BEq, Repr

def Money.specified (m : Money) : Bool := m.quantity > 0 && !m.unit.isEmpty

structure Loan where
  id : String
  lender : String
  borrower : String
  concluded : DatedOccurrence
  asOf : Tick
  amountAgreed : Option Money := none
  agreedAmountLegallyDetermined : Evidence := .unknown
  legallyEffectiveMoneyLoan : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def Loan.subject (l : Loan) : String := s!"Gelddarlehen {l.id}, Darlehensgeber {l.lender}, Darlehensnehmer {l.borrower}"

def Loan.scope (l : Loan) (src : String) : Guard := .all [
  .check "Genau bezeichnetes Darlehen und verschiedene Parteien sind bestimmt"
    (!l.id.isEmpty && !l.lender.isEmpty && !l.borrower.isEmpty && l.lender != l.borrower),
  l.concluded.scope l.asOf "Abschluss des bezeichneten Darlehensvertrags" src,
  .fact "Gepinnter Wortlaut ist in diesem Umfang auf das konkrete Gelddarlehen anwendbar" l.pinnedLawApplies [src],
  .fact "Der bezeichnete Vertrag ist im Ausgangspunkt ein wirksames Gelddarlehen" l.legallyEffectiveMoneyLoan [src]]

structure LoanRef where
  loan : String
  lender : String
  borrower : String
  deriving BEq, Repr

def LoanRef.from (l : Loan) : LoanRef := ⟨l.id, l.lender, l.borrower⟩

def LoanRef.scope (r : LoanRef) (l : Loan) : Guard :=
  .check "Beleg betrifft genau das bezeichnete Darlehen und dieselben Parteien" (r == LoanRef.from l)

private def branch (id src subject outcome : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"loan-obligations-" ++ id, [src], subject, outcome, guard, if guard.established then t else none⟩

def principalProvisionDutyRule (l : Loan) : Branch String :=
  branch "lender-must-provide-agreed-amount" fundsSource l.subject
    "Der Darlehensgeber muss dem Darlehensnehmer den vereinbarten Geldbetrag zur Verfügung stellen."
    (l.scope fundsSource) (some l.concluded.occurrence.atTime)

def principalProvisionAmountRule (l : Loan) : Branch String :=
  let src := fundsSource
  let (outcome, guard) := match l.amountAgreed with
    | some m => (s!"Der Darlehensgeber muss die konkret vereinbarte Darlehenssumme von {m.quantity} {m.unit} zur Verfügung stellen.",
        Guard.all [.check "Vereinbarte Darlehenssumme und Rechnungseinheit sind bestimmt" m.specified,
          .fact "Betrag ist die tatsächlich vereinbarte Darlehenssumme dieses Vertrags" l.agreedAmountLegallyDetermined [src]])
    | none => ("Die konkret vereinbarte Höhe der Darlehenssumme ist noch zu bestimmen.",
      .fact "Rechtlich vereinbarter Darlehensbetrag und Rechnungseinheit" .unknown [src])
  branch "specific-agreed-amount-must-be-provided" src l.subject outcome (.all [l.scope src, guard])
    (some l.concluded.occurrence.atTime)

inductive InterestStatus where
  | agreed (owedUnderThisAgreement : Evidence)
  | otherwiseOwed (legalDebtEstablished : Evidence)
  | interestFree (noInterestOwed : Evidence)
  | unknown | disputed
  deriving Repr

structure LoanInterest where
  reference : LoanRef
  interest : InterestStatus
  deriving Repr

def LoanInterest.owes (i : LoanInterest) (l : Loan) : Guard :=
  let src := interestSource
  .all [i.reference.scope l, match i.interest with
    | .agreed e => .fact "Darlehensnehmer schuldet für dieses Darlehen die vereinbarten Zinsen" e [src]
    | .otherwiseOwed e => .fact "Darlehensnehmer schuldet für dieses Darlehen rechtlich festgestellte andere Zinsen" e [src]
    | .interestFree e => .fact "Für das konkrete Darlehen werden Zinsen geschuldet"
        (if e == .yes then .no else if e == .disputed then .disputed else .unknown) [src]
    | .unknown => .fact "Ob Zinsen für dieses Darlehen geschuldet sind" .unknown [src]
    | .disputed => .fact "Zinsschuld ist für dieses Darlehen streitig" .disputed [src]]

def LoanInterest.agreedAndOwed (i : LoanInterest) (l : Loan) (src : String) : Guard := .all [
  i.reference.scope l, match i.interest with
  | .agreed e => .fact "Gerade die vertraglich vereinbarten Zinsen sind für dieses Darlehen geschuldet" e [src]
  | .otherwiseOwed e | .interestFree e =>
    .fact "Die für § 488 Abs. 2 maßgeblichen, konkret vereinbarten Zinsen liegen vor"
      (if e == .yes then .no else if e == .disputed then .disputed else .unknown) [src]
  | .unknown => .fact "Vereinbarte Zinsschuld für § 488 Abs. 2" .unknown [src]
  | .disputed => .fact "Vereinbarte Zinsschuld für § 488 Abs. 2 ist streitig" .disputed [src]]

def LoanInterest.knownInterestFree (i : LoanInterest) (l : Loan) : Guard := .all [
  i.reference.scope l, match i.interest with
  | .interestFree e => .fact "Bei diesem Darlehen sind nach vollständiger Prüfung keine Zinsen geschuldet" e [noInterestSource]
  | .agreed e | .otherwiseOwed e =>
    .fact "Bei diesem Darlehen sind keine Zinsen geschuldet"
      (if e == .yes then .no else if e == .disputed then .disputed else .unknown) [noInterestSource]
  | .unknown => .fact "Zinsfreiheit dieses Darlehens" .unknown [noInterestSource]
  | .disputed => .fact "Zinsfreiheit dieses Darlehens ist streitig" .disputed [noInterestSource]]

def interestDutyRule (l : Loan) (i : LoanInterest) : Branch String :=
  branch "borrower-must-pay-the-interest-owed" interestSource l.subject
    "Der Darlehensnehmer muss die konkret geschuldeten Zinsen zahlen. Höhe und Zeitpunkt der Zahlung sind eigenständig zu bestimmen."
    (.all [l.scope interestSource, i.owes l])

structure Draw where
  reference : LoanRef
  id : String
  available : DatedOccurrence
  supplied : Money
  actuallyProvidedToThisBorrowerForThisLoan : Evidence := .unknown
  deriving Repr

def Draw.scope (d : Draw) (l : Loan) (src : String) : Guard := .all [
  d.reference.scope l, .check "Auszahlung ist bezeichnet und muss nach Vertragsabschluss erfolgen"
    (!d.id.isEmpty && d.supplied.specified && l.concluded.occurrence.atTime ≤ d.available.occurrence.atTime),
  d.available.scope l.asOf "Tatsächliche Bereitstellung des bezeichneten Darlehensbetrags" src,
  .fact "Der konkret bezeichnete Betrag stand dem Darlehensnehmer aus diesem Darlehensvertrag tatsächlich zur Verfügung"
    d.actuallyProvidedToThisBorrowerForThisLoan [src]]

def drawnPrincipalReturnDutyRule (l : Loan) (d : Draw) : Branch String :=
  branch "borrower-returns-the-funds-actually-provided-at-maturity" repaymentSource (l.subject ++ ", " ++ d.id)
    s!"Bei Fälligkeit muss der Darlehensnehmer den tatsächlich zur Verfügung gestellten Betrag von {d.supplied.quantity} {d.supplied.unit} im geschuldeten Umfang zurückzahlen."
    (.all [l.scope repaymentSource, d.scope l repaymentSource]) (some d.available.occurrence.atTime)

structure AgreedRepaymentDate where
  reference : LoanRef
  whenDue : Moment
  legallyDeterminesThisRepayment : Evidence := .unknown
  deriving Repr

inductive RepaymentTime where
  | determined (time : AgreedRepaymentDate)
  | noTime (legallyNoTimeDetermined : Evidence)
  | unknown | disputed
  deriving Repr

def RepaymentTime.undetermined (r : RepaymentTime) (l : Loan) (src : String) : Guard :=
  match r with
  | .noTime e => .fact "Die Zeit der Rückzahlung ist für dieses Darlehen nach Prüfung nicht bestimmt"
      (if e == .no then .unknown else e) [src]
  | .determined d =>
    if (d.reference.scope l).established then
      .fact "Eine Rückzahlungszeit für genau dieses Darlehen fehlt"
        (if d.legallyDeterminesThisRepayment == .yes then .no
         else if d.legallyDeterminesThisRepayment == .disputed then .disputed else .unknown) [src]
    else .fact "Rechtlich maßgebliche Rückzahlungszeit des hier geprüften Darlehens" .unknown [src]
  | .unknown => .fact "Ob für dieses Darlehen eine Rückzahlungszeit bestimmt ist" .unknown [src]
  | .disputed => .fact "Bestimmung der Rückzahlungszeit ist streitig" .disputed [src]

structure TerminationNotice where
  reference : LoanRef
  id : String
  emitter : String
  addressee : String
  received : DatedOccurrence
  genuinelyDeclaresTerminationForThisLoan : Evidence := .unknown
  deriving Repr

def TerminationNotice.scope (n : TerminationNotice) (l : Loan) (src : String) : Guard := .all [
  n.reference.scope l,
  .check "Kündigung wurde durch eine Darlehenspartei gegenüber ihrer konkreten Gegenpartei erklärt"
    (!n.id.isEmpty && ((n.emitter == l.borrower && n.addressee == l.lender) ||
      (n.emitter == l.lender && n.addressee == l.borrower))),
  .check "Kündigung geht frühestens beim Abschluss des Darlehens zu"
    (l.concluded.occurrence.atTime ≤ n.received.occurrence.atTime),
  n.received.scope l.asOf "Wirksamer Zugang der konkret bezeichneten Kündigung" src,
  .fact "Erklärung ist für dieses Darlehen rechtlich als zugeordnete Kündigung wirksam abgegeben"
    n.genuinelyDeclaresTerminationForThisLoan [src]]

def firstAfterPeriod (begin : Moment) (span : Deadlines.Span) : Option Moment := do
  let day ← (Deadlines.evaluate .statute (.period begin.day .event span .other)).firstAfter?
  return ⟨day, 0⟩

structure ThreeMonthClock where
  notice : TerminationNotice
  effectiveAt : Moment
  statutoryComputationLegallyApplies : Evidence := .unknown
  legallyGovernsOnThisDate : Evidence := .unknown
  deriving Repr

def ThreeMonthClock.minimum (c : ThreeMonthClock) : Option Moment :=
  firstAfterPeriod c.notice.received.calendar (.months 3)

def ThreeMonthClock.scope (c : ThreeMonthClock) (l : Loan) (src : String) : Guard := .all [
  c.notice.scope l src,
  .fact "Die gesetzliche Ereignisfrist von drei Kalendermonaten ist im bezeichneten Fall maßgeblich"
    c.statutoryComputationLegallyApplies [src],
  .fact "Die Kündigung ist gerade zu diesem bestimmten Zeitpunkt rechtlich wirksam"
    c.legallyGovernsOnThisDate [src],
  match c.minimum, c.effectiveAt.tick? with
  | some minimum, some _ => .check s!"Wirksamkeitstermin wahrt die Dreimonatsgrenze ab Zugang ({minimum.display})"
      (minimum.noLaterThan c.effectiveAt)
  | _, _ => .fact "Konkrete Dreimonatsgrenze und wirksamer Kündigungstermin" .unknown [src]]

def terminationRequiredForMaturityRule (l : Loan) (p : RepaymentTime) : Branch String :=
  branch "maturity-depends-on-termination-by-either-party" noticeRequiredSource l.subject
    "Ohne bestimmte Rückzahlungszeit setzt die Fälligkeit die Kündigung durch den Darlehensgeber oder den Darlehensnehmer voraus."
    (.all [l.scope noticeRequiredSource, p.undetermined l noticeRequiredSource])

def threeMonthNoticeRule (l : Loan) (p : RepaymentTime) (c : ThreeMonthClock) : Branch String :=
  let src := noticePeriodSource
  branch "statutory-three-month-notice-period" src l.subject
    (match c.minimum with
      | some boundary => s!"Die gesetzliche Kündigungsfrist beträgt drei Monate. Die erste Wirksamkeitsmarke aus dem konkreten Zugang ist {boundary.display}."
      | none => "Die gesetzliche Kündigungsfrist beträgt drei Monate ab dem konkret zugeordneten Zugang.")
    (.all [l.scope src, p.undetermined l src, c.notice.scope l src,
      .fact "Konkrete Frist wird mit der gesetzlich zugeordneten Ereignisfrist berechnet" c.statutoryComputationLegallyApplies [src]])
    (some c.notice.received.occurrence.atTime)

inductive MaturityBasis where
  | atAgreedTime (time : AgreedRepaymentDate)
  | followingNotice (clock : ThreeMonthClock)
  | unknown | disputed
  deriving Repr

def MaturityBasis.time : MaturityBasis → Option Moment
  | .atAgreedTime t => some t.whenDue
  | .followingNotice c => some c.effectiveAt
  | _ => none

def MaturityBasis.scope (m : MaturityBasis) (l : Loan) (rp : RepaymentTime) (src : String) : Guard :=
  match m with
  | .atAgreedTime t => .all [
    t.reference.scope l, .fact "Genau diese Rückzahlungszeit ist für den konkreten Betrag rechtlich bestimmt"
      t.legallyDeterminesThisRepayment [src],
    match rp with
    | .determined agreed => .all [agreed.reference.scope l,
      .fact "Rechtliche Zuordnung der angegebenen vereinbarten Rückzahlungszeit" agreed.legallyDeterminesThisRepayment [src],
      .check "Beide Fälligkeitsangaben stimmen am rechtlich bestimmten Zeitpunkt überein"
        (compare agreed.whenDue.day t.whenDue.day == .eq && agreed.whenDue.second.val == t.whenDue.second.val)]
    | .noTime .yes => .bottom
    | .disputed => .fact "Vereinbarte Rückzahlungszeit ist streitig" .disputed [src]
    | _ => .fact "Rechtlich bestimmte Fälligkeit der Darlehensrückzahlung" .unknown [src]]
  | .followingNotice c => .all [rp.undetermined l src, c.scope l src]
  | .unknown => .fact "Maßgebliche Fälligkeit dieses Darlehens" .unknown [src]
  | .disputed => .fact "Maßgebliche Fälligkeit ist streitig" .disputed [src]

def principalMaturityGuard (l : Loan) (d : Draw) (p : RepaymentTime) (m : MaturityBasis) : Guard := .all [
  l.scope repaymentSource, d.scope l repaymentSource, m.scope l p repaymentSource,
  match m.time.bind Moment.tick? with
  | some t => .check "Geprüfte Rückzahlung ist nach Mittelbereitstellung und bis zum Bewertungszeitpunkt fällig"
      (d.available.occurrence.atTime ≤ t && t ≤ l.asOf)
  | none => .fact "Rechtlich bestimmter Zeitpunkt der Fälligkeit dieses Rückzahlungsbetrags" .unknown [repaymentSource]]

def principalDueRule (l : Loan) (d : Draw) (p : RepaymentTime) (m : MaturityBasis) : Branch String :=
  branch "repayment-of-the-allocated-draw-is-due" repaymentSource (l.subject ++ ", " ++ d.id)
    "Der Rückzahlungsanspruch für die konkret zur Verfügung gestellte Darlehensleistung ist zu diesem Zeitpunkt fällig."
    (principalMaturityGuard l d p m) (m.time.bind Moment.tick?)

def interestFreeRepaymentWithoutTerminationRule (l : Loan) (p : RepaymentTime) (i : LoanInterest) (d : Draw) : Branch String :=
  let src := noInterestSource
  branch "interest-free-borrower-can-repay-without-termination" src (l.subject ++ ", " ++ d.id)
    "Mangels bestimmter Rückzahlungszeit und geschuldeter Zinsen kann der Darlehensnehmer den konkret bereitgestellten Betrag auch ohne Kündigung zurückzahlen."
    (.all [l.scope src, p.undetermined l src, i.knownInterestFree l, d.scope l src])

structure InterestTiming where
  reference : LoanRef
  draw : String
  interest : LoanInterest
  legalAccrualBegins : DatedOccurrence
  beginningOfThisInterestPeriodLegallyDetermined : Evidence := .unknown
  noDifferentInterestDueDate : Evidence := .unknown
  deriving Repr

def InterestTiming.periodScope (t : InterestTiming) (l : Loan) (d : Draw) (src : String) : Guard := .all [
  l.scope src, t.reference.scope l, d.scope l src, t.interest.agreedAndOwed l src,
  .check "Zinsperiode betrifft den konkret bereitgestellten Betrag ab seiner tatsächlichen Bereitstellung"
    (t.draw == d.id && d.available.occurrence.atTime ≤ t.legalAccrualBegins.occurrence.atTime),
  t.legalAccrualBegins.scope l.asOf "Rechtlich bestimmter Beginn der Zinsperiode" src,
  .fact "Dieser Beginn ist für die konkrete vereinbarte Zinsperiode rechtlich maßgeblich"
    t.beginningOfThisInterestPeriodLegallyDetermined [src]]

def InterestTiming.scope (t : InterestTiming) (l : Loan) (d : Draw) (src : String) : Guard := .all [
  t.periodScope l d src,
  .fact "Für gerade diese Zinsen ist keine von § 488 Abs. 2 abweichende Fälligkeit bestimmt" t.noDifferentInterestDueDate [src]]

structure AnnualInterestTiming where
  terms : InterestTiming
  yearIndex : Nat
  appliesToThisAnnualPeriod : Evidence := .unknown
  noRepaymentDueBeforeFirstYear : Evidence := .unknown
  deriving Repr

def AnnualInterestTiming.boundary (a : AnnualInterestTiming) : Option Tick :=
  (firstAfterPeriod a.terms.legalAccrualBegins.calendar (.years a.yearIndex)).bind Moment.tick?

def annualInterestDueRule (l : Loan) (d : Draw) (a : AnnualInterestTiming) : Branch String :=
  let src := annualInterestSource
  branch "agreed-interest-due-after-this-completed-year" src (l.subject ++ ", " ++ d.id)
    "Die vereinbarten Zinsen der konkret bezeichneten Zinsperiode sind nach Ablauf des geprüften Jahres zu entrichten."
    (.all [a.terms.scope l d src, .check "Bezeichnetes vollendetes Zinsjahr hat eine positive Nummer" (a.yearIndex > 0),
      .fact "Der konkret geschuldete Zins ist gerade der belegten Jahresperiode zugeordnet" a.appliesToThisAnnualPeriod [src],
      .fact "Die für diese Zinsen einschlägige Rückzahlung ist nicht schon vor Ablauf des ersten Jahres geschuldet"
        a.noRepaymentDueBeforeFirstYear [src],
      match a.boundary with
      | some t => .check "Die rechtlich bestimmte Jahresperiode ist am Bewertungszeitpunkt abgelaufen" (t ≤ l.asOf)
      | none => .fact "Rechtlich bestimmtes Ende der konkreten Jahresperiode" .unknown [src]])
    a.boundary

structure SpecifiedInterestDate where
  reference : LoanRef
  draw : String
  due : Moment
  legallyDeterminesThisInterestPayment : Evidence := .unknown
  deriving Repr

def specifiedInterestDateRule (l : Loan) (d : Draw) (t : InterestTiming) (a : SpecifiedInterestDate) : Branch String :=
  let src := annualInterestSource
  branch "specifically-determined-interest-date-takes-precedence" src (l.subject ++ ", " ++ d.id)
    "Die für diese konkret vereinbarten Zinsen rechtlich festgelegte andere Fälligkeit ist maßgeblich."
    (.all [t.periodScope l d src, a.reference.scope l,
      .check "Abweichende Fälligkeit ist dem konkreten Auszahlungsbetrag zugeordnet" (a.draw == d.id),
      .fact "Für genau die fraglichen Zinsen wurde eine wirksame andere Fälligkeit bestimmt"
        a.legallyDeterminesThisInterestPayment [src],
      match a.due.tick? with
      | some atTime => .check "Die abweichende Zinsfälligkeit ist bis zur Bewertung eingetreten" (atTime ≤ l.asOf)
      | none => .fact "Rechtlich und kalendarisch zugeordnete abweichende Zinsfälligkeit" .unknown [src]])
    a.due.tick?

structure EarlyRepayment where
  terms : InterestTiming
  maturity : MaturityBasis
  contractualTime : RepaymentTime
  repaid : DatedOccurrence
  relatesToActualRepaymentOfThisDraw : Evidence := .unknown
  deriving Repr

def interestPayableAtEarlierRepayment (l : Loan) (d : Draw) (t : InterestTiming) (p : RepaymentTime)
    (m : MaturityBasis) : Guard :=
  let src := shortInterestSource
  .all [t.scope l d src, m.scope l p src,
    match m.time.bind Moment.tick?, (firstAfterPeriod t.legalAccrualBegins.calendar (.years 1)).bind Moment.tick? with
    | some due, some yearEnd =>
      .check "Rückzahlung ist frühestens ab Beginn der Zinsperiode und vor Ablauf ihres ersten Jahres geschuldet"
        (t.legalAccrualBegins.occurrence.atTime ≤ due && due < yearEnd)
    | _, _ => .fact "Rechtliche Zuordnung von Rückzahlungs- und Jahresgrenze" .unknown [src]]

def interestAtEarlyRepaymentDutyRule (l : Loan) (d : Draw) (t : InterestTiming) (p : RepaymentTime)
    (m : MaturityBasis) : Branch String :=
  branch "interest-owed-at-qualifying-early-repayment" shortInterestSource (l.subject ++ ", " ++ d.id)
    "Da das Darlehen vor Ablauf des ersten Zinsjahres zurückzuzahlen ist, sind die vereinbarten Zinsen bei der Rückzahlung zu entrichten."
    (interestPayableAtEarlierRepayment l d t p m)

def interestDueAtEarlierRepaymentRule (l : Loan) (d : Draw) (a : EarlyRepayment) : Branch String :=
  let src := shortInterestSource
  branch "agreed-interest-due-with-the-earlier-repayment" src (l.subject ++ ", " ++ d.id)
    "Ist dieses Darlehen vor Ablauf des ersten Zinsjahres zurückzuzahlen, sind die vereinbarten Zinsen bei der konkret festgestellten Rückzahlung zu entrichten."
    (.all [interestPayableAtEarlierRepayment l d a.terms a.contractualTime a.maturity,
      a.repaid.scope l.asOf "Bezeichnete Rückzahlung des Darlehens" src,
      .fact "Rückzahlung ist zu genau dem geprüften Darlehensbetrag rechtlich zugeordnet und bewirkt"
        a.relatesToActualRepaymentOfThisDraw [src],
      .check "Tatsächlich bewirkte Rückzahlung liegt frühestens bei Beginn dieser Zinsperiode"
        (a.terms.legalAccrualBegins.occurrence.atTime ≤ a.repaid.occurrence.atTime)])
    (some a.repaid.occurrence.atTime)

private def dated (label : String) (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : DatedOccurrence :=
  let time : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩
  ⟨⟨label, time.tick?.getD 0, .yes⟩, time, .yes⟩

private def assessment := dated "Bewertung" 2027 6 1
private def concluded := dated "Darlehensvertrag wirksam abgeschlossen" 2026 1 5
private def loan : Loan := ⟨"Darlehen D", "Darlehensgeber G", "Darlehensnehmer N", concluded,
  assessment.occurrence.atTime, some ⟨5000000, "Cent"⟩, .yes, .yes, .yes⟩
private def ref := LoanRef.from loan
private def draw : Draw := ⟨ref, "Auszahlungsbetrag A", dated "Teilbetrag tatsächlich bereitgestellt" 2026 1 10,
  ⟨2500000, "Cent"⟩, .yes⟩
private def interest : LoanInterest := ⟨ref, .agreed .yes⟩
private def interestFree : LoanInterest := ⟨ref, .interestFree .yes⟩
private def withoutTime := RepaymentTime.noTime .yes
private def knownReturn : AgreedRepaymentDate := ⟨ref, (dated "Rechtswirksam bestimmte Fälligkeit" 2026 7 11).calendar, .yes⟩
private def fixedReturn := RepaymentTime.determined knownReturn
private def fixedMaturity := MaturityBasis.atAgreedTime knownReturn
private def completeInterestTerms : InterestTiming := ⟨ref, draw.id, interest, draw.available, .yes, .yes⟩
private def annual : AnnualInterestTiming := ⟨completeInterestTerms, 1, .yes, .yes⟩
private def earlier : EarlyRepayment := ⟨completeInterestTerms, fixedMaturity, fixedReturn,
  dated "Darlehensnehmer stellt den Betrag zurück" 2026 7 11, .yes⟩
private def expirationOfFirstYear := dated "Erste Zeitmarke nach Ablauf des ersten Jahres" 2027 1 11
private def agreedInterestDate : SpecifiedInterestDate :=
  ⟨ref, draw.id, (dated "Abweichende Zinsfälligkeit" 2026 8 2).calendar, .yes⟩
private def alternativeInterest := { completeInterestTerms with noDifferentInterestDueDate := .no }
private def notice : TerminationNotice :=
  ⟨ref, "Kündigung N1", loan.borrower, loan.lender, dated "Kündigung wirksam empfangen" 2026 1 31, .yes⟩
private def noticeByLender : TerminationNotice := { notice with emitter := loan.lender, addressee := loan.borrower }
private def firstAfterThree := dated "Erste Zeitmarke nach drei Monaten" 2026 5 1
private def clock : ThreeMonthClock := ⟨notice, firstAfterThree.calendar, .yes, .yes⟩
private def lendingClock := { clock with notice := noticeByLender }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 8192 in
theorem agreedProvisionInterestDebtAndDrawnPrincipalHaveDifferentPrerequisites :
    (principalProvisionDutyRule loan).eventAt = some concluded.occurrence.atTime ∧
    (principalProvisionDutyRule { loan with amountAgreed := none }).supported = true ∧
    isOpen (principalProvisionAmountRule { loan with amountAgreed := none }) = true ∧
    (principalProvisionAmountRule loan).supported = true ∧
    (interestDutyRule loan interest).supported = true ∧
    (interestDutyRule loan interestFree).guard.established false = true ∧
    isOpen (interestDutyRule loan { interestFree with interest := .interestFree .no }) = true ∧
    (drawnPrincipalReturnDutyRule loan draw).eventAt = some draw.available.occurrence.atTime ∧
    (drawnPrincipalReturnDutyRule loan { draw with reference := { ref with loan := "Fremdes Darlehen" } }).guard.established false = true ∧
    (principalDueRule loan draw fixedReturn fixedMaturity).eventAt = knownReturn.whenDue.tick? ∧
    (principalDueRule loan draw withoutTime fixedMaturity).guard.established false = true := by decide

set_option maxHeartbeats 5300000 in
set_option maxRecDepth 8192 in
theorem annualEarlyOrDifferentInterestDatesFollowTheirOwnContractAndCalendar :
    (annualInterestDueRule loan draw annual).eventAt = some expirationOfFirstYear.occurrence.atTime ∧
    (annualInterestDueRule { loan with asOf := expirationOfFirstYear.occurrence.atTime - 1 } draw annual).guard.established false = true ∧
    (annualInterestDueRule loan draw { annual with noRepaymentDueBeforeFirstYear := .no }).guard.established false = true ∧
    (annualInterestDueRule loan draw { annual with terms := alternativeInterest }).guard.established false = true ∧
    (specifiedInterestDateRule loan draw alternativeInterest agreedInterestDate).eventAt = agreedInterestDate.due.tick? ∧
    (interestAtEarlyRepaymentDutyRule loan draw completeInterestTerms fixedReturn fixedMaturity).supported = true ∧
    (interestDueAtEarlierRepaymentRule loan draw earlier).eventAt = some earlier.repaid.occurrence.atTime ∧
    (interestDueAtEarlierRepaymentRule loan draw { earlier with
      relatesToActualRepaymentOfThisDraw := .no }).guard.established false = true ∧
    isOpen (interestDueAtEarlierRepaymentRule loan draw { earlier with maturity := .unknown }) = true ∧
    let exact := { knownReturn with whenDue := expirationOfFirstYear.calendar }
    (interestAtEarlyRepaymentDutyRule loan draw completeInterestTerms (.determined exact)
      (.atAgreedTime exact)).guard.established false = true := by decide

set_option maxHeartbeats 5700000 in
set_option maxRecDepth 8192 in
theorem ordinaryNoticePeriodAndInterestFreeRightKeepBothPartiesAndEffectiveDatesSeparate :
    (terminationRequiredForMaturityRule loan withoutTime).supported = true ∧
    (terminationRequiredForMaturityRule loan fixedReturn).guard.established false = true ∧
    isOpen (terminationRequiredForMaturityRule loan .unknown) = true ∧
    (threeMonthNoticeRule loan withoutTime clock).eventAt = some notice.received.occurrence.atTime ∧
    (clock.minimum.bind Moment.tick?) = some firstAfterThree.occurrence.atTime ∧
    (principalDueRule loan draw withoutTime (.followingNotice clock)).eventAt = some firstAfterThree.occurrence.atTime ∧
    (principalDueRule loan draw withoutTime (.followingNotice lendingClock)).supported = true ∧
    (principalDueRule loan draw withoutTime
      (.followingNotice { clock with effectiveAt := (dated "Zu früh" 2026 4 30).calendar })).guard.established false = true ∧
    (principalDueRule loan draw withoutTime (.followingNotice { clock with
      notice := { notice with addressee := "Fremder Adressat" } })).guard.established false = true ∧
    (interestFreeRepaymentWithoutTerminationRule loan withoutTime interestFree draw).supported = true ∧
    (interestFreeRepaymentWithoutTerminationRule loan withoutTime interest draw).guard.established false = true ∧
    (interestFreeRepaymentWithoutTerminationRule loan fixedReturn interestFree draw).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"DG-" ++ id, description, findings, some loan.asOf, [], []⟩

def package : Package := {
  id := "loan-obligations"
  title := "Gelddarlehen, Leistungs- und Fälligkeitsregeln (§ 488 BGB)"
  cases := [
    demo "VEREINBARTE-HAUPTSUMME-UND-BEREITGESTELLTER-TEIL" "Von vereinbarten 5.000.000 Cent sind tatsächlich 2.500.000 Cent für dieses Darlehen bereitgestellt. Auszahlungs- und Rückzahlungspflicht sind getrennt zugeordnet."
      [principalProvisionDutyRule loan, principalProvisionAmountRule loan, drawnPrincipalReturnDutyRule loan draw],
    demo "VEREINBARTE-HOEHE-OFFEN" "Der wirksam geschlossene Gelddarlehensvertrag steht im Ausgangspunkt fest. Welche Summe vereinbart ist, bleibt ausdrücklich ungeklärt."
      [principalProvisionDutyRule { loan with amountAgreed := none }, principalProvisionAmountRule { loan with amountAgreed := none }],
    demo "FREMDE-AUSZAHLUNG" "Die vorgelegte tatsächliche Auszahlung gehört zu einem anderen Darlehen."
      [drawnPrincipalReturnDutyRule loan { draw with reference := { ref with loan := "Fremdes Darlehen" } }],
    demo "ZINSEN-VERTRAGLICH-GESCHULDET" "Für dieses Darlehen sind die vertraglich vereinbarten Zinsen rechtlich zugeordnet."
      [interestDutyRule loan interest],
    demo "KEINE-ZINSSCHULD" "Das konkrete Darlehen ist nach ausdrücklicher Beurteilung zinsfrei."
      [interestDutyRule loan interestFree, interestFreeRepaymentWithoutTerminationRule loan withoutTime interestFree draw],
    demo "RECHTLICH-BESTIMMTE-RUECKZAHLUNGSZEIT" "Die rechtlich wirksam vereinbarte Fälligkeit des nachweislich bereitgestellten Betrags liegt am 11. Juli 2026."
      [principalDueRule loan draw fixedReturn fixedMaturity, terminationRequiredForMaturityRule loan fixedReturn],
    demo "JAHRESENDE-EINER-VEREINBARTEN-ZINSPERIODE" "Die bezeichnete Zinsperiode des konkreten bereitgestellten Betrags ist nach rechtlich bestimmtem Beginn am 10. Januar 2026 vollständig abgelaufen. Beide gesetzlich vorausgesetzten Ausnahmen sind geprüft."
      [annualInterestDueRule loan draw annual],
    demo "VEREINBARTE-ABDWEICHENDE-ZINSFAELLIGKEIT" "Für genau die fraglichen Zinsen haben die Parteien eine andere Fälligkeit rechtlich wirksam bestimmt."
      [annualInterestDueRule loan draw { annual with terms := alternativeInterest },
        specifiedInterestDateRule loan draw alternativeInterest agreedInterestDate],
    demo "RUECKZAHLUNG-VOR-ERSTEM-JAHR" "Die Rückzahlung ist bereits im Juli nach Beginn der Zinsperiode im Januar geschuldet und tatsächlich für denselben Betrag ausgeführt worden."
      [interestAtEarlyRepaymentDutyRule loan draw completeInterestTerms fixedReturn fixedMaturity,
        interestDueAtEarlierRepaymentRule loan draw earlier, annualInterestDueRule loan draw { annual with noRepaymentDueBeforeFirstYear := .no }],
    demo "FAELLIGKEIT-FUER-FRUEHE-ZINSZAHLUNG-OFFEN" "Eine Rückzahlung ist belegt. Ihre rechtlich maßgebliche Fälligkeit und Zuordnung vor Ablauf der maßgeblichen Jahresperiode bleiben offen."
      [interestDueAtEarlierRepaymentRule loan draw { earlier with maturity := .unknown }],
    demo "KEIN-RUECKZAHLUNGSTERMIN-KUENDIGUNG-NOETIG" "Eine Rückzahlungszeit wurde nachweisbar nicht bestimmt. Daher hängt die Fälligkeit von der wirksamen Kündigung einer der beiden Vertragsparteien ab."
      [terminationRequiredForMaturityRule loan withoutTime, principalDueRule loan draw withoutTime .unknown],
    demo "RUECKZAHLUNGSTERMIN-UNGEKLAERT" "Die Akte lässt offen, ob eine rechtlich wirksame Zeit für die Rückzahlung bestimmt wurde."
      [terminationRequiredForMaturityRule loan .unknown],
    demo "KUENDIGUNG-DREI-MONATE-AM-MONATSENDE" "Der Darlehensnehmer kündigt am 31. Januar. Die rechtlich zugeordnete Monatsfrist endet im April am letzten Kalendertag."
      [terminationRequiredForMaturityRule loan withoutTime, threeMonthNoticeRule loan withoutTime clock,
        principalDueRule loan draw withoutTime (.followingNotice clock)],
    demo "AUCH-DARLEHENSGEBER-KANN-KUENDIGEN" "Der bezeichnete Darlehensgeber kündigt gegenüber genau seinem Darlehensnehmer. Die Dreimonatsfrist wurde eingehalten."
      [terminationRequiredForMaturityRule loan withoutTime, threeMonthNoticeRule loan withoutTime lendingClock,
        principalDueRule loan draw withoutTime (.followingNotice lendingClock)],
    demo "DREIMONATSGRENZE-UNTERSCHRITTEN" "Die behauptete Wirksamkeit der Kündigung wäre am 30. April und damit noch vor Abschluss der gesetzlich zugeordneten Frist."
      [threeMonthNoticeRule loan withoutTime clock,
        principalDueRule loan draw withoutTime (.followingNotice { clock with effectiveAt := (dated "Zu früh" 2026 4 30).calendar })],
    demo "ZINSEN-GESCHULDET-SONDERBEFUGNIS-GESPERRT" "Bei fehlender Rückzahlungszeit sind nachgewiesene Vertragszinsen geschuldet. Die Sonderbefugnis in § 488 Abs. 3 Satz 3 scheidet aus."
      [interestFreeRepaymentWithoutTerminationRule loan withoutTime interest draw]]
}

end GermanLegalLean.BGB.LoanObligations
