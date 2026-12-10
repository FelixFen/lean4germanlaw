import GermanLegalLean.Statutes.BGB.AnnuityPromiseForm

namespace GermanLegalLean.BGB.AnnuityInterpretation

open AnnuityPeriods (AnnuityKey LifeEvidence Period)
open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev durationSource := "bgb.759.1.1.life-of-the-creditor-in-case-of-doubt"
abbrev annualSource := "bgb.759.2.1.specified-amount-is-annual-in-case-of-doubt"
abbrev intentionSource := "bgb.133.1.actual-intention"
abbrev contractInterpretationSource := "bgb.157.1.good-faith-and-usage"

structure ReviewKey where
  annuity : AnnuityKey
  entitlementBasis : String
  effectiveFrom : Occurrence
  asOf : Tick
  deriving Repr

def ReviewKey.subject (k : ReviewKey) : String :=
  k.annuity.entitlement ++ " · " ++ k.annuity.debtor ++ " → " ++ k.annuity.creditor

inductive ObligationBasis where
  | fromPromise (form : AnnuityPromiseForm.Review) (remainingLegalPrerequisitesForClaim : Evidence)
  | independentlyDetermined (decision : String) (thisClaimIsActuallyOwedFromTheRecordedTime : Evidence)
  | unknown | disputed
  deriving Repr

def ObligationBasis.established (b : ObligationBasis) (k : ReviewKey) : Guard := .all [
  .check "Rechtsgrund, Leibrente und Rolle der beteiligten Personen sind konkret bezeichnet"
    (![k.annuity.entitlement,k.annuity.debtor,k.annuity.creditor,k.entitlementBasis,k.effectiveFrom.name].any String.isEmpty &&
      k.annuity.debtor != k.annuity.creditor),
  k.effectiveFrom.observed k.asOf "Einschlägiger Beginn der bereits konkret begründeten Rentenpflicht ist festgestellt" [durationSource,annualSource],
  match b with
  | .fromPromise r e =>
    if r.promise.key.annuity != k.annuity || r.promise.key.contract != k.entitlementBasis ||
        r.promise.concluded.name != k.effectiveFrom.name || r.promise.concluded.atTime != k.effectiveFrom.atTime ||
        r.promise.asOf != k.asOf then
      gap durationSource "Formbefund und Entstehungszeitpunkt sind genau dieser formbedürftigen Leibrente zuzuordnen"
    else .all [
      r.formedInDueForm,
      fact durationSource "Die weiteren Voraussetzungen für diese materiell geschuldete Leibrente sind festgestellt" e]
  | .independentlyDetermined decision e =>
    .all [.check "Der eigenständig bestätigte Rechtsgrund ist für genau diese Rentenpflicht bezeichnet" !decision.isEmpty,
      fact durationSource "Aus der bezeichneten Rechtsgrundlage ist genau diese Leibrente tatsächlich geschuldet" e]
  | .unknown => gap durationSource "Eigenständiger Rechtsgrund für genau diese Rentenpflicht"
  | .disputed => fact durationSource "Bestehen dieser konkreten Rentenpflicht ist streitig" .disputed]

structure ClauseReview where
  annuity : AnnuityKey
  basis : String
  clause : String
  assessedAt : Tick
  interpretationOfThisExactRentTerm : Evidence := .unknown
  deriving Repr

def ClauseReview.bound (c : ClauseReview) (k : ReviewKey) (source : String) : Guard :=
  if c.annuity != k.annuity || c.basis != k.entitlementBasis || c.assessedAt != k.asOf || c.clause.isEmpty then
    gap source "Die Prüfung nach §§ 133 und 157 muss zur genauen Regelung, Rentenpflicht und Bewertungszeit passen"
  else .fact "Auslegung dieser konkret zugeordneten Rentenregelung wurde tatsächlich rechtlich geprüft"
    c.interpretationOfThisExactRentTerm [source,intentionSource,contractInterpretationSource]

inductive DurationReading where
  | doubtAfterInterpretation (actualRemainingDoubtAboutTheMeasuringLife : Evidence)
  | specifiedLife (person : String) (effectiveReadingUsesThisLifespan : Evidence)
  | otherDuration (description : String) (correctlyIdentifiedAsAnotherGoverningDuration : Evidence)
  | unknown | disputed
  deriving Repr

inductive AmountFrequency where
  | annual | monthly | other (interval : String)
  deriving BEq, Repr

inductive AmountReading where
  | doubtAfterInterpretation (actualRemainingDoubtAboutTheAmountInterval : Evidence)
  | expresslyDetermined (frequency : AmountFrequency) (effectiveIntervalOfStatedAmount : Evidence)
  | unknown | disputed
  deriving Repr

structure Quantity where
  units : Nat
  unit : String
  deriving BEq, Repr

structure AmountTerm where
  wording : ClauseReview
  stated : Quantity
  qualifiesAsTheSpecifiedRentAmount : Evidence := .unknown
  reading : AmountReading
  deriving Repr

structure Review where
  key : ReviewKey
  basis : ObligationBasis
  durationClause : ClauseReview
  duration : DurationReading
  amount : AmountTerm
  deriving Repr

def Review.owed (r : Review) : Guard := r.basis.established r.key

private def defaultIfOtherInterpretationUnresolved (source : String) (e : Evidence) : Guard :=
  match e with
  | .yes => .bottom
  | .disputed => fact source "Beleg über eine andere maßgebliche Auslegung ist streitig" .disputed
  | .no | .unknown => gap source "Ein anderer Vertragsinhalt oder verbleibender Auslegungszweifel ist konkret zu klären"

def Review.defaultCreditorLife (r : Review) : Guard := .all [
  r.owed,r.durationClause.bound r.key durationSource,
  match r.duration with
  | .doubtAfterInterpretation e =>
    fact durationSource "Nach rechtlicher Auslegung bleibt ein Zweifel darüber, an wessen Lebensdauer die Rente anknüpft" e
  | .specifiedLife _ e | .otherDuration _ e => defaultIfOtherInterpretationUnresolved durationSource e
  | .unknown => gap durationSource "Auslegungsergebnis zur maßgeblichen Lebensdauer fehlt"
  | .disputed => fact durationSource "Auslegung der Dauer ist im konkreten Fall streitig" .disputed]

def Review.withMeasuringLife (r : Review) (next : String → Guard) : Guard :=
  match r.duration with
  | .specifiedLife person e =>
    .all [r.owed,r.durationClause.bound r.key durationSource,
      .check "Die konkret vereinbarte Maßstabsperson ist identifiziert" !person.isEmpty,
      fact durationSource "Gerade die Lebensdauer der bezeichneten Person ist nach konkreter Auslegung maßgeblich"
        (if e == .no then .unknown else e),
      next person]
  | .otherDuration description e =>
    .all [r.owed,r.durationClause.bound r.key durationSource,
      .check "Eine andere konkret maßgebliche Dauerregel ist bezeichnet" !description.isEmpty,
      fact durationSource "Eine gesonderte Dauerregel ist für diesen Anspruch maßgeblich" e,
      gap durationSource "Die Wirkung der konkret anderen Dauerregel auf diesen Zahlungsabschnitt ist gesondert zu beurteilen"]
  | _ => .all [r.defaultCreditorLife,next r.key.annuity.creditor]

def AmountTerm.bound (a : AmountTerm) (k : ReviewKey) : Guard := .all [
  a.wording.bound k annualSource,
  .check "Positiver bestimmter Rentenbetrag ist mit zugehöriger Rechnungseinheit erfasst"
    (a.stated.units > 0 && !a.stated.unit.isEmpty),
  fact annualSource "Dieser Betrag wurde in der konkret bezeichneten Regelung für die Leibrente bestimmt"
    a.qualifiesAsTheSpecifiedRentAmount]

def Review.defaultAnnualAmount (r : Review) : Guard := .all [
  r.owed,r.amount.bound r.key,
  match r.amount.reading with
  | .doubtAfterInterpretation e =>
    fact annualSource "Nach Auslegung bleibt unklar, welchem Zahlungszeitraum der konkret bestimmte Rentenbetrag zugeordnet ist" e
  | .expresslyDetermined _ e => defaultIfOtherInterpretationUnresolved annualSource e
  | .unknown => gap annualSource "Vorgelagerte rechtliche Auslegung der zeitlichen Bedeutung des Betrags"
  | .disputed => fact annualSource "Die zeitliche Zuordnung des Rentenbetrags ist streitig" .disputed]

def Review.annualAmount (r : Review) : Option Quantity :=
  let final := match r.amount.reading with
    | .expresslyDetermined .annual e =>
      Guard.all [r.owed,r.amount.bound r.key,fact annualSource "Der Jahresbezug des Betrags ist rechtlich ausdrücklich festgelegt" e]
    | _ => r.defaultAnnualAmount
  if final.established then some r.amount.stated else none

inductive MeasuringLifeAtStart where
  | creditorEvidence
  | assessed (person : String) (interval : String) (startingAt : Tick) (livedAtTheStart : Evidence)
  | unknown | disputed
  deriving Repr

structure QuarterAllocation where
  claim : AnnuityKey
  interval : String
  startsAt : Tick
  endsAt : Tick
  sameUniformBasisAllowsQuarterOfGivenAnnualSum : Evidence := .unknown
  deriving Repr

structure PeriodReview where
  period : Period
  creditorLife : LifeEvidence
  measuringLife : MeasuringLifeAtStart
  allocation : Option QuarterAllocation := none
  startingDutyAlreadyOperativeAtSharedMark : Evidence := .unknown
  deriving Repr

def PeriodReview.outstandingAtStart (b : PeriodReview) (r : Review) : Guard :=
  let p := b.period
  let source := AnnuityPeriods.survivorSource
  .all [r.owed,
    .check "Der beurteilte Abschnitt ist derselben Rentenpflicht zugeordnet" (p.key == r.key.annuity),
    if p.startingAt == r.key.effectiveFrom.atTime then
      fact source "Bei gleicher Zeitmarke war die Rentenpflicht zu Beginn des Abschnitts bereits wirksam"
        b.startingDutyAlreadyOperativeAtSharedMark
    else .check "Der geprüfte Leistungsabschnitt liegt nach dem festgestellten Beginn der Rentenpflicht"
      (r.key.effectiveFrom.atTime < p.startingAt),
    r.withMeasuringLife fun person => match b.measuringLife with
    | .creditorEvidence =>
      if person == p.key.creditor then b.creditorLife.survivedStart p r.key.asOf source
      else gap durationSource "Lebensbeleg für die von der berechtigten Person verschiedene Maßstabsperson"
    | .assessed who id atTime e =>
      if who != person || id != p.interval || atTime != p.startingAt then
        gap durationSource "Lebensbeleg gehört zur festgestellten Maßstabsperson und genau diesem Abschnittsbeginn"
      else if atTime > r.key.asOf then gap durationSource "Leben der Maßstabsperson am noch ausstehenden Abschnittsbeginn"
      else fact durationSource "Die für die Laufzeit tatsächlich maßgebliche Person lebte am konkreten Abschnittsbeginn" e
    | .unknown => gap durationSource "Leben der maßgeblichen Person am Beginn des konkreten Abschnitts"
    | .disputed => fact durationSource "Leben der Maßstabsperson am Abschnittsbeginn ist streitig" .disputed]

def QuarterAllocation.applies (a : QuarterAllocation) (r : Review) (p : Period) : Guard :=
  if a.claim != r.key.annuity || a.interval != p.interval || a.startsAt != p.startingAt ||
      a.endsAt != p.endingAt then
    gap annualSource "Rechnerischer Verteilungsbeleg muss genau diesen Geldrentenabschnitt betreffen"
  else fact annualSource "Für diese gleichmäßig geschuldete Jahresrente entfällt im konkreten Geldabschnitt das gesetzte Viertel auf den rechtlich bestimmten Dreimonatszeitraum"
    a.sameUniformBasisAllowsQuarterOfGivenAnnualSum

def PeriodReview.allocatedMoney (b : PeriodReview) (r : Review) : Datum Nat :=
  let p := b.period
  match p.kind,r.annualAmount,b.allocation with
  | .money unit _,some yearly,some evidence =>
    if (evidence.applies r p).established &&
        (p.determined r.key.annuity (b.outstandingAtStart r)).established then
      if unit != yearly.unit then .disputed
      else if yearly.units % 4 == 0 then
        let due := yearly.units / 4
        match p.totalMoneyForThePeriod with
        | .found existing => if existing == due then .found due else .disputed
        | .unknown => .found due
        | .disputed => .disputed
      else
        match p.totalMoneyForThePeriod with
        | .found existing =>
          let floorQuarter := yearly.units / 4
          if existing == floorQuarter || existing == floorQuarter + 1 then .unknown else .disputed
        | .unknown => .unknown
        | .disputed => .disputed
    else p.totalMoneyForThePeriod
  | _,_,_ => p.totalMoneyForThePeriod

def PeriodReview.fullAmount (b : PeriodReview) (r : Review) : Guard :=
  b.period.fullAmount r.key.annuity (b.outstandingAtStart r) b.creditorLife r.key.asOf

def PeriodReview.moneyDue (b : PeriodReview) (r : Review) : Datum Nat :=
  let p : Period := {b.period with totalMoneyForThePeriod := b.allocatedMoney r}
  p.moneyForWholePeriod r.key.annuity (b.outstandingAtStart r) b.creditorLife r.key.asOf

private def branch (id : String) (sources : List String) (k : ReviewKey) (text : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,k.subject,text,g,if g.established then time else none⟩

def Review.findings (r : Review) : List (Branch String) := [
  branch "759-lifelong-for-this-creditor-under-the-doubt-rule" [durationSource] r.key
    ("Nach der Zweifelsregel richtet sich die Dauer der konkret geschuldeten Rente nach dem Leben von " ++ r.key.annuity.creditor ++ ".")
    r.defaultCreditorLife,
  branch "759-specified-amount-represents-one-year-under-the-doubt-rule" [annualSource] r.key
    (s!"Als Jahresbetrag gelten nach der geprüften Zweifelsregel {r.amount.stated.units} {r.amount.stated.unit}.")
    r.defaultAnnualAmount]

def PeriodReview.finding (b : PeriodReview) (r : Review) : Branch String :=
  let p := b.period
  let earned := b.fullAmount r
  let (text, detail) := match b.moneyDue r with
    | .found amount =>
      let unit := match p.kind with | .money currency _ => currency | _ => ""
      (s!"Für den konkreten vollen Abschnitt {p.interval} sind {amount} {unit} geschuldet.",earned)
    | .disputed => ("Für diesen Abschnitt widersprechen sich der rechnerisch zugeordnete und der vorgelegte Betrag.",
        fact annualSource "Ermittelter und zusätzlich behaupteter Abschnittsbetrag widersprechen sich" .disputed)
    | .unknown =>
      let message := match p.kind with
        | .other performance _ => "Für den konkreten Abschnitt ist die volle Sachleistung geschuldet: " ++ performance ++ "."
        | .money .. => "Die volle Abschnittsleistung folgt bei belegtem Erleben des Beginns. Ein konkreter Geldbetrag ist hier noch eigens zu bestimmen."
      (message,earned)
  branch "760-whole-advance-period-from-the-identified-annuity-obligation"
    [durationSource,annualSource,AnnuityPeriods.survivorSource] r.key text detail (some p.startingAt)

end GermanLegalLean.BGB.AnnuityInterpretation
