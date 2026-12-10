import GermanLegalLean.Statutes.BGB.MaintenancePerformance

namespace GermanLegalLean.BGB.ChildMinimumMaintenance

open MaintenancePerformance (ClaimMonth atOrBefore monthBeginning)
open RelativeSupport (AtClaim Review Kinship)
open Deadlines (Date)
open FamilySupport (fact gap)
open Obligations (Datum)

abbrev requestSource := "bgb.1612a.1.1.minor-can-claim-percentage-from-nonresident-parent"
abbrev basisSource := "bgb.1612a.1.2.minimum-follows-tax-free-material-subsistence"
abbrev firstSource := "bgb.1612a.1.3.1.first-age-band-at-eighty-seven-percent"
abbrev secondSource := "bgb.1612a.1.3.2.second-age-band-at-one-hundred-percent"
abbrev thirdSource := "bgb.1612a.1.3.3.third-age-band-at-one-hundred-seventeen-percent"
abbrev percentageSource := "bgb.1612a.2.1.truncate-percentage-to-one-decimal-place"
abbrev ceilSource := "bgb.1612a.2.2.round-maintenance-up-to-full-euros"
abbrev advancedBandSource := "bgb.1612a.3.1.higher-band-applies-from-start-of-birthday-month"
abbrev delegationSource := "bgb.1612a.4.1.federal-ministry-fixes-minimum-by-ordinance-every-two-years"
abbrev consentSource := "bgb.1612a.4.1.bundesrat-consent-not-required"

inductive Band where | first | second | third
  deriving BEq, DecidableEq, Repr

def Band.factor : Band → Nat
  | .first => 87 | .second => 100 | .third => 117

def Band.source : Band → String
  | .first => firstSource | .second => secondSource | .third => thirdSource

structure AgeCalendar where
  month : ClaimMonth
  birthday : Date
  birthDateOfThisChildEstablished : Evidence := .unknown
  deriving Repr

def AgeCalendar.bound (a : AgeCalendar) (r : Review) : Guard := .all [
  r.bound requestSource,a.month.bound r requestSource,
  fact requestSource "Geburtstag der genau als unterhaltsberechtigt bezeichneten Person ist rechtlich zugeordnet"
    a.birthDateOfThisChildEstablished]

private def followingBirthdayBoundary (date : Date) (years : Nat) : Option Date :=
  (Deadlines.ageEnd date years).toOption.map (·.lastDay.addDays 1)

def AgeCalendar.withBand (a : AgeCalendar) (r : Review) (next : Band → Guard) : Guard :=
  let base := a.bound r
  if !base.established then base
  else match followingBirthdayBoundary a.birthday 6,followingBirthdayBoundary a.birthday 12,followingBirthdayBoundary a.birthday 18 with
    | some six,some twelve,some adult =>
      let point := a.month.insideMonth
      if !atOrBefore a.birthday point || atOrBefore adult point then
        .check "Die Person ist am geprüften Leistungstag bereits geboren und hat das 18. Lebensjahr noch nicht vollendet" false
      else
        let ageBand :=
          if atOrBefore (monthBeginning twelve) point then Band.third
          else if atOrBefore (monthBeginning six) point then Band.second
          else Band.first
        .all [base,
          .check s!"Geprüfter Monat gehört zur Altersstufe {reprStr ageBand}; höhere Stufe beginnt mit dem Monat der Lebensjahresvollendung" true,
          next ageBand]
    | _,_,_ => gap advancedBandSource "Die maßgeblichen rechtlichen Kalendergrenzen der Lebensjahre sind ermittelbar"

structure ResidenceReview where
  context : AtClaim
  separatelyConfirmedNoCommonHouseholdWithThisParent : Evidence := .unknown
  deriving Repr

def ResidenceReview.separate (h : ResidenceReview) (r : Review) : Guard :=
  if !h.context.matches r then gap requestSource "Haushaltsprüfung betrifft genau dieses Kind und genau diesen Elternteil im Leistungszeitraum"
  else fact requestSource "Das minderjährige Kind lebt im geprüften Zeitraum mit diesem Elternteil in keinem gemeinsamen Haushalt"
    h.separatelyConfirmedNoCommonHouseholdWithThisParent

structure MinimumRequest where
  context : AtClaim
  calendar : AgeCalendar
  relationship : Kinship
  residence : ResidenceReview
  deriving Repr

def MinimumRequest.withClaimBand (q : MinimumRequest) (r : Review) (next : Band → Guard) : Guard :=
  if !q.context.matches r then gap requestSource "Verlangen betrifft genau diesen gesetzlichen Unterhaltsteil und den Leistungsmonat"
  else .all [q.relationship.parentDebtor r requestSource,q.residence.separate r,q.calendar.withBand r next]

inductive Ministry where | justiceAndConsumerProtection | justice | another (name : String)
  deriving BEq, Repr

def regulationCycleYear (regularCycle : Nat) : Nat := 2016 + 2 * regularCycle

def canSetMinimumByOrdinance (ministry : Ministry) : Guard :=
  .check "§ 1612a Abs. 4 ermächtigt das benannte Bundesministerium zur Festsetzung durch Rechtsverordnung"
    (ministry == .justiceAndConsumerProtection)

def consentNotRequired (ministry : Ministry) : Guard := .all [
  canSetMinimumByOrdinance ministry,
  .check "Der Bundesrat muss der durch diese Vorschrift ermächtigten Festsetzung nicht zustimmen" true]

structure IssuerReview where
  ministry : Ministry
  instrument : String
  issued : Date
  designationChangeEffective : Date
  preciseAdjustmentEvidence : String
  designatedMinistryRemainsCompetentForThisMatterAtIssue : Evidence := .unknown
  deriving Repr

def IssuerReview.canExerciseDelegatedPower (a : IssuerReview) : Guard :=
  let s := delegationSource
  .all [
    .check "Die konkret beurteilte Rechtsverordnung ist bezeichnet" !a.instrument.isEmpty,
    if a.ministry == .justiceAndConsumerProtection then canSetMinimumByOrdinance a.ministry
    else if a.ministry == .justice then .all [
      .check "Bezeichnungsänderung und ihre Wirksamkeit vor dem konkret beurteilten Erlass sind bezeichnet"
        (!a.preciseAdjustmentEvidence.isEmpty && atOrBefore a.designationChangeEffective a.issued),
      fact s "Für den konkret beurteilten Erlass bleibt derselbe zur Unterhaltsfestsetzung ermächtigte Aufgabenbereich beim bezeichneten Ministerium"
        a.designatedMinistryRemainsCompetentForThisMatterAtIssue]
    else .check "Der beurteilte Erlass ist dem gesetzlich benannten oder konkret nachfolgenden Bundesministerium der Justiz zugeordnet" false]

def ordinanceEuros (year : Int) (b : Band) : Option Nat :=
  match year,b with
  | 2025,.first => some 482
  | 2025,.second => some 554
  | 2025,.third => some 649
  | 2026,.first => some 486
  | 2026,.second => some 558
  | 2026,.third => some 653
  | _,_ => none

structure OrdinanceVersion where
  context : AtClaim
  seventhAmendmentTableLegallyAppliesHere : Evidence := .unknown
  deriving Repr

def OrdinanceVersion.withMinimum (v : OrdinanceVersion) (q : MinimumRequest) (r : Review) (next : Band → Nat → Guard) : Guard :=
  if !v.context.matches r then gap delegationSource "Verordnungsfassungsprüfung betrifft genau den beurteilten Anspruchsteil und Leistungsmonat"
  else .all [
    fact delegationSource "Die belegte Fassung der Mindestunterhaltsverordnung aus BGBl. 2024 I Nr. 359 ist für den konkreten Leistungsmonat einschlägig"
      v.seventhAmendmentTableLegallyAppliesHere,
    q.withClaimBand r fun band =>
      match ordinanceEuros q.calendar.month.insideMonth.year.toInt band with
      | some euros => next band euros
      | none => gap delegationSource "Für den bezeichneten Leistungsmonat ist in diesem Quellenpaket kein Betrag der maßgeblichen Verordnungsfassung ermittelt"]

structure RatioInput where
  context : AtClaim
  numerator : Nat
  denominator : Nat
  confirmedTargetPercentageForThisPart : Evidence := .unknown
  deriving Repr

def percentageTenths (numerator denominator : Nat) : Option Nat :=
  if denominator == 0 then none else some (10 * numerator / denominator)

def wholeEuros (scaledByThousand : Nat) : Nat := (scaledByThousand + 999) / 1000

theorem whole_euros_is_the_least_sufficient_integer (scaled : Nat) :
    scaled ≤ wholeEuros scaled * 1000 ∧
    ∀ limit : Nat, scaled ≤ limit * 1000 → wholeEuros scaled ≤ limit := by
  unfold wholeEuros
  constructor
  · omega
  · intro limit bound
    omega

def RatioInput.withTenths (p : RatioInput) (r : Review) (next : Nat → Guard) : Guard :=
  if !p.context.matches r then gap percentageSource "Gewählter Prozentsatz betrifft dieselbe Leistungsposition und Bezugszeit"
  else
    let legal := fact percentageSource "Die konkret beanspruchte Ausgangsquote ist für diesen Anspruchsteil rechtlich zugeordnet"
      p.confirmedTargetPercentageForThisPart
    if !legal.established then legal
    else match percentageTenths p.numerator p.denominator with
      | some tenths => .all [legal,next tenths]
      | none => gap percentageSource "Ein rechtlich zugeordneter Prozentsatz hat einen positiven Nenner"

def MinimumRequest.withPledgedAmount (q : MinimumRequest) (v : OrdinanceVersion) (p : RatioInput) (r : Review)
    (next : Nat → Guard) : Guard :=
  v.withMinimum q r fun _ minimum =>
    p.withTenths r fun tenths => next (wholeEuros (minimum * tenths))

structure AnnualQualification where
  month : ClaimMonth
  qualifyingYear : Int
  taxFreeChildSubsistenceAnnualEuros : Nat
  preciselyAssignedMaterialChildSubsistence : Evidence := .unknown
  deriving Repr

def AnnualQualification.withBase (a : AnnualQualification) (r : Review) (next : Nat → Guard) : Guard :=
  if !a.month.context.matches r || a.qualifyingYear != a.month.insideMonth.year.toInt then
    gap basisSource "Sächliches Existenzminimum ist für das konkret betroffene Kalenderjahr zu ermitteln"
  else .all [r.bound basisSource,a.month.bound r basisSource,
    .check "Der steuerlich freizustellende jährliche Betrag ist positiv" (a.taxFreeChildSubsistenceAnnualEuros > 0),
    fact basisSource "Die Eingabe bezeichnet das für dieses Jahr rechtlich eingeordnete sächliche Existenzminimum eines Kindes"
      a.preciselyAssignedMaterialChildSubsistence,
    next a.taxFreeChildSubsistenceAnnualEuros]

def wholeEuroReference (annualEuros : Nat) (band : Band) : Nat :=
  (annualEuros * band.factor + 1199) / 1200

def AnnualQualification.withReference (a : AnnualQualification) (r : Review) (b : Band) (next : Nat → Guard) : Guard :=
  a.withBase r fun annual => next (wholeEuroReference annual b)

def AnnualQualification.matchesOrdinance (a : AnnualQualification) (r : Review) (b : Band) (v : OrdinanceVersion) : Guard :=
  if !v.context.matches r then gap delegationSource "Vergleich verwendet die im selben Leistungsmonat beurteilte Verordnung"
  else .all [
    fact delegationSource "Die tatsächlich archivierte Verordnungstabelle ist für diesen Rechenvergleich maßgeblich"
      v.seventhAmendmentTableLegallyAppliesHere,
    a.withReference r b fun computed =>
      match ordinanceEuros a.qualifyingYear b with
      | some stated => .check "Die ganze Eurozahl aus § 1612a passt in dieser Altersstufe zum archivierten Verordnungsbetrag" (stated == computed)
      | none => gap delegationSource "Für dieses Jahr enthält das geprüfte Verordnungsquellenpaket keinen bezifferten Betrag"]

end GermanLegalLean.BGB.ChildMinimumMaintenance
