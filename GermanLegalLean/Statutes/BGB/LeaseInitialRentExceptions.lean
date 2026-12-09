import GermanLegalLean.Statutes.BGB.ResidentialLeaseScope
import GermanLegalLean.Statutes.BGB.LeaseOperatingCosts

namespace GermanLegalLean.BGB.LeaseInitialRentExceptions

open LeaseOperatingCosts (fact gap observed)
open LeaseObligationsAndRentReduction (LeaseRef)
open RentCapAndDesignation (InitialRentCase RegulationReview)
open AvoidanceGrounds (Moment Observation)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

abbrev priorSource := "bgb.556e.1.1.prior-rent-higher-than-standard-cap-permits-that-amount"
abbrev reductionsSource := "bgb.556e.1.2.rent-reductions-disregarded-in-prior-rent"
abbrev recentIncreasesSource := "bgb.556e.1.2.rent-increases-agreed-in-final-year-disregarded"
abbrev recentWorksSource := "bgb.556e.2.1.modernisation-within-three-years-permits-statutory-increment"
abbrev unmodernisedBasisSource := "bgb.556e.2.2.market-comparison-without-the-modernisation"
abbrev firstUseSource := "bgb.556f.1.first-use-and-letting-after-october-2014-excludes-section-556d"
abbrev firstRenovatedSource := "bgb.556f.2.first-rental-after-comprehensive-modernisation-excludes-556d-and-556e"

private def emit (id : String) (refs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,refs,subject,outcome,g,if g.established then time else none⟩

structure InitialRentContext where
  residence : ResidentialLeaseScope.Review
  rent : InitialRentCase
  ordinance : RegulationReview
  newTenancyBegins : Occurrence
  reviewedAt : Tick
  legalBeginningOfThisTenancy : Evidence := .unknown
  ordinaryRulesApartFromSections556eTo556g : Evidence := .unknown
  deriving Repr

def InitialRentContext.key (r : InitialRentContext) := r.residence.lease.key

def InitialRentContext.subject (r : InitialRentContext) := r.key.subject

def InitialRentContext.housing (r : InitialRentContext) (src : String) : Guard :=
  let lease := r.residence.lease
  .all [r.residence.withinForProvision .initialRent,
    .check "Wohnraumakte und festgestellte Anfangsmiete betreffen denselben Vertrag und dieselbe Wohnung"
      (r.rent.agreement == r.key.contract && r.rent.property == r.key.thing && r.residence.atTime ≤ r.reviewedAt &&
        r.reviewedAt ≤ lease.asOf),
    (match r.rent.conclusion.when?,lease.formation.established with
     | some moment,.yes => .check "Mietpreisakte und Wohnraumakte haben denselben Zeitpunkt des Vertragsschlusses"
         (moment.tick? == some r.residence.atTime && lease.formation.atTime == r.residence.atTime)
     | _,.no => .bottom
     | _,.disputed => fact src "Vertragsschluss für diese Anfangsmiete ist streitig" .disputed
     | _,_ => gap src "Feststehender Vertragsschluss des bezeichneten Mietverhältnisses"),
    fact src "Anfangsmiete dieses Vertrags liegt in der geprüften Rolle vor" r.rent.evaluatedInitialRentBearsOnThisContract]

def InitialRentContext.starts (r : InitialRentContext) (src : String) : Guard :=
  let period := r.residence.lease.period
  let consistent := match r.newTenancyBegins.established, r.legalBeginningOfThisTenancy, period.legallyCoversThisExtent with
    | .yes, .yes, .yes =>
      if r.newTenancyBegins.atTime == period.beginsAt then .top
      else fact src "Die Belege zum rechtlich maßgeblichen Beginn desselben Mietverhältnisses widersprechen einander" .disputed
    | .yes, .yes, .disputed => fact src "Der rechtlich maßgebliche Mietzeitraum ist streitig" .disputed
    | _, _, _ => .top
  .all [observed r.newTenancyBegins r.reviewedAt src "Rechtlich einschlägiger Beginn des neuen Mietverhältnisses",
    fact src "Das bezeichnete Eintrittsereignis bestimmt den rechtlich relevanten Beginn dieses Mietverhältnisses"
      r.legalBeginningOfThisTenancy, consistent]

/-- The area and ordinance are the prerequisites shared with § 556d. The question
    here is the amount before applying potentially relevant §§ 556e–556g. -/
def InitialRentContext.regulated (r : InitialRentContext) (src : String) : Guard := .all [
  r.housing src, r.ordinance.covered,
  .check "Bezeichnete Wohnung und Rechtsverordnung sind demselben ausgewiesenen Gebiet zugeordnet"
    (r.rent.area == r.ordinance.designation.area),
  (match r.rent.conclusion.when? with
   | some moment => r.ordinance.designation.activeOn moment
   | none => gap src "Rechtlich relevanter Vertragsschluss in der Gebietsverordnungsprüfung"),
  fact src "Geltung der Gebietsverordnung für genau diese Wohnung ist geprüft"
    r.ordinance.otherEnactmentRequirementsForThisDesignation,
  fact src "Wohnung liegt nach rechtlicher Prüfung im ausgewiesenen Gebiet" r.rent.legallyLocatedInTheDesignatedArea,
  fact src "Diese Prüfung betrifft die Regelmiete einschließlich der einschlägigen Ausnahmen nach §§ 556e bis 556g"
    r.ordinaryRulesApartFromSections556eTo556g]

def InitialRentContext.standardCap (r : InitialRentContext) : Option Rat := do
  if !(r.regulated priorSource).established || r.rent.rentAmountsLegallyComparableUnder558Two != .yes then none else do
    let comparison ← r.rent.comparableRentMonthlyCents.value?
    if comparison == 0 then none else some (mkRat (Int.ofNat (11 * comparison)) 10)

inductive IncreaseBasis where
  | partiesAgreed (made : Occurrence) (byOldLandlordAndOldTenant : Evidence)
  | doesNotFallUnderFinalYearAgreementRule (legalReason : String) (assessedOutsideTheExclusion : Evidence)
  | unresolved | disputed
  deriving Repr

structure FormerRentIncrease where
  formerAgreement : String
  id : String
  appliesFrom : Occurrence
  cents : Datum Nat := .unknown
  lawfullyPartOfTheUnreducedLastRent : Evidence := .unknown
  basis : IncreaseBasis := .unresolved
  deriving Repr

structure FormerRent where
  replacementLease : LeaseRef
  formerAgreement : String
  formerTenant : String
  ending : Occurrence
  finalYearStartsAt : Datum Tick := .unknown
  lastYearBoundaryLegallyDetermined : Evidence := .unknown
  unreducedBaseCents : Datum Nat := .unknown
  rentReductionsCents : Datum Nat := .unknown
  laterIncreases : List FormerRentIncrease := []
  completeUnreducedBaseAndChanges : Evidence := .unknown
  legallyTheImmediatelyPrecedingTenancyOfThisUnit : Evidence := .unknown
  deriving Repr

def FormerRent.scope (p : FormerRent) (r : InitialRentContext) : Guard :=
  let src := priorSource
  if p.replacementLease != r.key || p.formerAgreement.isEmpty || p.formerAgreement == r.key.contract || p.formerTenant.isEmpty then
    gap src "Rechtlich unmittelbar vorhergehender Mietvertrag derselben Wohnung"
  else .all [r.regulated src,r.starts src,observed p.ending r.reviewedAt src "Vorheriges Mietverhältnis ist beendet",
    fact src "Der bezeichnete Mietvertrag ist für genau diese Wohnung das rechtlich maßgebliche vorangegangene Mietverhältnis"
      p.legallyTheImmediatelyPrecedingTenancyOfThisUnit,
    (if p.ending.established == .yes && r.newTenancyBegins.established == .yes then
      .check "Vorangegangenes Mietverhältnis endet spätestens bei Beginn des neuen Mietverhältnisses"
        (p.ending.atTime ≤ r.newTenancyBegins.atTime)
     else .top)]

def FormerRent.increaseWithinLastYear (p : FormerRent) (r : InitialRentContext) (b : IncreaseBasis) : Guard :=
  let src := recentIncreasesSource
  match b with
  | .partiesAgreed when sameParties =>
    if when.established != .yes || p.ending.established != .yes then
      gap src "Zeitliche Zuordnung der rechtlich einschlägigen Vereinbarung zum Ende der Vormiete"
    else .all [observed when r.reviewedAt src "Mieterhöhung ist in der konkreten Vormiete vereinbart",
      fact src "Vereinbarung ist dem damaligen Vermieter und Mieter der bezeichneten Vormiete zugerechnet" sameParties,
      fact src "Beginn des letzten Jahres vor der rechtlichen Beendigung des Mietverhältnisses ist festgestellt"
        p.lastYearBoundaryLegallyDetermined,
      p.finalYearStartsAt.checked "Rechtlich bestimmte Zeitgrenze für das letzte Jahr vor Beendigung" [src] fun boundary =>
        .check "Die Mieterhöhung ist innerhalb des letzten Jahres vor Beendigung vereinbart worden"
          (boundary ≤ when.atTime && when.atTime < p.ending.atTime)]
  | .doesNotFallUnderFinalYearAgreementRule legalReason determined =>
    if legalReason.isEmpty then gap src "Bezeichneter Rechtsgrund der Mieterhöhung außerhalb der Vereinbarungsausnahme"
    else .deny (fact src s!"Die konkrete Erhöhung fällt aus dem bezeichneten Grund außerhalb der Regel über vereinbarte Erhöhungen ({legalReason})"
      (if determined == .no then .unknown else determined))
  | .unresolved => gap src "Rechtsgrund und Zeitpunkt der Mieterhöhung der Vormiete"
  | .disputed => fact src "Rechtlicher Grund oder Zeitpunkt der Erhöhung der Vormiete ist streitig" .disputed

structure PriorRentAmounts where
  legallyRelevantPriorRentCents : Nat
  actuallyOwedAfterReductionsCents : Option Nat
  disregardedAgreedIncreaseCents : Nat
  deriving Repr

def FormerRent.quantities (p : FormerRent) (r : InitialRentContext) : Option PriorRentAmounts := do
  if !(p.scope r).established || p.completeUnreducedBaseAndChanges != .yes then none else do
    let base ← p.unreducedBaseCents.value?
    let identities := p.laterIncreases.map (·.id)
    if identities.eraseDups.length != identities.length then none else do
      let values ← p.laterIncreases.mapM fun i => do
        if i.formerAgreement != p.formerAgreement || i.id.isEmpty then none else
          match i.lawfullyPartOfTheUnreducedLastRent with
          | .no => some ((0,0) : Nat × Nat)
          | .yes => do
            if i.appliesFrom.established != .yes || i.appliesFrom.atTime ≥ p.ending.atTime then none else do
              let cents ← i.cents.value?
              let excluded := p.increaseWithinLastYear r i.basis
              if excluded.established then some (0,cents)
              else if excluded.established false then some (cents,0)
              else none
          | _ => none
      let prior := base + (values.map Prod.fst).sum
      let excludedCents := (values.map Prod.snd).sum
      let actualOwed := p.rentReductionsCents.value?.bind fun reduction =>
        if reduction ≤ prior + excludedCents then some (prior + excludedCents - reduction) else none
      return ⟨prior,actualOwed,excludedCents⟩

def FormerRent.higherCap (p : FormerRent) (r : InitialRentContext) : Option Nat := do
  let statutory ← r.standardCap
  let quantities ← p.quantities r
  let prior := quantities.legallyRelevantPriorRentCents
  if statutory < mkRat (Int.ofNat prior) 1 then some prior else none

def FormerRent.material (p : FormerRent) (r : InitialRentContext) : Guard :=
  let hasHigherAmount := match r.standardCap,p.quantities r with
    | some cap,some values =>
      .check "Rechtlich ermittelte Vormiete ist höher als die reguläre Grenze"
        (cap < mkRat (Int.ofNat values.legallyRelevantPriorRentCents) 1)
    | _,_ => gap priorSource "Belegte reguläre Grenze und rechtlich errechnete Vormiete"
  .all [p.scope r,hasHigherAmount]

def FormerRent.findings (p : FormerRent) (r : InitialRentContext) : List (Branch String) :=
  let subject := r.subject ++ " · " ++ p.formerAgreement
  let amounts := p.quantities r
  let determination := match amounts with
    | some _ => Guard.top
    | none => gap priorSource "Vollständiger, rechtlich und rechnerisch erschlossener Verlauf der Vormiete"
  let grounded := Guard.all [p.scope r,determination]
  let reduction := p.rentReductionsCents.checked "Belegte Mietminderung in der Vormiete" [reductionsSource] fun cents =>
    match amounts with
    | some values =>
      if cents ≤ values.legallyRelevantPriorRentCents + values.disregardedAgreedIncreaseCents then
        .check "Betrag der Mietminderung vor Beendigung ist positiv" (0 < cents)
      else fact reductionsSource "Die festgestellte Mietminderung übersteigt den gleichzeitig festgestellten ungeminderten Betrag" .disputed
    | none => gap reductionsSource "Ungeminderter Zahlbetrag für dieselbe Vormiete und denselben Zeitraum"
  let disregarded := match amounts with
    | some values => Guard.check "Bezifferte, im letzten Jahr vereinbarte Erhöhungen bleiben außer Ansatz"
        (values.disregardedAgreedIncreaseCents > 0)
    | none => gap recentIncreasesSource "Bezeichnete ausgeschlossene Mieterhöhungen in der Vormiete"
  [emit "556e-higher-prior-rent-gives-a-material-ceiling" [priorSource] subject
      (match p.higherCap r with
       | some cents => s!"Die rechtlich ermittelte höhere Vormiete von {cents} Cent bestimmt den Höchstbetrag nach § 556e Absatz 1."
       | none => "Ein höherer Höchstbetrag aufgrund der Vormiete ist zu prüfen.")
      (p.material r) (some r.reviewedAt),
   emit "556e-deducted-rent-reduction-is-disregarded-for-prior-rent" [reductionsSource,priorSource] subject
      "Die belegte Zahlungskürzung aufgrund einer Mietminderung ändert die rechtlich relevante Vormiete nicht."
      (.all [grounded,reduction]) (some r.reviewedAt),
   emit "556e-final-year-agreed-increase-is-disregarded-for-prior-rent" [recentIncreasesSource,priorSource] subject
      "Die nachgewiesene im letzten Jahr vereinbarte Erhöhung wird bei der Vormiete außer Ansatz gelassen."
      (.all [grounded,disregarded]) (some r.reviewedAt)]

structure RecentModernisation where
  lease : LeaseRef
  project : String
  completed : Occurrence
  legallyQualifiedUnderSection555b : Evidence := .unknown
  threeYearWindowBeginning : Datum Tick := .unknown
  legallyDeterminedWindowForThisTenancy : Evidence := .unknown
  comparableMonthlyRentWithoutTheWorksCents : Datum Nat := .unknown
  legalComparableRentWithoutWorksUnder558Two : Evidence := .unknown
  modernisationIncrementCents : Datum Nat := .unknown
  incrementLegallyComputedUnder559And559a : Evidence := .unknown
  deriving Repr

def RecentModernisation.qualifies (m : RecentModernisation) (r : InitialRentContext) : Guard :=
  let src := recentWorksSource
  if m.lease != r.key || m.project.isEmpty then gap src "Modernisierung genau dieser vermieteten Wohnung"
  else .all [r.regulated src,r.starts src,observed m.completed r.reviewedAt src "Maßnahmen sind tatsächlich durchgeführt",
    fact src "Das Vorhaben ist im maßgeblichen Umfang als Modernisierung nach § 555b beurteilt" m.legallyQualifiedUnderSection555b,
    fact src "Beginn des dreijährigen Prüfzeitraums ist für dieses Mietverhältnis rechtlich bestimmt"
      m.legallyDeterminedWindowForThisTenancy,
    if m.completed.established == .yes && r.newTenancyBegins.established == .yes then
      m.threeYearWindowBeginning.checked "Rechtlich bestimmter Beginn der drei Jahre vor Mietbeginn" [src] fun boundary =>
        .check "Modernisierungsmaßnahmen liegen zeitlich innerhalb des Vorzeitraums"
          (boundary ≤ m.completed.atTime && m.completed.atTime < r.newTenancyBegins.atTime)
    else gap src "Feststehende Abfolge der Durchführung und des Beginns des Mietverhältnisses"]

def RecentModernisation.baseWithoutWorks (m : RecentModernisation) (r : InitialRentContext) : Guard := .all [
  m.qualifies r,
  fact unmodernisedBasisSource "Die ortsübliche Vergleichsmiete nach § 558 Abs. 2 ist für den Mietbeginn ohne die Modernisierung bestimmt"
    m.legalComparableRentWithoutWorksUnder558Two,
  m.comparableMonthlyRentWithoutTheWorksCents.checked "Belegte Vergleichsmiete ohne Modernisierung in Cent" [unmodernisedBasisSource] fun amount =>
    .check "Vergleichsmiete ohne Modernisierung ist positiv" (amount > 0)]

def RecentModernisation.chargeLimit (m : RecentModernisation) (r : InitialRentContext) : Option Rat := do
  if !(m.baseWithoutWorks r).established || m.incrementLegallyComputedUnder559And559a != .yes then none else do
    let comparable ← m.comparableMonthlyRentWithoutTheWorksCents.value?
    let increase ← m.modernisationIncrementCents.value?
    return mkRat (Int.ofNat (11 * comparable + 10 * increase)) 10

def RecentModernisation.material (m : RecentModernisation) (r : InitialRentContext) : Guard := .all [
  m.baseWithoutWorks r,
  fact recentWorksSource "Modernisierungsbetrag nach § 559 Abs. 1 bis 3a und § 559a Abs. 1 bis 4 ist rechtlich ermittelt"
    m.incrementLegallyComputedUnder559And559a,
  if (m.chargeLimit r).isSome then .top else gap recentWorksSource "Bezifferte mathematische Vergleichsgrundlage und zulässiger Modernisierungsbetrag"]

def RecentModernisation.findings (m : RecentModernisation) (r : InitialRentContext) : List (Branch String) :=
  let subject := r.subject ++ " · " ++ m.project
  let ceiling := m.chargeLimit r
  [emit "556e-modernisation-gives-a-material-ceiling-with-the-statutory-increment" [recentWorksSource,unmodernisedBasisSource] subject
      (match ceiling with
       | some cents => s!"Der Höchstbetrag nach § 556e Absatz 2 beträgt exakt {cents} Cent einschließlich des rechtlich ermittelten Modernisierungsbetrags."
       | none => "Ein höherer Höchstbetrag aufgrund der Modernisierung ist zu prüfen.")
      (m.material r) (some r.reviewedAt),
   emit "556e-comparable-rent-base-is-determined-without-the-recent-work" [unmodernisedBasisSource] subject
      "Für die Berechnung ist die Vergleichsmiete bei Mietbeginn ohne Berücksichtigung der konkreten Modernisierung maßgeblich."
      (m.baseWithoutWorks r) (some r.reviewedAt)]

structure FirstUseAndRental where
  lease : LeaseRef
  firstUse : Observation
  firstRental : Observation
  legallyFirstUseOfThisUnit : Evidence := .unknown
  legallyFirstRentalOfThisUnit : Evidence := .unknown
  deriving Repr

def firstUseBoundary : Deadlines.Date := Std.Time.PlainDate.ofYearMonthDayClip 2014 10 1

def FirstUseAndRental.excludes (f : FirstUseAndRental) (r : InitialRentContext) : Guard :=
  let src := firstUseSource
  let afterDate (o : Observation) (description : String) := match o with
    | .occurred moment => .all [.check "Rechtlich festgestelltes Ereignis liegt strikt nach dem 1. Oktober 2014"
        (compare moment.day firstUseBoundary == .gt),
        .check "Erstereignis liegt bis zum Beurteilungszeitpunkt vor"
          (moment.tick?.any (· ≤ r.reviewedAt))]
    | .absent => fact src description .no
    | .unknown => gap src description
    | .disputed => fact src description .disputed
  if f.lease != r.key then gap src "Erstnutzung und Erstvermietung genau dieser Wohnung"
  else .all [r.housing src,
    fact src "Genau dieses Ereignis ist die rechtlich maßgebliche erste Nutzung" f.legallyFirstUseOfThisUnit,
    fact src "Genau dieses Ereignis ist die rechtlich maßgebliche erste Vermietung" f.legallyFirstRentalOfThisUnit,
    afterDate f.firstUse "Rechtlich maßgeblicher Zeitpunkt der ersten Nutzung",
    afterDate f.firstRental "Rechtlich maßgeblicher Zeitpunkt der ersten Vermietung",
    if let .occurred moment := f.firstRental then
      .check "Erstvermietung ist in diesem oder einem früheren Vermietungsvorgang erfolgt"
        (moment.tick?.any (· ≤ r.residence.atTime))
    else gap src "Zeitliche Zuordnung der Erstvermietung zum geprüften Vertrag"]

structure FirstRentalAfterComprehensiveWork where
  lease : LeaseRef
  project : String
  completed : Occurrence
  workLegallyCountedAsComprehensiveModernisation : Evidence := .unknown
  thisIsTheFirstLegalRentalAfterTheWork : Evidence := .unknown
  priorModernisationCompletedBeforeRentalAtCommonTime : Evidence := .unknown
  deriving Repr

def FirstRentalAfterComprehensiveWork.excludes (f : FirstRentalAfterComprehensiveWork) (r : InitialRentContext) : Guard :=
  let src := firstRenovatedSource
  if f.lease != r.key || f.project.isEmpty then gap src "Umfassende Modernisierung und anschließende Vermietungsakte derselben Wohnung"
  else .all [r.housing src,observed f.completed r.reviewedAt src "Umfassende Modernisierung ist tatsächlich durchgeführt",
    fact src "Die Modernisierung dieser Wohnung ist im rechtlich einschlägigen Sinn umfassend"
      f.workLegallyCountedAsComprehensiveModernisation,
    fact src "Das bezeichnete Mietverhältnis ist die erste rechtlich einschlägige Vermietung nach der umfassenden Modernisierung"
      f.thisIsTheFirstLegalRentalAfterTheWork,
    (if f.completed.established == .yes && r.residence.lease.formation.established == .yes then
      AssignmentDebtorProtection.precedes f.completed.atTime r.residence.atTime f.priorModernisationCompletedBeforeRentalAtCommonTime
        "Die umfassende Modernisierung ist vor dem maßgeblichen Vermietungsvorgang abgeschlossen" src
    else gap src "Rechtlich belegte Abfolge des Vermietungsvorgangs und der umfassenden Modernisierung")]

def firstUseFinding (f : FirstUseAndRental) (r : InitialRentContext) : Branch String :=
  emit "556f-new-unit-first-used-and-let-after-cutoff" [firstUseSource] r.subject
    "Für die nach dem 1. Oktober 2014 erstmals genutzte und vermietete Wohnung ist der materielle Ausschluss des § 556d belegt."
    (f.excludes r) (some r.reviewedAt)

def comprehensiveFinding (f : FirstRentalAfterComprehensiveWork) (r : InitialRentContext) : Branch String :=
  emit "556f-first-rental-after-comprehensive-modernisation" [firstRenovatedSource] (r.subject ++ " · " ++ f.project)
    "Für die erste Vermietung nach umfassender Modernisierung sind die materiellen Ausschlüsse der §§ 556d und 556e belegt."
    (f.excludes r) (some r.reviewedAt)

inductive ExceptionGround where
  | formerRent | recentModernisation | newUnit | comprehensiveModernisation
  deriving BEq, Repr

def ExceptionGround.all : List ExceptionGround := [.formerRent,.recentModernisation,.newUnit,.comprehensiveModernisation]

def ExceptionGround.label : ExceptionGround → String
  | .formerRent => "höhere Vormiete"
  | .recentModernisation => "Modernisierung in den letzten drei Jahren"
  | .newUnit => "erstmals genutzte und vermietete Wohnung"
  | .comprehensiveModernisation => "erste Vermietung nach umfassender Modernisierung"

structure InitialRentExceptions where
  formerRent : Option FormerRent := none
  recentWorks : Option RecentModernisation := none
  newUnit : Option FirstUseAndRental := none
  firstAfterWorks : Option FirstRentalAfterComprehensiveWork := none
  assessmentOfAllFourGroundsComplete : Evidence := .unknown
  deriving Repr

def InitialRentExceptions.material (e : InitialRentExceptions) (r : InitialRentContext) (g : ExceptionGround) : Guard :=
  let unknown := fun src => fact src s!"In der nachgewiesenen Reichweite der Erhebung ist der bezeichnete Ausnahmetatbestand noch möglich ({g.label})"
    (absentEvidence e.assessmentOfAllFourGroundsComplete)
  match g with
  | .formerRent => (e.formerRent.map (·.material r)).getD (unknown priorSource)
  | .recentModernisation => (e.recentWorks.map (·.material r)).getD (unknown recentWorksSource)
  | .newUnit => (e.newUnit.map (·.excludes r)).getD (unknown firstUseSource)
  | .comprehensiveModernisation => (e.firstAfterWorks.map (·.excludes r)).getD (unknown firstRenovatedSource)

def InitialRentExceptions.exceptionalCap (e : InitialRentExceptions) (r : InitialRentContext) : ExceptionGround → Option Rat
  | .formerRent => (e.formerRent.bind (·.higherCap r)).map (fun cents => mkRat (Int.ofNat cents) 1)
  | .recentModernisation => e.recentWorks.bind (·.chargeLimit r)
  | .newUnit | .comprehensiveModernisation => none

namespace Examples

open RentCapAndDesignation (Area Designation firstDayBeyondSunset)
open LeaseObligationsAndRentReduction (LeaseContext)

def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month date

def instant (date : Deadlines.Date) : Tick := ((⟨date,0⟩ : Moment).tick?).getD 0

def witnessed (description : String) (date : Deadlines.Date) : Occurrence := ⟨description,instant date,.yes⟩

def happened (date : Deadlines.Date) : Observation := .occurred ⟨date,0⟩

def key : LeaseRef := ⟨"Wohnraummietvertrag T11","Mietwohnung bei der Kirche","Vermieter Esra","Mieterin Hala"⟩
def atConclusion := day 2027 3 21
def begins := day 2027 4 1
def asOfDay := day 2027 6 15
def evaluated := instant asOfDay

def lease : LeaseContext :=
  ⟨key,witnessed "Vertragsschluss über die bezeichnete Wohnung" atConclusion,⟨instant begins,none,evaluated,.yes⟩,
    evaluated,.residential,.yes,.yes,.yes⟩

def area : Area := ⟨.hessen,"Fiktive Gemeinde Birkendorf",some "Altstadt mit Wohngebiet"⟩
private def designation : Designation := {
  id := "Fiktive Ausweisung VI"
  area
  issuingLand := .hessen
  examined := happened (day 2026 10 5)
  asOf := ⟨asOfDay,0⟩
  startsOn := .found (day 2027 1 1)
  expiry := .firstDayExcluded firstDayBeyondSunset
  content := .areaDesignation
  applicableEnablingAct := .yes
  justifiedByThisProvision := .yes
  isActOfStateGovernment := .yes
  isRegulation := .yes }

def ordinance : RegulationReview :=
  ⟨designation,⟨area,.yes,.unknown,.unknown,.unknown,.unknown,.unknown,.unknown⟩,
    ⟨designation.id,area,.yes,.yes,.yes⟩,.yes⟩

def caseAtRent : InitialRentCase :=
  ⟨key.contract,key.thing,area,happened atConclusion,⟨asOfDay,0⟩,.yes,.yes,.yes,.unknown,.found 90000,.found 110000,.yes⟩

def context : InitialRentContext :=
  ⟨⟨lease,instant atConclusion,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,
    caseAtRent,ordinance,witnessed "Neues Mietverhältnis beginnt" begins,evaluated,.yes,.yes⟩

private def oldId := "Vorangegangener Mietvertrag T7"
private def priorIncrease : FormerRentIncrease :=
  ⟨oldId,"Abrede vor Beginn des letzten Jahres",witnessed "Rechtlich einschlägiger Beginn der Erhöhung" (day 2026 1 1),.found 4000,.yes,
    .partiesAgreed (witnessed "Alte Miete rechtlich erhöht" (day 2025 11 20)) .yes⟩
private def excludedIncrease : FormerRentIncrease :=
  ⟨oldId,"Einvernehmliche Erhöhung im letzten Jahr",witnessed "Hier bereits vorher vereinbart und nun wirksam" (day 2026 9 2),.found 6000,.yes,
    .partiesAgreed (witnessed "Erhöhung mit Vormieterin vereinbart" (day 2026 4 1)) .yes⟩
private def outsideAgreementRule : FormerRentIncrease :=
  ⟨oldId,"Anderer gesetzlicher Erhöhungsgrund",witnessed "Erhöhung nach gesetzlichem Recht wirksam" (day 2026 12 1),.found 1000,.yes,
    .doesNotFallUnderFinalYearAgreementRule "Nach Prüfung ohne zuletzt mit dem Vormieter geschlossene Erhöhungsvereinbarung" .yes⟩

def prior : FormerRent :=
  ⟨key,oldId,"Vormieterin Franziska",witnessed "Vormietvertrag endet" begins,.found (instant (day 2026 4 1)),.yes,
    .found 97000,.found 3000,[priorIncrease,excludedIncrease,outsideAgreementRule],.yes,.yes⟩

def works : RecentModernisation :=
  ⟨key,"Beendete energetische Maßnahme V8",witnessed "Maßnahmen sind abgeschlossen" (day 2026 10 19),.yes,
    .found (instant (day 2024 4 1)),.yes,.found 85000,.yes,.found 12500,.yes⟩

def fresh : FirstUseAndRental := ⟨key,happened (day 2014 10 2),happened (day 2014 10 3),.yes,.yes⟩

def comprehensive : FirstRentalAfterComprehensiveWork :=
  ⟨key,"Umfassende Modernisierung A53",witnessed "Modernisierung tatsächlich abgeschlossen" (day 2026 9 1),.yes,.yes,.unknown⟩

private def support (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == id)).map (·.supported)).getD false
private def refute (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == id)).map (·.guard.established false)).getD false
private def unresolved (branches : List (Branch String)) (id : String) : Bool :=
  (branches.find? (·.id == id)).isSome && !support branches id && !refute branches id

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

theorem priorRentDisregardsReductionsAndOnlyTheSpecifiedAgreedIncreases :
    let higher := "556e-higher-prior-rent-gives-a-material-ceiling"
    let unchanged : FormerRent := {prior with rentReductionsCents := .found 7000}
    let equalBase : FormerRent := {prior with unreducedBaseCents := .found 99000, laterIncreases := []}
    let unknownWindow : FormerRent := {prior with finalYearStartsAt := .unknown}
    context.standardCap = some 99000 ∧
    (prior.quantities context).map (·.legallyRelevantPriorRentCents) = some 102000 ∧
    (prior.quantities context).bind (·.actuallyOwedAfterReductionsCents) = some 105000 ∧
    (prior.quantities context).map (·.disregardedAgreedIncreaseCents) = some 6000 ∧
    unchanged.higherCap context = some 102000 ∧
    support (prior.findings context) higher = true ∧
    refute (equalBase.findings context) higher = true ∧
    support (prior.findings context) "556e-deducted-rent-reduction-is-disregarded-for-prior-rent" = true ∧
    support (prior.findings context) "556e-final-year-agreed-increase-is-disregarded-for-prior-rent" = true ∧
    unresolved (unknownWindow.findings context) higher = true := by decide

private def conflictingStart : InitialRentContext :=
  {context with newTenancyBegins := witnessed "Anderer behaupteter Beginn desselben Mietverhältnisses" (day 2027 5 1)}

private def excessiveReduction : FormerRent := {prior with rentReductionsCents := .found 108001}

theorem inconsistentReductionAndCompetingLeaseStartsAreReported :
    let reduction := "556e-deducted-rent-reduction-is-disregarded-for-prior-rent"
    let exactZero : FormerRent := {prior with rentReductionsCents := .found 108000}
    (exactZero.quantities context).bind (·.actuallyOwedAfterReductionsCents) = some 0 ∧
    (excessiveReduction.quantities context).bind (·.actuallyOwedAfterReductionsCents) = none ∧
    excessiveReduction.higherCap context = some 102000 ∧
    ((excessiveReduction.findings context).find? (·.id == reduction)).any
      (fun result => result.guard.gaps.any (·.evidence == .disputed)) = true ∧
    (conflictingStart.starts priorSource).established = false ∧
    (conflictingStart.starts priorSource).established false = false ∧
    (conflictingStart.starts priorSource).gaps.any (·.evidence == .disputed) = true ∧
    prior.higherCap conflictingStart = none := by decide

theorem modernisationUsesTheNonModernisedBaseAndChecksCompletionWindow :
    let near := "556e-modernisation-gives-a-material-ceiling-with-the-statutory-increment"
    let beginning : RecentModernisation := {works with completed := witnessed "Maßnahme innerhalb des ganzen Zeitraums" (day 2024 4 1)}
    let earlier : RecentModernisation := {works with completed := witnessed "Maßnahme vor Dreijahreszeitraum" (day 2024 3 31)}
    let unknown : RecentModernisation := {works with comparableMonthlyRentWithoutTheWorksCents := .unknown}
    works.chargeLimit context = some 106000 ∧ beginning.chargeLimit context = some 106000 ∧
    support (works.findings context) near = true ∧ refute (earlier.findings context) near = true ∧
    unresolved (unknown.findings context) near = true ∧
    support (works.findings context) "556e-comparable-rent-base-is-determined-without-the-recent-work" = true := by decide

theorem firstUseAndFirstRentalMustBothBeAfterTheExactCutoff :
    let useOnCutoff : FirstUseAndRental := {fresh with firstUse := .occurred ⟨day 2014 10 1,86399⟩}
    let rentalOnCutoff : FirstUseAndRental := {fresh with firstRental := happened (day 2014 10 1)}
    let futureRental : FirstUseAndRental := {fresh with firstRental := happened (day 2027 6 2)}
    let incomplete : FirstUseAndRental := {fresh with firstUse := .unknown}
    (fresh.excludes context).established = true ∧ (useOnCutoff.excludes context).established false = true ∧
    (rentalOnCutoff.excludes context).established false = true ∧ (futureRental.excludes context).established false = true ∧
    (incomplete.excludes context).established = false ∧ (incomplete.excludes context).established false = false := by decide

theorem onlyTheFirstRentalAfterTheQualifiedWorksClearsBothProvisions :
    let second : FirstRentalAfterComprehensiveWork := {comprehensive with thisIsTheFirstLegalRentalAfterTheWork := .no}
    let laterWork : FirstRentalAfterComprehensiveWork :=
      {comprehensive with completed := witnessed "Bauarbeiten erst nach Vermietung beendet" (day 2027 4 7)}
    (comprehensive.excludes context).established = true ∧ (second.excludes context).established false = true ∧
    (laterWork.excludes context).established false = true ∧
    ({comprehensive with workLegallyCountedAsComprehensiveModernisation := .unknown}.excludes context).established = false := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"LE-" ++ id,description,rows,some evaluated,[],[]⟩

def cases : List PackageCase := [
  demo "VORMIETE-BEREINIGT" "97.000 Cent Ausgangsmiete ohne Mietminderung. Hinzu kommen 4.000 Cent früher vereinbarte Erhöhung und 1.000 Cent aus einem anderen wirksamen Grund. 6.000 Cent innerhalb des letzten Jahres vereinbarte Erhöhung bleiben außer Ansatz. Die vom Vormieter zuletzt wegen 3.000 Cent Mietminderung geschuldete Zahlung und die gesetzlich erhebliche Vormiete ergeben unterschiedliche Beträge." (prior.findings context),
  demo "VORMIETE-NICHT-HOEHER" "Die rechtlich ermittelte Vormiete beträgt genau 99.000 Cent und entspricht der regulären Grenze nach § 556d Abs. 1. Die Erhöhungserlaubnis setzt eine höhere Vormiete voraus." (({prior with unreducedBaseCents := .found 99000,laterIncreases := []} : FormerRent).findings context),
  demo "VORMIETE-ZEITGRENZE-OFFEN" "Der Beginn des letzten Jahres des vorangegangenen Mietverhältnisses ist für die Abgrenzung der vereinbarten Erhöhungen noch unbekannt." (({prior with finalYearStartsAt := .unknown} : FormerRent).findings context),
  demo "VORMIETE-WIDERSPRUCH-MINDERUNG" "Die behauptete Minderung liegt einen Cent über dem ungeminderten Zahlbetrag. Für die tatsächliche Schuld fehlt ein widerspruchsfreier Betrag. Die unabhängig ermittelte gesetzliche Vormiete bleibt 102.000 Cent." (excessiveReduction.findings context),
  demo "MIETBEGINN-WIDERSPRUCH" "Die Wohnraumakte und die Angabe zum Beginn desselben Mietverhältnisses weisen zwei verschiedene rechtlich bezeugte Zeitpunkte aus. Die zeitabhängige Ausnahme bleibt offen." (prior.findings conflictingStart),
  demo "MODERNISIERUNG-VERGLEICH-OHNE-MASSNAHME" "Im Dreijahreszeitraum liegen durchgeführte Modernisierungsarbeiten nach § 555b. Die Vergleichsmiete ohne Modernisierung beträgt 850 EUR. Die rechtlich berechnete Modernisierungsumlage beträgt 125 EUR. Daraus ergeben sich 1.060 EUR." (works.findings context),
  demo "MODERNISIERUNG-AUSSERHALB" "Die Modernisierungsarbeiten waren am 31. März 2024 abgeschlossen. Der rechtlich festgestellte Dreijahreszeitraum beginnt am 1. April 2024." (({works with completed := witnessed "Arbeiten früher abgeschlossen" (day 2024 3 31)} : RecentModernisation).findings context),
  demo "MODERNISIERUNG-VERGLEICH-OFFEN" "Die Maßnahme ist im relevanten Zeitraum durchgeführt. Die Höhe der Vergleichsmiete ohne Modernisierung ist offen." (({works with comparableMonthlyRentWithoutTheWorksCents := .unknown} : RecentModernisation).findings context),
  demo "ERSTMALS-NACH-STICHTAG" "Erstnutzung am 2. Oktober 2014 und Erstvermietung am 3. Oktober 2014 sind für genau diese Wohnung rechtlich festgestellt." [firstUseFinding fresh context],
  demo "ERSTNUTZUNG-AM-STICHTAG" "Die Erstnutzung fällt noch auf den 1. Oktober 2014, die Erstvermietung auf den 3. Oktober. Beide Ereignisse müssen für die Ausnahme nach dem Stichtag liegen." [firstUseFinding {fresh with firstUse := happened firstUseBoundary} context],
  demo "ERSTNUTZUNG-OFFEN" "Die Erstvermietung ist hinreichend bestimmt; der Zeitpunkt der ersten tatsächlichen Nutzung bleibt offen." [firstUseFinding {fresh with firstUse := .unknown} context],
  demo "ERSTE-VERMIETUNG-NACH-UMFASSENDER-MODERNISIERUNG" "Die Modernisierung ist rechtlich als umfassend eingeordnet und abgeschlossen. Der bezeichnete Mietvertrag ist die erste einschlägige Vermietung nach der Maßnahme." [comprehensiveFinding comprehensive context],
  demo "WEITERE-VERMIETUNG-NACH-UMFASSENDER-MODERNISIERUNG" "Die umfassende Modernisierung ist abgeschlossen. Dieses Mietverhältnis ist nach ausdrücklichem Befund eine spätere Vermietung." [comprehensiveFinding {comprehensive with thisIsTheFirstLegalRentalAfterTheWork := .no} context]
]

end Examples

def package : Package := ⟨"lease-initial-rent-exceptions", "Ausnahmen zur Anfangsmiete §§ 556e–556f BGB", Examples.cases⟩

end GermanLegalLean.BGB.LeaseInitialRentExceptions
