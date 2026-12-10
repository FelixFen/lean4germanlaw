import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.Probation

open BGB (Branch Package PackageCase)

abbrev upToOneYearSource := "stgb.56.1.1.suspension-up-to-one-year"
abbrev upToTwoYearsSource := "stgb.56.2.1.suspension-up-to-two-years-special-circumstances"
abbrev defenceSource := "stgb.56.3.defence-of-legal-order"
abbrev periodSource := "stgb.56a.1.2.probation-two-to-five-years"
abbrev twoThirdsSource := "stgb.57.1.1.remainder-after-two-thirds"
abbrev halfSource := "stgb.57.2.remainder-after-half"
abbrev remainderPeriodSource := "stgb.57.3.1.probation-not-shorter-than-remainder"
abbrev lifeSource := "stgb.57a.1.1.life-remainder-after-fifteen-years"
abbrev lifePeriodSource := "stgb.57a.3.1.five-years-probation-after-life"

/-! ## § 56 Strafaussetzung -/

structure Suspension where
  person : String
  sentenceMonths : Nat
  probationYears : Nat := 3
  goodPrognosis : Evidence := .unknown
  specialCircumstances : Evidence := .unknown
  defenceOfLegalOrder : Evidence := .no
  deriving Repr

def Suspension.periodValid (s : Suspension) : Guard :=
  .check s!"Die Bewährungszeit von {s.probationYears} Jahren liegt zwischen zwei und fünf Jahren"
    (2 ≤ s.probationYears && s.probationYears ≤ 5)

def Suspension.notBlocked (s : Suspension) : Guard :=
  if s.sentenceMonths ≥ 6 then
    .deny (.fact "Die Verteidigung der Rechtsordnung gebietet die Vollstreckung" s.defenceOfLegalOrder [defenceSource])
  else .check "Freiheitsstrafe unter sechs Monaten" true

def Suspension.mandatory (s : Suspension) : Guard := .all [
  .check "Freiheitsstrafe von nicht mehr als einem Jahr" (0 < s.sentenceMonths && s.sentenceMonths ≤ 12),
  .fact "Es ist zu erwarten, dass der Verurteilte keine Straftaten mehr begehen wird" s.goodPrognosis [upToOneYearSource],
  s.notBlocked, s.periodValid]

def Suspension.discretionary (s : Suspension) : Guard := .all [
  .check "Höhere Freiheitsstrafe, die zwei Jahre nicht übersteigt" (12 < s.sentenceMonths && s.sentenceMonths ≤ 24),
  .fact "Es ist zu erwarten, dass der Verurteilte keine Straftaten mehr begehen wird" s.goodPrognosis [upToOneYearSource],
  .fact "Besondere Umstände nach Gesamtwürdigung von Tat und Persönlichkeit" s.specialCircumstances [upToTwoYearsSource],
  s.notBlocked, s.periodValid]

def Suspension.findings (s : Suspension) : List (Branch String) :=
  [⟨"stgb-56-1-mandatory", [upToOneYearSource, defenceSource, periodSource], s.person,
     "Das Gericht setzt die Vollstreckung zur Bewährung aus", s.mandatory, none⟩,
   ⟨"stgb-56-2-discretionary", [upToTwoYearsSource, upToOneYearSource, defenceSource, periodSource], s.person,
     "Das Gericht kann die Vollstreckung zur Bewährung aussetzen", s.discretionary, none⟩]

/-! ## §§ 57, 57a Aussetzung des Strafrestes -/

structure Parole where
  person : String
  life : Bool := false
  sentenceMonths : Nat
  servedMonths : Nat
  firstPrisonSentence : Bool := false
  specialCircumstances : Evidence := .unknown
  securityResponsible : Evidence := .unknown
  consent : Evidence := .unknown
  particularGravity : Evidence := .no
  probationMonths : Nat := 36
  deriving Repr

def Parole.common (p : Parole) : List Guard := [
  .fact "Die Aussetzung ist unter Berücksichtigung des Sicherheitsinteresses verantwortbar" p.securityResponsible [twoThirdsSource],
  .fact "Die verurteilte Person willigt ein" p.consent [twoThirdsSource]]

def Parole.remainder (p : Parole) : Nat := p.sentenceMonths - p.servedMonths

def Parole.periodValid (p : Parole) : Guard :=
  .check s!"Die Bewährungszeit ({p.probationMonths} Monate) liegt zwischen zwei und fünf Jahren und nicht unter dem Strafrest"
    (24 ≤ p.probationMonths && p.probationMonths ≤ 60 && p.remainder ≤ p.probationMonths)

/-- Zwei Drittel verbüßt, exakt verglichen: `3 · verbüßt ≥ 2 · verhängt`. -/
def Parole.twoThirds (p : Parole) : Guard := .all ([
  .check "Zeitige Freiheitsstrafe" !p.life,
  .check "Zwei Drittel der Strafe, mindestens zwei Monate, sind verbüßt"
    (3 * p.servedMonths ≥ 2 * p.sentenceMonths && p.servedMonths ≥ 2)] ++ p.common ++ [p.periodValid])

def Parole.half (p : Parole) : Guard := .all ([
  .check "Zeitige Freiheitsstrafe" !p.life,
  .check "Die Hälfte der Strafe, mindestens sechs Monate, ist verbüßt"
    (2 * p.servedMonths ≥ p.sentenceMonths && p.servedMonths ≥ 6),
  .any [.check "Erstverbüßung einer Freiheitsstrafe von höchstens zwei Jahren" (p.firstPrisonSentence && p.sentenceMonths ≤ 24),
        .fact "Besondere Umstände nach Gesamtwürdigung" p.specialCircumstances [halfSource]]] ++ p.common ++ [p.periodValid])

def Parole.lifeRelease (p : Parole) : Guard := .all ([
  .check "Lebenslange Freiheitsstrafe" p.life,
  .check "Fünfzehn Jahre sind verbüßt" (p.servedMonths ≥ 180),
  .deny (.fact "Die besondere Schwere der Schuld gebietet die weitere Vollstreckung" p.particularGravity [lifeSource]),
  .check "Die Bewährungszeit beträgt fünf Jahre" (p.probationMonths == 60)] ++ p.common)

def Parole.findings (p : Parole) : List (Branch String) :=
  [⟨"stgb-57-1-two-thirds", [twoThirdsSource, remainderPeriodSource, periodSource], p.person,
     "Das Gericht setzt den Strafrest zur Bewährung aus", p.twoThirds, none⟩,
   ⟨"stgb-57-2-half", [halfSource, twoThirdsSource, remainderPeriodSource, periodSource], p.person,
     "Das Gericht kann den Strafrest schon zur Halbstrafe aussetzen", p.half, none⟩,
   ⟨"stgb-57a-life", [lifeSource, lifePeriodSource, twoThirdsSource], p.person,
     "Das Gericht setzt den Rest der lebenslangen Freiheitsstrafe zur Bewährung aus", p.lifeRelease, none⟩]

namespace Examples

def shoplifter : Suspension := ⟨"Gina Wahl", 8, 3, .yes, .unknown, .no⟩
def fraudster : Suspension := ⟨"Rolf Hein", 20, 4, .yes, .yes, .no⟩

theorem up_to_one_year_with_good_prognosis_must_be_suspended :
    shoplifter.mandatory.established ∧ !shoplifter.discretionary.established := by decide

theorem up_to_two_years_needs_special_circumstances :
    fraudster.discretionary.established ∧
    ({ fraudster with specialCircumstances := .no } : Suspension).discretionary.established false ∧
    ({ fraudster with sentenceMonths := 25 } : Suspension).discretionary.established false := by decide

theorem defence_of_legal_order_blocks_only_from_six_months :
    ({ shoplifter with defenceOfLegalOrder := .yes } : Suspension).mandatory.established false ∧
    ({ shoplifter with sentenceMonths := 5, defenceOfLegalOrder := .yes } : Suspension).mandatory.established := by decide

theorem probation_period_must_lie_between_two_and_five_years :
    ({ shoplifter with probationYears := 1 } : Suspension).mandatory.established false ∧
    ({ shoplifter with probationYears := 6 } : Suspension).mandatory.established false := by decide

def inmate : Parole := ⟨"Rolf Hein", false, 36, 24, false, .unknown, .yes, .yes, .no, 36⟩

theorem two_thirds_exactly_suffices_one_month_less_does_not :
    inmate.twoThirds.established ∧
    ({ inmate with servedMonths := 23 } : Parole).twoThirds.established false := by decide

theorem half_time_for_first_sentence_up_to_two_years :
    ({ inmate with sentenceMonths := 24, servedMonths := 12, firstPrisonSentence := true } : Parole).half.established ∧
    ({ inmate with sentenceMonths := 10, servedMonths := 5, firstPrisonSentence := true } : Parole).half.established false ∧
    ({ inmate with servedMonths := 18, specialCircumstances := .no } : Parole).half.established false := by decide

theorem probation_may_not_be_shorter_than_the_remainder :
    ({ inmate with sentenceMonths := 120, servedMonths := 80, probationMonths := 36 } : Parole).twoThirds.established false ∧
    ({ inmate with sentenceMonths := 120, servedMonths := 80, probationMonths := 48 } : Parole).twoThirds.established := by decide

def lifer : Parole := ⟨"Karl Mohr", true, 0, 180, false, .unknown, .yes, .yes, .no, 60⟩

theorem life_remainder_after_fifteen_years_unless_particular_gravity :
    lifer.lifeRelease.established ∧
    ({ lifer with particularGravity := .yes } : Parole).lifeRelease.established false ∧
    ({ lifer with servedMonths := 179 } : Parole).lifeRelease.established false ∧
    !lifer.twoThirds.established := by decide

/-- Halbstrafe setzt stets höchstens so viel Verbüßung voraus wie zwei Drittel. -/
theorem two_thirds_bar_is_never_below_half_bar (sentence served : Nat) (h : 3 * served ≥ 2 * sentence) :
    2 * served ≥ sentence := by omega

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Prognose, Sicherheitsinteresse, Einwilligung und besondere Umstände sind festgestellt. Strafen und Verbüßung in vollen Monaten."]⟩

def cases : List PackageCase := [
  demo "56-1-eight-months" "Acht Monate, günstige Prognose." shoplifter.findings,
  demo "56-3-defence" "Acht Monate, aber die Verteidigung der Rechtsordnung gebietet die Vollstreckung."
    (Suspension.findings { shoplifter with defenceOfLegalOrder := .yes }),
  demo "56-2-twenty-months" "Zwanzig Monate, günstige Prognose und besondere Umstände." fraudster.findings,
  demo "56-2-no-special" "Zwanzig Monate ohne besondere Umstände." (Suspension.findings { fraudster with specialCircumstances := .no }),
  demo "56a-too-short" "Bewährungszeit von einem Jahr." (Suspension.findings { shoplifter with probationYears := 1 }),
  demo "57-1-two-thirds" "Drei Jahre, 24 Monate verbüßt." inmate.findings,
  demo "57-1-too-early" "Drei Jahre, 23 Monate verbüßt." (Parole.findings { inmate with servedMonths := 23 }),
  demo "57-2-first-sentence" "Erstverbüßung von zwei Jahren, ein Jahr verbüßt."
    (Parole.findings { inmate with sentenceMonths := 24, servedMonths := 12, firstPrisonSentence := true }),
  demo "57-2-under-six-months" "Erstverbüßung von zehn Monaten, fünf verbüßt."
    (Parole.findings { inmate with sentenceMonths := 10, servedMonths := 5, firstPrisonSentence := true }),
  demo "57-3-remainder" "Zehn Jahre, 80 Monate verbüßt, Bewährungszeit drei Jahre unter dem Strafrest."
    (Parole.findings { inmate with sentenceMonths := 120, servedMonths := 80, probationMonths := 36 }),
  demo "57a-fifteen-years" "Lebenslang, fünfzehn Jahre verbüßt." lifer.findings,
  demo "57a-gravity" "Lebenslang, besondere Schwere der Schuld festgestellt." (Parole.findings { lifer with particularGravity := .yes })
]

end Examples

def package : Package := ⟨"probation","Strafaussetzung und Aussetzung des Strafrestes nach §§ 56, 56a, 57, 57a StGB",Examples.cases⟩

end GermanLegalLean.StGB.Probation
