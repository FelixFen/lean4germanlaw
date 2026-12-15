import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.KSchG.ScopeApplication

open BGB (Branch Package PackageCase)

abbrev kleinSource := "kschg.23.1.kleinbetrieb-five-or-fewer"
abbrev post2003Source := "kschg.23.1.post-2003-ten-or-fewer"
abbrev parttimeSource := "kschg.23.1.parttime-weighting"
abbrev thirdSource := "kschg.23.2.third-section-scope"
abbrev fleetSource := "kschg.24.2.ship-fleet-as-establishment"
abbrev voyageSource := "kschg.24.3.six-month-voyage-extension"
abbrev deadlinesSource := "kschg.24.4.crew-action-deadlines"
abbrev industrialSource := "kschg.25.1.industrial-dispute-exclusion"
abbrev berlinSource := "kschg.25a.1.berlin-clause"
abbrev entrySource := "kschg.26.1.entry-into-force"

/-- Teilzeitgewichtung in Vierteln: ≤20 Stunden = 2 Viertel (0,5),
    ≤30 Stunden = 3 Viertel (0,75), sonst 4 Viertel (1,0).
    Die Liste enthält nur Arbeitnehmer außerhalb der Berufsbildung;
    Vollzeit wird mit dem vollen Wert 4 angesetzt (Prämisse). -/
def quarterWeight (weeklyHours : Nat) : Nat :=
  if weeklyHours <= 20 then 2 else if weeklyHours <= 30 then 3 else 4

def weightedQuarters (hours : List Nat) : Nat :=
  (hours.map quarterWeight).foldl (fun a b => a + b) 0

/-- Kleinbetrieb: höchstens fünf Arbeitnehmer = höchstens 20 Viertel. -/
def firstSectionExempt (weightedQ : Nat) : Bool := weightedQ <= 20

/-- Zehn-Arbeitnehmer-Grenze: höchstens 40 Viertel. -/
def tenOrFewer (weightedQ : Nat) : Bool := weightedQ <= 40

/-- Rechnerischer Teil der Nach-2003-Regel des § 23 Abs. 1 Satz 3. -/
def post2003ExclusionComputable (weightedQ : Nat) (startedAfter2003 : Bool) : Bool :=
  tenOrFewer weightedQ && startedAfter2003

/-- § 24 Abs. 3: Reise länger als sechs Monate. -/
def voyageExtendsSixMonth (voyageMonths : Nat) : Bool := voyageMonths > 6

/-- Verlängerung bis drei Tage nach Beendigung der Reise (Tick). -/
def voyageExtensionEnd (voyageEndTick : Nat) : Nat := voyageEndTick + 3

/-- Auslöser-Modus der Klagefrist des § 24 Abs. 4. -/
inductive CrewDeadlineMode where
  | onLand
  | duringVoyage
  | captivity
  deriving BEq, DecidableEq, Repr

/-- Drei Wochen = 21 Tage, sechs Wochen = 42 Tage (abstrakte Ticks). -/
def deadlineDays : CrewDeadlineMode → Nat
  | .onLand => 21
  | .duringVoyage => 42
  | .captivity => 42

def crewActionTimely (mode : CrewDeadlineMode) (startTick filingTick : Nat) : Bool :=
  startTick <= filingTick && filingTick <= startTick + deadlineDays mode

/-- § 26: Inkrafttreten am Tag nach der Verkündung (Tick). -/
def entryIntoForceTick (promulgationTick : Nat) : Nat := promulgationTick + 1

structure Facts where
  actor : String
  /-- Regelmäßige Wochenarbeitszeiten der Arbeitnehmer ohne Auszubildende. -/
  weeklyHours : List Nat := []
  /-- Regelmäßige Beschäftigtenzahl („in der Regel“) festgestellt. -/
  regularCountEstablished : Evidence := .yes
  employmentStartedAfter2003 : Bool := false
  /-- Ausnahme der §§ 4 bis 7 oder § 13 Abs. 1 Satz 1 und 2. -/
  exceptionApplies : Evidence := .no
  privateEstablishment : Evidence := .yes
  publicRunEstablishment : Evidence := .no
  economicPurpose : Evidence := .no
  /-- Gesamtheit der Schiffe/Luftfahrzeuge eines Betriebs (§ 24 Abs. 2). -/
  fleetTotality : Evidence := .no
  /-- Erste Reise eines Besatzungsmitglieds (§ 24 Abs. 3). -/
  firstVoyage : Evidence := .no
  voyageMonths : Nat := 0
  voyageEndTick : Nat := 0
  /-- Frist auslösendes Ereignis nach § 24 Abs. 4 festgestellt. -/
  deadlineTrigger : Evidence := .no
  deadlineMode : CrewDeadlineMode := .onLand
  deadlineStartTick : Nat := 0
  filingTick : Nat := 0
  /-- Lediglich Maßnahme in einem wirtschaftlichen Kampf (§ 25). -/
  industrialDisputeMeasure : Evidence := .no
  berlin : Evidence := .no
  promulgationTick : Nat := 10
  asOfTick : Nat := 10
  deriving Repr

def Facts.weightedQ (s : Facts) : Nat := weightedQuarters s.weeklyHours

def Facts.kleinbetriebExempt (s : Facts) : Guard := .all [
  .check "Höchstens fünf Arbeitnehmer in Vierteln (≤20 Viertel, § 23 Abs. 1 Satz 2)"
    (firstSectionExempt s.weightedQ),
  .fact "Regelmäßige Beschäftigtenzahl ohne die zu ihrer Berufsbildung Beschäftigten festgestellt"
    s.regularCountEstablished [kleinSource, parttimeSource]]

def Facts.post2003Excluded (s : Facts) : Guard := .all [
  .check "Höchstens zehn in Vierteln und Beginn nach dem 31. Dezember 2003 (§ 23 Abs. 1 Satz 3)"
    (post2003ExclusionComputable s.weightedQ s.employmentStartedAfter2003),
  .fact "Regelmäßige Beschäftigtenzahl ohne die zu ihrer Berufsbildung Beschäftigten festgestellt"
    s.regularCountEstablished [post2003Source, kleinSource, parttimeSource],
  .deny (.fact "Ausnahme der §§ 4 bis 7 und des § 13 Abs. 1 Satz 1 und 2"
    s.exceptionApplies [post2003Source, kleinSource])]

def Facts.parttimeWeighting (s : Facts) : Guard := .all [
  .check "Mindestens ein Arbeitnehmer mit regelmäßiger Wochenarbeitszeit von höchstens 30 Stunden"
    (s.weeklyHours.any (fun h => h <= 30)),
  .fact "Regelmäßige wöchentliche Arbeitszeit und regelmäßige Beschäftigtenzahl festgestellt"
    s.regularCountEstablished [parttimeSource]]

def Facts.thirdSectionScope (s : Facts) : Guard := .any [
  .fact "Betrieb oder Verwaltung des privaten Rechts" s.privateEstablishment [thirdSource],
  .all [.fact "Von einer öffentlichen Verwaltung geführter Betrieb"
          s.publicRunEstablishment [thirdSource],
        .fact "Soweit wirtschaftliche Zwecke verfolgt werden"
          s.economicPurpose [thirdSource]]]

def Facts.shipFleetAsEstablishment (s : Facts) : Guard :=
  .fact "Gesamtheit der Seeschiffe, Binnenschiffe oder Luftfahrzeuge eines Schifffahrts- oder Luftverkehrsbetriebs"
    s.fleetTotality [fleetSource]

def Facts.voyageExtension (s : Facts) : Guard := .all [
  .fact "Erste Reise eines Besatzungsmitglieds eines Seeschiffes oder Binnenschiffes"
    s.firstVoyage [voyageSource],
  .check "Erste Reise dauert länger als sechs Monate" (voyageExtendsSixMonth s.voyageMonths),
  .check "Verlängerung bis drei Tage nach Beendigung der Reise (Tick)"
    (s.voyageEndTick < voyageExtensionEnd s.voyageEndTick)]

def Facts.crewDeadlines (s : Facts) : Guard := .all [
  .fact "Kündigung an Land zugegangen, während der Fahrt zugegangen oder Gefangenschaft/Freilassung bzw. Dienstende nach § 24 Abs. 4"
    s.deadlineTrigger [deadlinesSource],
  .check "Klage innerhalb von 21 bzw. 42 abstrakten Tagen je nach Modus erhoben"
    (crewActionTimely s.deadlineMode s.deadlineStartTick s.filingTick)]

def Facts.industrialDisputeExclusion (s : Facts) : Guard :=
  .fact "Kündigung oder Entlassung lediglich als Maßnahme in wirtschaftlichen Kämpfen zwischen Arbeitgebern und Arbeitnehmern"
    s.industrialDisputeMeasure [industrialSource]

def Facts.berlinClause (s : Facts) : Guard :=
  .fact "Land Berlin nach Maßgabe des § 13 Abs. 1 des Dritten Überleitungsgesetzes"
    s.berlin [berlinSource]

def Facts.entryIntoForce (s : Facts) : Guard :=
  .check "Stichtag erreicht den Tag nach der Verkündung"
    (entryIntoForceTick s.promulgationTick <= s.asOfTick)

def Facts.findings (s : Facts) : List (Branch String) :=
  [⟨"kschg-23-1-kleinbetrieb-five-or-fewer", [kleinSource, parttimeSource], s.actor,
      s!"Erster Abschnitt gilt nicht (Kleinbetrieb, {s.weightedQ} Viertel ≤ 20)",
      s.kleinbetriebExempt, none⟩,
   ⟨"kschg-23-1-post-2003-ten-or-fewer", [post2003Source, kleinSource, parttimeSource], s.actor,
      "Erster Abschnitt gilt für diesen nach 2003 eingestellten Arbeitnehmer nicht",
      s.post2003Excluded, none⟩,
   ⟨"kschg-23-1-parttime-weighting", [parttimeSource], s.actor,
      s!"Teilzeitbeschäftigte werden gewichtet berücksichtigt ({s.weightedQ} Viertel)",
      s.parttimeWeighting, none⟩,
   ⟨"kschg-23-2-third-section-scope", [thirdSource], s.actor,
      "Dritter Abschnitt gilt", s.thirdSectionScope, none⟩,
   ⟨"kschg-24-2-ship-fleet-as-establishment", [fleetSource], s.actor,
      "Gesamtheit der Schiffe oder Luftfahrzeuge gilt als Betrieb", s.shipFleetAsEstablishment, none⟩,
   ⟨"kschg-24-3-six-month-voyage-extension", [voyageSource], s.actor,
      s!"Sechsmonatsfrist verlängert bis Tick {voyageExtensionEnd s.voyageEndTick}",
      s.voyageExtension, some (voyageExtensionEnd s.voyageEndTick)⟩,
   ⟨"kschg-24-4-crew-action-deadlines", [deadlinesSource], s.actor,
      s!"Klage fristgerecht innerhalb von {deadlineDays s.deadlineMode} Tagen",
      s.crewDeadlines, none⟩,
   ⟨"kschg-25-1-industrial-dispute-exclusion", [industrialSource], s.actor,
      "KSchG findet keine Anwendung (Arbeitskampfmaßnahme)", s.industrialDisputeExclusion, none⟩,
   ⟨"kschg-25a-1-berlin-clause", [berlinSource], s.actor,
      "Gesetz gilt auch im Land Berlin", s.berlinClause, none⟩,
   ⟨"kschg-26-1-entry-into-force", [entrySource], s.actor,
      s!"Gesetz in Kraft ab Tick {entryIntoForceTick s.promulgationTick}",
      s.entryIntoForce, some (entryIntoForceTick s.promulgationTick)⟩]

namespace Examples

def smallBusiness : Facts := { actor := "Kleinwerk GmbH", weeklyHours := [40, 40, 40, 40, 20] }
def parttimeBoundary : Facts := { actor := "Teilzeitbetrieb", weeklyHours := [20, 30, 40, 40, 40, 40] }
def postBusiness : Facts :=
  { actor := "Betrieb mit Neueinstellung nach 2003",
    weeklyHours := [40, 40, 40, 40, 40, 40, 40, 40, 40], employmentStartedAfter2003 := true }
def largerBusiness : Facts :=
  { actor := "Großbetrieb", weeklyHours := [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40],
    employmentStartedAfter2003 := true }
def voyageCrew : Facts :=
  { actor := "Besatzungsmitglied eines Seeschiffes", weeklyHours := [],
    regularCountEstablished := .no, privateEstablishment := .no,
    fleetTotality := .yes, firstVoyage := .yes, voyageMonths := 7, voyageEndTick := 200,
    deadlineTrigger := .yes, deadlineMode := .duringVoyage,
    deadlineStartTick := 200, filingTick := 242 }
def landCrew : Facts :=
  { actor := "Besatzungsmitglied an Land", weeklyHours := [],
    regularCountEstablished := .no, privateEstablishment := .no,
    fleetTotality := .yes, deadlineTrigger := .yes, deadlineMode := .onLand,
    deadlineStartTick := 10, filingTick := 31 }
def lateCrew : Facts :=
  { actor := "Besatzungsmitglied nach Gefangenschaft", weeklyHours := [],
    regularCountEstablished := .no, privateEstablishment := .no,
    fleetTotality := .yes, firstVoyage := .yes, voyageMonths := 3, voyageEndTick := 50,
    deadlineTrigger := .yes, deadlineMode := .captivity,
    deadlineStartTick := 10, filingTick := 53 }
def industrialCase : Facts :=
  { actor := "Betrieb im Arbeitskampf", weeklyHours := [], regularCountEstablished := .no,
    privateEstablishment := .no, industrialDisputeMeasure := .yes }
def berlinCase : Facts :=
  { actor := "Berliner Betrieb", weeklyHours := [], regularCountEstablished := .no,
    privateEstablishment := .no, berlin := .yes, promulgationTick := 10, asOfTick := 11 }

theorem quarter_weights_and_thresholds :
    quarterWeight 20 = 2 ∧ quarterWeight 21 = 3 ∧ quarterWeight 30 = 3 ∧
    quarterWeight 31 = 4 ∧ quarterWeight 40 = 4 ∧
    weightedQuarters [20, 30, 40] = 9 ∧
    firstSectionExempt 20 = true ∧ firstSectionExempt 21 = false ∧
    tenOrFewer 40 = true ∧ tenOrFewer 41 = false ∧
    post2003ExclusionComputable 40 true = true ∧
    post2003ExclusionComputable 40 false = false ∧
    post2003ExclusionComputable 41 true = false := by decide

theorem kleinbetrieb_and_parttime_boundary :
    smallBusiness.kleinbetriebExempt.established ∧
    smallBusiness.parttimeWeighting.established ∧
    smallBusiness.weightedQ = 18 ∧
    parttimeBoundary.weightedQ = 21 ∧
    parttimeBoundary.kleinbetriebExempt.established false ∧
    parttimeBoundary.parttimeWeighting.established ∧
    largerBusiness.kleinbetriebExempt.established false := by decide

theorem post2003_exclusion_and_exceptions :
    postBusiness.post2003Excluded.established ∧
    postBusiness.weightedQ = 36 ∧
    ({ postBusiness with employmentStartedAfter2003 := false } : Facts).post2003Excluded.established false ∧
    ({ postBusiness with exceptionApplies := .yes } : Facts).post2003Excluded.established false ∧
    largerBusiness.post2003Excluded.established false := by decide

theorem third_section_scope :
    smallBusiness.thirdSectionScope.established ∧
    ({ smallBusiness with privateEstablishment := .no } : Facts).thirdSectionScope.established false ∧
    ({ smallBusiness with privateEstablishment := .no, publicRunEstablishment := .yes, economicPurpose := .yes } : Facts).thirdSectionScope.established ∧
    ({ smallBusiness with privateEstablishment := .no, publicRunEstablishment := .yes, economicPurpose := .no } : Facts).thirdSectionScope.established false := by decide

theorem crew_fleet_voyage_and_deadlines :
    voyageCrew.shipFleetAsEstablishment.established ∧
    ({ voyageCrew with fleetTotality := .no } : Facts).shipFleetAsEstablishment.established false ∧
    voyageCrew.voyageExtension.established ∧
    ({ voyageCrew with voyageMonths := 6 } : Facts).voyageExtension.established false ∧
    voyageExtensionEnd 200 = 203 ∧
    voyageCrew.crewDeadlines.established ∧
    ({ voyageCrew with filingTick := 243 } : Facts).crewDeadlines.established false ∧
    landCrew.crewDeadlines.established ∧
    ({ landCrew with filingTick := 32 } : Facts).crewDeadlines.established false ∧
    lateCrew.crewDeadlines.established false ∧
    ({ lateCrew with filingTick := 52 } : Facts).crewDeadlines.established ∧
    deadlineDays .onLand = 21 ∧ deadlineDays .duringVoyage = 42 ∧
    deadlineDays .captivity = 42 := by decide

theorem industrial_berlin_and_entry_into_force :
    industrialCase.industrialDisputeExclusion.established ∧
    ({ industrialCase with industrialDisputeMeasure := .no } : Facts).industrialDisputeExclusion.established false ∧
    berlinCase.berlinClause.established ∧
    ({ berlinCase with berlin := .no } : Facts).berlinClause.established false ∧
    berlinCase.entryIntoForce.established ∧
    ({ berlinCase with asOfTick := 10 } : Facts).entryIntoForce.established false ∧
    entryIntoForceTick 10 = 11 := by decide

private def demo (id description : String) (s : Facts) : PackageCase :=
  ⟨"kschg-" ++ id, description, s.findings, none, [],
    ["Wochenarbeitszeiten ohne Auszubildende, regelmäßige Beschäftigtenzahl, Ausnahmen, Betriebsart, Reise-/Fristentatbestände und Berlin-Eigenschaft sind Eingaben; alle Ticks sind abstrakte Tageszählungen ohne Kalenderumrechnung."]⟩

def cases : List PackageCase := [
  demo "23-kleinbetrieb-five" "Fünf Arbeitnehmer, einer teilzeitbeschäftigt mit 20 Stunden: 18 Viertel, Kleinbetrieb." smallBusiness,
  demo "23-post-2003-ten" "Neun Vollzeitkräfte (36 Viertel), Arbeitsverhältnis nach 2003 begonnen." postBusiness,
  demo "23-larger-business" "Elf Vollzeitkräfte (44 Viertel): weder Kleinbetrieb noch Nach-2003-Ausschluss." largerBusiness,
  demo "23-parttime-boundary" "20- und 30-Stunden-Kräfte plus vier Vollzeitkräfte: 21 Viertel, kein Kleinbetrieb." parttimeBoundary,
  demo "23-post-2003-exception" "Nach-2003-Fall mit Ausnahme der §§ 4 bis 7 bzw. § 13 Abs. 1 Satz 1 und 2." { postBusiness with exceptionApplies := .yes },
  demo "24-voyage-crew-timely" "Erste Reise sieben Monate, Klage sechs Wochen nach Dienstende an Bord." voyageCrew,
  demo "24-land-deadline-timely" "Klage an Land binnen drei Wochen nach Zugang." landCrew,
  demo "24-captivity-deadline-late" "Sechs Wochen nach Freilassung um einen Tag versäumt; Reise nur drei Monate." lateCrew,
  demo "25-industrial-dispute" "Kündigung lediglich als Maßnahme im wirtschaftlichen Kampf." industrialCase,
  demo "25a-26-berlin-in-force" "Berliner Betrieb am Tag nach der Verkündung." berlinCase
]

end Examples

def package : Package := ⟨"scope-application",
  "Geltungsbereich und Sonderanwendung nach §§ 23 bis 26 KSchG (einschließlich § 25a)",
  Examples.cases⟩

end GermanLegalLean.KSchG.ScopeApplication
