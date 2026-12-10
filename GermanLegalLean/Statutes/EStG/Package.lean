import GermanLegalLean.Statutes.AO.Package

namespace GermanLegalLean.EStG

open BGB

/-- Die Inlandsmerkmale betreffen denselben Zeitpunkt. Wohnsitz (§ 8 AO) und
    gewöhnlicher Aufenthalt (§ 9 AO) werden als Feststellungen übernommen. -/
structure ResidenceFacts where
  naturalPerson : Evidence
  domesticDomicile : Evidence
  domesticHabitualAbode : Evidence

private def liabilityFinding (naturalPerson : Evidence) (domicile abode : Guard)
    (sources : List String := []) : Branch String := {
  id := "estg.unlimited"
  sources := "ESTG-1-1-S1" :: sources
  subject := "Person"
  outcome := "Unbeschränkte Einkommensteuerpflicht nach § 1 Abs. 1 Satz 1 EStG."
  guard := .conj (Guard.fact "Natürliche Person" naturalPerson) (.disj domicile abode)
}

def unlimitedLiability (facts : ResidenceFacts) : Branch String :=
  liabilityFinding facts.naturalPerson
    (Guard.fact "Wohnsitz im Inland (§ 8 AO)" facts.domesticDomicile)
    (Guard.fact "Gewöhnlicher Aufenthalt im Inland (§ 9 AO)" facts.domesticHabitualAbode)

theorem unlimited_supported_iff (facts : ResidenceFacts) :
    (unlimitedLiability facts).supported = true ↔ facts.naturalPerson = .yes ∧
      (facts.domesticDomicile = .yes ∨ facts.domesticHabitualAbode = .yes) := by
  rw [Branch.supported_iff]
  rfl

theorem unlimited_refuted_iff (facts : ResidenceFacts) :
    (unlimitedLiability facts).guard.established false = true ↔ facts.naturalPerson = .no ∨
      (facts.domesticDomicile = .no ∧ facts.domesticHabitualAbode = .no) := by
  rw [Guard.established_iff]
  rfl

/-- Die Wohnung und die Umstände nach § 9 Satz 1 AO werden für dieselbe
    Person am bezeichneten Ort und Stichtag geprüft. Für Satz 2 wird gesondert
    festgestellt, ob die berücksichtigte Aufenthaltsspanne im EStG-Inland
    liegt und den Stichtag umfasst. Ein Wechsel des Orts bleibt möglich. -/
structure LocalResidenceFacts where
  day : Tick
  place : String
  placeInEStGInland : Evidence
  naturalPerson : Evidence
  hasDwelling : Evidence
  retainsAndUses : Evidence
  stay : AO.Stay
  dayWithinStay : Evidence
  stayInEStGInland : Evidence

def liabilityFromAO (facts : LocalResidenceFacts) : Branch String :=
  let localInland := Guard.fact (facts.place ++ " liegt im Inland im Sinne des EStG") facts.placeInEStGInland
  let domicile := Guard.conj localInland (AO.domicile facts.hasDwelling facts.retainsAndUses)
  let ordinary := Guard.conj localInland (AO.ordinaryStay facts.stay.present facts.stay.moreThanTemporary)
  let deemed := Guard.conj (.fact "Geprüfter Aufenthalt im Inland im Sinne des EStG" facts.stayInEStGInland)
    (.conj (.fact "Stichtag liegt in der geprüften Aufenthaltsspanne" facts.dayWithinStay)
      (AO.deemedFromStart facts.stay))
  let finding := liabilityFinding facts.naturalPerson domicile (.disj ordinary deemed)
    ["AO-8", "AO-9-S1", "AO-9-S2", "AO-9-S2-UNTERBRECHUNG", "AO-9-S3"]
  { finding with
    id := "estg.unlimited-from-ao", eventAt := some facts.day,
    outcome := "Aus den geprüften Wohnungs- oder Aufenthaltsumständen folgt am Stichtag die unbeschränkte Einkommensteuerpflicht nach § 1 Abs. 1 Satz 1 EStG." }

theorem liability_from_ao_supported_iff (f : LocalResidenceFacts) :
    (liabilityFromAO f).supported = true ↔ f.naturalPerson = .yes ∧
      ((f.placeInEStGInland = .yes ∧ f.hasDwelling = .yes ∧ f.retainsAndUses = .yes) ∨
       (f.placeInEStGInland = .yes ∧ f.stay.present = .yes ∧ f.stay.moreThanTemporary = .yes) ∨
       (f.stayInEStGInland = .yes ∧ f.dayWithinStay = .yes ∧
         (AO.deemedFromStart f.stay).established = true)) := by
  rw [Branch.supported_iff, Guard.established_iff]
  rfl

inductive IncomeKind where
  | agriculture | trade | independentWork | employment | capital | rental | otherUnder22
  deriving DecidableEq, Repr

def IncomeKind.number : IncomeKind → Nat
  | .agriculture => 1 | .trade => 2 | .independentWork => 3 | .employment => 4
  | .capital => 5 | .rental => 6 | .otherUnder22 => 7

def IncomeKind.name : IncomeKind → String
  | .agriculture => "Land- und Forstwirtschaft"
  | .trade => "Gewerbebetrieb"
  | .independentWork => "Selbständige Arbeit"
  | .employment => "Nichtselbständige Arbeit"
  | .capital => "Kapitalvermögen"
  | .rental => "Vermietung und Verpachtung"
  | .otherUnder22 => "Sonstige Einkünfte im Sinne des § 22"

def IncomeKind.source (kind : IncomeKind) : String := s!"ESTG-2-1-N{kind.number}"

inductive IncomeMethod where
  | profit | surplus
  deriving DecidableEq, Repr

def IncomeKind.method : IncomeKind → IncomeMethod
  | .agriculture | .trade | .independentWork => .profit
  | .employment | .capital | .rental | .otherUnder22 => .surplus

theorem profit_iff (kind : IncomeKind) : kind.method = .profit ↔
    kind = .agriculture ∨ kind = .trade ∨ kind = .independentWork := by
  cases kind <;> decide

theorem surplus_iff (kind : IncomeKind) : kind.method = .surplus ↔
    kind = .employment ∨ kind = .capital ∨ kind = .rental ∨ kind = .otherUnder22 := by
  cases kind <;> decide

/-- Die Einkunftsart wird nach §§ 13–24 festgestellt. Die beiden Zeitmerkmale
    beziehen sich jeweils auf die Erzielung der bezeichneten Einkünfte. -/
structure IncomeFacts where
  kind : IncomeKind
  classified : Evidence
  duringUnlimited : Evidence
  duringLimited : Evidence
  domesticIncome : Evidence

private def classification (facts : IncomeFacts) : Guard :=
  Guard.fact ("Einkünfte dieser Art erzielt: " ++ facts.kind.name) facts.classified

def incomeScope (facts : IncomeFacts) : Branch String := {
  id := "estg.income-scope"
  sources := [facts.kind.source, "ESTG-2-1-ZEIT"]
  subject := facts.kind.name
  outcome := "Die Einkünfte fallen unter § 2 Abs. 1 Satz 1 EStG."
  guard := .conj (classification facts)
    (.disj (Guard.fact "Während unbeschränkter Steuerpflicht erzielt" facts.duringUnlimited)
      (.conj (Guard.fact "Während beschränkter Steuerpflicht erzielt" facts.duringLimited)
        (Guard.fact "Inländische Einkünfte (§ 49 EStG)" facts.domesticIncome)))
}

theorem income_scope_supported_iff (facts : IncomeFacts) :
    (incomeScope facts).supported = true ↔ facts.classified = .yes ∧
      (facts.duringUnlimited = .yes ∨ (facts.duringLimited = .yes ∧ facts.domesticIncome = .yes)) := by
  rw [Branch.supported_iff]
  rfl

/-- Kontrolliert die ausgegebene Bezeichnung und Fundstelle unabhängig von
    IncomeKind.name und IncomeKind.number für alle sieben Einkunftsarten. -/
theorem income_scope_citation (facts : IncomeFacts) :
    ((incomeScope facts).subject, (incomeScope facts).sources) =
      match facts.kind with
      | .agriculture => ("Land- und Forstwirtschaft", ["ESTG-2-1-N1", "ESTG-2-1-ZEIT"])
      | .trade => ("Gewerbebetrieb", ["ESTG-2-1-N2", "ESTG-2-1-ZEIT"])
      | .independentWork => ("Selbständige Arbeit", ["ESTG-2-1-N3", "ESTG-2-1-ZEIT"])
      | .employment => ("Nichtselbständige Arbeit", ["ESTG-2-1-N4", "ESTG-2-1-ZEIT"])
      | .capital => ("Kapitalvermögen", ["ESTG-2-1-N5", "ESTG-2-1-ZEIT"])
      | .rental => ("Vermietung und Verpachtung", ["ESTG-2-1-N6", "ESTG-2-1-ZEIT"])
      | .otherUnder22 => ("Sonstige Einkünfte im Sinne des § 22", ["ESTG-2-1-N7", "ESTG-2-1-ZEIT"]) := by
  cases facts with
  | mk kind classified unlimited limited domestic =>
    cases kind <;> dsimp [incomeScope, IncomeKind.name, IncomeKind.source, IncomeKind.number] <;> decide

def incomeMethod (facts : IncomeFacts) : Branch String :=
  let (sources, outcome) := match facts.kind.method, facts.kind with
    | .profit, _ => (["ESTG-2-2-N1"], "Die Ermittlungsart ist der Gewinn.")
    | .surplus, .capital => (["ESTG-2-2-N2", "ESTG-2-2-S2"],
        "Die Grundform ist der Überschuss. Für den Kostenabzug gilt nach § 2 Abs. 2 Satz 2 EStG anstelle der §§ 9 und 9a der § 20 Abs. 9, vorbehaltlich § 32d Abs. 2.")
    | .surplus, _ => (["ESTG-2-2-N2"], "Die Ermittlungsart ist der Überschuss der Einnahmen über die Werbungskosten.")
  { id := "estg.income-method", sources := facts.kind.source :: sources,
    subject := facts.kind.name, outcome, guard := classification facts }

theorem capital_deduction_reference_iff (facts : IncomeFacts) :
    "ESTG-2-2-S2" ∈ (incomeMethod facts).sources ↔ facts.kind = .capital := by
  cases facts with
  | mk kind classified unlimited limited domestic =>
    cases kind <;> dsimp [incomeMethod, IncomeKind.method, IncomeKind.source, IncomeKind.number] <;> decide

theorem method_supported_iff (facts : IncomeFacts) :
    (incomeMethod facts).supported = true ↔ facts.classified = .yes := by
  cases facts with
  | mk kind classified unlimited limited domestic =>
    cases kind <;> rw [Branch.supported_iff] <;> rfl

private def residenceCase (id description : String) (facts : ResidenceFacts) : PackageCase :=
  { id, description, findings := [unlimitedLiability facts] }

private def incomeCase (id description : String) (facts : IncomeFacts) : PackageCase :=
  { id, description, findings := [incomeScope facts, incomeMethod facts] }

private def localResidenceCase (id description : String) (facts : LocalResidenceFacts) : PackageCase :=
  { id, description, asOf := some facts.day, findings := [liabilityFromAO facts] }

def package : Package := {
  id := "estg"
  title := "Persönliche Steuerpflicht, Einkunftsarten und Ermittlungsart"
  cases := [
    residenceCase "estg-wohnsitz" "Eine natürliche Person hat einen Wohnsitz im Inland."
      ⟨.yes, .yes, .unknown⟩,
    residenceCase "estg-aufenthalt" "Nur der gewöhnliche Aufenthalt liegt im Inland."
      ⟨.yes, .no, .yes⟩,
    residenceCase "estg-ausland" "Beide Inlandsmerkmale sind widerlegt. Geprüft wird § 1 Abs. 1 Satz 1."
      ⟨.yes, .no, .no⟩,
    residenceCase "estg-aufenthalt-offen" "Ein Wohnsitz fehlt. Der gewöhnliche Aufenthalt ist ungeklärt."
      ⟨.yes, .no, .unknown⟩,
    residenceCase "estg-koerperschaft" "Eine Körperschaft ist keine natürliche Person."
      ⟨.no, .unknown, .unknown⟩,
    localResidenceCase "estg-ao-ab-beginn"
      "Eine natürliche Person arbeitet sechs Monate und einen Tag an wechselnden Orten in Deutschland. Geprüft wird rückblickend der erste Tag des Inlandsaufenthalts."
      { day := 1, place := "Bonn", placeInEStGInland := .yes, naturalPerson := .yes
        hasDwelling := .no, retainsAndUses := .no, dayWithinStay := .yes, stayInEStGInland := .yes,
        stay := {
          present := .yes, moreThanTemporary := .unknown, inTerritory := .yes
          continuity := .uninterrupted, duration := some ⟨6, true⟩, exclusivelyPrivate := .no } },
    localResidenceCase "estg-ao-wohnung-offen"
      "Eine natürliche Person hat am Stichtag eine Wohnung in Bonn inne. Ihre weitere Nutzung ist offen. Der spätere Dienstaufenthalt beginnt erst nach dem Stichtag."
      { day := 1, place := "Bonn", placeInEStGInland := .yes, naturalPerson := .yes
        hasDwelling := .yes, retainsAndUses := .unknown, dayWithinStay := .no, stayInEStGInland := .yes,
        stay := {
          present := .no, moreThanTemporary := .no, inTerritory := .yes
          continuity := .uninterrupted, duration := some ⟨7, false⟩, exclusivelyPrivate := .no } },
    incomeCase "estg-landwirtschaft" "Landwirtschaftliche Einkünfte während unbeschränkter Steuerpflicht."
      ⟨.agriculture, .yes, .yes, .no, .unknown⟩,
    incomeCase "estg-gewerbe" "Inländische gewerbliche Einkünfte während beschränkter Steuerpflicht."
      ⟨.trade, .yes, .no, .yes, .yes⟩,
    incomeCase "estg-selbstaendig" "Ausländische Einkünfte aus selbständiger Arbeit während beschränkter Steuerpflicht."
      ⟨.independentWork, .yes, .no, .yes, .no⟩,
    incomeCase "estg-arbeitslohn" "Arbeitslohn während beschränkter Steuerpflicht. Die Inlandszuordnung ist offen."
      ⟨.employment, .yes, .no, .yes, .unknown⟩,
    incomeCase "estg-kapital" "Kapitalerträge während unbeschränkter Steuerpflicht. Der Kostenabzug richtet sich gesondert nach § 2 Abs. 2 Satz 2."
      ⟨.capital, .yes, .yes, .no, .no⟩,
    incomeCase "estg-vermietung" "Eine Vermieterin erzielt während unbeschränkter Steuerpflicht ausländische Mieteinkünfte."
      ⟨.rental, .yes, .yes, .no, .no⟩,
    incomeCase "estg-sonstige" "Während unbeschränkter Steuerpflicht werden Einkünfte im Sinne des § 22 erzielt."
      ⟨.otherUnder22, .yes, .yes, .no, .yes⟩,
    incomeCase "estg-sonstige-offen" "Ein Zufluss ist belegt. Seine Zuordnung zu § 22 ist offen."
      ⟨.otherUnder22, .unknown, .yes, .no, .yes⟩]
}

end GermanLegalLean.EStG
