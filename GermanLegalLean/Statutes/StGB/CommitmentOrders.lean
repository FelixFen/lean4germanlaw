import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.CommitmentOrders

open BGB (Branch Package PackageCase)

abbrev proportionalitySource := "stgb.62.1.measure-not-disproportionate"
abbrev psychiatricSource := "stgb.63.1.psychiatric-hospital-for-significant-acts"
abbrev minorActSource := "stgb.63.2.minor-act-needs-special-circumstances"
abbrev addictionSource := "stgb.64.1.addiction-treatment-for-habit-offences"
abbrev prospectSource := "stgb.64.2.only-with-concrete-prospect-of-success"

/-- Eingaben zu §§ 62 bis 64 StGB. Schuldunfähigkeit (§ 20), verminderte Schuldfähigkeit (§ 21), Erheblichkeit, Gefährlichkeit, Hang, Ursachenzusammenhang und Erfolgsaussicht sind festgestellte Wertungen des Gerichts. -/
structure Commitment where
  person : String
  /-- Die Maßregel steht außer Verhältnis zur Bedeutung der begangenen und zu erwartenden Taten und zum Grad der Gefahr (§ 62). -/
  disproportionate : Evidence := .no
  incapacityState : Evidence := .unknown
  significantAct : Evidence := .unknown
  seriousActsExpected : Evidence := .unknown
  dangerous : Evidence := .unknown
  specialCircumstances : Evidence := .unknown
  habit : Evidence := .unknown
  actFromHabit : Evidence := .unknown
  convictedOrIncapable : Evidence := .unknown
  dangerFromHabit : Evidence := .unknown
  prospect : Evidence := .unknown
  deriving Repr

def Commitment.proportionate (c : Commitment) : Guard :=
  .deny (.fact "Die Maßregel steht außer Verhältnis zur Bedeutung der Taten und zum Grad der Gefahr" c.disproportionate [proportionalitySource])

/-- § 63: Satz 1 bei erheblicher Anlasstat; Satz 2 verlangt bei nicht erheblicher Anlasstat besondere Umstände. -/
def Commitment.psychiatricOrder (c : Commitment) : Guard := .all [
  .fact "Rechtswidrige Tat im Zustand der Schuldunfähigkeit oder verminderten Schuldfähigkeit" c.incapacityState [psychiatricSource],
  .fact "Infolge seines Zustandes sind erhebliche rechtswidrige Taten zu erwarten" c.seriousActsExpected [psychiatricSource],
  .fact "Der Täter ist deshalb für die Allgemeinheit gefährlich" c.dangerous [psychiatricSource],
  .any [
    .fact "Die begangene Tat ist eine erhebliche Tat" c.significantAct [psychiatricSource],
    .all [.deny (.fact "Die begangene Tat ist eine erhebliche Tat" c.significantAct [minorActSource]),
          .fact "Besondere Umstände rechtfertigen die Erwartung erheblicher Taten" c.specialCircumstances [minorActSource]]],
  c.proportionate]

/-- § 64 Satz 1: Voraussetzungen der Regelanordnung („soll“). -/
def Commitment.addictionGrounds (c : Commitment) : Guard := .all [
  .fact "Hang mit Substanzkonsumstörung und dauernder, schwerwiegender Beeinträchtigung" c.habit [addictionSource],
  .fact "Die Tat geht überwiegend auf den Hang zurück" c.actFromHabit [addictionSource],
  .fact "Verurteilung oder nur wegen erwiesener oder nicht auszuschließender Schuldunfähigkeit keine Verurteilung" c.convictedOrIncapable [addictionSource],
  .fact "Es besteht die Gefahr erheblicher rechtswidriger Taten infolge des Hanges" c.dangerFromHabit [addictionSource]]

/-- § 64: „soll“ bedeutet Anordnung im Regelfall; Satz 2 und § 62 sind zwingende Schranken. Atypische Ausnahmen vom Regelfall sind nicht modelliert. -/
def Commitment.addictionOrder (c : Commitment) : Guard := .all [
  c.addictionGrounds,
  .fact "Aufgrund tatsächlicher Anhaltspunkte ist ein Behandlungserfolg innerhalb der Frist des § 67d Abs. 1 zu erwarten" c.prospect [prospectSource],
  c.proportionate]

def Commitment.findings (c : Commitment) : List (Branch String) :=
  [⟨"stgb-62-proportionality", [proportionalitySource], c.person, "Die Maßregel steht nicht außer Verhältnis", c.proportionate, none⟩,
   ⟨"stgb-63-order", [psychiatricSource, minorActSource, proportionalitySource], c.person,
     "Das Gericht ordnet die Unterbringung in einem psychiatrischen Krankenhaus an", c.psychiatricOrder, none⟩,
   ⟨"stgb-64-grounds", [addictionSource], c.person,
     "Die Voraussetzungen der Regelanordnung nach § 64 Satz 1 liegen vor", c.addictionGrounds, none⟩,
   ⟨"stgb-64-order", [addictionSource, prospectSource, proportionalitySource], c.person,
     "Das Gericht soll die Unterbringung in einer Entziehungsanstalt anordnen", c.addictionOrder, none⟩]

namespace Examples

def patient : Commitment := { person := "Ida Brandt", incapacityState := .yes, significantAct := .yes, seriousActsExpected := .yes, dangerous := .yes, specialCircumstances := .no }

def addict : Commitment := { person := "Rolf Hein", habit := .yes, actFromHabit := .yes, convictedOrIncapable := .yes, dangerFromHabit := .yes, prospect := .yes }

theorem disproportion_blocks_every_order :
    patient.psychiatricOrder.established ∧
    ({ patient with disproportionate := .yes } : Commitment).psychiatricOrder.established false ∧
    addict.addictionOrder.established ∧
    ({ addict with disproportionate := .yes } : Commitment).addictionOrder.established false ∧
    ({ addict with disproportionate := .yes } : Commitment).addictionGrounds.established := by decide

theorem psychiatric_order_needs_danger_from_the_condition :
    ({ patient with dangerous := .no } : Commitment).psychiatricOrder.established false ∧
    ({ patient with seriousActsExpected := .unknown } : Commitment).psychiatricOrder.established = false ∧
    ({ patient with incapacityState := .no } : Commitment).psychiatricOrder.established false := by decide

theorem minor_act_needs_special_circumstances :
    ({ patient with significantAct := .no } : Commitment).psychiatricOrder.established false ∧
    ({ patient with significantAct := .no, specialCircumstances := .yes } : Commitment).psychiatricOrder.established ∧
    ({ patient with significantAct := .unknown, specialCircumstances := .yes } : Commitment).psychiatricOrder.established = false := by decide

theorem addiction_order_needs_habit_and_prospect :
    ({ addict with habit := .no } : Commitment).addictionGrounds.established false ∧
    ({ addict with prospect := .no } : Commitment).addictionGrounds.established ∧
    ({ addict with prospect := .no } : Commitment).addictionOrder.established false ∧
    ({ addict with prospect := .disputed } : Commitment).addictionOrder.established = false := by decide

theorem addiction_order_follows_the_cause_of_the_act :
    ({ addict with actFromHabit := .no } : Commitment).addictionOrder.established false ∧
    ({ addict with dangerFromHabit := .no } : Commitment).addictionGrounds.established false ∧
    ({ addict with convictedOrIncapable := .no } : Commitment).addictionOrder.established false := by decide

private def demo (id description : String) (c : Commitment) : PackageCase :=
  ⟨"stgb-" ++ id, description, c.findings, none, [],
    ["Zustand, Erheblichkeit, Gefährlichkeit, Hang, Ursachenzusammenhang, Verhältnismäßigkeit und Erfolgsaussicht sind vom Gericht festgestellt."]⟩

def cases : List PackageCase := [
  demo "63-significant" "Schwere Körperverletzung im Zustand der Schuldunfähigkeit; erhebliche Taten sind zu erwarten." patient,
  demo "63-disproportionate" "Wie zuvor, aber die Unterbringung steht außer Verhältnis zur Gefahr." { patient with disproportionate := .yes },
  demo "63-not-dangerous" "Wie zuvor, aber die Gefährlichkeit für die Allgemeinheit ist verneint." { patient with dangerous := .no },
  demo "63-minor-no-circumstances" "Geringfügige Anlasstat, keine besonderen Umstände." { patient with significantAct := .no },
  demo "63-minor-special" "Geringfügige Anlasstat, besondere Umstände begründen die Erwartung erheblicher Taten."
    { patient with significantAct := .no, specialCircumstances := .yes },
  demo "64-order" "Alkoholabhängiger wird wegen einer überwiegend hangbedingten Tat verurteilt; Behandlung verspricht Erfolg." addict,
  demo "64-no-habit" "Kein Hang im Sinne einer Substanzkonsumstörung." { addict with habit := .no },
  demo "64-no-prospect" "Hang und Gefahr bestehen, aber keine hinreichend konkrete Erfolgsaussicht." { addict with prospect := .no },
  demo "64-prospect-disputed" "Die Erfolgsaussicht der Behandlung ist streitig." { addict with prospect := .disputed },
  demo "64-not-from-habit" "Die Tat geht nicht überwiegend auf den Hang zurück." { addict with actFromHabit := .no },
  demo "64-disproportionate" "Entziehungsanstalt außer Verhältnis zur Bedeutung der zu erwartenden Taten." { addict with disproportionate := .yes }
]

end Examples

def package : Package := ⟨"commitment-orders","Anordnung der Unterbringung nach §§ 62, 63, 64 StGB",Examples.cases⟩

end GermanLegalLean.StGB.CommitmentOrders
