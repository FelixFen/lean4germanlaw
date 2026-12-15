import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.AGG.ScopeAndGoals

open BGB (Branch Package PackageCase)

abbrev goalSource := "agg.1.1.prevent-or-eliminate-disadvantage"
abbrev inadmissibleSource := "agg.2.1.1.inadmissible-in-listed-fields"
abbrev accessFieldSource := "agg.2.1.1.access-to-work-field"
abbrev employmentFieldSource := "agg.2.1.2.employment-conditions-field"
abbrev goodsFieldSource := "agg.2.1.8.goods-services-housing-field"
abbrev sgbSource := "agg.2.2.1.sgb-benefits-other-regime"
abbrev pensionSource := "agg.2.2.2.occupational-pension-other-regime"
abbrev otherProhibitionsSource := "agg.2.3.1.other-prohibitions-unaffected"
abbrev dismissalSource := "agg.2.4.1.dismissals-only-dismissal-protection"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## § 1 Ziel und Gründe -/

/-- Die sechs Gründe des § 1 als Nummerncode: 1 Rasse oder ethnische Herkunft,
    2 Geschlecht, 3 Religion oder Weltanschauung, 4 Behinderung, 5 Alter,
    6 sexuelle Identität. Jeder andere Code ist kein in § 1 genannter Grund. -/
def groundName : Nat → String
  | 1 => "Rasse oder ethnische Herkunft"
  | 2 => "Geschlecht"
  | 3 => "Religion oder Weltanschauung"
  | 4 => "Behinderung"
  | 5 => "Alter"
  | 6 => "sexuelle Identität"
  | _ => "kein in § 1 genannter Grund"

/-! ## § 2 Anwendungsbereich -/

/-- Ein Gegenstand im Anwendungsbereich des § 2. `ground` ist der Code eines
    Grundes aus § 1 (1 bis 6), `field` die Nummer eines Feldes aus
    § 2 Abs. 1 (1 bis 8). Ob eine Kündigung, eine Leistung nach dem
    Sozialgesetzbuch oder betriebliche Altersvorsorge vorliegt, ist als
    `Evidence` festgestellt oder bleibt offen. -/
structure Matter where
  subject : String
  ground : Nat
  field : Nat
  isDismissal : Evidence := .unknown
  isSgbBenefit : Evidence := .unknown
  isOccupationalPension : Evidence := .unknown
  deriving Repr

def Matter.named (m : Matter) : Guard :=
  .check "Der Gegenstand ist bezeichnet" !m.subject.isEmpty

def Matter.groundListed (m : Matter) : Guard :=
  .check "Der Grund ist in § 1 genannt (Code 1 bis 6)" (1 ≤ m.ground && m.ground ≤ 6)

def Matter.fieldListed (m : Matter) : Guard :=
  .check "Das Feld ist in § 2 Abs. 1 Nr. 1 bis 8 genannt" (1 ≤ m.field && m.field ≤ 8)

def Matter.dismissalFact (m : Matter) : Guard :=
  fact dismissalSource "Es liegt eine Kündigung vor" m.isDismissal

def Matter.sgbFact (m : Matter) : Guard :=
  fact sgbSource "Es handelt sich um eine Leistung nach dem Sozialgesetzbuch" m.isSgbBenefit

def Matter.pensionFact (m : Matter) : Guard :=
  fact pensionSource "Es handelt sich um betriebliche Altersvorsorge" m.isOccupationalPension

/-- § 1: Das Gesetz zielt darauf, Benachteiligungen aus einem genannten Grund
    zu verhindern oder zu beseitigen. -/
def Matter.goal (m : Matter) : Guard := .all [
  m.named,
  m.groundListed]

/-- Kein Fall der Absätze 2 und 4: weder Kündigung noch Sozialgesetzbuch-
    leistung noch betriebliche Altersvorsorge. Bei `unknown` bleibt auch
    diese Verneinung offen. -/
def Matter.notOtherRegime (m : Matter) : Guard := .all [
  .deny m.dismissalFact,
  .deny m.sgbFact,
  .deny m.pensionFact]

/-- § 2 Abs. 1: Benachteiligungen aus einem in § 1 genannten Grund sind in
    den gelisteten Feldern unzulässig, soweit nicht die Absätze 2 und 4
    ein anderes Regime vorsehen. -/
def Matter.inadmissible (m : Matter) : Guard := .all [
  m.named,
  m.groundListed,
  m.fieldListed,
  m.notOtherRegime]

def Matter.inAccessField (m : Matter) : Guard := .all [
  m.inadmissible,
  .check "§ 2 Abs. 1 Nr. 1: Zugang zu unselbstständiger und selbstständiger Erwerbstätigkeit" (m.field == 1)]

def Matter.inEmploymentField (m : Matter) : Guard := .all [
  m.inadmissible,
  .check "§ 2 Abs. 1 Nr. 2: Beschäftigungs- und Arbeitsbedingungen" (m.field == 2)]

def Matter.inGoodsField (m : Matter) : Guard := .all [
  m.inadmissible,
  .check "§ 2 Abs. 1 Nr. 8: Zugang zu Gütern und Dienstleistungen einschließlich Wohnraum" (m.field == 8)]

/-- § 2 Abs. 2 Satz 1: Für Leistungen nach dem Sozialgesetzbuch gelten die
    dort genannten Vorschriften. -/
def Matter.sgbRegime (m : Matter) : Guard := .all [
  m.named,
  m.sgbFact]

/-- § 2 Abs. 2 Satz 2: Für die betriebliche Altersvorsorge gilt das
    Betriebsrentengesetz. -/
def Matter.pensionRegime (m : Matter) : Guard := .all [
  m.named,
  m.pensionFact]

/-- § 2 Abs. 3 Satz 1: Sonstige Benachteiligungsverbote bleiben unberührt. -/
def Matter.otherProhibitionsUnaffected (m : Matter) : Guard := .all [
  m.named,
  m.groundListed]

/-- § 2 Abs. 4: Für Kündigungen gelten ausschließlich die Bestimmungen zum
    allgemeinen und besonderen Kündigungsschutz. -/
def Matter.dismissalRegime (m : Matter) : Guard := .all [
  m.named,
  m.dismissalFact]

/-! ## Fallbefunde -/

def Matter.findings (m : Matter) : List (Branch String) :=
  [⟨"agg-1-goal", [goalSource], m.subject,
     s!"Ziel des Gesetzes ist, Benachteiligungen wegen {groundName m.ground} zu verhindern oder zu beseitigen", m.goal, none⟩,
   ⟨"agg-2-inadmissible", [goalSource, inadmissibleSource, dismissalSource, sgbSource, pensionSource], m.subject,
     "Benachteiligung aus einem in § 1 genannten Grund ist nach Maßgabe dieses Gesetzes unzulässig", m.inadmissible, none⟩,
   ⟨"agg-2-1-access-to-work", [goalSource, inadmissibleSource, accessFieldSource, dismissalSource, sgbSource, pensionSource], m.subject,
     "Unzulässig ist die Benachteiligung beim Zugang zu unselbstständiger und selbstständiger Erwerbstätigkeit", m.inAccessField, none⟩,
   ⟨"agg-2-1-employment-conditions", [goalSource, inadmissibleSource, employmentFieldSource, dismissalSource, sgbSource, pensionSource], m.subject,
     "Unzulässig ist die Benachteiligung bei den Beschäftigungs- und Arbeitsbedingungen", m.inEmploymentField, none⟩,
   ⟨"agg-2-1-goods-services-housing", [goalSource, inadmissibleSource, goodsFieldSource, dismissalSource, sgbSource, pensionSource], m.subject,
     "Unzulässig ist die Benachteiligung beim Zugang zu Gütern und Dienstleistungen einschließlich Wohnraum", m.inGoodsField, none⟩,
   ⟨"agg-2-2-sgb-benefits", [sgbSource], m.subject,
     "Für Leistungen nach dem Sozialgesetzbuch gelten § 33c des Ersten Buches und § 19a des Vierten Buches Sozialgesetzbuch", m.sgbRegime, none⟩,
   ⟨"agg-2-2-occupational-pension", [pensionSource], m.subject,
     "Für die betriebliche Altersvorsorge gilt das Betriebsrentengesetz", m.pensionRegime, none⟩,
   ⟨"agg-2-3-other-prohibitions", [otherProhibitionsSource], m.subject,
     "Sonstige Benachteiligungsverbote bleiben unberührt", m.otherProhibitionsUnaffected, none⟩,
   ⟨"agg-2-4-dismissal", [dismissalSource], m.subject,
     "Für Kündigungen gelten ausschließlich die Bestimmungen zum allgemeinen und besonderen Kündigungsschutz", m.dismissalRegime, none⟩]

namespace Examples

def hiring : Matter := ⟨"Bewerbung A — Zugang zu Erwerbstätigkeit", 1, 1, .no, .no, .no⟩

def employment : Matter :=
  { hiring with subject := "Arbeitsbedingungen B", ground := 2, field := 2 }

def housing : Matter :=
  { hiring with subject := "Wohnraum C", ground := 6, field := 8 }

def dismissal : Matter :=
  { hiring with subject := "Kündigung D", ground := 1, field := 2, isDismissal := .yes }

def sgbBenefit : Matter :=
  { hiring with subject := "Sozialleistung E", ground := 4, field := 5, isSgbBenefit := .yes }

def pension : Matter :=
  { hiring with subject := "Betriebliche Altersvorsorge F", ground := 5, field := 2, isOccupationalPension := .yes }

def boundary : Matter := ⟨"Grenzfall G", 7, 9, .no, .no, .no⟩

theorem ground_names_cover_the_six_grounds_of_section_1 :
    groundName 1 = "Rasse oder ethnische Herkunft" ∧
    groundName 2 = "Geschlecht" ∧
    groundName 3 = "Religion oder Weltanschauung" ∧
    groundName 4 = "Behinderung" ∧
    groundName 5 = "Alter" ∧
    groundName 6 = "sexuelle Identität" ∧
    groundName 7 = "kein in § 1 genannter Grund" := by decide

theorem hiring_access_with_listed_ground_is_inadmissible :
    hiring.goal.established ∧
    hiring.inadmissible.established ∧
    hiring.inAccessField.established := by decide

theorem employment_and_goods_fields_are_listed_too :
    employment.inEmploymentField.established ∧
    employment.inadmissible.established ∧
    housing.inGoodsField.established ∧
    housing.inadmissible.established := by decide

theorem ground_code_seven_and_field_nine_are_outside_the_lists :
    ({ hiring with ground := 7 } : Matter).inadmissible.established false ∧
    ({ hiring with ground := 0 } : Matter).inadmissible.established false ∧
    ({ hiring with field := 9 } : Matter).inadmissible.established false ∧
    ({ hiring with field := 0 } : Matter).inadmissible.established false ∧
    boundary.inadmissible.established false ∧
    boundary.groundListed.established false ∧
    boundary.fieldListed.established false := by decide

theorem dismissal_sgb_and_pension_are_governed_by_the_other_regime :
    dismissal.dismissalRegime.established ∧
    dismissal.inadmissible.established false ∧
    sgbBenefit.sgbRegime.established ∧
    sgbBenefit.inadmissible.established false ∧
    pension.pensionRegime.established ∧
    pension.inadmissible.established false := by decide

theorem unknown_classification_leaves_inadmissibility_open :
    ({ hiring with isDismissal := .unknown } : Matter).inadmissible.established = false ∧
    ({ hiring with isDismissal := .unknown } : Matter).inadmissible.established false = false ∧
    ({ hiring with isSgbBenefit := .unknown } : Matter).inadmissible.established = false ∧
    ({ hiring with isOccupationalPension := .unknown } : Matter).inadmissible.established = false := by decide

theorem other_prohibitions_unaffected_requires_a_listed_ground :
    hiring.otherProhibitionsUnaffected.established ∧
    ({ hiring with ground := 7 } : Matter).otherProhibitionsUnaffected.established false ∧
    boundary.otherProhibitionsUnaffected.established false := by decide

private def demo (id description : String) (m : Matter) : PackageCase :=
  ⟨"agg-scope-" ++ id, description, m.findings, none, [],
    ["Grund, Feld und die Einstufung als Kündigung, Leistung nach dem Sozialgesetzbuch oder betriebliche Altersvorsorge sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "hiring-access" "Rasse oder ethnische Herkunft (Code 1) beim Zugang zu Erwerbstätigkeit (Nr. 1)." hiring,
  demo "employment-conditions" "Geschlecht (Code 2) bei den Beschäftigungsbedingungen (Nr. 2)." employment,
  demo "goods-services-housing" "Sexuelle Identität (Code 6) beim Zugang zu Wohnraum (Nr. 8)." housing,
  demo "dismissal" "Es liegt eine Kündigung vor; es gilt ausschließlich der Kündigungsschutz." dismissal,
  demo "sgb-benefit" "Leistung nach dem Sozialgesetzbuch im Feld Sozialschutz (Nr. 5)." sgbBenefit,
  demo "occupational-pension" "Betriebliche Altersvorsorge im Feld der Beschäftigungsbedingungen (Nr. 2)." pension,
  demo "boundary" "Grundcode 7 und Feld 9 liegen außerhalb der Listen der §§ 1, 2 Abs. 1." boundary
]

end Examples

def package : Package :=
  ⟨"scope-and-goals", "Ziel, Gründe und Anwendungsbereich nach §§ 1, 2 AGG", Examples.cases⟩

end GermanLegalLean.AGG.ScopeAndGoals
