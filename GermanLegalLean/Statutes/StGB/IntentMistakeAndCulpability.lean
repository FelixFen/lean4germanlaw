import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.StGB.IntentMistakeAndCulpability

open BGB (Branch Package PackageCase)
open Std.Time (PlainDate)

abbrev intentSource := "stgb.15.1.only-intentional-conduct-unless-negligence-expressly-punishable"
abbrev unknownCircumstanceSource := "stgb.16.1.1.unknown-statutory-circumstance-excludes-intent"
abbrev negligenceUnaffectedSource := "stgb.16.1.2.negligence-liability-unaffected"
abbrev milderLawSource := "stgb.16.2.1.imagined-milder-offence-caps-intentional-liability"
abbrev unavoidableMistakeSource := "stgb.17.1.unavoidable-mistake-of-law-excludes-guilt"
abbrev avoidableMistakeSource := "stgb.17.2.avoidable-mistake-of-law-allows-mitigation"
abbrev aggravatedConsequenceSource := "stgb.18.1.aggravated-consequence-requires-at-least-negligence"
abbrev childSource := "stgb.19.1.child-under-fourteen-incapable-of-guilt"
abbrev incapacitySource := "stgb.20.1.mental-disorder-incapacity-excludes-guilt"
abbrev diminishedSource := "stgb.21.1.substantially-diminished-capacity-allows-mitigation"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

structure Act where
  id : String
  actor : String
  deriving BEq, Repr

def Act.named (a : Act) : Guard :=
  .check "Tat und Täter sind bezeichnet" (!a.id.isEmpty && !a.actor.isEmpty)

def Act.subject (a : Act) : String := a.actor ++ " · " ++ a.id

/-! ## §§ 15, 16 Vorsatz, Fahrlässigkeit und Tatumstandsirrtum -/

structure MentalElement where
  act : Act
  intent : Evidence := .unknown
  unknownCircumstance : Evidence := .unknown
  negligent : Evidence := .unknown
  negligenceExpresslyPunishable : Evidence := .unknown
  imaginedMilderOffence : Evidence := .unknown
  deriving Repr

def MentalElement.intentional (m : MentalElement) : Guard := .all [
  m.act.named,
  fact intentSource "Der Täter handelt im Übrigen mit Wissen und Wollen der Tatbestandsverwirklichung" m.intent,
  .deny (fact unknownCircumstanceSource "Der Täter kennt einen Umstand nicht, der zum gesetzlichen Tatbestand gehört"
    m.unknownCircumstance)]

/-- § 16 Abs. 1 Satz 2: die Fahrlässigkeitshaftung hängt nicht vom Tatumstandsirrtum ab. -/
def MentalElement.negligenceLiability (m : MentalElement) : Guard := .all [
  m.act.named,
  fact negligenceUnaffectedSource "Der Täter handelt fahrlässig" m.negligent,
  fact intentSource "Das Gesetz bedroht fahrlässiges Handeln ausdrücklich mit Strafe" m.negligenceExpresslyPunishable]

def MentalElement.cappedToMilderLaw (m : MentalElement) : Guard := .all [
  m.act.named,
  fact milderLawSource "Der Täter nimmt irrig Umstände an, die den Tatbestand eines milderen Gesetzes verwirklichen würden"
    m.imaginedMilderOffence]

/-! ## § 17 Verbotsirrtum -/

structure MistakeOfLaw where
  act : Act
  lacksInsight : Evidence := .unknown
  avoidable : Evidence := .unknown
  deriving Repr

def MistakeOfLaw.mistaken (m : MistakeOfLaw) : Guard := .all [
  m.act.named,
  fact unavoidableMistakeSource "Dem Täter fehlt bei Begehung der Tat die Einsicht, Unrecht zu tun" m.lacksInsight]

def MistakeOfLaw.withoutGuilt (m : MistakeOfLaw) : Guard := .all [
  m.mistaken, .deny (fact unavoidableMistakeSource "Der Täter konnte den Irrtum vermeiden" m.avoidable)]

def MistakeOfLaw.mitigationAvailable (m : MistakeOfLaw) : Guard := .all [
  m.mistaken, fact avoidableMistakeSource "Der Täter konnte den Irrtum vermeiden" m.avoidable]

/-! ## § 18 Erfolgsqualifikation -/

structure AggravatedConsequence where
  act : Act
  consequenceOccurred : Evidence := .unknown
  atLeastNegligent : Evidence := .unknown
  deriving Repr

def AggravatedConsequence.aggravatedPenalty (c : AggravatedConsequence) : Guard := .all [
  c.act.named,
  fact aggravatedConsequenceSource "Die besondere Tatfolge, an die das Gesetz eine schwerere Strafe knüpft, ist eingetreten"
    c.consequenceOccurred,
  fact aggravatedConsequenceSource "Dem Täter oder Teilnehmer fällt hinsichtlich dieser Folge wenigstens Fahrlässigkeit zur Last"
    c.atLeastNegligent]

/-! ## §§ 19–21 Schuldfähigkeit -/

/-- Letzter Tag vor Vollendung des vierzehnten Lebensjahres (§ 187 Abs. 2 Satz 2 BGB). -/
def lastDayUnderFourteen (birthday : PlainDate) : Option PlainDate :=
  match BGB.Deadlines.ageEnd birthday 14 with
  | .ok result => some result.lastDay
  | .error _ => none

def underFourteen (birthday act : PlainDate) : Bool :=
  match lastDayUnderFourteen birthday with
  | some last => compare act last != .gt
  | none => false

structure Capacity where
  act : Act
  actDate : PlainDate
  birthday : Option PlainDate := none
  disorder : Evidence := .unknown
  incapable : Evidence := .unknown
  substantiallyDiminished : Evidence := .unknown
  deriving Repr

def Capacity.child (c : Capacity) : Guard := .all [
  c.act.named,
  match c.birthday with
  | some birthday => .check "Der Täter ist am Tag der Tat noch nicht vierzehn Jahre alt" (underFourteen birthday c.actDate)
  | none => fact childSource "Geburtsdatum des Täters" .unknown]

def Capacity.ground (c : Capacity) : Guard :=
  fact incapacitySource
    "Eine krankhafte seelische Störung, tiefgreifende Bewusstseinsstörung, Intelligenzminderung oder schwere andere seelische Störung liegt vor"
    c.disorder

def Capacity.incapacity (c : Capacity) : Guard :=
  fact incapacitySource "Der Täter ist deswegen unfähig, das Unrecht einzusehen oder nach dieser Einsicht zu handeln"
    c.incapable

def Capacity.withoutGuiltByDisorder (c : Capacity) : Guard := .all [c.act.named, c.ground, c.incapacity]

def Capacity.mitigationForDiminished (c : Capacity) : Guard := .all [
  c.act.named, c.ground, .deny c.incapacity,
  fact diminishedSource "Die Einsichts- oder Steuerungsfähigkeit ist deswegen erheblich vermindert" c.substantiallyDiminished]

/-! ## Fallbefunde -/

def MentalElement.findings (m : MentalElement) : List (Branch String) :=
  [⟨"stgb-15-16-intentional", [intentSource, unknownCircumstanceSource], m.act.subject,
     "Der Täter handelt vorsätzlich", m.intentional, none⟩,
   ⟨"stgb-15-16-negligence", [intentSource, negligenceUnaffectedSource], m.act.subject,
     "Eine Strafbarkeit wegen fahrlässiger Begehung kommt in Betracht", m.negligenceLiability, none⟩]

def MentalElement.milderFindings (m : MentalElement) : List (Branch String) :=
  m.findings ++
  [⟨"stgb-16-2-milder-law", [milderLawSource], m.act.subject,
     "Wegen vorsätzlicher Begehung kann nur nach dem milderen Gesetz bestraft werden", m.cappedToMilderLaw, none⟩]

def MistakeOfLaw.findings (m : MistakeOfLaw) : List (Branch String) :=
  [⟨"stgb-17-without-guilt", [unavoidableMistakeSource], m.act.subject,
     "Der Täter handelt wegen unvermeidbaren Verbotsirrtums ohne Schuld", m.withoutGuilt, none⟩,
   ⟨"stgb-17-mitigation", [avoidableMistakeSource], m.act.subject,
     "Die Strafe kann nach § 49 Abs. 1 gemildert werden", m.mitigationAvailable, none⟩]

def AggravatedConsequence.findings (c : AggravatedConsequence) : List (Branch String) :=
  [⟨"stgb-18-aggravated", [aggravatedConsequenceSource], c.act.subject,
     "Die schwerere Strafe für die besondere Tatfolge trifft den Täter", c.aggravatedPenalty, none⟩]

def Capacity.findings (c : Capacity) : List (Branch String) :=
  [⟨"stgb-19-child", [childSource], c.act.subject, "Der Täter ist als Kind schuldunfähig", c.child, none⟩,
   ⟨"stgb-20-without-guilt", [incapacitySource], c.act.subject,
     "Der Täter handelt wegen einer seelischen Störung ohne Schuld", c.withoutGuiltByDisorder, none⟩,
   ⟨"stgb-21-mitigation", [diminishedSource], c.act.subject,
     "Die Strafe kann wegen erheblich verminderter Schuldfähigkeit nach § 49 Abs. 1 gemildert werden",
     c.mitigationForDiminished, none⟩]

namespace Examples

private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : PlainDate :=
  PlainDate.ofYearMonthDayClip y m d

def hunter : MentalElement :=
  ⟨⟨"Schuss auf eine Person im Gebüsch","Karl Brandt"⟩,.yes,.yes,.yes,.yes,.no⟩

def umbrella : MentalElement :=
  { hunter with act := ⟨"Mitnahme eines fremden Schirms","Karl Brandt"⟩,
                negligenceExpresslyPunishable := .no }

def milder : MentalElement :=
  { hunter with act := ⟨"Wegnahme in der Annahme eines geringeren Delikts","Karl Brandt"⟩,
                unknownCircumstance := .no, negligent := .no, imaginedMilderOffence := .yes }

def advisedImport : MistakeOfLaw := ⟨⟨"Einfuhr nach falscher Behördenauskunft","Nora Kim"⟩,.yes,.no⟩

def fatalAssault : AggravatedConsequence := ⟨⟨"Körperverletzung mit Todesfolge","Tim Hahn"⟩,.yes,.yes⟩

/-- Geburtstag 1. März 2012: vierzehn Jahre alt mit Beginn des 1. März 2026. -/
def boy : Capacity := ⟨⟨"Sachbeschädigung","Ben Lutz"⟩, day 2026 2 28, some (day 2012 3 1), .no, .no, .no⟩

def boyOnBirthday : Capacity := { boy with actDate := day 2026 3 1 }

def psychosis : Capacity :=
  ⟨⟨"Angriff im akuten Wahn","Eva Moll"⟩, day 2026 6 1, some (day 1990 5 5), .yes, .yes, .unknown⟩

def drunk : Capacity :=
  { psychosis with act := ⟨"Schlägerei mit erheblicher Alkoholisierung","Eva Moll"⟩,
                   incapable := .no, substantiallyDiminished := .yes }

theorem unknown_circumstance_excludes_intent_but_not_negligence :
    hunter.intentional.established false ∧ hunter.negligenceLiability.established ∧
    ({ hunter with unknownCircumstance := .no } : MentalElement).intentional.established := by decide

theorem negligence_is_punishable_only_where_expressly_provided :
    umbrella.intentional.established false ∧ umbrella.negligenceLiability.established false := by decide

theorem imagined_milder_offence_caps_intentional_liability :
    milder.intentional.established ∧ milder.cappedToMilderLaw.established ∧
    hunter.cappedToMilderLaw.established false := by decide

theorem unavoidable_mistake_of_law_excludes_guilt_avoidable_allows_mitigation :
    let avoidable : MistakeOfLaw := { advisedImport with avoidable := .yes }
    advisedImport.withoutGuilt.established ∧ advisedImport.mitigationAvailable.established false ∧
    avoidable.withoutGuilt.established false ∧ avoidable.mitigationAvailable.established := by decide

theorem open_avoidability_leaves_both_results_open :
    let open_ : MistakeOfLaw := { advisedImport with avoidable := .unknown }
    !open_.withoutGuilt.established ∧ !open_.withoutGuilt.established false ∧
    !open_.mitigationAvailable.established ∧ !open_.mitigationAvailable.established false := by decide

theorem aggravated_penalty_requires_negligence_as_to_the_consequence :
    fatalAssault.aggravatedPenalty.established ∧
    ({ fatalAssault with atLeastNegligent := .no } : AggravatedConsequence).aggravatedPenalty.established false := by decide

theorem fourteenth_birthday_ends_childhood_incapacity :
    boy.child.established ∧ boyOnBirthday.child.established false := by decide

theorem leap_day_birthday_reaches_fourteen_on_the_first_of_march :
    let leap : Capacity := { boy with birthday := some (day 2012 2 29) }
    leap.child.established ∧ ({ leap with actDate := day 2026 3 1 } : Capacity).child.established false := by decide

theorem missing_birthday_leaves_age_open :
    let open_ : Capacity := { boy with birthday := none }
    !open_.child.established ∧ !open_.child.established false := by decide

theorem full_incapacity_excludes_guilt_and_displaces_mitigation :
    psychosis.withoutGuiltByDisorder.established ∧ psychosis.mitigationForDiminished.established false := by decide

theorem diminished_capacity_allows_mitigation_without_excluding_guilt :
    drunk.withoutGuiltByDisorder.established false ∧ drunk.mitigationForDiminished.established ∧
    ({ drunk with disorder := .no } : Capacity).mitigationForDiminished.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Tatbestand, Rechtswidrigkeit und die Bemessung einer gemilderten Strafe sind nicht Teil des Pakets."]⟩

def cases : List PackageCase := [
  demo "16-hunter" "Ein Jäger hält eine Person im Gebüsch für ein Wildschwein; fahrlässige Tötung ist strafbar."
    hunter.milderFindings,
  demo "15-negligence-not-punishable" "Der Täter hält einen fremden Schirm für seinen eigenen; fahrlässige Zueignung ist nicht strafbar."
    umbrella.findings,
  demo "16-2-milder-law" "Der Täter nimmt irrig Umstände an, die nur ein milderes Delikt verwirklichen würden."
    milder.milderFindings,
  demo "17-unavoidable" "Der Täter verlässt sich auf eine falsche Auskunft der zuständigen Behörde."
    advisedImport.findings,
  demo "17-avoidable" "Der Täter hätte das Verbot durch eine einfache Nachfrage erkennen können."
    (MistakeOfLaw.findings { advisedImport with avoidable := .yes }),
  demo "17-avoidability-open" "Ob der Täter den Irrtum vermeiden konnte, ist nicht festgestellt."
    (MistakeOfLaw.findings { advisedImport with avoidable := .unknown }),
  demo "18-negligent-death" "Der Tod des Opfers war für den Täter vorhersehbar."
    fatalAssault.findings,
  demo "18-unforeseeable-death" "Der Tod beruht auf einer für niemanden erkennbaren Vorerkrankung."
    (AggravatedConsequence.findings { fatalAssault with atLeastNegligent := .no }),
  demo "19-day-before-birthday" "Die Tat geschieht am Tag vor dem vierzehnten Geburtstag."
    boy.findings,
  demo "19-on-birthday" "Die Tat geschieht am vierzehnten Geburtstag."
    boyOnBirthday.findings,
  demo "19-birthday-unknown" "Das Geburtsdatum des Täters ist nicht festgestellt."
    (Capacity.findings { boy with birthday := none }),
  demo "20-psychosis" "Die Täterin kann im akuten Wahn das Unrecht der Tat nicht einsehen."
    psychosis.findings,
  demo "21-diminished" "Die Steuerungsfähigkeit der Täterin ist durch Alkohol erheblich vermindert, aber nicht aufgehoben."
    drunk.findings
]

end Examples

def package : Package :=
  ⟨"intent-mistake-and-culpability","Vorsatz, Irrtum und Schuldfähigkeit nach §§ 15–21 StGB",Examples.cases⟩

end GermanLegalLean.StGB.IntentMistakeAndCulpability
