import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.LibertyOffences

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev deprivationSource := "stgb.239.1.1.deprivation-of-liberty"
abbrev deprivationAttemptSource := "stgb.239.2.1.attempt-punishable"
abbrev qualifiedSource := "stgb.239.3.1.qualified"
abbrev weekSource := "stgb.239.3.1.1.longer-than-a-week"
abbrev healthSource := "stgb.239.3.1.2.serious-health-damage"
abbrev deathSource := "stgb.239.4.1.death-of-victim"
abbrev deprivationLessSource := "stgb.239.5.1.less-serious-cases"
abbrev coercionSource := "stgb.240.1.1.coercion"
abbrev reprehensibleSource := "stgb.240.2.1.reprehensible"
abbrev coercionAttemptSource := "stgb.240.3.1.attempt-punishable"
abbrev severeSource := "stgb.240.4.1.especially-severe-cases"
abbrev ruleSource := "stgb.240.4.2.rule-examples"
abbrev pregnantSource := "stgb.240.4.2.1.pregnant-abortion"
abbrev officialSource := "stgb.240.4.2.2.official-abuse"
abbrev threatSource := "stgb.241.1.1.threat-of-offence"
abbrev felonyThreatSource := "stgb.241.2.1.threat-of-felony"
abbrev feignedSource := "stgb.241.3.1.feigned-felony"
abbrev publicSource := "stgb.241.4.1.public-commission"

def basicDeprivationRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def qualifiedDeprivationRange : Range := { minMonths := 12, maxMonths := 120 }
def qualifiedDeprivationLessRange : Range := { minMonths := 6, maxMonths := 60 }
/-- § 239 Abs. 4: nicht unter drei Jahren (Höchstmaß 15 Jahre nach § 38 Abs. 2). -/
def deathDeprivationRange : Range := { minMonths := 36 }
def deathDeprivationLessRange : Range := { minMonths := 12, maxMonths := 120 }
def coercionRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
def severeCoercionRange : Range := { minMonths := 6, maxMonths := 60 }
def threatRange : Range := { maxMonths := 12, fineMaxRates := some 360 }
def felonyThreatRange : Range := { maxMonths := 24, fineMaxRates := some 360 }
def publicThreatRange : Range := { maxMonths := 24, fineMaxRates := some 360 }
def publicFelonyThreatRange : Range := { maxMonths := 36, fineMaxRates := some 360 }

/-- Alle drei Straftaten in einem Sachverhalt; Merkmale, die nicht gesetzt sind, gelten als nicht festgestellt. -/
structure Liberty where
  actor : String
  intent : Evidence := .yes
  /-- Die Tat ist vollendet; sonst liegt höchstens ein strafbarer Versuch vor. -/
  completed : Bool := true
  /-- § 239 Abs. 1: Einsperren oder Beraubung der Freiheit auf andere Weise. -/
  deprived : Evidence := .no
  longerThanWeek : Evidence := .no
  healthDamage : Evidence := .no
  deathCaused : Evidence := .no
  lessSevere : Evidence := .no
  /-- § 240 Abs. 1: Gewalt oder Drohung mit einem empfindlichen Übel. -/
  forceOrThreat : Evidence := .no
  /-- Handlung, Duldung oder Unterlassung des Opfers. -/
  compelled : Evidence := .no
  /-- § 240 Abs. 2: Mittel-Zweck-Relation ist verwerflich. -/
  reprehensible : Evidence := .no
  pregnantAbortion : Evidence := .no
  officialAbuse : Evidence := .no
  /-- Die Regelwirkung des besonders schweren Falls ist widerlegt. -/
  ruleRebutted : Evidence := .no
  /-- § 241: Bedrohung eines Menschen mit einer Tat. -/
  threatened : Evidence := .no
  /-- Die Tat richtet sich gegen den Bedrohten oder eine ihm nahestehende Person. -/
  closeTarget : Evidence := .yes
  /-- Abs. 1: Tat gegen sexuelle Selbstbestimmung, körperliche Unversehrtheit, persönliche Freiheit oder Sache von bedeutendem Wert. -/
  listedOffence : Evidence := .no
  felony : Evidence := .no
  feigned : Evidence := .no
  public : Evidence := .no
  deriving Repr

def Liberty.deprivation (l : Liberty) : Guard := .all [
  .fact "Vorsatz" l.intent [deprivationSource],
  .any [.fact "Ein Mensch wird eingesperrt oder auf andere Weise der Freiheit beraubt" l.deprived [deprivationSource],
        .check "Versuch (Abs. 2)" !l.completed]]

def Liberty.qualified3 (l : Liberty) : Guard := .all [
  l.deprivation,
  .check "Die Tat ist vollendet" l.completed,
  .any [.fact "Das Opfer wird länger als eine Woche der Freiheit beraubt (Abs. 3 Nr. 1)" l.longerThanWeek [weekSource],
        .fact "Schwere Gesundheitsschädigung des Opfers (Abs. 3 Nr. 2)" l.healthDamage [healthSource]]]

def Liberty.deathCase (l : Liberty) : Guard := .all [
  l.deprivation,
  .check "Die Tat ist vollendet" l.completed,
  .fact "Der Tod des Opfers wird durch die Tat oder eine während der Tat begangene Handlung verursacht" l.deathCaused [deathSource]]

def Liberty.qualifiedRange (l : Liberty) : Range :=
  if l.lessSevere == .yes then qualifiedDeprivationLessRange else qualifiedDeprivationRange

def Liberty.deathRange (l : Liberty) : Range :=
  if l.lessSevere == .yes then deathDeprivationLessRange else deathDeprivationRange

def Liberty.coercion (l : Liberty) : Guard := .all [
  .fact "Vorsatz" l.intent [coercionSource],
  .fact "Gewalt oder Drohung mit einem empfindlichen Übel" l.forceOrThreat [coercionSource],
  .any [.fact "Das Opfer handelt, duldet oder unterlässt" l.compelled [coercionSource],
        .check "Versuch (Abs. 3)" !l.completed],
  .fact "Gewalt oder Drohung ist zu dem angestrebten Zweck verwerflich (Abs. 2)" l.reprehensible [reprehensibleSource]]

def Liberty.severeCoercion (l : Liberty) : Guard := .all [
  l.coercion,
  .any [.fact "Nötigung einer Schwangeren zum Schwangerschaftsabbruch (Nr. 1)" l.pregnantAbortion [pregnantSource],
        .fact "Missbrauch von Befugnissen oder Stellung als Amtsträger (Nr. 2)" l.officialAbuse [officialSource]],
  .deny (.fact "Die Regelwirkung ist widerlegt" l.ruleRebutted [ruleSource])]

def Liberty.coercionRange (l : Liberty) : Range :=
  if l.pregnantAbortion == .yes || l.officialAbuse == .yes then
    (if l.ruleRebutted == .yes then LibertyOffences.coercionRange else severeCoercionRange)
  else LibertyOffences.coercionRange

/-- Absatz 1: nicht-Verbrechen aus dem Katalog; Verbrechen fallen unter Absatz 2. -/
def Liberty.threat1 (l : Liberty) : Guard := .all [
  .fact "Vorsatz" l.intent [threatSource],
  .fact "Bedrohung mit der Begehung einer Tat" l.threatened [threatSource],
  .fact "Die Tat richtet sich gegen den Bedrohten oder eine ihm nahestehende Person" l.closeTarget [threatSource],
  .fact "Rechtswidrige Tat gegen sexuelle Selbstbestimmung, körperliche Unversehrtheit, persönliche Freiheit oder Sache von bedeutendem Wert" l.listedOffence [threatSource],
  .deny (.fact "Die angedrohte Tat ist ein Verbrechen (dann Absatz 2)" l.felony [threatSource])]

def Liberty.threat2 (l : Liberty) : Guard := .all [
  .fact "Vorsatz" l.intent [felonyThreatSource],
  .fact "Bedrohung mit der Begehung einer Tat" l.threatened [felonyThreatSource],
  .fact "Die Tat richtet sich gegen den Bedrohten oder eine ihm nahestehende Person" l.closeTarget [felonyThreatSource],
  .fact "Die angedrohte Tat ist ein Verbrechen" l.felony [felonyThreatSource]]

def Liberty.threat3 (l : Liberty) : Guard := .all [
  .fact "Wider besseres Wissen wird vorgetäuscht, dass ein Verbrechen bevorstehe" l.feigned [feignedSource],
  .fact "Das Verbrechen richtet sich gegen den Getäuschten oder eine ihm nahestehende Person" l.closeTarget [feignedSource]]

def Liberty.publicThreat (l : Liberty) : Guard := .all [
  .any [l.threat1, l.threat2, l.threat3],
  .fact "Öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts" l.public [publicSource]]

def Liberty.threatRange (l : Liberty) : Range :=
  if l.felony == .yes || l.feigned == .yes then felonyThreatRange else LibertyOffences.threatRange

def Liberty.publicRange (l : Liberty) : Range :=
  if l.felony == .yes || l.feigned == .yes then publicFelonyThreatRange else publicThreatRange

def Liberty.findings (l : Liberty) : List (Branch String) :=
  [⟨"stgb-239-1-deprivation", [deprivationSource, deprivationAttemptSource], l.actor,
     s!"Freiheitsberaubung: {basicDeprivationRange.text}", l.deprivation, none⟩,
   ⟨"stgb-239-3-qualified", [qualifiedSource, weekSource, healthSource, deprivationLessSource], l.actor,
     s!"Freiheitsberaubung nach Absatz 3: {l.qualifiedRange.text}", l.qualified3, none⟩,
   ⟨"stgb-239-4-death", [deathSource, deprivationLessSource], l.actor,
     s!"Freiheitsberaubung mit Todesfolge: {l.deathRange.text}", l.deathCase, none⟩,
   ⟨"stgb-240-1-coercion", [coercionSource, reprehensibleSource, coercionAttemptSource], l.actor,
     s!"Nötigung: {LibertyOffences.coercionRange.text}", l.coercion, none⟩,
   ⟨"stgb-240-4-severe", [severeSource, ruleSource, pregnantSource, officialSource], l.actor,
     s!"Besonders schwerer Fall der Nötigung: {l.coercionRange.text}", l.severeCoercion, none⟩,
   ⟨"stgb-241-1-threat", [threatSource], l.actor,
     s!"Bedrohung mit einer Tat unterhalb eines Verbrechens: {LibertyOffences.threatRange.text}", l.threat1, none⟩,
   ⟨"stgb-241-2-felony-threat", [felonyThreatSource], l.actor,
     s!"Bedrohung mit einem Verbrechen: {felonyThreatRange.text}", l.threat2, none⟩,
   ⟨"stgb-241-3-feigned", [feignedSource], l.actor,
     s!"Vortäuschen eines bevorstehenden Verbrechens: {felonyThreatRange.text}", l.threat3, none⟩,
   ⟨"stgb-241-4-public", [publicSource], l.actor,
     s!"Öffentlich begangene Bedrohung: {l.publicRange.text}", l.publicThreat, none⟩]

namespace Examples

def lockUp : Liberty := { actor := "Karl Brandt", deprived := .yes }
def week : Liberty := { lockUp with longerThanWeek := .yes }
def coerce : Liberty := { actor := "Mia Lenz", forceOrThreat := .yes, compelled := .yes, reprehensible := .yes }
def official : Liberty := { coerce with officialAbuse := .yes }
def beating : Liberty := { actor := "Tom Arnd", threatened := .yes, listedOffence := .yes }
def killing : Liberty := { beating with felony := .yes }

theorem attempt_needs_no_deprivation_but_intent :
    lockUp.deprivation.established ∧
    ({ lockUp with deprived := .no, completed := false } : Liberty).deprivation.established ∧
    ({ lockUp with deprived := .no } : Liberty).deprivation.established false ∧
    ({ lockUp with intent := .no } : Liberty).deprivation.established false := by decide

theorem qualification_needs_week_or_serious_harm_and_completion :
    lockUp.qualified3.established false ∧ week.qualified3.established ∧
    ({ lockUp with healthDamage := .yes } : Liberty).qualified3.established ∧
    ({ week with completed := false } : Liberty).qualified3.established false := by decide

theorem qualified_and_death_ranges :
    week.qualifiedRange = qualifiedDeprivationRange ∧
    ({ week with lessSevere := .yes } : Liberty).qualifiedRange = qualifiedDeprivationLessRange ∧
    ({ lockUp with deathCaused := .yes } : Liberty).deathCase.established ∧
    lockUp.deathCase.established false ∧
    lockUp.deathRange = deathDeprivationRange ∧
    ({ lockUp with lessSevere := .yes } : Liberty).deathRange = deathDeprivationLessRange := by decide

theorem coercion_must_be_reprehensible :
    coerce.coercion.established ∧
    ({ coerce with reprehensible := .no } : Liberty).coercion.established false ∧
    ({ coerce with forceOrThreat := .no } : Liberty).coercion.established false ∧
    ({ coerce with compelled := .no, completed := false } : Liberty).coercion.established ∧
    ({ coerce with compelled := .no } : Liberty).coercion.established false := by decide

theorem severe_coercion_is_a_rebuttable_rule :
    official.severeCoercion.established ∧ official.coercionRange = severeCoercionRange ∧
    coerce.severeCoercion.established false ∧
    ({ official with ruleRebutted := .yes } : Liberty).severeCoercion.established false ∧
    ({ official with ruleRebutted := .yes } : Liberty).coercionRange = LibertyOffences.coercionRange ∧
    ({ official with reprehensible := .no } : Liberty).severeCoercion.established false := by decide

theorem threat_of_felony_is_paragraph_2_other_offences_paragraph_1 :
    beating.threat1.established ∧ beating.threat2.established false ∧
    killing.threat2.established ∧ killing.threat1.established false ∧
    beating.threatRange = LibertyOffences.threatRange ∧ killing.threatRange = felonyThreatRange ∧
    ({ beating with listedOffence := .no } : Liberty).threat1.established false ∧
    ({ beating with closeTarget := .no } : Liberty).threat1.established false := by decide

theorem public_commission_raises_the_range :
    ({ beating with public := .yes } : Liberty).publicThreat.established ∧
    ({ beating with public := .yes } : Liberty).publicRange = publicThreatRange ∧
    ({ killing with public := .yes } : Liberty).publicRange = publicFelonyThreatRange ∧
    beating.publicThreat.established false ∧
    ({ actor := "Eva Rau", feigned := .yes, public := .yes } : Liberty).publicThreat.established := by decide

private def demo (id description : String) (l : Liberty) : PackageCase :=
  ⟨"stgb-" ++ id, description, l.findings, none, [],
    ["Vorsatz, Tatbestandsmerkmale, Verwerflichkeit, Regelwirkung und Qualifikationen sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "239-lock-up" "Der Täter sperrt seinen Mitbewohner einen Nachmittag lang im Keller ein." lockUp,
  demo "239-attempt" "Der Täter will den Mitbewohner einsperren, dieser entkommt, bevor der Schlüssel gedreht ist."
    { lockUp with deprived := .no, completed := false },
  demo "239-no-intent" "Der Hausmeister schließt versehentlich eine Person ein, ohne dies zu bemerken." { lockUp with intent := .no },
  demo "239-week" "Das Opfer wird zehn Tage im Keller festgehalten." week,
  demo "239-week-less-severe" "Das Opfer wird acht Tage festgehalten, aber versorgt und gut behandelt, minder schwerer Fall."
    { week with lessSevere := .yes },
  demo "239-health" "Das Opfer erleidet durch die Gefangenschaft eine schwere Traumafolgestörung."
    { lockUp with healthDamage := .yes },
  demo "239-death" "Das Opfer erstickt im verschlossenen Raum." { lockUp with deathCaused := .yes },
  demo "239-death-less-severe" "Das eingeschlossene Opfer stirbt, weil es entgegen der Absprache keine Hilfe rief, minder schwerer Fall."
    { lockUp with deathCaused := .yes, lessSevere := .yes },
  demo "240-reprehensible" "Der Täter droht, intime Fotos zu veröffentlichen, wenn das Opfer nicht zahlt." coerce,
  demo "240-not-reprehensible" "Die Gläubigerin droht mit Strafanzeige, um eine berechtigte Forderung durchzusetzen; die Drohung ist nicht verwerflich."
    { coerce with reprehensible := .no },
  demo "240-attempt" "Der Täter hält das Opfer fest, dieses lässt sich aber nicht beirren." { coerce with compelled := .no, completed := false },
  demo "240-severe-official" "Ein Polizist droht mit einer Festnahme und lässt sich Geld geben." official,
  demo "240-severe-rebutted" "Ein Amtsträger nötigt unter Missbrauch der Stellung, die Umstände entkräften die Regelwirkung."
    { official with ruleRebutted := .yes },
  demo "240-severe-pregnant" "Der Partner droht der Schwangeren mit Trennung, wenn sie das Kind nicht abtreibt."
    { coerce with pregnantAbortion := .yes },
  demo "241-1-misdemeanor" "Der Täter kündigt an, den Nachbarn zusammenzuschlagen." beating,
  demo "241-1-no-listed-offence" "Der Täter droht, den Nachbarn bei einem Verein zu verleumden." { beating with listedOffence := .no },
  demo "241-2-felony" "Der Täter kündigt an, den Nachbarn umzubringen." killing,
  demo "241-3-feigned" "Der Anrufer behauptet wider besseres Wissen, in der Wohnung des Opfers sei eine Bombe versteckt."
    { actor := "Eva Rau", feigned := .yes },
  demo "241-4-public-misdemeanor" "Der Täter kündigt in einer Versammlung an, einen Kritiker zu schlagen."
    { beating with public := .yes },
  demo "241-4-public-felony" "Der Täter kündigt in einem Netzwerk öffentlich einen Mord an." { killing with public := .yes }
]

end Examples

def package : Package := ⟨"liberty-offences","Freiheitsberaubung, Nötigung und Bedrohung nach §§ 239–241 StGB",Examples.cases⟩

end GermanLegalLean.StGB.LibertyOffences
