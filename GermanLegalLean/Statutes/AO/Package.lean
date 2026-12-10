import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.AO

open BGB

def domicile (hasDwelling retainsAndUses : Evidence) : Guard :=
  .conj (.fact "Die Person hat am geprüften Ort eine Wohnung inne" hasDwelling ["AO-8"])
    (.fact "Die Umstände lassen auf Beibehaltung und Benutzung schließen" retainsAndUses ["AO-8"])

def ordinaryStay (present moreThanTemporary : Evidence) : Guard :=
  .conj (.fact "Die Person hält sich am geprüften Ort oder im Gebiet auf" present ["AO-9-S1"])
    (.fact "Die Umstände lassen auf ein nicht nur vorübergehendes Verweilen schließen"
      moreThanTemporary ["AO-9-S1"])

/-- Festgestellte Dauer des geprüften Zeitraums in vollen Kalendermonaten.
    Der Rest unterscheidet den letzten Tag der Frist vom nächsten Tag.
    Die kalendarische Ermittlung aus den konkreten Daten ist Fallprämisse. -/
structure StayDuration where
  wholeMonths : Nat
  furtherDays : Bool
  deriving Repr

def StayDuration.exceeds (d : StayDuration) (months : Nat) : Bool :=
  decide (months < d.wholeMonths) || (d.wholeMonths == months && d.furtherDays)

theorem StayDuration.exceeds_iff (d : StayDuration) (months : Nat) :
    d.exceeds months = true ↔ months < d.wholeMonths ∨
      (months = d.wholeMonths ∧ d.furtherDays = true) := by
  simp [StayDuration.exceeds, eq_comm (a := d.wholeMonths) (b := months)]

/-- Die Prüfung betrifft eine konkrete Aufenthaltsspanne. Bei getrennten Aufenthalten
    ist die Dauer jedes in Betracht kommenden Einzelaufenthalts gesondert zu prüfen. -/
inductive Continuity where
  | uninterrupted | onlyShortBreaks | separateStays | unknown | disputed
  deriving Repr

def Continuity.evidence : Continuity → Evidence
  | .uninterrupted | .onlyShortBreaks => .yes
  | .separateStays => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure Stay where
  present : Evidence := .unknown
  moreThanTemporary : Evidence := .unknown
  inTerritory : Evidence := .unknown
  continuity : Continuity := .unknown
  duration : Option StayDuration := none
  exclusivelyPrivate : Evidence := .unknown
  deriving Repr

private def exceedsGuard (duration : Option StayDuration) (months : Nat) (source : String) : Guard :=
  let label := s!"Der Aufenthalt dauert länger als {months} Kalendermonate"
  match duration with
  | some d => .check label (d.exceeds months)
  | none => .fact label .unknown [source]

def privateException (s : Stay) : Guard :=
  .conj (.fact "Ausschließlich Besuchs-, Erholungs-, Kur- oder ähnliche private Zwecke"
      s.exclusivelyPrivate ["AO-9-S3"])
    (.neg (exceedsGuard s.duration 12 "AO-9-S3"))

def deemedFromStart (s : Stay) : Guard :=
  .all [.fact "Aufenthalt im Geltungsbereich der AO" s.inTerritory ["AO-9-S2"],
    .fact "Zeitlich zusammenhängender Aufenthalt unter Außerachtlassung kurzfristiger Unterbrechungen"
      s.continuity.evidence ["AO-9-S2-UNTERBRECHUNG"],
    exceedsGuard s.duration 6 "AO-9-S2", .neg (privateException s)]

theorem domicile_iff (housing use : Evidence) :
    (domicile housing use).established = true ↔ housing = .yes ∧ use = .yes := by
  simp [domicile, Guard.established, Guard.fact]

theorem ordinaryStay_iff (present circumstances : Evidence) :
    (ordinaryStay present circumstances).established = true ↔
      present = .yes ∧ circumstances = .yes := by
  simp [ordinaryStay, Guard.established, Guard.fact]

theorem privateException_iff (s : Stay) (d : StayDuration) (hd : s.duration = some d) :
    (privateException s).established = true ↔
      s.exclusivelyPrivate = .yes ∧ d.exceeds 12 = false := by
  cases h : d.exceeds 12 <;>
    simp [privateException, exceedsGuard, hd, h, Guard.established, Guard.fact, Guard.check]

/-- Bei bekannter Dauer werden sowohl die strikte Sechsmonatsgrenze als auch
    die ausdrücklich widerlegte Privatausnahme verlangt. Bei mehr als einem Jahr
    genügt die Dauer, um die Ausnahme auch bei ungeklärtem Zweck auszuschließen. -/
theorem deemedFromStart_iff (s : Stay) (d : StayDuration) (hd : s.duration = some d) :
    (deemedFromStart s).established = true ↔
      s.inTerritory = .yes ∧ s.continuity.evidence = .yes ∧ d.exceeds 6 = true ∧
        (s.exclusivelyPrivate = .no ∨ d.exceeds 12 = true) := by
  cases h6 : d.exceeds 6 <;> cases h12 : d.exceeds 12 <;>
    simp [deemedFromStart, privateException, exceedsGuard, hd, h6, h12, Guard.all,
      Guard.established, Guard.fact, Guard.check]

theorem shortBreaks_do_not_change_deeming (s : Stay) :
    (deemedFromStart {s with continuity := .onlyShortBreaks}).established =
      (deemedFromStart {s with continuity := .uninterrupted}).established := rfl

private def dwellingCase (id description : String) (housing use : Evidence) : PackageCase :=
  { id, description, findings := [
      ⟨"ao-wohnsitz", ["AO-8"], "Geprüfte Wohnung", "Wohnsitz an diesem Ort",
        domicile housing use, none⟩] }

private def stayCase (id description : String) (s : Stay) : PackageCase :=
  { id, description, findings := [
      ⟨"ao-aufenthalt-umstaende", ["AO-9-S1"], "Geprüfter Ort oder Gebiet",
        "Gewöhnlicher Aufenthalt nach den Umständen", ordinaryStay s.present s.moreThanTemporary, none⟩,
      ⟨"ao-aufenthalt-von-beginn", ["AO-9-S2", "AO-9-S2-UNTERBRECHUNG", "AO-9-S3"],
        "Geprüfte Aufenthaltsspanne", "Gewöhnlicher Aufenthalt im Geltungsbereich von Beginn an",
        deemedFromStart s, none⟩,
      ⟨"ao-privatausnahme", ["AO-9-S3"], "Geprüfte Aufenthaltsspanne",
        "Die Ausnahme für private Aufenthalte schließt die Regel des Satzes 2 aus",
        privateException s, none⟩] }

private def workStay : Stay :=
  { present := .yes, moreThanTemporary := .no, inTerritory := .yes,
    continuity := .uninterrupted, duration := some ⟨6, true⟩, exclusivelyPrivate := .no }

def package : Package :=
  { id := "ao", title := "AO §§ 8 und 9 – Wohnsitz und gewöhnlicher Aufenthalt", cases := [
      dwellingCase "ao-wohnung" "Innegehabte Wohnung, auf Dauer zur eigenen Nutzung beibehalten." .yes .yes,
      dwellingCase "ao-keine-wohnung" "Die Person hat an diesem Ort keine Wohnung inne." .no .unknown,
      dwellingCase "ao-wohnung-offen" "Bei innegehabter Wohnung ist die weitere Nutzung ungeklärt." .yes .unknown,
      stayCase "ao-sechs-monate" "Dienstaufenthalt von genau sechs Monaten."
        {workStay with duration := some ⟨6, false⟩},
      stayCase "ao-kurz-unterbrochen" "Sechs Monate und ein Tag mit nur kurzfristiger Unterbrechung."
        {workStay with continuity := .onlyShortBreaks},
      stayCase "ao-getrennte-aufenthalte" "Zwei getrennte Dienstaufenthalte, nur die Gesamtspanne überschreitet sechs Monate."
        {workStay with continuity := .separateStays},
      stayCase "ao-besuch-ein-jahr" "Genau ein Jahr zu Besuch. Die Umstände belegen eigenständig einen gewöhnlichen Aufenthalt."
        {workStay with duration := some ⟨12, false⟩, exclusivelyPrivate := .yes, moreThanTemporary := .yes},
      stayCase "ao-besuch-ueber-ein-jahr" "Privatbesuch von einem Jahr und einem Tag."
        {workStay with duration := some ⟨12, true⟩, exclusivelyPrivate := .yes},
      stayCase "ao-zweck-offen" "Nach gut sechs Monaten bleibt der ausschließliche private Zweck offen."
        {workStay with exclusivelyPrivate := .unknown},
      stayCase "ao-ausland" "Siebenmonatiger dienstlicher Aufenthalt außerhalb des Geltungsbereichs."
        {workStay with inTerritory := .no, duration := some ⟨7, false⟩},
      stayCase "ao-dauer-offen" "Die Umstände belegen einen gewöhnlichen Aufenthalt, die Dauer steht noch nicht fest."
        {workStay with duration := none, moreThanTemporary := .yes}] }

end GermanLegalLean.AO
