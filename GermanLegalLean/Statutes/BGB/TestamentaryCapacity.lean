import GermanLegalLean.Statutes.BGB.TestamentaryDesignations

namespace GermanLegalLean.BGB.TestamentaryCapacity

open InheritanceAcceptance (Observed)
open TestamentaryDesignations (Evaluation Will)

abbrev minimumAgeSource := "bgb.2229.1.1.minor-testamentary-capacity-from-completed-sixteenth-year"
abbrev consentSource := "bgb.2229.2.1.no-consent-by-minors-legal-representative"
abbrev impairmentSource := "bgb.2229.4.1.no-capacity-if-covered-impairment-prevents-insight-or-conduct"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject outcome : String) (sources : List String) (g : Guard) (t : Tick) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then some t else none⟩

inductive MentalCause where
  | pathologicalMentalDisorder (established : Evidence)
  | mentalWeakness (established : Evidence)
  | impairedConsciousness (established : Evidence)
  | noCoveredCauseAfterReview | unknown | disputed
  deriving Repr

def MentalCause.covered : MentalCause → Guard
  | .pathologicalMentalDisorder e => fact impairmentSource "Eine krankhafte Störung der Geistestätigkeit ist festgestellt" e
  | .mentalWeakness e => fact impairmentSource "Geistesschwäche im Sinne der Testierfähigkeitsvorschrift ist festgestellt" e
  | .impairedConsciousness e => fact impairmentSource "Eine Bewusstseinsstörung im Sinne der Testierfähigkeitsvorschrift ist festgestellt" e
  | .noCoveredCauseAfterReview =>
    fact impairmentSource "Ein gesetzlich erfasster Grund für das Fehlen der Testierfähigkeit ist festgestellt" .no
  | .unknown => gap impairmentSource "Ein gesetzlich erfasster Grund einer möglichen Testierunfähigkeit ist geprüft"
  | .disputed => fact impairmentSource "Der gesetzlich erfasste Grund einer möglichen Testierunfähigkeit ist streitig" .disputed

structure CognitiveAssessment where
  cause : MentalCause := .unknown
  cannotUnderstandTheSignificance : Evidence := .unknown
  inabilityToUnderstandFollowsFromThisCause : Evidence := .unknown
  cannotActAccordingToThatInsight : Evidence := .unknown
  inabilityToActFollowsFromThisCause : Evidence := .unknown
  deriving Repr

def CognitiveAssessment.withoutRequiredAbility (m : CognitiveAssessment) : Guard := .all [m.cause.covered,
  .any [
    .all [fact impairmentSource "Die Bedeutung genau dieser letztwilligen Erklärung kann nicht eingesehen werden"
        m.cannotUnderstandTheSignificance,
      fact impairmentSource "Das fehlende Verständnis beruht auf dem bezeichneten erfassten Zustand"
        m.inabilityToUnderstandFollowsFromThisCause],
    .all [fact impairmentSource "Die Person kann hinsichtlich dieser Erklärung nicht nach der Einsicht handeln"
        m.cannotActAccordingToThatInsight,
      fact impairmentSource "Die fehlende Steuerungsfähigkeit beruht auf dem bezeichneten erfassten Zustand"
        m.inabilityToActFollowsFromThisCause]]]

structure Assessment where
  testament : String
  testator : String
  atExecution : Tick
  completedAge : Option Nat
  cognition : CognitiveAssessment := {}
  deriving Repr

def Assessment.bound (a : Assessment) (w : Will) (source : String) : Guard := .all [
  w.guard [source],
  .check "Alter und Erkenntnisbefund sind gerade dieser Person und Verfügung zugeordnet"
    (a.testament == w.id && a.testator == w.testator && a.atExecution ≤ w.review.asOf),
  match w.executed.time with
  | some t => .check "Testierfähigkeit wird für den belegten Zeitpunkt der Erklärung geprüft" (t == a.atExecution)
  | none => gap source "Errichtung und ihr Zeitpunkt sind dem Befund zur Testierfähigkeit zugeordnet"]

private def age (a : Assessment) (source description : String) (predicate : Nat → Bool) : Guard :=
  match a.completedAge with
  | some n => fact source s!"{description} · festgestelltes vollendetes Lebensalter {n}"
      (if predicate n then .yes else .no)
  | none => gap source "Vollendetes Lebensalter zur Errichtung ist rechtlich festgestellt"

def Assessment.ageAllows (a : Assessment) (w : Will) : Guard := .all [a.bound w minimumAgeSource,
  age a minimumAgeSource "Das sechzehnte Lebensjahr ist bei der Errichtung vollendet" (16 ≤ ·)]

def Assessment.ageBars (a : Assessment) (w : Will) : Guard := .all [a.bound w minimumAgeSource,
  age a minimumAgeSource "Das sechzehnte Lebensjahr ist bei der Errichtung noch nicht vollendet" (· < 16)]

def Assessment.isMinor (a : Assessment) (w : Will) : Guard := .all [a.bound w consentSource,
  age a consentSource "Der Testierende ist bei der Errichtung minderjährig" (· < 18)]

def Assessment.consentUnnecessary (a : Assessment) (w : Will) : Guard := a.isMinor w

def Assessment.mentalExclusion (a : Assessment) (w : Will) : Guard :=
  .all [a.bound w impairmentSource,a.cognition.withoutRequiredAbility]

def Assessment.mayMakeWill (a : Assessment) (w : Will) : Guard := .all [
  a.ageAllows w,a.bound w impairmentSource,.deny a.cognition.withoutRequiredAbility]

def Assessment.findings (a : Assessment) (w : Will) : List (Branch String) := [
  emit "2229-age-of-sixteen-allows-the-testamentary-capacity-check-to-proceed" w.id
    "Die Testierfähigkeit ist nach dem festgestellten Alter für die bezeichnete Errichtung eröffnet."
    [minimumAgeSource] (a.ageAllows w) a.atExecution,
  emit "2229-age-under-sixteen-bars-making-the-will" w.id
    "Wegen des festgestellten Alters unter sechzehn Jahren kann die Person das Testament zu diesem Zeitpunkt nicht errichten."
    [minimumAgeSource] (a.ageBars w) a.atExecution,
  emit "2229-minor-needs-no-consent-of-the-legal-representative-to-make-a-will" w.id
    "Für die Errichtung des Testaments besteht keine Zustimmungsvoraussetzung des gesetzlichen Vertreters."
    [consentSource] (a.consentUnnecessary w) a.atExecution,
  emit "2229-covered-inability-at-the-act-excludes-testamentary-capacity" w.id
    "Der Testierende konnte bei der Erklärung aus dem festgestellten gesetzlichen Grund die Bedeutung nicht einsehen oder nicht nach der Einsicht handeln."
    [impairmentSource] (a.mentalExclusion w) a.atExecution,
  emit "2229-assessed-testamentary-capacity-for-the-specific-act" w.id
    "Nach den festgestellten Alters- und Einsichtsbefunden besteht bei der konkreten Erklärung Testierfähigkeit."
    [minimumAgeSource,impairmentSource] (a.mayMakeWill w) a.atExecution]

namespace Examples

private def will : Will := ⟨⟨"Testamentsakte H20","Errichtung einer letztwilligen Verfügung",550,.yes⟩,
  "Verfügung V42","Alma Senger",Observed.at 320⟩

private def capableMind : CognitiveAssessment := ⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩
private def factsAt (n : Nat) : Assessment := ⟨will.id,will.testator,320,some n,capableMind⟩

private def inabilityToUnderstand : CognitiveAssessment :=
  ⟨.pathologicalMentalDisorder .yes,.yes,.yes,.unknown,.unknown⟩
private def inabilityToAct : CognitiveAssessment :=
  ⟨.mentalWeakness .yes,.no,.no,.yes,.yes⟩
private def momentaryFailure : CognitiveAssessment :=
  ⟨.impairedConsciousness .yes,.yes,.yes,.unknown,.unknown⟩
private def diagnosedAlone : CognitiveAssessment :=
  ⟨.pathologicalMentalDisorder .yes,.unknown,.unknown,.unknown,.unknown⟩
private def diagnosisWithIntactFunctions : CognitiveAssessment :=
  ⟨.pathologicalMentalDisorder .yes,.no,.unknown,.no,.unknown⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 14000
set_option maxHeartbeats 14000000

theorem age_threshold_and_the_minors_consent_question_are_separate :
    ((factsAt 15).ageBars will).established &&
    ((factsAt 15).consentUnnecessary will).established &&
    ((factsAt 15).mayMakeWill will).established false &&
    ((factsAt 16).mayMakeWill will).established &&
    ((factsAt 17).mayMakeWill will).established &&
    ((factsAt 18).mayMakeWill will).established &&
    ((factsAt 18).consentUnnecessary will).established false &&
    openGuard ({factsAt 26 with completedAge := none}.mayMakeWill will) := by decide

theorem the_covered_condition_must_cause_the_inability_to_understand_or_act_at_execution :
    ({factsAt 48 with cognition := inabilityToUnderstand}.mentalExclusion will).established &&
    ({factsAt 48 with cognition := inabilityToAct}.mentalExclusion will).established &&
    ({factsAt 48 with cognition := momentaryFailure}.mentalExclusion will).established &&
    openGuard ({factsAt 48 with cognition := diagnosedAlone}.mentalExclusion will) &&
    ({factsAt 48 with cognition := diagnosisWithIntactFunctions}.mayMakeWill will).established &&
    ({factsAt 48 with cognition := inabilityToUnderstand,atExecution := 321}.mentalExclusion will).established false := by decide

private def row (id description : String) (a : Assessment) : PackageCase :=
  ⟨"TCAP-" ++ id,description,a.findings will,some will.review.asOf,[],
    ["Das Lebensalter ist vollendet und für die Errichtung als rechtlich bestimmter Fallwert vorgegeben. Die Form des Testaments bleibt eigenständig."]⟩

def cases : List PackageCase := [
  row "AGE-15" "Die testierende Person hat das fünfzehnte Lebensjahr vollendet." (factsAt 15),
  row "AGE-16" "Die testierende Person hat bei dieser Errichtung gerade das sechzehnte Lebensjahr vollendet." (factsAt 16),
  row "AGE-17" "Die testierende Person hat das siebzehnte Lebensjahr vollendet." (factsAt 17),
  row "AGE-18" "Die testierende Person ist im Zeitpunkt der Errichtung volljährig." (factsAt 18),
  row "OPEN-AGE" "Das vollendete Lebensalter zur Errichtung ist ungeklärt." {factsAt 18 with completedAge := none},
  row "NO-UNDERSTANDING" "Aufgrund einer krankhaften Störung ist die Einsicht in die Bedeutung dieser Erklärung bei ihrer Abgabe ausgeschlossen."
    {factsAt 48 with cognition := inabilityToUnderstand},
  row "NO-CONTROL" "Eine festgestellte Geistesschwäche hindert die Person daran, nach der vorhandenen Einsicht zu handeln."
    {factsAt 48 with cognition := inabilityToAct},
  row "CONSCIOUSNESS" "Eine vorübergehende Bewusstseinsstörung verhindert bei genau dieser Erklärung das erforderliche Verständnis."
    {factsAt 48 with cognition := momentaryFailure},
  row "DIAGNOSIS-ONLY" "Eine Diagnose ist belegt. Erkenntnis, Steuerung und ihr Zusammenhang mit dem Zustand bleiben ungeklärt."
    {factsAt 48 with cognition := diagnosedAlone},
  row "INTACT" "Eine Diagnose ist belegt. Das Verständnis für die konkrete Erklärung und die Fähigkeit, danach zu handeln, bestehen nachweislich."
    {factsAt 48 with cognition := diagnosisWithIntactFunctions},
  row "OTHER-TIME" "Der Befund zu einer Störung betrifft einen späteren Zeitpunkt und deckt die beurteilte Errichtung nicht ab."
    {factsAt 48 with cognition := inabilityToUnderstand,atExecution := 321}]

end Examples

def package : Package :=
  ⟨"testamentary-capacity","Testierfähigkeit nach § 2229 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryCapacity
