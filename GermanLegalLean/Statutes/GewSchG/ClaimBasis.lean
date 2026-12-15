import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GewSchG.ClaimBasis

open BGB (Branch Package PackageCase)

abbrev injurySource := "gewschg.1.1.intentional-unlawful-injury"
abbrev courtMeasuresSource := "gewschg.1.1.court-measures-on-application"
abbrev limitedSource := "gewschg.1.1.orders-should-be-limited-extendable"
abbrev threatSource := "gewschg.1.2.unlawful-threat"
abbrev entrySource := "gewschg.1.2.unlawful-intentional-entry"
abbrev stalkingSource := "gewschg.1.2.unreasonable-stalking"
abbrev legitimateSource := "gewschg.1.2.legitimate-interests-no-unreasonable-harassment"
abbrev incapacitySource := "gewschg.1.3.incapacity-self-induced-by-intoxicants"

structure Facts where
  injured : String := ""
  perpetrator : String := ""
  timeLimited : Bool := false
  intentionalInjury : Evidence := .unknown
  unlawfulInjury : Evidence := .unknown
  applicationByInjured : Evidence := .unknown
  furtherInjuryAversionRequired : Evidence := .unknown
  unlawfulThreat : Evidence := .unknown
  unlawfulIntentionalEntry : Evidence := .unknown
  unlawfulIntentionalUnreasonableStalking : Evidence := .unknown
  stalkingAgainstExpressWill : Evidence := .unknown
  repeatedStalking : Evidence := .unknown
  remoteCommunicationPursuit : Evidence := .unknown
  legitimateInterestsServed : Evidence := .unknown
  incapacitatedIllness : Evidence := .unknown
  selfInducedByDrinkOrSimilar : Evidence := .unknown
  deriving Repr

def Facts.named (f : Facts) : Guard :=
  .check "Verletzte Person und handelnde Person sind bezeichnet und verschieden"
    (!f.injured.isEmpty && !f.perpetrator.isEmpty && f.injured != f.perpetrator)

/-- Antrag der verletzten Person (§ 1 Abs. 1 Satz 1 Halbsatz 2). -/
def Facts.application (f : Facts) : Guard :=
  .fact "Die verletzte Person hat die Maßnahmen beantragt" f.applicationByInjured [courtMeasuresSource]

def Facts.injuryClaim (f : Facts) : Guard := .all [
  f.named,
  .fact "Die Person hat vorsätzlich den Körper, die Gesundheit, die Freiheit oder die sexuelle Selbstbestimmung einer anderen Person verletzt"
    f.intentionalInjury [injurySource],
  .fact "Die Verletzung war widerrechtlich" f.unlawfulInjury [injurySource],
  f.application,
  .fact "Die Maßnahmen sind zur Abwendung weiterer Verletzungen erforderlich"
    f.furtherInjuryAversionRequired [courtMeasuresSource]]

def Facts.limitedClaim (f : Facts) : Guard := .all [
  f.injuryClaim,
  .check "Die Anordnung ist befristet" f.timeLimited]

def Facts.threatClaim (f : Facts) : Guard := .all [
  f.named,
  .fact "Eine Person hat einer anderen mit einer Verletzung des Lebens, des Körpers, der Gesundheit, der Freiheit oder der sexuellen Selbstbestimmung widerrechtlich gedroht"
    f.unlawfulThreat [threatSource],
  f.application]

def Facts.entryClaim (f : Facts) : Guard := .all [
  f.named,
  .fact "Eine Person ist widerrechtlich und vorsätzlich in die Wohnung einer anderen Person oder deren befriedetes Besitztum eingedrungen"
    f.unlawfulIntentionalEntry [entrySource],
  f.application]

/-- Nachstellungs-Verhalten nach § 1 Abs. 2 Satz 1 Nr. 2 Buchstabe b:
    gegen den ausdrücklich erklärten Willen wiederholtes Nachstellen
    oder Verfolgen unter Verwendung von Fernkommunikationsmitteln. -/
def Facts.stalkingConduct (f : Facts) : Guard := .all [
  f.named,
  .fact "Eine Person belästigt eine andere Person widerrechtlich und vorsätzlich dadurch, dass sie ihr nachstellt oder sie verfolgt"
    f.unlawfulIntentionalUnreasonableStalking [stalkingSource],
  .any [
    .all [
      .fact "Die Person stellt der anderen gegen ihren ausdrücklich erklärten Willen wiederholt nach"
        f.stalkingAgainstExpressWill [stalkingSource],
      .fact "Die Person stellt der anderen wiederholt nach" f.repeatedStalking [stalkingSource]],
    .fact "Die Person verfolgt die andere unter Verwendung von Fernkommunikationsmitteln"
      f.remoteCommunicationPursuit [stalkingSource]]]

def Facts.stalkingClaim (f : Facts) : Guard := .all [
  f.stalkingConduct,
  f.application,
  .deny (.fact "Die Handlung dient der Wahrnehmung berechtigter Interessen"
    f.legitimateInterestsServed [legitimateSource])]

def Facts.noUnreasonableHarassment (f : Facts) : Guard := .all [
  f.stalkingConduct,
  .fact "Die Handlung dient der Wahrnehmung berechtigter Interessen"
    f.legitimateInterestsServed [legitimateSource]]

def Facts.incapacityClaim (f : Facts) : Guard := .all [
  f.named,
  .fact "Die Person hat vorsätzlich den Körper, die Gesundheit, die Freiheit oder die sexuelle Selbstbestimmung einer anderen Person verletzt"
    f.intentionalInjury [injurySource],
  .fact "Die Verletzung war widerrechtlich" f.unlawfulInjury [injurySource],
  f.application,
  .fact "Die Tat wurde in einem die freie Willensbestimmung ausschließenden Zustand krankhafter Störung der Geistestätigkeit begangen"
    f.incapacitatedIllness [incapacitySource],
  .fact "Die Person hat sich durch geistige Getränke oder ähnliche Mittel vorübergehend in diesen Zustand versetzt"
    f.selfInducedByDrinkOrSimilar [incapacitySource]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"gewschg-1-injury-measures", [injurySource, courtMeasuresSource], f.injured,
     "Das Gericht trifft auf Antrag der verletzten Person die zur Abwendung weiterer Verletzungen erforderlichen Maßnahmen.",
     f.injuryClaim, none⟩,
   ⟨"gewschg-1-limited-extendable", [injurySource, courtMeasuresSource, limitedSource], f.injured,
     "Die Anordnung soll befristet werden; die Frist kann verlängert werden.", f.limitedClaim, none⟩,
   ⟨"gewschg-1-threat-measures", [courtMeasuresSource, threatSource], f.injured,
     "Absatz 1 gilt entsprechend: Das Gericht trifft auf Antrag der verletzten Person die erforderlichen Maßnahmen.",
     f.threatClaim, none⟩,
   ⟨"gewschg-1-entry-measures", [courtMeasuresSource, entrySource], f.injured,
     "Absatz 1 gilt entsprechend: Das Gericht trifft auf Antrag der verletzten Person die erforderlichen Maßnahmen.",
     f.entryClaim, none⟩,
   ⟨"gewschg-1-stalking-measures", [courtMeasuresSource, stalkingSource, legitimateSource], f.injured,
     "Absatz 1 gilt entsprechend: Das Gericht trifft auf Antrag der verletzten Person die erforderlichen Maßnahmen.",
     f.stalkingClaim, none⟩,
   ⟨"gewschg-1-no-unreasonable-harassment", [stalkingSource, legitimateSource], f.injured,
     "Keine unzumutbare Belästigung, weil die Handlung der Wahrnehmung berechtigter Interessen dient.",
     f.noUnreasonableHarassment, none⟩,
   ⟨"gewschg-1-incapacity-measures", [injurySource, courtMeasuresSource, incapacitySource], f.injured,
     "Das Gericht kann die Maßnahmen nach Absatz 1 auch dann anordnen, wenn die Tat in einem die freie Willensbestimmung ausschließenden Zustand krankhafter Störung der Geistestätigkeit begangen wurde, in den sich die Person durch geistige Getränke oder ähnliche Mittel vorübergehend versetzt hat.",
     f.incapacityClaim, none⟩]

namespace Examples

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def base : Facts := {
  injured := "Lena Berger"
  perpetrator := "Jonas Weber"
  timeLimited := true
  intentionalInjury := .yes
  unlawfulInjury := .yes
  applicationByInjured := .yes
  furtherInjuryAversionRequired := .yes
  unlawfulThreat := .no
  unlawfulIntentionalEntry := .no
  unlawfulIntentionalUnreasonableStalking := .no
  stalkingAgainstExpressWill := .no
  repeatedStalking := .no
  remoteCommunicationPursuit := .no
  legitimateInterestsServed := .no
  incapacitatedIllness := .no
  selfInducedByDrinkOrSimilar := .no }

private def injuryFacts : Facts := base

private def threatFacts : Facts := { base with intentionalInjury := .no, unlawfulInjury := .no, furtherInjuryAversionRequired := .no, unlawfulThreat := .yes }

private def entryFacts : Facts := { base with intentionalInjury := .no, unlawfulInjury := .no, furtherInjuryAversionRequired := .no, unlawfulIntentionalEntry := .yes }

private def stalkingFacts : Facts := { base with intentionalInjury := .no, unlawfulInjury := .no, furtherInjuryAversionRequired := .no, unlawfulIntentionalUnreasonableStalking := .yes, stalkingAgainstExpressWill := .yes, repeatedStalking := .yes }

private def legitimateStalkingFacts : Facts :=
  { stalkingFacts with legitimateInterestsServed := .yes }

private def incapacityFacts : Facts :=
  { base with incapacitatedIllness := .yes, selfInducedByDrinkOrSimilar := .yes }

private def noApplicationFacts : Facts :=
  { injuryFacts with applicationByInjured := .no }

private def openThreatFacts : Facts :=
  { threatFacts with unlawfulThreat := .unknown }

theorem injury_measures_supported_and_refuted_without_application :
    injuryFacts.injuryClaim.established ∧
    ({ injuryFacts with intentionalInjury := .no } : Facts).injuryClaim.established false ∧
    noApplicationFacts.injuryClaim.established false ∧
    openGuard ({ injuryFacts with intentionalInjury := .unknown } : Facts).injuryClaim = true := by decide

theorem orders_should_be_limited_and_extendable :
    injuryFacts.limitedClaim.established ∧
    ({ injuryFacts with timeLimited := false } : Facts).limitedClaim.established false ∧
    noApplicationFacts.limitedClaim.established false := by decide

theorem threat_measures_supported_open_and_refuted :
    threatFacts.threatClaim.established ∧
    ({ threatFacts with unlawfulThreat := .no } : Facts).threatClaim.established false ∧
    openGuard openThreatFacts.threatClaim = true ∧
    openThreatFacts.findings.any (fun b => b.id == "gewschg-1-threat-measures" &&
      !b.supported && !b.guard.established false) := by decide

theorem entry_measures_supported_and_refuted :
    entryFacts.entryClaim.established ∧
    ({ entryFacts with unlawfulIntentionalEntry := .no } : Facts).entryClaim.established false ∧
    ({ entryFacts with applicationByInjured := .no } : Facts).entryClaim.established false := by decide

theorem stalking_measures_supported_without_legitimate_interests :
    stalkingFacts.stalkingClaim.established ∧
    ({ stalkingFacts with legitimateInterestsServed := .yes } : Facts).stalkingClaim.established false ∧
    ({ stalkingFacts with repeatedStalking := .no, remoteCommunicationPursuit := .no } : Facts).stalkingClaim.established false ∧
    ({ stalkingFacts with stalkingAgainstExpressWill := .no, repeatedStalking := .no, remoteCommunicationPursuit := .yes } : Facts).stalkingClaim.established := by decide

theorem legitimate_interests_no_unreasonable_harassment :
    legitimateStalkingFacts.noUnreasonableHarassment.established ∧
    legitimateStalkingFacts.stalkingClaim.established false ∧
    stalkingFacts.noUnreasonableHarassment.established false := by decide

theorem incapacity_self_induced_measures_may_be_ordered :
    incapacityFacts.incapacityClaim.established ∧
    ({ incapacityFacts with selfInducedByDrinkOrSimilar := .no } : Facts).incapacityClaim.established false ∧
    openGuard ({ incapacityFacts with incapacitatedIllness := .unknown } : Facts).incapacityClaim = true := by decide

theorem findings_support_the_modeled_branches :
    injuryFacts.findings.any (fun b => b.id == "gewschg-1-injury-measures" && b.supported) ∧
    injuryFacts.findings.any (fun b => b.id == "gewschg-1-limited-extendable" && b.supported) ∧
    threatFacts.findings.any (fun b => b.id == "gewschg-1-threat-measures" && b.supported) ∧
    entryFacts.findings.any (fun b => b.id == "gewschg-1-entry-measures" && b.supported) ∧
    stalkingFacts.findings.any (fun b => b.id == "gewschg-1-stalking-measures" && b.supported) ∧
    legitimateStalkingFacts.findings.any (fun b => b.id == "gewschg-1-no-unreasonable-harassment" && b.supported) ∧
    incapacityFacts.findings.any (fun b => b.id == "gewschg-1-incapacity-measures" && b.supported) := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  { id := "gewschg-" ++ id
    description := description
    findings := f.findings
    issues := ["Die tatsächlichen Feststellungen zu Tat, Rechtsgut, Widerrechtlichkeit, Vorsatz und Erforderlichkeit sind Eingaben."] }

def cases : List PackageCase := [
  demo "1-injury" "Vorsätzliche widerrechtliche Verletzung mit Antrag der verletzten Person; die Maßnahmen sind zur Abwendung weiterer Verletzungen erforderlich und die Anordnung ist befristet." injuryFacts,
  demo "1-threat" "Widerrechtliche Drohung mit einer Verletzung des Lebens, des Körpers, der Gesundheit, der Freiheit oder der sexuellen Selbstbestimmung; Antrag der verletzten Person." threatFacts,
  demo "1-entry" "Widerrechtliches und vorsätzliches Eindringen in Wohnung oder befriedetes Besitztum; Antrag der verletzten Person." entryFacts,
  demo "1-stalking" "Unzumutbare Belästigung durch wiederholtes Nachstellen gegen den ausdrücklich erklärten Willen; berechtigte Interessen dienen der Handlung nicht." stalkingFacts,
  demo "1-stalking-legitimate-interests" "Die Handlung dient der Wahrnehmung berechtigter Interessen; eine unzumutbare Belästigung liegt nicht vor." legitimateStalkingFacts,
  demo "1-incapacity" "Die Tat wurde in einem die freie Willensbestimmung ausschließenden Zustand krankhafter Störung der Geistestätigkeit begangen, in den sich die Person durch geistige Getränke oder ähnliche Mittel vorübergehend versetzt hat." incapacityFacts,
  demo "1-injury-no-application" "Die verletzte Person hat keine Maßnahmen beantragt." noApplicationFacts,
  demo "1-threat-open" "Ob die widerrechtliche Drohung erfolgte, ist ungeklärt." openThreatFacts
]

end Examples

def package : Package := ⟨"claim-basis", "Anspruchsgrundlagen: Verletzung, Drohung, Eindringen, Nachstellung und selbst herbeigeführte Schuldunfähigkeit (§ 1 GewSchG)", Examples.cases⟩

end GermanLegalLean.GewSchG.ClaimBasis
