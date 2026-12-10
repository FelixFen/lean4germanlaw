import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.FailureToReport

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev mainSource := "stgb.138.1.1.failure-to-report-listed-offence"
abbrev homicideSource := "stgb.138.1.1.5.homicide-genocide-crimes"
abbrev robberySource := "stgb.138.1.1.7.robbery-extortion"
abbrev terrorSource := "stgb.138.2.1.terrorist-offences"
abbrev recklessSource := "stgb.138.3.1.reckless-omission"
abbrev waiveSource := "stgb.139.1.1.waive-if-not-attempted"
abbrev clergySource := "stgb.139.2.1.clergy-confidence"
abbrev relativeSource := "stgb.139.3.1.relative-exempt-after-effort"
abbrev murderExceptionSource := "stgb.139.3.1.1.murder-exception"
abbrev professionSource := "stgb.139.3.2.professional-confidence"
abbrev assistantSource := "stgb.139.3.3.assistants-confidence"
abbrev preventSource := "stgb.139.4.1.prevention-otherwise"
abbrev noHelpSource := "stgb.139.4.2.prevention-without-help"

def abs1Range : Range := { maxMonths := 60, fineMaxRates := some 360 }
def abs3Range : Range := { maxMonths := 12, fineMaxRates := some 360 }

/-- Die Katalogtat und ihre Merkmale sind Eingaben; die Tatbestände der geplanten Tat werden nicht geprüft. -/
structure Report where
  actor : String
  /-- Vorsatz hinsichtlich der Nichtanzeige (Abs. 1, 2). -/
  intent : Evidence := .yes
  /-- Der Täter erfährt von dem Vorhaben oder der Ausführung glaubhaft. -/
  learned : Evidence := .yes
  /-- Die Kenntnis kommt zu einer Zeit, zu der Ausführung oder Erfolg noch abgewendet werden kann. -/
  timely : Evidence := .yes
  /-- Anzeige bei der Behörde (Abs. 2: unverzüglich) oder beim Bedrohten (Abs. 1: rechtzeitig) ist erstattet. -/
  reported : Evidence := .no
  /-- Abs. 3: Die Anzeige unterbleibt leichtfertig. -/
  reckless : Evidence := .no
  /-- Nr. 2: Hochverrat. -/
  nr2HighTreason : Evidence := .no
  /-- Nr. 3: Landesverrat oder Gefährdung der äußeren Sicherheit. -/
  nr3Treason : Evidence := .no
  /-- Nr. 4: Geld- oder Wertpapierfälschung, Zahlungskartenfälschung. -/
  nr4Counterfeiting : Evidence := .no
  /-- Nr. 5: Mord oder Totschlag (§§ 211, 212). -/
  nr5Homicide : Evidence := .no
  /-- Nr. 5: Völkermord, Verbrechen gegen die Menschlichkeit, Kriegsverbrechen, Aggression. -/
  nr5Crimes : Evidence := .no
  /-- Nr. 6: Straftat gegen die persönliche Freiheit. -/
  nr6Liberty : Evidence := .no
  /-- Nr. 7: Raub oder räuberische Erpressung. -/
  nr7Robbery : Evidence := .no
  /-- Nr. 8: gemeingefährliche Straftat. -/
  nr8Danger : Evidence := .no
  /-- Abs. 2 Nr. 1: Straftat nach § 89a. -/
  terrorPreparation : Evidence := .no
  /-- Abs. 2 Nr. 2: Straftat nach § 129a. -/
  terrorOrganisation : Evidence := .no
  /-- § 139 Abs. 1: Die Tat ist versucht worden. -/
  attempted : Evidence := .no
  /-- § 139 Abs. 2: Geistlicher, dem die Tat in seiner Eigenschaft als Seelsorger anvertraut wurde. -/
  clergyConfided : Evidence := .no
  /-- § 139 Abs. 3 Satz 1: Die Anzeige wäre gegen einen Angehörigen zu erstatten. -/
  relative : Evidence := .no
  /-- Der Täter bemüht sich ernsthaft, den Täter abzuhalten oder den Erfolg abzuwenden. -/
  seriousEffort : Evidence := .no
  /-- § 139 Abs. 3 Nr. 2: Völkermord, Verbrechen gegen die Menschlichkeit oder Kriegsverbrechen in den dort genannten Fällen. -/
  crimesException : Evidence := .no
  /-- § 139 Abs. 3 Nr. 3: Menschenraub, Geiselnahme oder Angriff auf den Luft- und Seeverkehr durch eine terroristische Vereinigung. -/
  terrorException : Evidence := .no
  /-- § 139 Abs. 3 Satz 2: Rechtsanwalt, Verteidiger, Arzt oder Psychotherapeut, dem die Tat in dieser Eigenschaft anvertraut wurde. -/
  professionalConfided : Evidence := .no
  /-- § 139 Abs. 3 Satz 3: berufsmäßiger Gehilfe oder Auszubildender, dem die Tat beruflich bekannt wurde. -/
  assistantInformed : Evidence := .no
  /-- § 139 Abs. 4 Satz 1: Der Täter wendet Ausführung oder Erfolg anders als durch Anzeige ab. -/
  preventedOtherwise : Evidence := .no
  /-- § 139 Abs. 4 Satz 2: Ausführung oder Erfolg unterbleibt ohne Zutun des Verpflichteten. -/
  preventedWithoutHelp : Evidence := .no
  deriving Repr

def Report.catalogue (r : Report) : Guard := .any [
  .fact "Hochverrat (Nr. 2)" r.nr2HighTreason [mainSource],
  .fact "Landesverrat oder Gefährdung der äußeren Sicherheit (Nr. 3)" r.nr3Treason [mainSource],
  .fact "Geld- oder Wertpapierfälschung (Nr. 4)" r.nr4Counterfeiting [mainSource],
  .fact "Mord oder Totschlag (Nr. 5)" r.nr5Homicide [homicideSource],
  .fact "Völkermord, Verbrechen gegen die Menschlichkeit, Kriegsverbrechen oder Aggression (Nr. 5)" r.nr5Crimes [homicideSource],
  .fact "Straftat gegen die persönliche Freiheit (Nr. 6)" r.nr6Liberty [mainSource],
  .fact "Raub oder räuberische Erpressung (Nr. 7)" r.nr7Robbery [robberySource],
  .fact "Gemeingefährliche Straftat (Nr. 8)" r.nr8Danger [mainSource]]

def Report.terror (r : Report) : Guard := .any [
  .fact "Straftat nach § 89a (Abs. 2 Nr. 1)" r.terrorPreparation [terrorSource],
  .fact "Straftat nach § 129a (Abs. 2 Nr. 2)" r.terrorOrganisation [terrorSource]]

def Report.knowledge (r : Report) (s : String) : Guard := .all [
  .fact "Der Täter erfährt von dem Vorhaben oder der Ausführung glaubhaft" r.learned [s],
  .fact "Die Ausführung oder der Erfolg kann noch abgewendet werden" r.timely [s],
  .deny (.fact "Die Anzeige ist rechtzeitig erstattet" r.reported [s])]

def Report.offence1 (r : Report) : Guard := .all [
  .fact "Vorsatz" r.intent [mainSource], r.catalogue, r.knowledge mainSource]

def Report.offence2 (r : Report) : Guard := .all [
  .fact "Vorsatz" r.intent [terrorSource], r.terror, r.knowledge terrorSource]

def Report.offence3 (r : Report) : Guard := .all [
  .deny (.fact "Vorsatz" r.intent [recklessSource]),
  .fact "Die Anzeige unterbleibt leichtfertig" r.reckless [recklessSource],
  .any [r.catalogue, r.terror], r.knowledge recklessSource]

/-- § 139 Abs. 3 Nr. 1 bis 3: Ausnahmen, in denen Angehörige und Berufsträger nicht frei werden. -/
def Report.excepted (r : Report) : Guard := .any [
  .fact "Mord oder Totschlag (Nr. 1)" r.nr5Homicide [murderExceptionSource],
  .fact "Völkermord, Verbrechen gegen die Menschlichkeit oder Kriegsverbrechen (Nr. 2)" r.crimesException [murderExceptionSource],
  .fact "Menschenraub, Geiselnahme oder Luft- und Seeverkehr durch terroristische Vereinigung (Nr. 3)" r.terrorException [murderExceptionSource]]

def Report.clergyExempt (r : Report) : Guard :=
  .fact "Dem Geistlichen ist die Tat als Seelsorger anvertraut" r.clergyConfided [clergySource]

def Report.relativeExempt (r : Report) : Guard := .all [
  .fact "Die Anzeige wäre gegen einen Angehörigen zu erstatten" r.relative [relativeSource],
  .fact "Ernsthaftes Bemühen, abzuhalten oder den Erfolg abzuwenden" r.seriousEffort [relativeSource],
  .deny r.excepted]

def Report.professionalExempt (r : Report) : Guard := .all [
  .fact "Dem Berufsgeheimnisträger ist die Tat in dieser Eigenschaft anvertraut" r.professionalConfided [professionSource],
  .deny r.excepted]

def Report.assistantExempt (r : Report) : Guard := .all [
  .fact "Dem Gehilfen ist die Tat beruflich bekannt geworden" r.assistantInformed [assistantSource],
  .deny r.excepted]

def Report.preventionExempt (r : Report) : Guard := .any [
  .fact "Ausführung oder Erfolg wird anders als durch Anzeige abgewendet" r.preventedOtherwise [preventSource],
  .all [.fact "Ausführung oder Erfolg unterbleibt ohne Zutun" r.preventedWithoutHelp [noHelpSource],
        .fact "Ernsthaftes Bemühen, den Erfolg abzuwenden" r.seriousEffort [noHelpSource]]]

def Report.exempt (r : Report) : Guard := .any [
  r.clergyExempt, r.relativeExempt, r.professionalExempt, r.assistantExempt, r.preventionExempt]

def Report.abs1 (r : Report) : Guard := .all [r.offence1, .deny r.exempt]
def Report.abs2 (r : Report) : Guard := .all [r.offence2, .deny r.exempt]
def Report.abs3 (r : Report) : Guard := .all [r.offence3, .deny r.exempt]

/-- § 139 Abs. 1: Absehen von Strafe ist möglich, wenn die Tat nicht versucht wurde. -/
def Report.waivable (r : Report) : Guard := .all [
  .any [r.abs1, r.abs2, r.abs3],
  .deny (.fact "Die Tat ist versucht worden" r.attempted [waiveSource])]

def Report.findings (r : Report) : List (Branch String) :=
  [⟨"stgb-138-1", [mainSource, homicideSource, robberySource], r.actor,
     s!"Nichtanzeige einer geplanten Katalogtat: {abs1Range.text}", r.abs1, none⟩,
   ⟨"stgb-138-1-homicide", [homicideSource, mainSource], r.actor,
     "Nichtanzeige eines geplanten Mordes oder Totschlags", .all [r.abs1, .fact "Mord oder Totschlag" r.nr5Homicide [homicideSource]], none⟩,
   ⟨"stgb-138-1-robbery", [robberySource, mainSource], r.actor,
     "Nichtanzeige eines geplanten Raubes oder einer räuberischen Erpressung", .all [r.abs1, .fact "Raub oder räuberische Erpressung" r.nr7Robbery [robberySource]], none⟩,
   ⟨"stgb-138-2", [terrorSource], r.actor,
     s!"Nichtanzeige einer geplanten Tat nach § 89a oder § 129a: {abs1Range.text}", r.abs2, none⟩,
   ⟨"stgb-138-3", [recklessSource], r.actor,
     s!"Leichtfertige Nichtanzeige: {abs3Range.text}", r.abs3, none⟩,
   ⟨"stgb-139-1-waive", [waiveSource, mainSource], r.actor,
     "Absehen von Strafe nach § 139 Abs. 1 ist möglich", r.waivable, none⟩,
   ⟨"stgb-139-2-clergy", [clergySource], r.actor,
     "Keine Anzeigepflicht des Geistlichen für Anvertrautes", r.clergyExempt, none⟩,
   ⟨"stgb-139-3-relative", [relativeSource, murderExceptionSource], r.actor,
     "Straffrei: Angehöriger angezeigt hätte werden müssen, Bemühen ernsthaft, keine Ausnahme", r.relativeExempt, none⟩,
   ⟨"stgb-139-3-excepted", [murderExceptionSource, relativeSource], r.actor,
     "Straffreiheit entfällt: Ausnahmetat nach § 139 Abs. 3 Nr. 1 bis 3",
     .all [.fact "Die Anzeige wäre gegen einen Angehörigen zu erstatten" r.relative [relativeSource], r.excepted], none⟩,
   ⟨"stgb-139-3-professional", [professionSource, murderExceptionSource], r.actor,
     "Keine Anzeigepflicht des Berufsgeheimnisträgers für Anvertrautes", r.professionalExempt, none⟩,
   ⟨"stgb-139-3-assistant", [assistantSource, murderExceptionSource], r.actor,
     "Keine Mitteilungspflicht des berufsmäßigen Gehilfen", r.assistantExempt, none⟩,
   ⟨"stgb-139-4-prevented", [preventSource], r.actor,
     "Straffrei: Tat auf andere Weise als durch Anzeige abgewendet",
     .fact "Ausführung oder Erfolg wird anders als durch Anzeige abgewendet" r.preventedOtherwise [preventSource], none⟩,
   ⟨"stgb-139-4-no-help", [noHelpSource], r.actor,
     "Straffrei: Tat unterbleibt ohne Zutun, ernsthaftes Bemühen genügt",
     .all [.fact "Ausführung oder Erfolg unterbleibt ohne Zutun" r.preventedWithoutHelp [noHelpSource],
           .fact "Ernsthaftes Bemühen, den Erfolg abzuwenden" r.seriousEffort [noHelpSource]], none⟩]

namespace Examples

def base : Report := { actor := "Mitwisser Anton" }
def homicidePlot : Report := { base with nr5Homicide := .yes }
def robberyPlot : Report := { base with nr7Robbery := .yes }
def terrorPlot : Report := { base with terrorOrganisation := .yes }

theorem catalogue_membership_makes_138_abs1_apply_and_unlisted_plans_do_not :
    homicidePlot.abs1.established ∧ robberyPlot.abs1.established ∧
    ({ base with nr8Danger := .yes } : Report).abs1.established ∧
    ({ base with nr2HighTreason := .yes } : Report).abs1.established ∧
    base.abs1.established false ∧
    abs1Range.maxMonths = 60 := by decide

theorem knowledge_too_late_or_timely_report_excludes_138 :
    ({ homicidePlot with timely := .no } : Report).abs1.established false ∧
    ({ homicidePlot with reported := .yes } : Report).abs1.established false ∧
    ({ homicidePlot with learned := .no } : Report).abs1.established false ∧
    ({ homicidePlot with intent := .no } : Report).abs1.established false := by decide

theorem recklessness_replaces_intent_and_lowers_the_range :
    ({ robberyPlot with intent := .no, reckless := .yes } : Report).abs3.established ∧
    ({ robberyPlot with intent := .no, reckless := .yes } : Report).abs1.established false ∧
    ({ robberyPlot with reckless := .yes } : Report).abs3.established false ∧
    ({ robberyPlot with intent := .no } : Report).abs3.established false ∧
    abs3Range.maxMonths = 12 ∧ abs3Range.maxMonths < abs1Range.maxMonths := by decide

theorem terrorist_offences_follow_abs_2_and_not_the_catalogue :
    terrorPlot.abs2.established ∧ terrorPlot.abs1.established false ∧
    ({ base with terrorPreparation := .yes } : Report).abs2.established ∧
    ({ terrorPlot with timely := .no } : Report).abs2.established false ∧
    ({ terrorPlot with reported := .yes } : Report).abs2.established false := by decide

theorem absehen_von_strafe_needs_a_punishable_omission_and_no_attempt :
    homicidePlot.waivable.established ∧
    ({ homicidePlot with attempted := .yes } : Report).waivable.established false ∧
    base.waivable.established false ∧
    ({ homicidePlot with reported := .yes } : Report).waivable.established false := by decide

theorem relatives_are_exempt_after_effort_except_for_homicide_and_listed_exceptions :
    ({ robberyPlot with relative := .yes, seriousEffort := .yes } : Report).abs1.established false ∧
    ({ homicidePlot with relative := .yes, seriousEffort := .yes } : Report).abs1.established ∧
    ({ robberyPlot with relative := .yes, seriousEffort := .yes, terrorException := .yes } : Report).abs1.established ∧
    ({ robberyPlot with relative := .yes, seriousEffort := .yes, crimesException := .yes } : Report).abs1.established ∧
    ({ robberyPlot with relative := .yes } : Report).abs1.established ∧
    ({ robberyPlot with seriousEffort := .yes } : Report).abs1.established := by decide

theorem confidence_of_clergy_professions_and_assistants :
    ({ homicidePlot with clergyConfided := .yes } : Report).abs1.established false ∧
    ({ robberyPlot with professionalConfided := .yes } : Report).abs1.established false ∧
    ({ homicidePlot with professionalConfided := .yes } : Report).abs1.established ∧
    ({ robberyPlot with assistantInformed := .yes } : Report).abs1.established false ∧
    ({ homicidePlot with assistantInformed := .yes } : Report).abs1.established := by decide

theorem prevention_by_other_means_or_without_help_with_effort_is_exempt :
    ({ homicidePlot with preventedOtherwise := .yes } : Report).abs1.established false ∧
    ({ homicidePlot with preventedWithoutHelp := .yes, seriousEffort := .yes } : Report).abs1.established false ∧
    ({ homicidePlot with preventedWithoutHelp := .yes } : Report).abs1.established ∧
    ({ homicidePlot with seriousEffort := .yes } : Report).abs1.established := by decide

private def demo (id description : String) (r : Report) : PackageCase :=
  ⟨"stgb-" ++ id, description, r.findings, none, [],
    ["Katalogtat, Kenntnis, Zeitpunkt, Anzeige, Angehörigen- und Berufseigenschaft sowie Bemühen sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "138-1-homicide" "Anton erfährt von einem geplanten Mord, solange er noch zu verhindern ist, und zeigt nichts an." homicidePlot,
  demo "138-1-robbery" "Anton erfährt von einem geplanten Raubüberfall und schweigt." robberyPlot,
  demo "138-1-arson" "Anton erfährt von einer geplanten Brandstiftung an einem bewohnten Haus und schweigt." { base with nr8Danger := .yes },
  demo "138-1-too-late" "Anton erfährt vom Mord erst, als die Tat vollendet und nicht mehr abzuwenden ist." { homicidePlot with timely := .no },
  demo "138-1-reported" "Anton erstattet rechtzeitig Anzeige bei der Polizei." { homicidePlot with reported := .yes },
  demo "138-1-unlisted" "Anton erfährt von einem geplanten Ladendiebstahl, der nicht im Katalog steht." base,
  demo "138-2-terror" "Anton erfährt vom Vorhaben einer terroristischen Vereinigung und zeigt es nicht unverzüglich an." terrorPlot,
  demo "138-3-reckless" "Anton ignoriert grob unachtsam alle Hinweise auf einen geplanten Raub und zeigt nichts an." { robberyPlot with intent := .no, reckless := .yes },
  demo "139-1-not-attempted" "Der geplante Mord wird nicht einmal versucht; von Strafe kann abgesehen werden." homicidePlot,
  demo "139-1-attempted" "Der Mord wird versucht; Absehen von Strafe nach Abs. 1 scheidet aus." { homicidePlot with attempted := .yes },
  demo "139-2-clergy" "Dem Pfarrer wurde der Mordplan in der Seelsorge anvertraut." { homicidePlot with clergyConfided := .yes },
  demo "139-3-relative-robbery" "Antons Bruder plant einen Raub; Anton redet ihm ernsthaft ins Gewissen und schweigt." { robberyPlot with relative := .yes, seriousEffort := .yes },
  demo "139-3-relative-murder" "Antons Bruder plant einen Mord; die Ausnahme nach Abs. 3 Nr. 1 greift trotz Bemühens." { homicidePlot with relative := .yes, seriousEffort := .yes },
  demo "139-3-relative-no-effort" "Antons Bruder plant einen Raub; Anton unternimmt nichts." { robberyPlot with relative := .yes },
  demo "139-3-lawyer" "Der Rechtsanwalt erfährt vom Raubplan seines Mandanten im Mandat." { robberyPlot with professionalConfided := .yes },
  demo "139-3-assistant" "Die Praxishelferin erfährt beruflich vom Raubplan eines Patienten." { robberyPlot with assistantInformed := .yes },
  demo "139-4-prevented" "Anton verhindert den Raub, indem er das Opfer warnt und das Tatwerkzeug versteckt." { robberyPlot with preventedOtherwise := .yes },
  demo "139-4-no-help-effort" "Der Mord unterbleibt von selbst; Anton hatte sich ernsthaft um Abwendung bemüht." { homicidePlot with preventedWithoutHelp := .yes, seriousEffort := .yes },
  demo "139-4-no-help-no-effort" "Der Mord unterbleibt von selbst; Anton hatte sich nicht bemüht." { homicidePlot with preventedWithoutHelp := .yes }
]

end Examples

def package : Package := ⟨"failure-to-report", "Nichtanzeige geplanter Straftaten und Straflosigkeit nach §§ 138, 139 StGB", Examples.cases⟩

end GermanLegalLean.StGB.FailureToReport
