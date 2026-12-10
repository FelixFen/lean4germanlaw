import GermanLegalLean.Statutes.StGB.AttemptAndWithdrawal

namespace GermanLegalLean.StGB.Participation

open BGB (Branch Package PackageCase)
open AttemptAndWithdrawal (Offence)

abbrev perpetratorSource := "stgb.25.1.perpetrator-commits-personally-or-through-another"
abbrev coPerpetratorSource := "stgb.25.2.joint-commission-makes-each-a-perpetrator"
abbrev instigatorSource := "stgb.26.1.intentional-determination-to-intentional-unlawful-act"
abbrev aiderSource := "stgb.27.1.intentional-assistance-to-intentional-unlawful-act"
abbrev aiderPenaltySource := "stgb.27.2.2.aider-penalty-mandatorily-mitigated"
abbrev constitutiveMarksSource := "stgb.28.1.missing-constitutive-personal-marks-mitigate"
abbrev modifyingMarksSource := "stgb.28.2.modifying-personal-marks-apply-only-to-their-bearer"
abbrev ownGuiltSource := "stgb.29.1.each-participant-punished-by-own-guilt"
abbrev attemptedInstigationSource := "stgb.30.1.1.attempted-instigation-to-felony"
abbrev attemptedInstigationMitigationSource := "stgb.30.1.2.attempted-instigation-mandatory-mitigation"
abbrev conspiracySource := "stgb.30.2.readiness-acceptance-or-agreement-to-felony"
abbrev abandonInstigationSource := "stgb.31.1.1.1.abandon-instigation-and-avert-danger"
abbrev abandonReadinessSource := "stgb.31.1.1.2.abandon-plan-after-readiness"
abbrev preventAgreedActSource := "stgb.31.1.1.3.prevent-agreed-act"
abbrev conspiracyEffortSource := "stgb.31.2.earnest-effort-suffices"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## §§ 25–29 Täterschaft und Teilnahme -/

structure Participant where
  person : String
  offence : Offence
  selfCommits : Evidence := .unknown
  throughAnother : Evidence := .unknown
  jointPlan : Evidence := .unknown
  essentialContribution : Evidence := .unknown
  determined : Evidence := .unknown
  assisted : Evidence := .unknown
  ownIntent : Evidence := .unknown
  principalActIntentionalAndUnlawful : Evidence := .unknown
  principalGuilty : Evidence := .unknown
  ownGuilt : Evidence := .unknown
  constitutiveMarkInOffence : Evidence := .unknown
  hasConstitutiveMark : Evidence := .unknown
  modifyingMarkInOffence : Evidence := .unknown
  hasModifyingMark : Evidence := .unknown
  deriving Repr

def Participant.subject (p : Participant) : String := p.person ++ " · " ++ p.offence.name

def Participant.named (p : Participant) : Guard :=
  .check "Beteiligter und Straftat sind bezeichnet" (!p.person.isEmpty && !p.offence.name.isEmpty)

def Participant.coPerpetration (p : Participant) : Guard := .all [
  fact coPerpetratorSource "Die Beteiligten handeln aufgrund eines gemeinsamen Tatplans" p.jointPlan,
  fact coPerpetratorSource "Der Beteiligte leistet einen wesentlichen Tatbeitrag" p.essentialContribution]

def Participant.perpetrator (p : Participant) : Guard := .all [
  p.named,
  .any [
    fact perpetratorSource "Der Beteiligte begeht die Straftat selbst" p.selfCommits,
    fact perpetratorSource "Der Beteiligte begeht die Straftat durch einen anderen als Werkzeug" p.throughAnother,
    p.coPerpetration]]

def Participant.accessory (p : Participant) : Guard := .all [
  p.named,
  .deny p.perpetrator,
  fact instigatorSource "Die Haupttat ist vorsätzlich und rechtswidrig begangen" p.principalActIntentionalAndUnlawful]

def Participant.instigator (p : Participant) : Guard := .all [
  p.accessory,
  fact instigatorSource "Der Beteiligte hat den anderen zu dessen Tat bestimmt" p.determined,
  fact instigatorSource "Der Beteiligte handelt vorsätzlich" p.ownIntent]

def Participant.aider (p : Participant) : Guard := .all [
  p.accessory,
  .deny (fact instigatorSource "Der Beteiligte hat den anderen zu dessen Tat bestimmt" p.determined),
  fact aiderSource "Der Beteiligte hat dem anderen zu dessen Tat Hilfe geleistet" p.assisted,
  fact aiderSource "Der Beteiligte handelt vorsätzlich" p.ownIntent]

def Participant.constitutiveMitigation (p : Participant) : Guard := .all [
  .any [p.instigator, p.aider],
  fact constitutiveMarksSource "Besondere persönliche Merkmale begründen die Strafbarkeit des Täters" p.constitutiveMarkInOffence,
  .deny (fact constitutiveMarksSource "Das Merkmal liegt beim Teilnehmer vor" p.hasConstitutiveMark)]

def Participant.modifyingMarkApplies (p : Participant) : Guard := .all [
  p.named,
  fact modifyingMarksSource "Ein besonderes persönliches Merkmal schärft, mildert oder schließt die Strafe aus" p.modifyingMarkInOffence,
  fact modifyingMarksSource "Das Merkmal liegt bei diesem Beteiligten vor" p.hasModifyingMark]

/-- § 29: die Schuld des Haupttäters (`principalGuilty`) geht in keine Regel ein. -/
def Participant.punishedByOwnGuilt (p : Participant) : Guard := .all [
  .any [p.perpetrator, p.instigator, p.aider],
  fact ownGuiltSource "Der Beteiligte handelt selbst schuldhaft" p.ownGuilt]

/-! ## §§ 30, 31 Versuch der Beteiligung und Rücktritt -/

inductive Preparation where
  | attemptedInstigation | readiness | acceptance | agreement
  deriving BEq, DecidableEq, Repr

structure Conspiracy where
  person : String
  offence : Offence
  kind : Preparation
  conduct : Evidence := .unknown
  grossIgnorance : Evidence := .unknown
  voluntary : Evidence := .unknown
  abandons : Evidence := .unknown
  avertsDanger : Evidence := .unknown
  prevents : Evidence := .unknown
  earnestEffort : Evidence := .unknown
  actOmittedOrIndependent : Evidence := .unknown
  deriving Repr

def Conspiracy.subject (c : Conspiracy) : String := c.person ++ " · " ++ c.offence.name

def Conspiracy.kindLabel : Preparation → String
  | .attemptedInstigation => "Der Beteiligte versucht, einen anderen zu dem Verbrechen oder zur Anstiftung dazu zu bestimmen"
  | .readiness => "Der Beteiligte erklärt sich zu dem Verbrechen oder zur Anstiftung dazu bereit"
  | .acceptance => "Der Beteiligte nimmt das Erbieten eines anderen zu dem Verbrechen an"
  | .agreement => "Der Beteiligte verabredet mit einem anderen das Verbrechen oder die Anstiftung dazu"

def Conspiracy.kindSource : Preparation → String
  | .attemptedInstigation => attemptedInstigationSource
  | _ => conspiracySource

def Conspiracy.punishable (c : Conspiracy) : Guard := .all [
  .check "Der Beteiligte ist bezeichnet" !c.person.isEmpty,
  c.offence.felony,
  fact (Conspiracy.kindSource c.kind) (Conspiracy.kindLabel c.kind) c.conduct]

def Conspiracy.discretionaryDischarge (c : Conspiracy) : Guard := .all [
  c.punishable,
  .check "Es handelt sich um einen Anstiftungsversuch" (c.kind == .attemptedInstigation),
  fact attemptedInstigationSource "Der Beteiligte verkennt aus grobem Unverstand die Untauglichkeit des Versuchs" c.grossIgnorance]

def Conspiracy.ownRoute (c : Conspiracy) : Guard :=
  match c.kind with
  | .attemptedInstigation => .all [
      fact abandonInstigationSource "Der Beteiligte gibt den Versuch auf, den anderen zu bestimmen" c.abandons,
      fact abandonInstigationSource "Der Beteiligte wendet eine etwa bestehende Gefahr ab, dass der andere die Tat begeht"
        c.avertsDanger]
  | .readiness => fact abandonReadinessSource "Der Beteiligte gibt sein Vorhaben auf" c.abandons
  | .acceptance | .agreement => fact preventAgreedActSource "Der Beteiligte verhindert die Tat" c.prevents

def Conspiracy.exempt (c : Conspiracy) : Guard := .all [
  c.punishable,
  fact abandonInstigationSource "Der Beteiligte handelt freiwillig" c.voluntary,
  .any [
    c.ownRoute,
    .all [
      fact conspiracyEffortSource "Die Tat unterbleibt ohne sein Zutun oder wird unabhängig von seinem früheren Verhalten begangen"
        c.actOmittedOrIndependent,
      fact conspiracyEffortSource "Der Beteiligte bemüht sich ernsthaft, die Tat zu verhindern" c.earnestEffort]]]

/-! ## Fallbefunde -/

def Participant.findings (p : Participant) : List (Branch String) :=
  [⟨"stgb-25-perpetrator", [perpetratorSource, coPerpetratorSource], p.subject,
     "Der Beteiligte wird als Täter bestraft", p.perpetrator, none⟩,
   ⟨"stgb-26-instigator", [instigatorSource], p.subject,
     "Der Beteiligte wird als Anstifter gleich einem Täter bestraft", p.instigator, none⟩,
   ⟨"stgb-27-aider", [aiderSource, aiderPenaltySource], p.subject,
     "Der Beteiligte wird als Gehilfe bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern", p.aider, none⟩,
   ⟨"stgb-28-1-mitigation", [constitutiveMarksSource], p.subject,
     "Die Strafe des Teilnehmers ist wegen des fehlenden strafbegründenden Merkmals nach § 49 Abs. 1 zu mildern",
     p.constitutiveMitigation, none⟩,
   ⟨"stgb-28-2-own-mark", [modifyingMarksSource], p.subject,
     "Das strafändernde persönliche Merkmal gilt für diesen Beteiligten", p.modifyingMarkApplies, none⟩,
   ⟨"stgb-29-own-guilt", [ownGuiltSource], p.subject,
     "Der Beteiligte wird ohne Rücksicht auf die Schuld des anderen nach seiner Schuld bestraft",
     p.punishedByOwnGuilt, none⟩]

def Conspiracy.findings (c : Conspiracy) : List (Branch String) :=
  [⟨"stgb-30-punishable", [attemptedInstigationSource, attemptedInstigationMitigationSource, conspiracySource], c.subject,
     "Der Beteiligte wird nach den Vorschriften über den Versuch des Verbrechens bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern",
     c.punishable, none⟩,
   ⟨"stgb-30-1-discharge", [attemptedInstigationSource], c.subject,
     "Nach § 23 Abs. 3 kann das Gericht von Strafe absehen oder sie nach § 49 Abs. 2 mildern",
     c.discretionaryDischarge, none⟩,
   ⟨"stgb-31-exempt", [abandonInstigationSource, abandonReadinessSource, preventAgreedActSource, conspiracyEffortSource],
     c.subject, "Der Beteiligte wird nach § 30 nicht bestraft", c.exempt, none⟩]

namespace Examples

open AttemptAndWithdrawal.Examples (robbery theft manslaughter)

def gunman : Participant :=
  { person := "Ole Frank", offence := robbery, selfCommits := .yes, throughAnother := .no, jointPlan := .yes,
    essentialContribution := .yes, determined := .no, assisted := .no, ownIntent := .yes,
    principalActIntentionalAndUnlawful := .yes, principalGuilty := .yes, ownGuilt := .yes,
    constitutiveMarkInOffence := .no, hasConstitutiveMark := .no, modifyingMarkInOffence := .no, hasModifyingMark := .no }

def lookout : Participant :=
  { gunman with person := "Pia Graf", selfCommits := .no, throughAnother := .no }

def instigator : Participant :=
  { gunman with person := "Max Ober", selfCommits := .no, jointPlan := .no, essentialContribution := .no,
                determined := .yes }

def driver : Participant :=
  { instigator with person := "Sven Rau", determined := .no, assisted := .yes }

def embezzlementAider : Participant :=
  { driver with person := "Kai Lenz", offence := ⟨"Untreue (§ 266 Abs. 1)", 1, true, false, none⟩,
                constitutiveMarkInOffence := .yes, hasConstitutiveMark := .no }

def hiredKiller : Conspiracy :=
  { person := "Dora Wolf", offence := manslaughter, kind := .attemptedInstigation, conduct := .yes,
    grossIgnorance := .no, voluntary := .yes, abandons := .yes, avertsDanger := .yes, prevents := .no,
    earnestEffort := .no, actOmittedOrIndependent := .no }

def gang : Conspiracy :=
  { hiredKiller with person := "Jan Moor", offence := robbery, kind := .agreement, abandons := .yes,
                     avertsDanger := .no, prevents := .no }

theorem each_route_to_perpetration_suffices :
    gunman.perpetrator.established ∧ lookout.perpetrator.established ∧
    ({ lookout with essentialContribution := .no } : Participant).perpetrator.established false := by decide

theorem instigator_and_aider_are_exclusive_accessory_roles :
    instigator.instigator.established ∧ instigator.aider.established false ∧
    driver.aider.established ∧ driver.instigator.established false ∧
    gunman.instigator.established false ∧ gunman.aider.established false := by decide

theorem accessory_liability_needs_an_intentional_unlawful_principal_act :
    ({ instigator with principalActIntentionalAndUnlawful := .no } : Participant).instigator.established false ∧
    ({ driver with principalActIntentionalAndUnlawful := .no } : Participant).aider.established false := by decide

theorem principal_guilt_does_not_matter_own_guilt_does :
    ({ instigator with principalGuilty := .no } : Participant).punishedByOwnGuilt.established ∧
    ({ instigator with ownGuilt := .no } : Participant).punishedByOwnGuilt.established false := by decide

theorem missing_constitutive_mark_mitigates_only_accessories :
    embezzlementAider.constitutiveMitigation.established ∧
    ({ embezzlementAider with hasConstitutiveMark := .yes } : Participant).constitutiveMitigation.established false ∧
    ({ gunman with constitutiveMarkInOffence := .yes } : Participant).constitutiveMitigation.established false := by decide

theorem modifying_mark_applies_only_to_its_bearer :
    ({ driver with modifyingMarkInOffence := .yes, hasModifyingMark := .yes } : Participant).modifyingMarkApplies.established ∧
    ({ driver with modifyingMarkInOffence := .yes } : Participant).modifyingMarkApplies.established false := by decide

theorem preparation_is_punishable_only_for_felonies :
    hiredKiller.punishable.established ∧ gang.punishable.established ∧
    ({ gang with offence := theft } : Conspiracy).punishable.established false := by decide

theorem gross_ignorance_discharge_only_for_attempted_instigation :
    ({ hiredKiller with grossIgnorance := .yes } : Conspiracy).discretionaryDischarge.established ∧
    ({ gang with grossIgnorance := .yes } : Conspiracy).discretionaryDischarge.established false := by decide

theorem each_preparation_has_its_own_withdrawal_route :
    hiredKiller.exempt.established ∧
    ({ hiredKiller with avertsDanger := .no } : Conspiracy).exempt.established false ∧
    gang.exempt.established false ∧
    ({ gang with prevents := .yes } : Conspiracy).exempt.established ∧
    ({ gang with kind := .readiness } : Conspiracy).exempt.established := by decide

theorem earnest_effort_suffices_when_the_act_fails_independently :
    ({ gang with earnestEffort := .yes, actOmittedOrIndependent := .yes } : Conspiracy).exempt.established ∧
    ({ gang with earnestEffort := .yes, actOmittedOrIndependent := .yes, voluntary := .no } : Conspiracy).exempt.established false
    := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Tatplan, Tatbeitrag, Bestimmen, Hilfeleisten, Vorsatz und Freiwilligkeit sind festgestellte Wertungen."]⟩

def cases : List PackageCase := [
  demo "25-gunman" "Der Täter bedroht die Kassiererin selbst mit einer Waffe."
    gunman.findings,
  demo "25-2-lookout" "Die Mittäterin steht nach gemeinsamem Plan Schmiere und ist für das Gelingen wesentlich."
    lookout.findings,
  demo "25-2-minor-role" "Die Beteiligte steht Schmiere, ihr Beitrag ist aber nicht wesentlich."
    (Participant.findings { lookout with essentialContribution := .no }),
  demo "26-instigator" "Der Anstifter überredet einen anderen zum Raub."
    instigator.findings,
  demo "26-no-intentional-principal" "Der Angestiftete handelt ohne Vorsatz."
    (Participant.findings { instigator with principalActIntentionalAndUnlawful := .no }),
  demo "29-guiltless-principal" "Der Angestiftete handelt vorsätzlich und rechtswidrig, aber ohne Schuld."
    (Participant.findings { instigator with principalGuilty := .no }),
  demo "27-driver" "Der Fahrer bringt die Täter zum Tatort."
    driver.findings,
  demo "28-1-embezzlement-aider" "Ein Außenstehender hilft einem Vermögensbetreuer bei der Untreue."
    embezzlementAider.findings,
  demo "28-2-own-mark" "Nur beim Gehilfen liegt ein strafschärfendes persönliches Merkmal vor."
    (Participant.findings { driver with modifyingMarkInOffence := .yes, hasModifyingMark := .yes }),
  demo "30-hired-killer" "Die Täterin versucht, einen Auftragsmörder anzuwerben, und zieht den Auftrag rechtzeitig zurück."
    hiredKiller.findings,
  demo "30-gang-leaves" "Ein Mitglied verabredet einen Raub und erscheint dann einfach nicht."
    gang.findings,
  demo "31-gang-prevents" "Das Mitglied verhindert den verabredeten Raub durch eine Warnung."
    (Conspiracy.findings { gang with prevents := .yes }),
  demo "31-readiness-abandoned" "Ein Beteiligter erklärt sich zu einem Raub bereit und gibt das Vorhaben freiwillig auf."
    (Conspiracy.findings { gang with kind := .readiness }),
  demo "30-theft-agreement" "Die Beteiligten verabreden einen Diebstahl."
    (Conspiracy.findings { gang with offence := theft })
]

end Examples

def package : Package :=
  ⟨"participation","Täterschaft, Teilnahme und Versuch der Beteiligung nach §§ 25–31 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Participation
