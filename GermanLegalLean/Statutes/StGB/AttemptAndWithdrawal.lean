import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.AttemptAndWithdrawal

open BGB (Branch Package PackageCase)

abbrev felonySource := "stgb.12.1.felony-minimum-one-year-imprisonment"
abbrev misdemeanourSource := "stgb.12.2.misdemeanour-lower-minimum-or-fine"
abbrev classificationSource := "stgb.12.3.aggravations-and-mitigations-disregarded"
abbrev attemptSource := "stgb.22.1.attempt-is-immediate-start-according-to-own-conception"
abbrev attemptPunishableSource := "stgb.23.1.felony-attempt-always-misdemeanour-attempt-only-if-provided"
abbrev attemptMitigationSource := "stgb.23.2.attempt-may-be-punished-more-leniently"
abbrev grossIgnoranceSource := "stgb.23.3.gross-ignorance-allows-discharge-or-discretionary-mitigation"
abbrev withdrawalSource := "stgb.24.1.1.voluntary-abandonment-or-prevention"
abbrev effortSource := "stgb.24.1.2.earnest-effort-suffices-if-completion-fails-independently"
abbrev participantsSource := "stgb.24.2.1.participant-must-prevent-completion"
abbrev participantsEffortSource := "stgb.24.2.2.participant-effort-suffices-if-independent"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## § 12 Verbrechen und Vergehen -/

/-- Strafdrohung des Regelstrafrahmens. Sonderstrafrahmen bleiben nach § 12 Abs. 3 außer Betracht. -/
structure Offence where
  name : String
  minimumImprisonmentMonths : Nat
  fineAlternative : Bool := false
  attemptExpresslyPunishable : Bool := false
  specialCaseMinimumMonths : Option Nat := none
  deriving BEq, Repr

def Offence.isFelony (o : Offence) : Bool := !o.fineAlternative && o.minimumImprisonmentMonths ≥ 12

def Offence.felony (o : Offence) : Guard := .all [
  .check "Der Straftatbestand ist bezeichnet" !o.name.isEmpty,
  .check "Der Regelstrafrahmen droht im Mindestmaß Freiheitsstrafe von einem Jahr oder darüber an" o.isFelony]

def Offence.misdemeanour (o : Offence) : Guard := .all [
  .check "Der Straftatbestand ist bezeichnet" !o.name.isEmpty,
  .check "Der Regelstrafrahmen droht ein geringeres Mindestmaß oder Geldstrafe an" !o.isFelony]

/-! ## §§ 22, 23 Versuch -/

structure Attempt where
  actor : String
  offence : Offence
  decision : Evidence := .unknown
  immediateStart : Evidence := .unknown
  completed : Evidence := .unknown
  grossIgnorance : Evidence := .unknown
  deriving Repr

def Attempt.subject (a : Attempt) : String := a.actor ++ " · " ++ a.offence.name

def Attempt.attempted (a : Attempt) : Guard := .all [
  .check "Der Täter ist bezeichnet" !a.actor.isEmpty,
  fact attemptSource "Der Täter hat den Entschluss zur Verwirklichung des Tatbestands gefasst" a.decision,
  fact attemptSource "Der Täter setzt nach seiner Vorstellung von der Tat unmittelbar zur Verwirklichung an" a.immediateStart,
  .deny (fact attemptSource "Die Tat ist vollendet" a.completed)]

def Attempt.punishableByLaw (a : Attempt) : Guard := .any [
  a.offence.felony,
  .check "Das Gesetz bestimmt die Strafbarkeit des Versuchs dieses Vergehens ausdrücklich"
    a.offence.attemptExpresslyPunishable]

def Attempt.punishable (a : Attempt) : Guard := .all [a.attempted, a.punishableByLaw]

def Attempt.discretionaryDischarge (a : Attempt) : Guard := .all [
  a.punishable,
  fact grossIgnoranceSource
    "Der Täter verkennt aus grobem Unverstand, dass der Versuch nach Gegenstand oder Mittel überhaupt nicht zur Vollendung führen konnte"
    a.grossIgnorance]

/-! ## § 24 Rücktritt -/

structure Withdrawal where
  attempt : Attempt
  severalParticipants : Bool := false
  finished : Evidence := .unknown
  abandons : Evidence := .unknown
  prevents : Evidence := .unknown
  earnestEffort : Evidence := .unknown
  notCompletedWithoutContribution : Evidence := .unknown
  committedIndependently : Evidence := .unknown
  voluntary : Evidence := .unknown
  deriving Repr

private def Withdrawal.voluntarily (w : Withdrawal) (source : String) : Guard :=
  fact source "Der Zurücktretende handelt freiwillig" w.voluntary

def Withdrawal.alone (w : Withdrawal) : Guard := .all [
  .check "Der Täter handelt allein" !w.severalParticipants,
  w.attempt.punishable,
  w.voluntarily withdrawalSource,
  .any [
    .all [.deny (fact withdrawalSource "Der Täter hat nach seiner Vorstellung alles zur Vollendung Erforderliche getan" w.finished),
          fact withdrawalSource "Der Täter gibt die weitere Ausführung der Tat auf" w.abandons],
    fact withdrawalSource "Der Täter verhindert die Vollendung" w.prevents,
    .all [fact effortSource "Die Tat wird ohne Zutun des Zurücktretenden nicht vollendet" w.notCompletedWithoutContribution,
          fact effortSource "Der Zurücktretende bemüht sich ernsthaft, die Vollendung zu verhindern" w.earnestEffort]]]

def Withdrawal.participant (w : Withdrawal) : Guard := .all [
  .check "An der Tat sind mehrere beteiligt" w.severalParticipants,
  w.attempt.punishable,
  w.voluntarily participantsSource,
  .any [
    fact participantsSource "Der Beteiligte verhindert die Vollendung" w.prevents,
    .all [
      fact participantsEffortSource "Der Beteiligte bemüht sich ernsthaft, die Vollendung zu verhindern" w.earnestEffort,
      .any [
        fact participantsEffortSource "Die Tat wird ohne sein Zutun nicht vollendet" w.notCompletedWithoutContribution,
        fact participantsEffortSource "Die Tat wird unabhängig von seinem früheren Tatbeitrag begangen" w.committedIndependently]]]]

def Withdrawal.exempt (w : Withdrawal) : Guard := .any [w.alone, w.participant]

/-! ## Fallbefunde -/

def Offence.findings (o : Offence) : List (Branch String) :=
  [⟨"stgb-12-felony", [felonySource, classificationSource], o.name, "Die Tat ist ein Verbrechen", o.felony, none⟩,
   ⟨"stgb-12-misdemeanour", [misdemeanourSource, classificationSource], o.name, "Die Tat ist ein Vergehen",
     o.misdemeanour, none⟩]

def Attempt.findings (a : Attempt) : List (Branch String) :=
  [⟨"stgb-23-punishable", [attemptSource, attemptPunishableSource], a.subject,
     "Der Versuch ist strafbar", a.punishable, none⟩,
   ⟨"stgb-23-optional-mitigation", [attemptMitigationSource], a.subject,
     "Der Versuch kann nach § 49 Abs. 1 milder bestraft werden als die vollendete Tat", a.punishable, none⟩,
   ⟨"stgb-23-3-discharge", [grossIgnoranceSource], a.subject,
     "Das Gericht kann von Strafe absehen oder sie nach § 49 Abs. 2 mildern", a.discretionaryDischarge, none⟩]

def Withdrawal.findings (w : Withdrawal) : List (Branch String) :=
  w.attempt.findings ++
  [⟨"stgb-24-exempt", [withdrawalSource, effortSource, participantsSource, participantsEffortSource], w.attempt.subject,
     "Der Zurücktretende wird wegen Versuchs nicht bestraft", w.exempt, none⟩]

namespace Examples

def robbery : Offence := ⟨"Raub (§ 249 Abs. 1)", 12, false, false, some 6⟩
def theft : Offence := ⟨"Diebstahl (§ 242 Abs. 1)", 1, true, true, none⟩
def trespass : Offence := ⟨"Hausfriedensbruch (§ 123 Abs. 1)", 1, true, false, none⟩
def manslaughter : Offence := ⟨"Totschlag (§ 212 Abs. 1)", 60, false, false, some 12⟩

def theftAttempt : Attempt := ⟨"Lars Vogt", theft, .yes, .yes, .no, .no⟩
def preparation : Attempt := { theftAttempt with immediateStart := .no }
def voodoo : Attempt := ⟨"Rita Haas", manslaughter, .yes, .yes, .no, .yes⟩

def abandoned : Withdrawal :=
  { attempt := theftAttempt, finished := .no, abandons := .yes, prevents := .no,
    earnestEffort := .no, notCompletedWithoutContribution := .no, committedIndependently := .no, voluntary := .yes }

def rescue : Withdrawal :=
  { attempt := ⟨"Rita Haas", manslaughter, .yes, .yes, .no, .no⟩, finished := .yes, abandons := .no,
    prevents := .yes, earnestEffort := .yes, notCompletedWithoutContribution := .no,
    committedIndependently := .no, voluntary := .yes }

def accomplice : Withdrawal :=
  { rescue with attempt := { rescue.attempt with actor := "Udo Kern", offence := robbery },
                severalParticipants := true, finished := .no, abandons := .yes, prevents := .no,
                earnestEffort := .no }

theorem minimum_of_one_year_without_fine_is_a_felony :
    robbery.felony.established ∧ manslaughter.felony.established ∧
    theft.misdemeanour.established ∧ theft.felony.established false := by decide

theorem eleven_months_minimum_is_a_misdemeanour :
    ({ robbery with minimumImprisonmentMonths := 11 } : Offence).misdemeanour.established ∧
    ({ robbery with fineAlternative := true } : Offence).misdemeanour.established := by decide

theorem special_case_ranges_do_not_change_the_classification (o : Offence) (m : Option Nat) :
    ({ o with specialCaseMinimumMonths := m } : Offence).isFelony = o.isFelony := rfl

theorem felony_attempt_is_always_punishable_misdemeanour_attempt_only_if_provided :
    theftAttempt.punishable.established ∧
    ({ theftAttempt with offence := trespass } : Attempt).punishable.established false ∧
    ({ theftAttempt with offence := robbery } : Attempt).punishable.established := by decide

theorem preparation_or_completion_is_no_attempt :
    preparation.punishable.established false ∧
    ({ theftAttempt with completed := .yes } : Attempt).punishable.established false := by decide

theorem gross_ignorance_opens_discharge_only_for_a_punishable_attempt :
    voodoo.discretionaryDischarge.established ∧ theftAttempt.discretionaryDischarge.established false ∧
    ({ voodoo with offence := trespass } : Attempt).discretionaryDischarge.established false := by decide

theorem abandoning_an_unfinished_attempt_exempts :
    abandoned.exempt.established ∧
    ({ abandoned with voluntary := .no } : Withdrawal).exempt.established false := by decide

theorem a_finished_attempt_needs_prevention_or_earnest_effort :
    let finishedOnly : Withdrawal := { abandoned with finished := .yes }
    rescue.exempt.established ∧ finishedOnly.exempt.established false ∧
    ({ finishedOnly with notCompletedWithoutContribution := .yes, earnestEffort := .yes } : Withdrawal).exempt.established
    := by decide

theorem a_participant_cannot_withdraw_by_merely_abandoning :
    accomplice.exempt.established false ∧
    ({ accomplice with prevents := .yes } : Withdrawal).exempt.established ∧
    ({ accomplice with earnestEffort := .yes, committedIndependently := .yes } : Withdrawal).exempt.established
    := by decide

theorem open_voluntariness_leaves_withdrawal_open :
    let open_ : Withdrawal := { abandoned with voluntary := .unknown }
    !open_.exempt.established ∧ !open_.exempt.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Tatentschluss, unmittelbares Ansetzen, Abschluss des Versuchs und Freiwilligkeit sind festgestellte Wertungen."]⟩

def cases : List PackageCase := [
  demo "12-robbery" "Raub ist im Regelstrafrahmen mit Freiheitsstrafe nicht unter einem Jahr bedroht; der minder schwere Fall bleibt außer Betracht."
    robbery.findings,
  demo "12-theft" "Diebstahl ist mit Freiheitsstrafe oder Geldstrafe bedroht."
    theft.findings,
  demo "23-theft-attempt" "Der Täter greift bereits in die fremde Jackentasche, wird aber gestört."
    theftAttempt.findings,
  demo "23-trespass-attempt" "Versuchter Hausfriedensbruch; das Gesetz bestimmt die Versuchsstrafbarkeit nicht."
    (Attempt.findings { theftAttempt with offence := trespass }),
  demo "22-preparation" "Der Täter beschafft nur Werkzeug und setzt noch nicht unmittelbar an."
    preparation.findings,
  demo "23-3-voodoo" "Die Täterin will durch einen Zauberspruch töten."
    voodoo.findings,
  demo "24-abandoned" "Der Täter lässt von der Tasche ab, obwohl er ungestört weitermachen könnte."
    abandoned.findings,
  demo "24-not-voluntary" "Der Täter gibt nur auf, weil eine Polizeistreife naht."
    (Withdrawal.findings { abandoned with voluntary := .no }),
  demo "24-rescue" "Nach dem tödlich gemeinten Stich ruft die Täterin aus eigenem Antrieb den Notarzt; das Opfer überlebt."
    rescue.findings,
  demo "24-voluntariness-open" "Warum der Täter aufgehört hat, ist nicht festgestellt."
    (Withdrawal.findings { abandoned with voluntary := .unknown }),
  demo "24-2-accomplice-leaves" "Ein Mittäter beim Raub geht einfach nach Hause, die anderen machen weiter."
    accomplice.findings,
  demo "24-2-accomplice-prevents" "Der Mittäter warnt die Polizei, die den Raub verhindert."
    (Withdrawal.findings { accomplice with prevents := .yes })
]

end Examples

def package : Package :=
  ⟨"attempt-and-withdrawal","Verbrechen und Vergehen, Versuch und Rücktritt nach §§ 12, 22–24 StGB",Examples.cases⟩

end GermanLegalLean.StGB.AttemptAndWithdrawal
