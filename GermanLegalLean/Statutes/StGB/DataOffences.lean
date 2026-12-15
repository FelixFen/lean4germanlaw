import GermanLegalLean.Statutes.StGB.Mitigation
import GermanLegalLean.Statutes.StGB.Fraud

namespace GermanLegalLean.StGB.DataOffences

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev spyingSource := "stgb.202a.1.1.access-to-secured-data"
abbrev dataNotionSource := "stgb.202a.2.1.notion-of-data"
abbrev fraudSource := "stgb.263a.1.1.computer-fraud"
abbrev fraudRulesSource := "stgb.263a.2.1.fraud-rules-apply"
abbrev prepSource := "stgb.263a.3.1.preparation"
abbrev programsSource := "stgb.263a.3.1.1.programs"
abbrev codesSource := "stgb.263a.3.1.2.access-codes"
abbrev repentanceSource := "stgb.263a.4.1.active-repentance"
abbrev alterationSource := "stgb.303a.1.1.data-alteration"
abbrev attemptSource := "stgb.303a.2.1.attempt-punishable"
abbrev alterationPrepSource := "stgb.303a.3.1.preparation-as-202c"

def spyingRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
def computerFraudRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def preparationRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
def alterationRange : Range := { maxMonths := 24, fineMaxRates := some 360 }

structure Incident where
  actor : String
  /-- § 202a Abs. 2: elektronisch, magnetisch oder sonst nicht unmittelbar wahrnehmbar gespeichert oder übermittelt. -/
  electronic : Evidence := .yes
  notForActor : Evidence := .no
  secured : Evidence := .no
  unauthorized : Evidence := .no
  circumvented : Evidence := .no
  accessObtained : Evidence := .no
  /-- § 263a Abs. 1: die vier Begehungsweisen. -/
  intentToGain : Evidence := .yes
  wrongProgram : Evidence := .no
  wrongData : Evidence := .no
  unauthorizedUse : Evidence := .no
  otherInfluence : Evidence := .no
  resultInfluenced : Evidence := .yes
  damage : Evidence := .yes
  completed : Bool := true
  /-- Regelbeispiele nach § 263 Abs. 3 Satz 2 Nr. 1 bis 5 (über § 263a Abs. 2). -/
  regularExamples : List Nat := []
  regularEffectRebutted : Evidence := .no
  petty : Evidence := .no
  commercialGang : Evidence := .no
  /-- § 263a Abs. 3 Nr. 1 und 2, Abs. 4. -/
  prepProgram : Evidence := .no
  prepCodes : Evidence := .no
  repentance : Evidence := .no
  /-- § 303a -/
  unlawful : Evidence := .yes
  deleted : Evidence := .no
  suppressed : Evidence := .no
  rendered : Evidence := .no
  altered : Evidence := .no
  prep202c : Evidence := .no
  deriving Repr

def Incident.dataNotion (i : Incident) : Guard :=
  .fact "Daten sind elektronisch, magnetisch oder sonst nicht unmittelbar wahrnehmbar gespeichert oder übermittelt"
    i.electronic [dataNotionSource]

def Incident.spying (i : Incident) : Guard := .all [
  i.dataNotion,
  .fact "Die Daten sind nicht für den Täter bestimmt" i.notForActor [spyingSource],
  .fact "Die Daten sind gegen unberechtigten Zugang besonders gesichert" i.secured [spyingSource],
  .fact "Unbefugt" i.unauthorized [spyingSource],
  .fact "Unter Überwindung der Zugangssicherung" i.circumvented [spyingSource],
  .fact "Der Täter verschafft sich oder einem anderen den Zugang" i.accessObtained [spyingSource]]

def Incident.manipulation (i : Incident) : Guard := .any [
  .fact "Unrichtige Gestaltung des Programms" i.wrongProgram [fraudSource],
  .fact "Verwendung unrichtiger oder unvollständiger Daten" i.wrongData [fraudSource],
  .fact "Unbefugte Verwendung von Daten" i.unauthorizedUse [fraudSource],
  .fact "Sonst unbefugte Einwirkung auf den Ablauf" i.otherInfluence [fraudSource]]

def Incident.fraud (i : Incident) : Guard := .all [
  .fact "Absicht rechtswidriger Bereicherung" i.intentToGain [fraudSource],
  i.manipulation,
  .fact "Das Ergebnis eines Datenverarbeitungsvorgangs wird beeinflusst" i.resultInfluenced [fraudSource],
  .fact "Das Vermögen eines anderen ist dadurch beschädigt" i.damage [fraudSource],
  .check "Die Tat ist vollendet" i.completed]

/-- § 263a Abs. 2 mit § 263 Abs. 2: Versuch. -/
def Incident.attempt (i : Incident) : Guard := .all [
  .fact "Absicht rechtswidriger Bereicherung" i.intentToGain [fraudRulesSource],
  i.manipulation,
  .check "Der Versuch ist nicht vollendet" !i.completed]

/-- § 263 Abs. 3 und § 243 Abs. 2 entsprechend. -/
def Incident.seriousCase (i : Incident) : Guard := .all [
  .any [i.fraud, i.attempt],
  .check "Ein Regelbeispiel des § 263 Abs. 3 Satz 2 ist verwirklicht" (i.regularExamples.any (fun n => 1 ≤ n && n ≤ 5)),
  .deny (.fact "Die Tat bezieht sich auf einen geringwertigen Vermögenswert" i.petty [fraudRulesSource]),
  .deny (.fact "Die Regelwirkung ist widerlegt" i.regularEffectRebutted [fraudRulesSource])]

def Incident.gangFraud (i : Incident) : Guard := .all [
  .any [i.fraud, i.attempt],
  .fact "Gewerbsmäßige Begehung als Mitglied einer Bande" i.commercialGang [fraudRulesSource]]

def Incident.prepares (i : Incident) (what : String) (e : Evidence) (src : String) : Guard := .all [
  .fact what e [prepSource, src],
  .deny (.fact "Tätige Reue nach § 149 Abs. 2 und 3" i.repentance [repentanceSource])]

def Incident.preparesWithProgram (i : Incident) : Guard :=
  i.prepares "Computerprogramme, deren Zweck eine Tat nach Absatz 1 ist, werden hergestellt, verschafft, feilgehalten, verwahrt oder überlassen" i.prepProgram programsSource

def Incident.preparesWithCodes (i : Incident) : Guard :=
  i.prepares "Passwörter oder Sicherungscodes, die zu einer Tat nach Absatz 1 geeignet sind, werden hergestellt, verschafft, feilgehalten, verwahrt oder überlassen" i.prepCodes codesSource

def Incident.activeRepentance (i : Incident) : Guard := .all [
  .any [.fact "Vorbereitung mit Programmen" i.prepProgram [programsSource],
        .fact "Vorbereitung mit Passwörtern oder Sicherungscodes" i.prepCodes [codesSource]],
  .fact "Tätige Reue nach § 149 Abs. 2 und 3" i.repentance [repentanceSource]]

def Incident.acts (i : Incident) : Guard := .any [
  .fact "Daten werden gelöscht" i.deleted [alterationSource],
  .fact "Daten werden unterdrückt" i.suppressed [alterationSource],
  .fact "Daten werden unbrauchbar gemacht" i.rendered [alterationSource],
  .fact "Daten werden verändert" i.altered [alterationSource]]

def Incident.alteration (i : Incident) : Guard := .all [
  .fact "Daten im Sinne des § 202a Abs. 2" i.electronic [alterationSource, dataNotionSource],
  .fact "Rechtswidrig" i.unlawful [alterationSource],
  i.acts,
  .check "Die Tat ist vollendet" i.completed]

def Incident.alterationAttempt (i : Incident) : Guard := .all [
  .fact "Daten im Sinne des § 202a Abs. 2" i.electronic [attemptSource, dataNotionSource],
  .fact "Rechtswidrig" i.unlawful [attemptSource],
  .check "Der Versuch ist nicht vollendet" !i.completed]

def Incident.alterationPrep (i : Incident) : Guard :=
  .fact "Vorbereitung einer Tat nach § 303a Abs. 1 im Sinne des § 202c" i.prep202c [alterationPrepSource]

def Incident.findings (i : Incident) : List (Branch String) :=
  [⟨"stgb-202a-notion", [dataNotionSource], i.actor, "Daten im Sinne des § 202a Abs. 2", i.dataNotion, none⟩,
   ⟨"stgb-202a-spying", [spyingSource], i.actor, s!"Ausspähen von Daten: {spyingRange.text}", i.spying, none⟩,
   ⟨"stgb-263a-fraud", [fraudSource], i.actor, s!"Computerbetrug: {computerFraudRange.text}", i.fraud, none⟩,
   ⟨"stgb-263a-2-attempt", [fraudRulesSource], i.actor, "Der Versuch des Computerbetrugs ist strafbar", i.attempt, none⟩,
   ⟨"stgb-263a-2-serious", [fraudRulesSource], i.actor,
     s!"Besonders schwerer Fall des Computerbetrugs: {Fraud.seriousRange.text}", i.seriousCase, none⟩,
   ⟨"stgb-263a-2-gang", [fraudRulesSource], i.actor,
     s!"Gewerbsmäßiger Bandencomputerbetrug: {Fraud.gangRange.text}", i.gangFraud, none⟩,
   ⟨"stgb-263a-3-programs", [prepSource, programsSource], i.actor,
     s!"Vorbereitung eines Computerbetrugs mit Programmen: {preparationRange.text}", i.preparesWithProgram, none⟩,
   ⟨"stgb-263a-3-codes", [prepSource, codesSource], i.actor,
     s!"Vorbereitung eines Computerbetrugs mit Passwörtern oder Sicherungscodes: {preparationRange.text}", i.preparesWithCodes, none⟩,
   ⟨"stgb-263a-4-repentance", [repentanceSource], i.actor, "Tätige Reue: Straflosigkeit der Vorbereitung nach § 149 Abs. 2 und 3", i.activeRepentance, none⟩,
   ⟨"stgb-303a-alteration", [alterationSource], i.actor, s!"Datenveränderung: {alterationRange.text}", i.alteration, none⟩,
   ⟨"stgb-303a-2-attempt", [attemptSource], i.actor, "Der Versuch der Datenveränderung ist strafbar", i.alterationAttempt, none⟩,
   ⟨"stgb-303a-3-preparation", [alterationPrepSource], i.actor, "Vorbereitung nach § 202c (Strafrahmen dort geregelt)", i.alterationPrep, none⟩]

namespace Examples

def hacker : Incident :=
  { actor := "Ida Koch", notForActor := .yes, secured := .yes, unauthorized := .yes, circumvented := .yes, accessObtained := .yes }
def cardThief : Incident := { actor := "Bert Sahl", unauthorizedUse := .yes }
def botMaker : Incident := { actor := "Kim Roth", wrongProgram := .yes, regularExamples := [1] }
def skimmer : Incident := { actor := "Ole Brandt", prepProgram := .yes }
def wiper : Incident := { actor := "Jan Voss", deleted := .yes }

theorem spying_needs_secured_unauthorised_electronic_data :
    hacker.spying.established ∧
    ({ hacker with secured := .no } : Incident).spying.established false ∧
    ({ hacker with unauthorized := .no } : Incident).spying.established false ∧
    ({ hacker with circumvented := .no } : Incident).spying.established false ∧
    ({ hacker with electronic := .no } : Incident).spying.established false := by decide

theorem authorised_use_of_data_is_no_computer_fraud :
    cardThief.fraud.established ∧
    ({ cardThief with unauthorizedUse := .no } : Incident).fraud.established false ∧
    ({ cardThief with damage := .no } : Incident).fraud.established false := by decide

theorem manipulation_without_result_is_attempt_and_serious_case_needs_example :
    ({ botMaker with damage := .no, resultInfluenced := .no, completed := false } : Incident).attempt.established ∧
    botMaker.seriousCase.established ∧
    ({ botMaker with petty := .yes } : Incident).seriousCase.established false ∧
    ({ botMaker with commercialGang := .yes } : Incident).gangFraud.established ∧
    Fraud.gangRange.minMonths = 12 := by decide

theorem preparation_is_punishable_unless_the_actor_repents :
    skimmer.preparesWithProgram.established ∧
    ({ skimmer with repentance := .yes } : Incident).preparesWithProgram.established false ∧
    ({ skimmer with repentance := .yes } : Incident).activeRepentance.established ∧
    ({ skimmer with prepProgram := .no, prepCodes := .yes } : Incident).preparesWithCodes.established := by decide

theorem alteration_needs_unlawfulness_and_completion :
    wiper.alteration.established ∧
    ({ wiper with unlawful := .no } : Incident).alteration.established false ∧
    ({ wiper with electronic := .no } : Incident).alteration.established false ∧
    ({ wiper with deleted := .no, completed := false } : Incident).alterationAttempt.established ∧
    ({ wiper with prep202c := .yes } : Incident).alterationPrep.established := by decide

private def demo (id description : String) (i : Incident) : PackageCase :=
  ⟨"stgb-" ++ id, description, i.findings, none, [],
    ["Zugangssicherung, Datenbegriff, Befugnis, Bereicherungsabsicht, Beeinflussung des Ergebnisses, Schaden und tätige Reue sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "202a-hack" "Ida Koch knackt das Passwort eines Firmenservers und liest fremde Kundendaten." hacker,
  demo "202a-unsecured" "Die Daten liegen frei zugänglich auf einem offenen Server." { hacker with secured := .no, circumvented := .no },
  demo "202a-authorised" "Ida Koch greift mit Erlaubnis des Inhabers auf den Server zu." { hacker with unauthorized := .no },
  demo "202a-paper" "Ida Koch liest Akten aus Papier, die nicht elektronisch gespeichert sind." { hacker with electronic := .no },
  demo "263a-stolen-card" "Bert Sahl hebt mit einer gestohlenen Karte und fremder PIN Geld am Automaten ab." cardThief,
  demo "263a-holder" "Der Karteninhaber hebt im Rahmen der Vereinbarung mit seiner Bank Geld ab." { cardThief with unauthorizedUse := .no, damage := .no },
  demo "263a-program" "Kim Roth lässt ein Buchungsprogramm gewerbsmäßig falsch rechnen und leitet Gutschriften um." botMaker,
  demo "263a-attempt" "Die Manipulation des Zahlungsprogramms wird entdeckt, bevor etwas gebucht wird." { botMaker with damage := .no, resultInfluenced := .no, completed := false, regularExamples := [] },
  demo "263a-gang" "Eine Bande setzt gewerbsmäßig gestohlene Kartendaten für Abbuchungen ein." { cardThief with commercialGang := .yes, regularExamples := [1] },
  demo "263a-3-skimmer" "Ole Brandt stellt Software her, mit der Kartendaten für Betrug ausgelesen werden." skimmer,
  demo "263a-3-codes" "Ole Brandt verkauft gestohlene Zugangscodes für Online-Banking." { skimmer with prepProgram := .no, prepCodes := .yes },
  demo "263a-4-repentance" "Ole Brandt gibt die Vorbereitung auf und vernichtet die Software freiwillig." { skimmer with repentance := .yes },
  demo "303a-delete" "Jan Voss löscht rechtswidrig die Datenbank seines früheren Arbeitgebers." wiper,
  demo "303a-own-data" "Jan Voss löscht seine eigenen Daten auf dem eigenen Rechner." { wiper with unlawful := .no },
  demo "303a-attempt" "Die Löschung scheitert an einer Sperre." { wiper with deleted := .no, completed := false },
  demo "303a-3-preparation" "Jan Voss beschafft ein Programm zur Datenveränderung." { wiper with deleted := .no, prep202c := .yes }
]

end Examples

def package : Package := ⟨"data-offences","Ausspähen von Daten, Computerbetrug und Datenveränderung nach §§ 202a, 263a, 303a StGB",Examples.cases⟩

end GermanLegalLean.StGB.DataOffences
