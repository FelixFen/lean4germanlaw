import GermanLegalLean.Statutes.HGB.CommercialAgentOrdinaryNotice

namespace GermanLegalLean.HGB.CommercialAgentOrdinaryNotice.Examples

open BGB.Deadlines (Date)
open BGB.AvoidanceGrounds (Moment Observation)
open Std.Time

def ordinary : Review := ⟨⟨"Vertretervertrag A",⟨date("2026-12-10"),0⟩,.yes⟩,.yes,date("2024-02-01"),
  .indefinite,date("2024-10-10"),date("2024-11-30"),.agent,0,0,.monthEnd⟩
def second := { ordinary with received := date("2025-02-01"), target := date("2025-04-30") }
def third := { ordinary with received := date("2026-02-01"), target := date("2026-05-31") }
def fifth := { ordinary with start := date("2020-02-01"), received := date("2025-01-31"), target := date("2025-04-30") }
def sixth := { fifth with received := date("2025-02-01"), target := date("2025-08-31") }
def midMonth := { ordinary with target := date("2024-11-15") }
def agreedDay := { midMonth with endpoint := .fixedDay 15 }
def late := { sixth with target := date("2025-07-31") }
def parity := { ordinary with terminating := .principal, agreedAgentMonths := 4, agreedPrincipalMonths := 2, target := date("2025-02-28") }
def shorter := { parity with target := date("2024-12-31") }
def extendedAgent := { parity with terminating := .agent, agreedPrincipalMonths := 8 }
def rolled := { sixth with term := .fixed (date("2025-01-01")) .yes .yes }
def unilateral := { rolled with term := .fixed (date("2025-01-01")) .yes .no }
def disputed := { rolled with term := .fixed (date("2025-01-01")) .disputed .yes }
def fixedBeforeEnd := { sixth with term := .fixed (date("2025-11-01")) .yes .yes }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem statutory_tiers :
    ordinary.minimumMonths = 1 ∧ second.minimumMonths = 2 ∧ third.minimumMonths = 3 ∧ fifth.minimumMonths = 3 ∧ sixth.minimumMonths = 6 ∧ late.permittedTermination.established false := by decide

theorem end_date_and_extension :
    midMonth.permittedDay.established false ∧ agreedDay.permittedTermination.established ∧ extendedAgent.extended.established := by decide

theorem principal_cannot_use_shorter_period :
    parity.principalSteppedUp.established ∧ parity.permittedTermination.established ∧ shorter.permittedTermination.established false := by decide

theorem both_parties_must_continue :
    rolled.overallDurationUsed.established ∧ unilateral.continued.established false ∧ fixedBeforeEnd.continued.established false ∧ !(disputed.continued.established || disputed.continued.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-agent-ordinary-notice-" ++ id,details,[
    r.assessment.finding tierSource [tierSource] "Eine der gesetzlichen Fristen der ersten fünf Vertragsjahre gilt" r.firstFive,
    r.assessment.finding sixSource [sixSource] "Die gesetzliche Sechsmonatsfrist gilt" r.afterFive,
    r.assessment.finding endpointSource [endpointSource] "Der Endtermin entspricht der maßgeblichen Terminregel" r.permittedDay,
    r.assessment.finding extensionSource [extensionSource] "Der Kündigende hat eine verlängerte Frist" r.extended,
    r.assessment.finding paritySource [paritySource] "Für den Unternehmer gilt die längere Vertreterfrist" r.principalSteppedUp,
    r.assessment.finding continuationSource [continuationSource] "Die Fortsetzung begründet einen unbefristeten Vertrag" r.continued,
    r.assessment.finding totalSource [totalSource] "Der Endtermin wahrt die Frist aus der Gesamtdauer des fortgesetzten Vertrags" r.overallDurationUsed],
    r.assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ordinary" "Im ersten Vertragsjahr wird mit einem Monat zum Monatsende gekündigt." ordinary,
  row "second" "Am Beginn des zweiten Vertragsjahrs beträgt die Frist zwei Monate." second,
  row "third" "Mit Beginn des dritten Jahres werden drei Monate verlangt." third,
  row "fifth" "Am letzten Tag des fünften Jahres genügt die Dreimonatsfrist." fifth,
  row "sixth" "Am fünften Jahrestag beginnt die Sechsmonatsstufe." sixth,
  row "late" "Die Kündigung lässt nur fünf Monate bis zum Endtermin." late,
  row "midMonth" "Die Kündigung soll ohne Terminabrede zur Monatsmitte wirken." midMonth,
  row "agreedDay" "Der fünfzehnte Monatstag ist vertraglich als Endtermin vereinbart." agreedDay,
  row "parity" "Die kürzere Unternehmerfrist wird auf die Vertreterfrist verlängert." parity,
  row "shorter" "Der Unternehmer hält nur seine eigene kürzere Vertragsfrist ein." shorter,
  row "extendedAgent" "Die Vertreterin hält ihre vertraglich verlängerte Frist ein." extendedAgent,
  row "rolled" "Der befristete Vertrag wurde einvernehmlich fortgesetzt." rolled,
  row "unilateral" "Nur der Vertreter setzt den Vertrag nach Ablauf fort." unilateral,
  row "disputed" "Die Mitwirkung an der Fortsetzung ist streitig." disputed,
  row "fixedBeforeEnd" "Die feste Laufzeit ist bei Kündigungszugang noch nicht abgelaufen." fixedBeforeEnd
]

end GermanLegalLean.HGB.CommercialAgentOrdinaryNotice.Examples

namespace GermanLegalLean.HGB.CommercialAgentOrdinaryNotice

def package : BGB.Package := ⟨"agent-ordinary-notice","Ordentliche Kündigung und Fortsetzung nach § 89 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgentOrdinaryNotice
