import GermanLegalLean.Statutes.HGB.Commission394
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission394
namespace Examples

def commission := Commission383.Examples.contract
def undertaken : Guarantee :=
  ⟨commission,"Ausführung 4","Becker Anlagen",.yes,.yes,.no,.occurred ⟨date("2026-07-07"),0⟩,.yes⟩
def customary : Guarantee :=
  { undertaken with guaranteeUndertakenForThisObligation := .no, localTradeCustomAtEstablishment := .yes }
def unguaranteed : Guarantee := { customary with localTradeCustomAtEstablishment := .no }
def customDisputed : Guarantee := { customary with localTradeCustomAtEstablishment := .disputed }
def rescinded : Guarantee := {
  undertaken with
  commission := { commission with direction := .purchase, subjectKind := .securities, subjectId := "ISIN DE0000000001" }
  effectiveExecutionForPrincipal := .no
}
def later : Guarantee := { undertaken with matures := .occurred ⟨date("2026-12-11"),0⟩ }
def alreadyPaid : Guarantee := { undertaken with outstandingAndEnforceable := .no }
def enforceabilityDisputed : Guarantee := { undertaken with outstandingAndEnforceable := .disputed }
def selfDealing : Guarantee := { undertaken with thirdParty := commission.agent }

theorem undertaking_and_local_custom_are_two_bases_of_guarantee :
    undertaken.applies.established ∧ customary.applies.established ∧ unguaranteed.applies.established false ∧
    rescinded.applies.established false ∧ selfDealing.applies.established false ∧
    !(customDisputed.applies.established || customDisputed.applies.established false) := by decide

theorem direct_performance_requires_maturity_and_subsisting_enforceable_claim :
    undertaken.directPerformance.established ∧ later.directPerformance.established false ∧
    alreadyPaid.directPerformance.established false ∧ rescinded.directPerformance.established false ∧
    !(enforceabilityDisputed.directPerformance.established || enforceabilityDisputed.directPerformance.established false) := by decide

theorem special_remuneration_does_not_depend_on_counterparty_default :
    later.remuneration.established ∧ alreadyPaid.remuneration.established ∧
    unguaranteed.remuneration.established false := by decide

private def row (id description : String) (g : Guarantee) : BGB.PackageCase :=
  let a := g.commission.assessment
  ⟨"hgb-commission-394-" ++ id,description,[
    a.finding guaranteeSource [guaranteeSource] "Der Kommissionär hat für die konkrete Drittverbindlichkeit einzustehen" g.applies,
    a.finding performanceSource [performanceSource] "Der Kommittent kann die fällige und noch durchsetzbare Leistung unmittelbar vom Kommissionär verlangen"
      g.directPerformance,
    a.finding remunerationSource [remunerationSource] "Der Kommissionär kann eine besondere Delkredereprovision beanspruchen" g.remuneration],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "undertaken" "Der Kommissionär übernimmt die Garantie für die nun fällige und durchsetzbare Drittverbindlichkeit." undertaken,
  row "customary" "Das Einstehen entspricht dem Handelsgebrauch am Ort der Niederlassung des Kommissionärs." customary,
  row "no-guarantee" "Weder eine Übernahme des Delkredere noch ein einschlägiger Handelsgebrauch liegen vor." unguaranteed,
  row "disputed-custom" "Die Parteien streiten über den Handelsgebrauch am Niederlassungsort." customDisputed,
  row "cancelled-execution-contract" "Das nach Börsenregeln aufgehobene Ausführungsgeschäft begründet keine durchsetzbare Drittverbindlichkeit." rescinded,
  row "not-yet-due" "Die Garantie ist übernommen, die gesicherte Forderung wird erst nach dem Stichtag fällig." later,
  row "already-performed" "Der Dritte hat vollständig erfüllt. Das Delkredere war bis zur Erfüllung übernommen." alreadyPaid,
  row "enforceability-open" "Die Durchsetzbarkeit der behaupteten Leistung gegenüber dem Dritten bleibt offen." enforceabilityDisputed,
  row "no-third-party" "Der Kommissionär benennt sich selbst als Schuldner des angeblichen Drittgeschäfts." selfDealing
]

end Examples

def package : BGB.Package :=
  ⟨"commission-394","Einstehen für Drittverbindlichkeit und Delkredereprovision nach § 394 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission394
