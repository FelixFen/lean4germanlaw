import GermanLegalLean.Statutes.HGB.BrokerDiaryProduction
import GermanLegalLean.Statutes.HGB.BrokerStatusCases

namespace GermanLegalLean.HGB.BrokerDiaryProduction
namespace Examples

def base := BrokerStatus.Examples.goods
def court := "Landgericht Hamburg"
def pending : Review := ⟨base,"12 O 4/26",court,court,.occurred ⟨date("2026-03-09"),0⟩,.absent,
  base.assessment.subject,"Tagebuch I",.closingNote "Schlussnote 24",.yes,.no,.absent⟩
def requested : Review := { pending with partyMotion := .yes }
def requestOpen : Review := { pending with partyMotion := .unknown }
def ordered : Review := { pending with orderedAt := .occurred ⟨date("2026-05-04"),0⟩ }
def afterEnd : Review := { ordered with proceedingsEnded := .occurred ⟨date("2026-05-01"),0⟩ }
def validHistoricalOrder : Review := { ordered with proceedingsEnded := .occurred ⟨date("2026-06-01"),0⟩ }
def notStarted : Review := { pending with proceedingsStarted := .occurred ⟨date("2026-07-01"),0⟩ }
def otherCourt : Review := { pending with proposingActor := "Anderes Gericht" }
def differentDiary : Review := { pending with diaryOf := "Anderes Maklerhaus" }
def extract : Review := { pending with comparator := .extract "Auszug A" }
def evidence : Review := { pending with comparator := .otherEvidence "Schriftwechsel" }
def noComparison : Review := { pending with comparisonInThisDispute := .no }
def noEvidence : Review := { pending with comparator := .none }
def unresolved : Review := { pending with proceedingsEnded := .unknown }
def retail : Review := { pending with status := { base with goodsInRetailTrade := .yes } }

theorem pending_litigation_court_and_comparison_control_production :
    pending.mayOrder.established ∧ extract.mayOrder.established ∧ evidence.mayOrder.established ∧
    notStarted.mayOrder.established false ∧ otherCourt.mayOrder.established false ∧
    differentDiary.mayOrder.established false ∧ noComparison.mayOrder.established false ∧
    noEvidence.mayOrder.established false ∧ retail.mayOrder.established false ∧
    !(unresolved.mayOrder.established || unresolved.mayOrder.established false) := by decide

theorem court_can_act_ex_officio_and_power_does_not_establish_actual_order :
    pending.mayOrderWithoutMotion.established ∧ requested.mayOrder.established ∧ requestOpen.mayOrder.established ∧
    requested.mayOrderWithoutMotion.established false ∧ pending.orderIssuedWithinPower.established false ∧
    ordered.orderIssuedWithinPower.established ∧ afterEnd.orderIssuedWithinPower.established false ∧
    validHistoricalOrder.orderIssuedWithinPower.established ∧ validHistoricalOrder.mayOrder.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.status.assessment
  ⟨"hgb-broker-diary-production-" ++ id,details,[
    a.finding productionSource [productionSource] "Das Gericht darf die Vorlegung zum Beweisvergleich anordnen" r.mayOrder,
    a.finding noMotionSource [noMotionSource] "Das Gericht darf ohne Parteiantrag von Amts wegen handeln" r.mayOrderWithoutMotion,
    a.finding "order-issued" [productionSource,noMotionSource] "Eine Vorlegungsanordnung ist unter den Voraussetzungen des § 102 HGB ergangen"
      r.orderIssuedWithinPower],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ex-officio" "Das Prozessgericht erwägt ohne Parteiantrag den Vergleich mit der Schlußnote." pending,
  row "party-motion" "Eine Partei hat die Vorlegung beantragt." requested,
  row "motion-open" "Ob ein Antrag vorliegt, ist ungeklärt. Das Gericht prüft seine Anordnungsbefugnis." requestOpen,
  row "order-issued" "Das Gericht hat den Vergleich während des laufenden Rechtsstreits angeordnet." ordered,
  row "after-proceedings" "Die Anordnung ergeht nach Beendigung des Rechtsstreits." afterEnd,
  row "previously-issued" "Die Vorlegung wurde vor dem inzwischen eingetretenen Verfahrensende angeordnet." validHistoricalOrder,
  row "before-proceedings" "Der Rechtsstreit beginnt erst nach dem Stichtag." notStarted,
  row "other-court" "Das bezeichnete Gericht ist nicht das Gericht des Rechtsstreits." otherCourt,
  row "different-diary" "Das angeforderte Tagebuch stammt von einem anderen Makler." differentDiary,
  row "diary-extract" "Ein Tagebuchauszug dient als Vergleichsmittel." extract,
  row "other-evidence" "Die geschäftliche Korrespondenz soll als anderes Beweismittel verglichen werden." evidence,
  row "unrelated-purpose" "Die Vorlage soll ausschließlich einer betriebswirtschaftlichen Prüfung dienen." noComparison,
  row "no-comparator" "Das Tagebuch soll ohne Vergleich mit einem Beweismittel vorgelegt werden." noEvidence,
  row "pendency-open" "Die Beendigung des Rechtsstreits ist streitig." unresolved,
  row "exempt-retail" "Der Vorgang betrifft eine Vermittlung im Kleinverkehr." retail
]

end Examples

def package : BGB.Package :=
  ⟨"broker-diary-production","Gerichtliche Vorlegung des Maklertagebuchs nach § 102 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerDiaryProduction
