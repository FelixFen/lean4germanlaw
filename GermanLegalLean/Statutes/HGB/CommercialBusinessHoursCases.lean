import GermanLegalLean.Statutes.HGB.CommercialBusinessHours
import GermanLegalLean.Statutes.HGB.CommercialTransactionEffectsCases

namespace GermanLegalLean.HGB.CommercialBusinessHours
namespace Examples

open CommercialTransactionEffects.Examples (unilateral inverse neither basedOnPresumption)

def ordinary : Review := ⟨unilateral,"Berlin",⟨date("2026-03-16"),10⟩,.yes,.no⟩
def afterHours : Review := { ordinary with withinUsualBusinessHours := .no }
def unknownWindow : Review := { ordinary with withinUsualBusinessHours := .unknown }
def disputedWindow : Review := { ordinary with withinUsualBusinessHours := .disputed }
def displaced : Review := { afterHours with displacedByApplicableTerms := .yes }
def creditorIsMerchant : Review := { ordinary with transaction := inverse }
def privateDeal : Review := { ordinary with transaction := neither }
def beforeDeal : Review := { ordinary with atTime := ⟨date("2026-03-09"),10⟩ }
def openDeal : Review := { ordinary with transaction :=
  { unilateral with deal := CommercialTransaction.Examples.transactionOpen } }
def presumedCommercial : Review := { ordinary with transaction := basedOnPresumption }

set_option maxHeartbeats 600000

theorem rendering_and_demand_follow_ordinary_hours :
    ordinary.renderingWithinBusinessHours.established ∧ ordinary.demandWithinBusinessHours.established ∧
    creditorIsMerchant.renderingWithinBusinessHours.established ∧
    presumedCommercial.demandWithinBusinessHours.established ∧
    afterHours.renderingWithinBusinessHours.established false ∧
    afterHours.demandWithinBusinessHours.established false := by decide

theorem contractual_override_and_noncommercial_or_premature_performance_are_outside_section :
    displaced.demandWithinBusinessHours.established false ∧
    privateDeal.renderingWithinBusinessHours.established false ∧ beforeDeal.demandWithinBusinessHours.established false := by decide

theorem unresolved_business_hours_and_occurrence_leave_findings_open :
    !(unknownWindow.renderingWithinBusinessHours.established || unknownWindow.renderingWithinBusinessHours.established false) ∧
    !(disputedWindow.demandWithinBusinessHours.established || disputedWindow.demandWithinBusinessHours.established false) ∧
    !(openDeal.renderingWithinBusinessHours.established || openDeal.renderingWithinBusinessHours.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.transaction.deal.assessment
  ⟨"hgb-commercial-business-hours-" ++ id,details,[
    a.finding renderingSource [renderingSource] "Die Leistung liegt im nach § 358 HGB maßgeblichen Zeitfenster"
      r.renderingWithinBusinessHours,
    a.finding demandSource [demandSource] "Die Leistungsforderung liegt im nach § 358 HGB maßgeblichen Zeitfenster"
      r.demandWithinBusinessHours],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ordinary-window" "Die Leistung oder Leistungsforderung erfolgt während der gewöhnlichen Geschäftszeit am Leistungsort." ordinary,
  row "after-hours" "Die gewöhnliche Geschäftszeit am Leistungsort ist bereits beendet." afterHours,
  row "presumed-commercial" "Die Zuordnung zum Handelsgewerbe folgt aus der Vermutung nach § 344 HGB." presumedCommercial,
  row "one-sided" "Nur für den Gläubiger ist der Vertrag ein Handelsgeschäft." creditorIsMerchant,
  row "agreed-exception" "Eine vorrangige vertragliche Zeitregelung erfasst den Vorgang nach Geschäftsschluss." displaced,
  row "private-deal" "Der Vertrag gehört für keine Partei zum Betrieb eines Handelsgewerbes." privateDeal,
  row "before-deal" "Die Leistungsforderung liegt zeitlich vor dem bezeichneten Geschäft." beforeDeal,
  row "unknown-window" "Die gewöhnliche Geschäftszeit ist am Leistungsort noch nicht festgestellt." unknownWindow,
  row "disputed-window" "Die Parteien streiten über die gewöhnliche Geschäftszeit am Leistungsort." disputedWindow,
  row "open-deal" "Ob und wann das Geschäft zustande gekommen ist, bleibt ungeklärt." openDeal
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-business-hours","Leistung und Leistungsforderung während der gewöhnlichen Geschäftszeit nach § 358 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialBusinessHours
