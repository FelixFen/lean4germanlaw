import GermanLegalLean.Statutes.HGB.PrincipalAgentSupport
import GermanLegalLean.Statutes.HGB.CommercialAgentStatusCases

namespace GermanLegalLean.HGB.PrincipalAgentSupport
namespace Examples

def agent := CommercialAgentStatus.Examples.regular
def event : BGB.AvoidanceGrounds.Observation := .occurred ⟨date("2026-03-01"),0⟩
def notice : CommercialAgentDuties.Notice := ⟨"Geschäft A",agent.principal,agent.operation.business.operator,event,.yes⟩

def base : Review := ⟨agent,.yes,.yes,.yes,.mediated,.accepted,notice.subject,event,notice,.unknown,.other⟩
def irrelevant : Review := { base with materialNecessary := .no }
def withheld : Review := { base with materialAvailableToAgent := .no }
def otherParty : Review := { base with relationship := CommercialAgentStatus.Examples.oneOff }
def newsUnneeded : Review := { base with newsNecessary := .no }
def wrongRecipient : Review := { base with notice := { notice with recipient := "anderer Vertreter" } }
def rejected : Review := { base with origin := .closedWithoutPower, occasion := .rejected }
def closedWithPower : Review := { base with origin := .closedWithPower }
def late : Review := { base with notice := { notice with withoutCulpableDelay := .no } }
def unperformed : Review := { closedWithPower with occasion := .notPerformed }
def unperformedMediated : Review := { base with occasion := .notPerformed }
def notHisDeal : Review := { unperformed with origin := .other }
def capacity : Review := { base with occasion := .lowerCapacity, significantVsOrdinaryExpectation := .yes }
def intention : Review := { capacity with occasion := .lowerIntention }
def minor : Review := { capacity with significantVsOrdinaryExpectation := .no }
def lateWarning : Review := { capacity with notice := late.notice }
def sizeUnknown : Review := { capacity with significantVsOrdinaryExpectation := .unknown }
def waiveMaterial : Review := { base with derogatingClause := .supply }
def waiveNews : Review := { base with derogatingClause := .news }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem supply_necessary_materials_cases :
    (base.materialsSupplied).established ∧
    (irrelevant.materialsSupplied).established false ∧
    (withheld.materialsSupplied).established false ∧
    (otherParty.materialsSupplied).established false := by decide

theorem give_required_news_cases :
    (base.requiredNewsGiven).established ∧
    (newsUnneeded.requiredNewsGiven).established false ∧
    (wrongRecipient.requiredNewsGiven).established false := by decide

theorem notify_acceptance_or_rejection_cases :
    (base.decisionReported).established ∧
    (rejected.decisionReported).established ∧
    (closedWithPower.decisionReported).established false ∧
    (late.decisionReported).established false := by decide

theorem notify_nonperformance_cases :
    (unperformed.nonperformanceReported).established ∧
    (unperformedMediated.nonperformanceReported).established ∧
    (base.nonperformanceReported).established false ∧
    (notHisDeal.nonperformanceReported).established false := by decide

theorem warn_of_significantly_lower_volume_cases :
    (capacity.volumeWarningGiven).established ∧
    (intention.volumeWarningGiven).established ∧
    (minor.volumeWarningGiven).established false ∧
    (lateWarning.volumeWarningGiven).established false ∧
    !((sizeUnknown.volumeWarningGiven).established || (sizeUnknown.volumeWarningGiven).established false) := by decide

theorem derogating_agreement_ineffective_cases :
    (waiveMaterial.derogationIneffective).established ∧
    (waiveNews.derogationIneffective).established ∧
    (base.derogationIneffective).established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := r.relationship.assessment
  ⟨"hgb-principal-agent-support-" ++ id,details,[
    a.finding supplySource [supplySource] "Der Unternehmer hat die erforderliche Unterlage zur Verfügung gestellt" (r.materialsSupplied),
    a.finding newsSource [newsSource] "Eine für die Vertretung erforderliche Nachricht wurde erteilt" (r.requiredNewsGiven),
    a.finding decisionSource [decisionSource] "Annahme oder Ablehnung wurde unverzüglich mitgeteilt" (r.decisionReported),
    a.finding executionSource [executionSource] "Die Nichtausführung wurde unverzüglich mitgeteilt" (r.nonperformanceReported),
    a.finding forecastSource [forecastSource] "Ein erheblicher voraussichtlicher Rückgang gegenüber der gewöhnlichen Erwartung wurde unverzüglich angekündigt" (r.volumeWarningGiven),
    a.finding mandatorySource [mandatorySource] "Eine von Absatz 1 oder 2 abweichende Vereinbarung ist unwirksam" (r.derogationIneffective)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "base" "Eine erforderliche Preisliste wird bereitgestellt. Die Annahme des vermittelten Geschäfts wird rechtzeitig mitgeteilt." base,
  row "irrelevant" "Die fragliche Unterlage wird für diese Tätigkeit nicht benötigt." irrelevant,
  row "withheld" "Der Unternehmer hält das benötigte Muster zurück." withheld,
  row "other-party" "Der Empfänger ist nur ausnahmsweise tätig." otherParty,
  row "news-unneeded" "Die untersuchte weitere Nachricht ist entbehrlich." newsUnneeded,
  row "wrong-recipient" "Die Nachricht ging einem anderen Vertreter zu." wrongRecipient,
  row "rejected" "Der Unternehmer lehnt den vollmachtlosen Abschluss ab und teilt das unverzüglich mit." rejected,
  row "closed-with-power" "Der Vertreter hat den Vertrag bereits wirksam abgeschlossen." closedWithPower,
  row "late" "Die Mitteilung über die Annahme erfolgt schuldhaft verspätet." late,
  row "unperformed" "Ein mit Vollmacht abgeschlossenes Geschäft wird nicht ausgeführt." unperformed,
  row "unperformed-mediated" "Ein vom Vertreter vermitteltes Geschäft wird nicht ausgeführt." unperformedMediated,
  row "not-his-deal" "Ein anderer Vertreter hat das Geschäft betreut." notHisDeal,
  row "capacity" "Ein absehbarer Kapazitätsverlust unterschreitet die gewöhnliche Erwartung erheblich." capacity,
  row "intention" "Der Unternehmer plant, erheblich weniger Aufträge anzunehmen." intention,
  row "minor" "Die erwartete Abweichung ist gering." minor,
  row "late-warning" "Die Warnung über den erheblichen Rückgang ist verspätet." lateWarning,
  row "size-unknown" "Ob der Rückgang erheblich ist, lässt sich noch nicht beurteilen." sizeUnknown,
  row "waive-material" "Der Unternehmer soll von der Pflicht zur Unterlagenbereitstellung befreit werden." waiveMaterial,
  row "waive-news" "Die Parteien wollen eine gesetzliche Nachrichtspflicht ausschließen." waiveNews
]

end Examples

def package : BGB.Package :=
  ⟨"principal-agent-support","Unterlagen und Mitteilungspflichten des Unternehmers nach § 86a HGB",Examples.cases⟩

end GermanLegalLean.HGB.PrincipalAgentSupport
