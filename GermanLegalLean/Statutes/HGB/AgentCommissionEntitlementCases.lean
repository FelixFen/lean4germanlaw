import GermanLegalLean.Statutes.HGB.AgentCommissionEntitlement

namespace GermanLegalLean.HGB.AgentCommissionEntitlement
namespace Examples

open BGB.AvoidanceGrounds (Moment)
def startTime : Moment := ⟨date("2026-01-01"),0⟩
def boundary : Moment := ⟨date("2026-05-01"),0⟩
def mayClose : Moment := ⟨date("2026-05-12"),0⟩
def aprilClose : Moment := ⟨date("2026-04-04"),0⟩
def direct : Review := {
  assessment := ⟨"Geschäft K-4",⟨date("2026-07-01"),0⟩,.yes⟩
  agentInRelationship := .yes, starts := startTime, ends := some boundary, closed := aprilClose
  attributable := .yes, recruitedCustomer := .no, sameKind := .no
  inAssignedDistrict := .no, inAssignedCustomerGroup := .no, priorShareBps := some 0
  mediated := .no, initiated := .no, preparedPredominantly := .no, reasonableInterval := .yes
  thirdPartyOffer := .absent, offerAddressee := .agent, successorExists := .no
  extraordinaryCircumstances := .no, divisionEquitable := .no
  collectedCents := some 0, collectedUnderMandate := .no, collectedAt := .absent }
def unrelated := { direct with attributable := .no }
def recruited := { unrelated with recruitedCustomer := .yes, sameKind := .yes }
def otherTrade := { recruited with sameKind := .no }
def unclearCause := { unrelated with attributable := .unknown }
def zone := { unrelated with inAssignedDistrict := .yes }
def customerGroup := { unrelated with inAssignedCustomerGroup := .yes }
def zoneOpen := { unrelated with inAssignedCustomerGroup := .disputed }
def partialPrior := { direct with priorShareBps := some 3500, inAssignedDistrict := .yes }
def fullPrior := { partialPrior with priorShareBps := some 10000 }
def priorOpen := { partialPrior with priorShareBps := none }
def lateMediated := { direct with closed := mayClose, mediated := .yes }
def latePrepared := { lateMediated with mediated := .no, initiated := .yes, preparedPredominantly := .yes }
def longAfter := { latePrepared with reasonableInterval := .no }
def intervalOpen := { lateMediated with reasonableInterval := .unknown }
def timelyOffer := { longAfter with thirdPartyOffer := .occurred aprilClose }
def offerToPrincipal := { timelyOffer with offerAddressee := .principal }
def simultaneousOffer := { timelyOffer with thirdPartyOffer := .occurred boundary }
def wrongAddressee := { timelyOffer with offerAddressee := .other }
def offerOpen := { timelyOffer with thirdPartyOffer := .unknown }
def split := { lateMediated with successorExists := .yes, extraordinaryCircumstances := .yes, divisionEquitable := .yes }
def fairnessOpen := { split with divisionEquitable := .unknown }
def collection := { unrelated with collectedAt := .occurred aprilClose, collectedCents := some 50000, collectedUnderMandate := .yes }
def unpaid := { collection with collectedCents := some 0 }
def collectionOpen := { collection with collectedUnderMandate := .unknown }

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem personal_cases :
    direct.personalCommission.established ∧
    recruited.personalCommission.established ∧
    partialPrior.personalCommission.established ∧
    unrelated.personalCommission.established false ∧
    otherTrade.personalCommission.established false ∧
    fullPrior.personalCommission.established false ∧
    !(unclearCause.personalCommission.established || unclearCause.personalCommission.established false) := by decide

theorem personalPriority_cases :
    partialPrior.personalPriority.established ∧
    fullPrior.personalPriority.established ∧
    direct.personalPriority.established false ∧
    !(priorOpen.personalPriority.established || priorOpen.personalPriority.established false) := by decide

theorem district_cases :
    zone.districtCommission.established ∧
    customerGroup.districtCommission.established ∧
    partialPrior.districtCommission.established ∧
    unrelated.districtCommission.established false ∧
    fullPrior.districtCommission.established false ∧
    !(zoneOpen.districtCommission.established || zoneOpen.districtCommission.established false) := by decide

theorem districtPriority_cases :
    partialPrior.districtPriority.established ∧
    fullPrior.districtPriority.established ∧
    zone.districtPriority.established false ∧
    !(priorOpen.districtPriority.established || priorOpen.districtPriority.established false) := by decide

theorem prepared_cases :
    lateMediated.postContractPreparation.established ∧
    latePrepared.postContractPreparation.established ∧
    longAfter.postContractPreparation.established false ∧
    direct.postContractPreparation.established false ∧
    !(intervalOpen.postContractPreparation.established || intervalOpen.postContractPreparation.established false) := by decide

theorem offer_cases :
    timelyOffer.postContractOffer.established ∧
    offerToPrincipal.postContractOffer.established ∧
    simultaneousOffer.postContractOffer.established false ∧
    wrongAddressee.postContractOffer.established false ∧
    !(offerOpen.postContractOffer.established || offerOpen.postContractOffer.established false) := by decide

theorem equitable_cases :
    split.successorParticipation.established ∧
    lateMediated.successorParticipation.established false ∧
    direct.successorParticipation.established false ∧
    !(fairnessOpen.successorParticipation.established || fairnessOpen.successorParticipation.established false) := by decide

theorem collection_cases :
    collection.collectionCommission.established ∧
    unpaid.collectionCommission.established false ∧
    direct.collectionCommission.established false ∧
    !(collectionOpen.collectionCommission.established || collectionOpen.collectionCommission.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-agent-commission-entitlement-" ++ id,description,[
    a.finding personalSource [personalSource] "Provision für den während des Vertragsverhältnisses vermittelten Abschluss oder ein Folgegeschäft gleicher Art" r.personalCommission,
    a.finding personalPrioritySource [personalPrioritySource] "Ein eigener Provisionsgrund wird im Umfang der vorrangigen Provision des ausgeschiedenen Vertreters verdrängt" r.personalPriority,
    a.finding districtSource [districtSource] "Der zugewiesene Bezirk oder Kundenkreis begründet Provision auch ohne Mitwirkung" r.districtCommission,
    a.finding districtPrioritySource [districtPrioritySource] "Die Bezirks- oder Kundenkreisprovision tritt im Umfang des vorrangigen Anteils zurück" r.districtPriority,
    a.finding preparedSource [preparedSource] "Nachvertraglicher Anspruch aus Vermittlung oder überwiegend ursächlicher Vorbereitung innerhalb angemessener Frist" r.postContractPreparation,
    a.finding offerSource [offerSource] "Das Angebot zu einem provisionsfähigen Geschäft ging dem Vertreter oder Unternehmer vor Vertragsende zu" r.postContractOffer,
    a.finding equitableSource [equitableSource] "Ein Anteil der nachvertraglichen Provision steht dem Nachfolger bei besonderer Billigkeitsgrundlage zu" r.successorParticipation,
    a.finding collectionSource [collectionSource] "Inkassoprovision für den durch den Vertreter auftragsgemäß eingezogenen positiven Betrag" r.collectionCommission],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "direct" "Abschluss aufgrund der eigenen Tätigkeit im laufenden Vertrag." direct,
  row "unrelated" "Geschäft ohne Zurechnung, Kundenwerbung oder Bezirkszuordnung." unrelated,
  row "recruited" "Wiederholungsgeschäft gleicher Art mit einem selbst geworbenen Kunden." recruited,
  row "other-trade" "Der geworbene Kunde tätigt ein Geschäft anderer Art." otherTrade,
  row "unclear-cause" "Die ursächliche Mitwirkung ist offen." unclearCause,
  row "zone" "Verkauf des Unternehmers in den zugewiesenen Bezirk ohne Vermittlung." zone,
  row "group" "Verkauf an die zugewiesene Kundengruppe ohne Vermittlung." customerGroup,
  row "zone-open" "Die Zuweisung zum Kundenkreis ist streitig." zoneOpen,
  row "partial-prior" "Dem Vorgänger stehen 35 Prozent der Geschäftsprovision zu." partialPrior,
  row "full-prior" "Die vollständige Provision steht dem ausgeschiedenen Vertreter zu." fullPrior,
  row "prior-open" "Der vorrangige Anteil des Vorgängers ist ungeklärt." priorOpen,
  row "mediated" "Vermitteltes Geschäft wird nach Beendigung innerhalb angemessener Frist geschlossen." lateMediated,
  row "prepared" "Einleitung und überwiegend ursächliche Vorbereitung führen zeitnah nach Beendigung zum Abschluss." latePrepared,
  row "late" "Der vorbereitete Abschluss erfolgt außerhalb der angemessenen Frist." longAfter,
  row "interval-open" "Angemessenheit der Frist ist ungeklärt." intervalOpen,
  row "timely-offer" "Das Angebot ging vor Beendigung dem Vertreter zu." timelyOffer,
  row "principal-offer" "Vor Beendigung erhielt der Unternehmer das Angebot des Dritten." offerToPrincipal,
  row "boundary-offer" "Zugang erst im Zeitpunkt der Beendigung." simultaneousOffer,
  row "wrong-addressee" "Vorzeitiger Zugang ausschließlich bei einem unbeteiligten Dritten." wrongAddressee,
  row "offer-open" "Der Zeitpunkt des Angebotszugangs ist offen." offerOpen,
  row "split" "Besondere Umstände rechtfertigen die Beteiligung des Nachfolgers." split,
  row "fairness-open" "Ob die Teilung der Billigkeit entspricht, ist offen." fairnessOpen,
  row "collection" "Der Vertreter zieht auftragsgemäß 500 Euro ein." collection,
  row "zero" "Trotz Inkassoauftrag erfolgt kein Zahlungseingang." unpaid,
  row "collection-open" "Der Zahlungseingang ist belegt, der Auftrag ist ungeklärt." collectionOpen
]

end Examples

def package : BGB.Package :=
  ⟨"agent-commission-entitlement","Provisionsberechtigung und Nachfolge nach § 87 HGB",Examples.cases⟩

end GermanLegalLean.HGB.AgentCommissionEntitlement
