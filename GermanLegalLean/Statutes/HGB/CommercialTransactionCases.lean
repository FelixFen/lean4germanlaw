import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialTransaction
namespace Examples

def base := CommercialBusiness.Examples.establishedTrade
def merchant : Party := ⟨base.business.operator,base,.ordinary,.yes⟩
def counterpartyOperation := { base with business := ⟨"Geschäft B","Franz Linden"⟩ }
def customer : Party := ⟨counterpartyOperation.business.operator,counterpartyOperation,.excluded,.yes⟩
def secondMerchant : Party := { customer with merchantBasis := .ordinary }
def privateMerchant : Party := { merchant with relatesToOperation := .no }
def unclearRelationship : Party := { merchant with relatesToOperation := .unknown }
def disputedRelationship : Party := { merchant with relatesToOperation := .disputed }
def unclearMerchant : Party := { merchant with merchantBasis := .unresolved }
def differentPerson : Party := { merchant with id := "Eine andere Person" }
def assessment : CompanyRegister.Assessment := ⟨"Vorgang A",base.atTime,.yes⟩
def deal : Deal := ⟨"Vertrag A",.legalTransaction,.occurred ⟨date("2026-03-10"),0⟩,assessment⟩
def relatedAct : Deal := { deal with kind := .comparableCommercialAct }
def tort : Deal := { deal with kind := .otherAct }
def futureDeal : Deal := { deal with made := .occurred ⟨date("2027-01-01"),0⟩ }
def transactionOpen : Deal := { deal with made := .unknown }

set_option maxHeartbeats 600000

theorem commercial_transactions_require_merchant_and_operational_relationship :
    (deal.isCommercialFor merchant).established ∧ (deal.isCommercialFor secondMerchant).established ∧
    (deal.isCommercialFor privateMerchant).established false ∧ (deal.isCommercialFor customer).established false ∧
    (deal.isCommercialFor differentPerson).established false := by decide

theorem legal_transactions_and_comparable_acts_are_distinct_from_unrelated_acts :
    (relatedAct.isCommercialFor merchant).established ∧ (tort.isCommercialFor merchant).established false ∧
    (futureDeal.isCommercialFor merchant).established false := by decide

theorem incomplete_facts_do_not_resolve_commercial_status :
    !((deal.isCommercialFor unclearRelationship).established || (deal.isCommercialFor unclearRelationship).established false) ∧
    !((deal.isCommercialFor disputedRelationship).established || (deal.isCommercialFor disputedRelationship).established false) ∧
    !((deal.isCommercialFor unclearMerchant).established || (deal.isCommercialFor unclearMerchant).established false) ∧
    !((transactionOpen.isCommercialFor merchant).established || (transactionOpen.isCommercialFor merchant).established false) := by decide

private def row (id details : String) (d : Deal) (p : Party) : BGB.PackageCase :=
  let check := d.assessment
  ⟨"hgb-commercial-transaction-" ++ id,details,[
    check.finding "merchant-at-transaction" [definitionSource] "Die geprüfte Partei ist im Zeitpunkt des Geschäfts Kaufmann"
      (d.partyIsMerchant p definitionSource),
    check.finding definitionSource [definitionSource] "Das Geschäft ist für die geprüfte Partei ein Handelsgeschäft"
      (d.isCommercialFor p)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ordinary-operation" "Eine Kaufmannsfrau bestellt Ware für den laufenden Geschäftsbetrieb." deal merchant,
  row "supporting-operation" "Der Vertrag eines Kaufmanns dient als Hilfsgeschäft der Ausstattung seines Betriebs." deal merchant,
  row "private-deal" "Das Geschäft eines Kaufmanns ist nachweislich seiner privaten Sphäre zuzuordnen." deal privateMerchant,
  row "not-a-merchant" "Die geprüfte Partei ist trotz des Bezugs zu ihrer Tätigkeit kein Kaufmann." deal customer,
  row "separate-merchant" "Auch der andere beteiligte Kaufmann schließt das Geschäft für seinen eigenen Betrieb." deal secondMerchant,
  row "wrong-operator" "Die kaufmännische Tätigkeit einer anderen Person wird dem Handelnden zugerechnet, obwohl er nicht ihr Unternehmensträger ist." deal differentPerson,
  row "comparable-act" "Der Kaufmann nimmt eine geschäftsähnliche Handlung im Betrieb seines Handelsgewerbes vor." relatedAct merchant,
  row "non-transactional-act" "Der Vorgang ist eine unerlaubte Handlung und kein Betriebsgeschäft." tort merchant,
  row "not-yet" "Das bezeichnete Geschäft wird erst nach dem Prüfungsstichtag vorgenommen." futureDeal merchant,
  row "status-open" "Die Kaufmannseigenschaft im maßgeblichen Zeitpunkt ist ungeklärt." deal unclearMerchant,
  row "operation-open" "Ob das Geschäft zum Betrieb gehört, lässt sich anhand der Tatsachen noch nicht feststellen." deal unclearRelationship,
  row "operation-disputed" "Die Parteien streiten über den betrieblichen Bezug des Geschäfts." deal disputedRelationship,
  row "occurrence-open" "Ob der Vertrag bereits zustande gekommen ist, bleibt offen." transactionOpen merchant
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-transaction","Handelsgeschäft und Betriebsbezug nach § 343 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialTransaction
