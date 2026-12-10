import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.Commission406

abbrev differentTransactionSource := "hgb.406.1.1.professional-commission-other-transaction"
abbrev occasionalCommissionSource := "hgb.406.1.2.merchant-incidental-commission"
abbrev productionSource := "hgb.406.2.1.custom-manufactured-movable"

structure Engagement where
  assessment : CompanyRegister.Assessment
  id : String
  agent : String
  principal : String
  subjectId : String
  undertookToConclude : Evidence
  inOwnName : Evidence
  forPrincipalsAccount : Evidence
  partOfAgentsCommercialBusiness : Evidence
  actorIsCommissionAgent : Evidence
  partOfProfessionalCommissionActivity : Evidence
  actorIsMerchant : Evidence
  transactionDifferentFrom383 : Evidence
  deliveryOfMovable : Evidence
  nonFungible : Evidence
  needsManufacture : Evidence
  manufacturerMustProcureMaterials : Evidence
  deriving Repr

def Engagement.scope (e : Engagement) (source : String) : Guard := .all [
  e.assessment.scope source,
  .check "Auftrag, Parteien und Geschäftsgegenstand sind bezeichnet"
    (!e.id.isEmpty && !e.agent.isEmpty && !e.principal.isEmpty && !e.subjectId.isEmpty &&
      e.agent != e.principal),
  .fact "Der Handelnde hat übernommen, das bezeichnete Geschäft zu schließen" e.undertookToConclude [source],
  .fact "Das Ausführungsgeschäft wird im eigenen Namen geschlossen"
    e.inOwnName [source],
  .fact "Der Handelnde schließt das Geschäft für Rechnung des anderen"
    e.forPrincipalsAccount [source]]

def Engagement.otherTransactionOfCommissionAgent (e : Engagement) : Guard := .all [
  e.scope differentTransactionSource,
  .fact "Der Handelnde ist Kommissionär" e.actorIsCommissionAgent [differentTransactionSource],
  .fact "Das konkrete Geschäft gehört zum Betrieb seines Handelsgewerbes"
    e.partOfAgentsCommercialBusiness [differentTransactionSource],
  .fact "Es handelt sich um ein Geschäft anderer Art als nach § 383"
    e.transactionDifferentFrom383 [differentTransactionSource]]

def Engagement.incidentalCommissionOfMerchant (e : Engagement) : Guard := .all [
  e.scope occasionalCommissionSource,
  .fact "Der Handelnde ist Kaufmann" e.actorIsMerchant [occasionalCommissionSource],
  .deny (.fact "Der handelnde Kaufmann ist bereits Kommissionär" e.actorIsCommissionAgent
    [occasionalCommissionSource]),
  .fact "Die Übernahme des konkreten Auftrags gehört zum Betrieb seines Handelsgewerbes"
    e.partOfAgentsCommercialBusiness [occasionalCommissionSource]]

def Engagement.equivalentToPurchaseOrSaleCommission (e : Engagement) : Guard := .all [
  e.scope productionSource,
  .any [
    .all [
      .fact "Der Handelnde ist Kommissionär" e.actorIsCommissionAgent [productionSource],
      .fact "Der konkrete Auftrag ist Teil seiner gewerbsmäßigen Kommissionstätigkeit"
        e.partOfProfessionalCommissionActivity [productionSource]],
    .all [
      .fact "Der Handelnde ist Kaufmann" e.actorIsMerchant [productionSource],
      .fact "Die Übernahme des Auftrags gehört zum Betrieb seines Handelsgewerbes"
        e.partOfAgentsCommercialBusiness [productionSource]]],
  .fact "Kommissionsgegenstand ist die Lieferung einer beweglichen Sache"
    e.deliveryOfMovable [productionSource],
  .fact "Die bewegliche Sache ist nicht vertretbar" e.nonFungible [productionSource],
  .fact "Die Sache ist erst herzustellen" e.needsManufacture [productionSource],
  .fact "Der Unternehmer muss den für die Herstellung benötigten Stoff beschaffen"
    e.manufacturerMustProcureMaterials [productionSource]]

end GermanLegalLean.HGB.Commission406
