import GermanLegalLean.Statutes.HGB.CommercialTransactionEffects

namespace GermanLegalLean.HGB.CommercialGenericQuality

abbrev standardSource := "hgb.360.1.commercial-average-kind-and-quality"

inductive GoodsIdentification where
  | byGenus (genus : String)
  | individuallyIdentified | service | unresolved
  deriving Repr

structure Review where
  transaction : CommercialTransactionEffects.Transaction
  debtor : CommercialTransactionEffects.Side
  subject : GoodsIdentification
  goodsObligationExists : Evidence
  moreSpecificTermsGovern : Evidence
  deriving Repr

def Review.standardApplies (r : Review) : Guard := .all [
  r.transaction.ruleApplies .commercialForAffectedParty r.debtor,
  .fact "Aus dem Handelsgeschäft schuldet der Kaufmann die bezeichnete Leistung"
    r.goodsObligationExists [standardSource],
  match r.subject with
  | .byGenus genus => .check "Die Ware ist lediglich durch eine bestimmte Gattung bezeichnet" (!genus.isEmpty)
  | .individuallyIdentified | .service => .bottom
  | .unresolved => .fact "Leistungspflicht und Einordnung als Gattungsware sind ungeklärt" .unknown [standardSource],
  .deny (.fact "Für die Frage der Art und Güte gelten vorrangige Anforderungen"
    r.moreSpecificTermsGovern [standardSource])]

structure OfferedGoods where
  dealId : String
  genus : String
  inRelevantTrade : Evidence
  meetsAverageKind : Evidence
  meetsAverageQuality : Evidence
  deriving Repr

def Review.offeredGoodsMeetStandard (r : Review) (o : OfferedGoods) : Guard := .all [
  r.standardApplies,
  .check "Das Leistungsangebot gehört zur geprüften Verbindlichkeit" (o.dealId == r.transaction.deal.id),
  match r.subject with
  | .byGenus genus => .check "Die angebotene Ware gehört gerade zur geschuldeten Gattung" (o.genus == genus)
  | _ => .bottom,
  .fact "Die Ware ist Handelsgut der relevanten Verkehrskreise" o.inRelevantTrade [standardSource],
  .fact "Die angebotene Ware genügt dem Maßstab mittlerer Art" o.meetsAverageKind [standardSource],
  .fact "Die angebotene Ware genügt dem Maßstab mittlerer Güte" o.meetsAverageQuality [standardSource]]

end GermanLegalLean.HGB.CommercialGenericQuality
