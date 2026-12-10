import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission389

abbrev remedySource := "hgb.389.1.1.seller-remedies-for-principal-omission"

structure Review where
  commission : Commission383.Contract
  goods : String
  principalMustGiveDirections : Evidence
  omittedDueDirections : Evidence
  deriving Repr

def Review.remedies (r : Review) : Guard := .all [
  r.commission.qualifies,
  r.commission.matchingTransaction r.commission.id r.goods,
  .fact "Der Kommittent war nach Lage der Sache zur Verfügung über das Gut verpflichtet"
    r.principalMustGiveDirections [remedySource],
  .fact "Der Kommittent hat die gebotene Verfügung bis zum Prüfzeitpunkt unterlassen"
    r.omittedDueDirections [remedySource]]

def Review.canDeposit (r : Review) (secureStorage : Evidence) : Guard := .all [
  r.remedies,
  .fact "Das Gut wird in einem öffentlichen Lagerhaus oder sonst in sicherer Weise hinterlegt"
    secureStorage [remedySource]]

inductive SaleMethod where
  | publicAuction
  | privateSale (marketPrice authorisedSeller currentPrice : Evidence)
  | other
  deriving Repr

structure Sale where
  method : SaleMethod
  warned : Evidence
  perishable : Evidence
  imminentDanger : Evidence
  warningImpracticable : Evidence
  deriving Repr

def Sale.allowed (s : Sale) (r : Review) : Guard := .all [
  r.remedies,
  .any [
    .fact "Der Verkauf wurde vorher angedroht" s.warned [remedySource],
    .all [
      .fact "Das Gut ist dem Verderb ausgesetzt" s.perishable [remedySource],
      .fact "Es besteht Gefahr im Verzug" s.imminentDanger [remedySource]],
    .fact "Die vorherige Androhung ist aus anderen Gründen untunlich" s.warningImpracticable [remedySource]],
  match s.method with
  | .publicAuction => .top
  | .privateSale marketPrice authorisedSeller currentPrice => .all [
    .fact "Das Gut hat einen Börsen- oder Marktpreis" marketPrice [remedySource],
    .fact "Der freihändige Verkäufer ist öffentlich hierzu ermächtigt oder zur öffentlichen Versteigerung befugt"
      authorisedSeller [remedySource],
    .fact "Der Verkauf erfolgt zum laufenden Preis" currentPrice [remedySource]]
  | .other => .bottom]

end GermanLegalLean.HGB.Commission389
