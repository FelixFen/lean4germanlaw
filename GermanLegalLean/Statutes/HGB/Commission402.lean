import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission402

abbrev protectedPriceRulesSource := "hgb.402.1.principal-adverse-price-deviations-prohibited"

inductive Rule where
  | selfEntryAuthority | priceAccounting | afterMarketClose | specifiedRate
  | officialPrice | betterObtainablePrice | earlierThirdPartyPrice | other | unknown
  deriving Repr

def Rule.protected : Rule → Evidence
  | .priceAccounting | .afterMarketClose | .specifiedRate | .officialPrice
  | .betterObtainablePrice | .earlierThirdPartyPrice => .yes
  | .selfEntryAuthority | .other => .no
  | .unknown => .unknown

structure Clause where
  contract : Commission383.Contract
  agreedByParties : Evidence
  target : Rule
  departsFromRule : Evidence
  adverseToPrincipal : Evidence
  deriving Repr

def Clause.prohibitedDeviation (c : Clause) : Guard := .all [
  c.contract.qualifies,
  .fact "Die Parteien haben die Abrede getroffen" c.agreedByParties [protectedPriceRulesSource],
  .fact "Die Abrede betrifft einen in § 402 genannten Preis- oder Rechenschaftstatbestand"
    c.target.protected [protectedPriceRulesSource],
  .fact "Die Abrede weicht von dieser Regel ab" c.departsFromRule [protectedPriceRulesSource],
  .fact "Die Abweichung benachteiligt den Kommittenten" c.adverseToPrincipal [protectedPriceRulesSource]]

end GermanLegalLean.HGB.Commission402
