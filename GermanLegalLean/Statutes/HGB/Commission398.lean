import GermanLegalLean.Statutes.HGB.Commission397

namespace GermanLegalLean.HGB.Commission398

abbrev satisfactionSource := "hgb.398.1.satisfaction-also-from-agent-owned-goods"

structure Review where
  security : Commission397.Review
  remediesAvailable : Evidence
  deriving Repr

def Review.agentOwnedSecurity (r : Review) : Guard := .all [
  r.security.claim.securedCategory r.security.contract,
  r.security.control,
  r.security.agentOwnedGoods]

def Review.satisfaction (r : Review) : Guard := .all [
  .any [r.security.lien,r.agentOwnedSecurity],
  .fact "Die einschlägigen Pfandverwertungsvoraussetzungen liegen für die konkrete Maßnahme vor"
    r.remediesAvailable [satisfactionSource]]

end GermanLegalLean.HGB.Commission398
