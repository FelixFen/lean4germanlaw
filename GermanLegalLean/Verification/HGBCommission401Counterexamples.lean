import GermanLegalLean.Statutes.HGB.Commission401Cases

namespace GermanLegalLean.HGB.Verification

open Commission401.Examples

theorem section_401_market_trade_does_not_depend_on_diligent_opportunity :
    unavailablePrice.passesOnBetterPrice.established false ∧
    (unavailablePrice.respectsAgreedPrice actualMarketTrade).established := by decide

theorem section_401_actual_dispatch_cutoff_and_exact_market_identification :
    let offMarket := { actualMarketTrade with onExchangeOrMarket := .no }
    let missingRecipient := { actualMarketTrade with counterparty := "" }
    let beforeDispatch := { actualMarketTrade with concluded := .occurred ⟨date("2026-06-11"),999⟩ }
    (baseline.respectsAgreedPrice beforeDispatch).established ∧
    (baseline.respectsAgreedPrice sameTimeTrade).established false ∧
    (baseline.respectsAgreedPrice offMarket).established false ∧
    (baseline.respectsAgreedPrice missingRecipient).established false := by decide

#print axioms section_401_market_trade_does_not_depend_on_diligent_opportunity
#print axioms section_401_actual_dispatch_cutoff_and_exact_market_identification

end GermanLegalLean.HGB.Verification
