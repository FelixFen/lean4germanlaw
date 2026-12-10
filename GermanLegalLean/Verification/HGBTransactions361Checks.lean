import GermanLegalLean.Statutes.HGB.CommercialLocalStandardsCases

namespace GermanLegalLean.HGB.Verification

open CommercialLocalStandards.Examples

set_option maxHeartbeats 600000

theorem section_361_identical_currency_names_do_not_replace_the_performance_place :
    let anotherPlace := { currencyStandard with place := "Leistungsort B" }
    (currency.matchesLocalStandard anotherPlace "Euro").established false := by decide

theorem section_361_proved_local_usage_does_not_resolve_disputed_contract_terms :
    let disputed := { timeReckoning with interpretationInDoubt := .disputed }
    let finding := disputed.localStandardGoverns timeStandard
    !(finding.established || finding.established false) := by decide

#print axioms section_361_identical_currency_names_do_not_replace_the_performance_place
#print axioms section_361_proved_local_usage_does_not_resolve_disputed_contract_terms

end GermanLegalLean.HGB.Verification
