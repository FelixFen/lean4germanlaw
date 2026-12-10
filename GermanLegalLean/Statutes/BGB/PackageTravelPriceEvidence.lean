import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence

namespace GermanLegalLean.BGB.PackageTravelPriceEvidence

open PackageTravelContracts (Trip fact)
open PackageTravelChangeEvidence (Booking)
open Obligations (Datum)

/-- Only an established total can contradict a numerical contract-price allocation.
    Rules requiring an amount still make their own positive evidential requirements. -/
def withinKnownTotal (share : Datum Nat) (b : Booking) (t : Trip) (source : String) : Guard :=
  match share.value?, b.priceValue with
  | some part,some total =>
    if (b.withPrice t source (fun _ => .top)).established && total < part then
      fact source "Zugeordneter Preisanteil übersteigt den nachgewiesenen gesamten vereinbarten Reisepreis" .disputed
    else .top
  | _,_ => .top

end GermanLegalLean.BGB.PackageTravelPriceEvidence
