import GermanLegalLean.Statutes.BGB.InstalmentWithdrawalPeriods
import GermanLegalLean.Statutes.BGB.DistanceWithdrawalPeriod

namespace GermanLegalLean.BGB.InstalmentWithdrawalWebsite

open ConsumerWithdrawalBasics (Notice)
open DistanceWithdrawalPeriod (WebsiteOffer WebsiteUse WebsiteConfirmation WebsiteUseBasis)
open InstalmentWithdrawalPeriods (Clock websiteSource)

structure OnlineReview where
  withdrawal : ConsumerWithdrawalBasics.Context
  offer : WebsiteOffer
  deriving Repr

def OnlineReview.scope (r : OnlineReview) (clock : Clock) : Guard :=
  let c := clock.delivery
  let offered := r.withdrawal.contract
  .all [clock.scope websiteSource,
    .check "Beide Akten betreffen denselben Ratenlieferungsvertrag, dieselben Beteiligten und Zeitpunkte"
      (c.ref.loan == offered.id && c.ref.borrower == offered.customer && c.ref.lender == offered.business &&
        c.transaction.contract.atTime == offered.atTime && c.transaction.asOf == r.withdrawal.asOf),
    r.withdrawal.namedDeclaration]

private def OnlineReview.origin (r : OnlineReview) (c : Clock) : WebsiteUseBasis :=
  let checked := r.scope c
  .corresponding (if checked.established then .yes else if checked.established false then .no else .unknown)
    "§ 356d Absatz 2 Satz 1 BGB"

def OnlineReview.voluntaryOffer (r : OnlineReview) (c : Clock) : Guard :=
  .all [r.scope c, r.offer.qualifies r.withdrawal]

def OnlineReview.confirmationOwed (r : OnlineReview) (c : Clock) (use : WebsiteUse) (notice : Notice) : Guard :=
  .all [r.scope c,use.confirmationOwed r.offer (r.origin c) r.withdrawal notice]

def OnlineReview.confirmationComplies (r : OnlineReview) (c : Clock) (use : WebsiteUse) (notice : Notice)
    (confirmation : WebsiteConfirmation) : Guard :=
  .all [r.scope c,confirmation.complies use r.offer (r.origin c) r.withdrawal notice]

end GermanLegalLean.BGB.InstalmentWithdrawalWebsite
