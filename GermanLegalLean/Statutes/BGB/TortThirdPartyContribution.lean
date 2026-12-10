import GermanLegalLean.Statutes.BGB.TortThirdPartyDamage
import GermanLegalLean.Statutes.BGB.DamageCompensation

namespace GermanLegalLean.BGB.TortThirdPartyContribution

open TortThirdPartyDamage
open TortPersonalDamage (TortInjury)
open DamageCompensation (Matter Mitigation)
open Obligations (Datum)
open Std.Internal (Rat)
open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)

abbrev contributionSource := "bgb.846.1.section_254_applies_to_fault_of_the_primary_victim_contributing_to_the_third_partys_loss"

inductive ThirdPartyClaim where
  | funeral (cost : FuneralCost) (death : DeathRecord)
  | lostMaintenance (lost : LostMaintenance) (death : DeathRecord)
  | bereavement (damages : BereavementCompensation) (death : DeathRecord)
  | lostServices (services : LostServices)
  deriving Repr

def ThirdPartyClaim.key : ThirdPartyClaim → ThirdPartyKey
  | .funeral cost _ => cost.key
  | .lostMaintenance lost _ => lost.key
  | .bereavement damages _ => damages.key
  | .lostServices services => services.key

def ThirdPartyClaim.established (claim : ThirdPartyClaim) (injury : TortInjury) (asOf : Tick) : Guard :=
  match claim with
  | .funeral costs death => costs.compensation injury death asOf
  | .lostMaintenance lost death => lost.basis injury death asOf
  | .bereavement damages death => damages.basis injury death asOf
  | .lostServices services => services.basis injury asOf

def ThirdPartyClaim.firstQualifyingEvent : ThirdPartyClaim → Occurrence
  | .funeral _ death | .lostMaintenance _ death | .bereavement _ death => death.death
  | .lostServices services => services.lostAt

def ThirdPartyClaim.establishedPrincipal : ThirdPartyClaim → Datum Nat
  | .funeral cost _ => cost.amount
  | .bereavement damages _ =>
    match damages.appropriateSumAssessed with
    | .yes => damages.proportionateSum
    | .disputed => .disputed
    | _ => .unknown
  | .lostMaintenance .. | .lostServices .. => .unknown

structure ContributionReview where
  key : ThirdPartyKey
  lossOccurrence : Occurrence
  exactOccurrenceOfThisThirdPartyLoss : Evidence := .unknown
  lawAppliesToThisThirdPartyLoss : Evidence := .unknown
  assessment : Mitigation
  principalAmountReviewedForThisLoss : Evidence := .unknown
  deriving Repr

def ContributionReview.boundLoss (review : ContributionReview) (claim : ThirdPartyClaim) (injury : TortInjury) (asOf : Tick) :
    Guard :=
  if review.key != claim.key || review.assessment.victimRole != injury.key.injured then
    gap contributionSource "Der Erstverletzte als Träger des Mitverschuldens an genau diesem Schaden der drittberechtigten Person"
  else .all [claim.established injury asOf,
    review.lossOccurrence.observed asOf "Festgestellter Eintritt der konkret bezeichneten Schadensposition des Dritten" [contributionSource],
    PaidBusinessManagement.chronology contributionSource [claim.firstQualifyingEvent,review.lossOccurrence],
    .check "Der konkret geprüfte Drittschaden entstand frühestens im Zeitpunkt des zugehörigen Todes oder Entgangs"
      (claim.firstQualifyingEvent.atTime ≤ review.lossOccurrence.atTime),
    fact contributionSource "Das bezeichnete Ereignis betrifft gerade den geprüften Drittschaden"
      review.exactOccurrenceOfThisThirdPartyLoss,
    fact contributionSource "Der gepinnte Normstand gilt für diese konkrete Schadensfolge" review.lawAppliesToThisThirdPartyLoss]

/-- Der Erstverletzte nimmt für die Prüfung des Verschuldens die Rolle aus § 254 ein.
    In der Sachprüfung bleibt die drittberechtigte Person im Anspruchsschlüssel erhalten. -/
def ContributionReview.asMitigationMatter (review : ContributionReview) (claim : ThirdPartyClaim)
    (injury : TortInjury) (asOf : Tick) : Matter :=
  let key := claim.key
  let verified := review.boundLoss claim injury asOf
  let evidence := if verified.established then Evidence.yes
                  else if verified.established false then .no
                  else if verified.gaps.any (·.evidence == .disputed) then .disputed else .unknown
  let claimId := key.component ++ " (" ++ key.claimant ++ ")"
  ⟨⟨claimId,injury.key.injured,injury.key.debtor,review.lossOccurrence.name,key.component⟩,
    review.lossOccurrence.atTime,asOf,review.lawAppliesToThisThirdPartyLoss,
    {subject := claimId, alreadyLiable := evidence}⟩

def ContributionReview.applies (review : ContributionReview) (claim : ThirdPartyClaim) (injury : TortInjury) (asOf : Tick) : Guard :=
  let (origin,warning,mitigation) := review.assessment.candidates (review.asMitigationMatter claim injury asOf)
  .all [review.boundLoss claim injury asOf,.any [origin,warning,mitigation]]

def ContributionReview.principal (review : ContributionReview) (claim : ThirdPartyClaim) : Datum Nat :=
  if review.key != claim.key then .unknown
  else match claim.establishedPrincipal,review.assessment.originalSum with
  | .disputed,_ | _,.disputed => .disputed
  | .found established,.found entered => if established == entered then .found established else .disputed
  | .found established,.unknown => .found established
  | .unknown,entered =>
    match review.principalAmountReviewedForThisLoss with
    | .yes => entered
    | .disputed => .disputed
    | _ => .unknown

def ContributionReview.adjustedPayment (review : ContributionReview) (claim : ThirdPartyClaim)
    (injury : TortInjury) (asOf : Tick) : Option Rat :=
  if !(review.applies claim injury asOf).established then none
  else
    let understood := {review.assessment with originalSum := review.principal claim}
    understood.payable (review.asMitigationMatter claim injury asOf)

end GermanLegalLean.BGB.TortThirdPartyContribution
