import GermanLegalLean.Statutes.BGB.FractionalCommunityManagement

namespace GermanLegalLean.Verification.IndependentFractionalManagement

open GermanLegalLean.BGB

open FractionalCommunity FractionalCommunityManagement
open Obligations (Datum)
open Std.Internal (Rat mkRat)

private def titleAt : Tick := 800
private def right : CommunityKey := ⟨"Gemeinschaftlich bestehendes konkretes dingliches Recht D71","Technische Einheit G38"⟩
private def a := "Amelie Faust"
private def b := "Johann Berning"
private def c := "Mahin Großmann"
private def group : Community := ⟨right,titleAt,[a,b,c],.jointlyHeldRight .yes,.yes⟩
private def shareRegime : StatutoryReview := ⟨right,titleAt,.shareSize,.no,""⟩
private def oppositeRule : StatutoryReview := ⟨right,titleAt,.management,.yes,"Spezielle gesetzliche Verwaltungszuweisung V38"⟩
private def unclear (guard : Guard) : Bool := !guard.established && !guard.established false
private def part (datum : Datum Rat) (expected : Rat) : Bool := match datum with
  | .found r => r == expected
  | _ => false
private def isUnknown (x : Datum Rat) : Bool := match x with | .unknown => true | _ => false
private def doubted : ShareReview := ⟨right,titleAt,.equalInDoubt .yes⟩

private def aShare : RecordedShare := ⟨a,mkRat 6 10⟩
private def bTwo : RecordedShare := ⟨b,mkRat 2 10⟩
private def bFour : RecordedShare := ⟨b,mkRat 4 10⟩
private def cOne : RecordedShare := ⟨c,mkRat 1 10⟩
private def measuredWithPositiveRoom : ShareReview := ⟨right,titleAt,.specified [aShare,bTwo] .yes .unknown⟩
private def measuredNoRoom : ShareReview := ⟨right,titleAt,.specified [aShare,bFour] .yes .unknown⟩
private def measuredAllKnownButShort : ShareReview := ⟨right,titleAt,.specified [aShare,bTwo,cOne] .yes .unknown⟩

private def fruitRegime : StatutoryReview := {shareRegime with issue := .fruits}
private def useRegime : StatutoryReview := {shareRegime with issue := .personalUse}
private def admin : StatutoryReview := {shareRegime with issue := .management}
private def beforeMemberChange : Community := {group with asOf := 790, members := [a,b]}
private def formerFruitRegime : StatutoryReview := {fruitRegime with atTime := 790}
private def rent : CommonFruit := ⟨right,.found 60000,"EUR",⟨"Bereits t790 erzielte Frucht dieser Sache",790,.yes⟩,800,.found 790,.yes⟩
private def weights : ShareReview := ⟨right,titleAt,.specified [aShare,bTwo,⟨c,mkRat 2 10⟩] .yes .yes⟩
private def formerShareRegime : StatutoryReview := {shareRegime with atTime := 790}
private def formerWeights : ShareReview := ⟨right,790,.specified [aShare,bFour] .yes .yes⟩
private def evaluation := rent.amount group fruitRegime shareRegime weights c
private def laterEffectiveAllocation := {rent with legallyRelevantAllocationTime := .found 800}

theorem a_known_fraction_and_fruit_value_allow_an_exact_amount_for_an_entitled_member :
    (laterEffectiveAllocation.entitled group fruitRegime a).established ∧
    part (rent.amount beforeMemberChange formerFruitRegime formerShareRegime formerWeights a) (mkRat 36000 1) ∧
    ({laterEffectiveAllocation with grossValue := .unknown}.entitled group fruitRegime a).established ∧
    isUnknown ({laterEffectiveAllocation with grossValue := .unknown}.amount group fruitRegime shareRegime weights a) ∧
    ({laterEffectiveAllocation with fruitOfExactlyThisCommonObject := .no}.entitled group fruitRegime a).established false := by decide

theorem past_fruit_follows_its_legally_determined_share_date :
    (rent.entitled beforeMemberChange formerFruitRegime c).established false ∧
    (rent.entitled group fruitRegime c).established false ∧ isUnknown evaluation ∧
    part (laterEffectiveAllocation.amount group fruitRegime shareRegime weights c) (mkRat 12000 1) ∧
    unclear ({rent with legallyRelevantAllocationTime := .unknown}.entitled group fruitRegime c) := by decide

private def regularUse : ContemporaneousUse := ⟨right,a,"Zugeordnete Benutzung im festgelegten Umfang",titleAt,.no⟩
private def action : ManagementMeasure := ⟨right,"Sicherungsmaßnahme U59",titleAt,a,"Abdeckung des undichten gemeinschaftlichen Bauteils"⟩
private def needed : Preservation := ⟨action,.yes,.pending 800 .yes⟩

theorem use_and_necessary_preservation_and_the_prior_consent_demand_follow_separate_conditions :
    (regularUse.permitted group useRegime).established ∧
    ({regularUse with interferesWithOtherParticipantsUse := .yes}.permitted group useRegime).established false ∧
    unclear ({regularUse with interferesWithOtherParticipantsUse := .unknown}.permitted group useRegime) ∧
    (collectiveManagement group admin).established ∧
    (needed.individualAuthority group admin).established ∧
    (needed.priorConsentClaim group admin).established ∧
    ({needed with necessaryForKeepingTheCommonObject := .no}.individualAuthority group admin).established false ∧
    unclear ({needed with execution := .unknown}.priorConsentClaim group admin) ∧
    ({needed with execution := .carriedOut ⟨action.question,799,.yes⟩}.priorConsentClaim group admin).established false ∧
    unclear ({needed with execution := .pending 799 .yes}.priorConsentClaim group admin) ∧
    (needed.priorConsentClaim group admin).established := by decide

#print axioms a_known_fraction_and_fruit_value_allow_an_exact_amount_for_an_entitled_member
#print axioms past_fruit_follows_its_legally_determined_share_date
#print axioms use_and_necessary_preservation_and_the_prior_consent_demand_follow_separate_conditions

end GermanLegalLean.Verification.IndependentFractionalManagement
