import GermanLegalLean.Statutes.BGB.FractionalCommunity

namespace GermanLegalLean.Verification.IndependentFractionalShares

open GermanLegalLean.BGB

open FractionalCommunity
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

theorem a_special_statutory_basis_for_another_issue_does_not_displace_this_share_regime :
    (shareRegime.fractionalRegime group .shareSize).established ∧
    (oppositeRule.fractionalRegime group .management).established false ∧
    unclear (oppositeRule.fractionalRegime group .shareSize) ∧
    unclear ({shareRegime with substitutingStatutoryRuleApplies := .unknown}.fractionalRegime group .shareSize) ∧
    ({shareRegime with atTime := 801}.fractionalRegime group .shareSize).established = false := by decide

theorem the_doubt_rule_uses_the_verified_roster_and_legally_confirmed_doubt :
    (doubted.equality group shareRegime).established ∧
    part (doubted.apportioned group shareRegime a) (mkRat 1 3) ∧
    isUnknown (doubted.apportioned {group with rosterComplete := .unknown} shareRegime a) ∧
    isUnknown ({doubted with determination := .equalInDoubt .unknown}.apportioned group shareRegime a) ∧
    (measuredWithPositiveRoom.equality group shareRegime).established false ∧
    part (measuredWithPositiveRoom.apportioned group shareRegime a) (mkRat 6 10) ∧
    isUnknown (measuredWithPositiveRoom.apportioned group shareRegime c) := by decide

private def isDisputed (x : Datum Rat) : Bool := match x with | .disputed => true | _ => false

theorem unambiguous_membership_and_exact_fractions_are_checked_for_compatibility :
    (group.formed equalSource).established ∧
    isDisputed (measuredNoRoom.apportioned group shareRegime a) ∧
    isDisputed (measuredNoRoom.apportioned group shareRegime b) ∧
    isDisputed (measuredNoRoom.apportioned group shareRegime c) ∧
    isDisputed (measuredAllKnownButShort.apportioned group shareRegime c) ∧
    part (measuredAllKnownButShort.apportioned {group with rosterComplete := .unknown} shareRegime c) (mkRat 1 10) := by decide

#print axioms a_special_statutory_basis_for_another_issue_does_not_displace_this_share_regime
#print axioms the_doubt_rule_uses_the_verified_roster_and_legally_confirmed_doubt
#print axioms unambiguous_membership_and_exact_fractions_are_checked_for_compatibility

end GermanLegalLean.Verification.IndependentFractionalShares
