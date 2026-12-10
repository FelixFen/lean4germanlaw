import GermanLegalLean.Verification.IndependentInternalCompulsoryShare

namespace GermanLegalLean.IndependentLegacyAccretionBurden

open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.IndependentInternalCompulsoryShare
open Std.Internal (mkRat)

def continuing := "Fortbestehender Mitvermächtnisnehmer V225"

def accretion : TestamentaryLegacyAccretion.Accretion.Facts :=
  let l := legatee.grant.legacy
  let lost : TestamentaryLegacyAccretion.Accretion.LossKey :=
    ⟨l.scope.key,first,"Ausgeschlagener Anteil U226",(declinedEvent).declaration.id,246⟩
  let examination : TestamentaryLegacyAccretion.Accretion.Examination := ⟨lost,l.scope.key.extent,.yes⟩
  ⟨l,
    .independentlyCertified ⟨l.scope.key,610,
      ⟨[⟨first,lost.appointment,none,mkRat 1 3⟩,⟨continuing,"Fortbestehender Anteil U227",none,mkRat 2 3⟩],0⟩,.yes,.yes⟩,
    lost,.renunciation ⟨lost,increases,increases,.at 246,.yes,.yes,.opening .yes⟩,
    .noneInThisScope examination,.missingAfterReview examination,
    [⟨lost,continuing,"Fortbestehender Anteil U227",246,.yes⟩],.yes,.yes⟩

def gain : CompulsoryShareLegacyDisclaimerBurden.Advantage :=
  ⟨elective.key,continuing,"Geldwert genau des angewachsenen Drittels U228",
    value "Geldwert genau des angewachsenen Drittels U228" continuing 12000,
   .accretion accretion .allRemaining (value bestowed.subject continuing 36000)⟩

def actual : CompulsoryShareLegacyDisclaimerBurden.Review := {
  allocatedAfterDisclaimer with
  benefitingParty := .legatee elective.legacy continuing .yes
  advantage := gain }

set_option maxRecDepth 45000
set_option maxHeartbeats 110000000

theorem the_same_election_and_exact_increment_limit_a_colegatees_internal_burden :
    actual.internallyOwed = some (mkRat 12000 1) ∧
    ({actual with advantage.assessedIncrease.value := 23999}.positiveBurden).established false ∧
    ({actual with election := {actualRenunciation := some (declinedEvent 247)}}.internallyOwed).isNone ∧
    ({actual with benefitingParty := .legatee elective.legacy "Fremde Mitbedachte U229" .yes}.internallyOwed).isNone := by decide +kernel

#print axioms the_same_election_and_exact_increment_limit_a_colegatees_internal_burden

end GermanLegalLean.IndependentLegacyAccretionBurden
