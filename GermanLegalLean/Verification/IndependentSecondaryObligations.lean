import GermanLegalLean.Statutes.BGB.CompulsoryShareStatutoryReductionLimit
import GermanLegalLean.Statutes.BGB.CompulsoryShareTestamentaryAllocation
import GermanLegalLean.Verification.IndependentInternalCompulsoryShare

namespace GermanLegalLean.IndependentSecondaryObligations

open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.IndependentInternalCompulsoryShare
open CompulsoryShareTestamentaryBurden (Appraisal AllocatedLoad ProtectedPosition)
open CompulsoryShareSecondaryBurden (Primary Chain BecameBeneficiary)
open TestamentaryLegacyAllocation (Scope)
open Std.Internal (mkRat)

def primary : Primary := .legacy legatee declined
def boundBurden := gift "Fremdleistungsanordnung Y300" "Leistungsgegenstand der Nebenbeschwer"
def changedPosition := "Erhaltener Nachlasszuwachs aus Ausschlagung Y301"

def originalCharge : TestamentaryChargeExecution.Duty := ⟨⟨boundBurden,.yes⟩,first,first,.yes⟩
def presentCharge : TestamentaryChargeExecution.Duty := ⟨⟨boundBurden,.yes⟩,first,increases,.yes⟩
def gain : BecameBeneficiary := ⟨primary.key,increases,occurred "Zuordnung des verschobenen Anteils Y302" 288,
  changedPosition,.yes⟩
def netAfterCharge (amount := 24000) : Appraisal :=
  value (changedPosition ++ " nach voller Erfüllung dieser sekundären Beschwer") increases (mkRat amount 1)
def innerLoad (amount := 35000) : AllocatedLoad := ⟨measured,right.identity,increases,mkRat amount 1,.yes⟩

def charged : CompulsoryShareSecondaryBurden.Review :=
  ⟨load,primary,gain,⟨primary.key,.charge originalCharge,.charge presentCharge,.yes⟩,
    innerLoad,netAfterCharge,value boundBurden.subject increases 30000,.yes⟩

def underlying (s : Scope) (who : String)
    (role : TestamentaryLegacyAllocation.Burden.Role) : TestamentaryLegacyAllocation.Burden.Facts :=
  ⟨⟨s,.yes⟩,who,⟨s.key,who,role,610,.yes⟩,
    .appoints ⟨s.key,"Genau die bezeichnete Beschwer in dieser Rolle",.yes⟩ who⟩

def nestedLegacy (who : String) (role : TestamentaryLegacyAllocation.Burden.Role) :
    CompulsoryShareTestamentaryBurden.Subject :=
  .legacy (underlying boundBurden who role) third .yes

def nested : CompulsoryShareSecondaryBurden.Review := {charged with
  secondary := ⟨primary.key,nestedLegacy first .legatee,nestedLegacy increases .heir,.yes⟩
  secondaryFullValue := value boundBurden.subject third 30000 }

def ordinaryLegacy := gift "Vermächtnisakte X303" "Rechtlich gewichtete Kapitalforderung X304"
def applicable : CompulsoryShareTestamentaryBurden.Review :=
  ⟨load,.legacy (underlying ordinaryLegacy increases .heir) third .yes,
    ⟨measured,right.identity,increases,40000,.unknown⟩,
    value "Verbleibender Erbteil vor Pflichtteilslast" increases 75000,
    value ordinaryLegacy.subject third 25000,[],.yes,.ordinary .yes,none,.unknown⟩

def corroborated : CompulsoryShareTestamentaryBurden.Review :=
  {applicable with allocated.applicableInternalAllocationFullyDetermined := .yes}

def actualPart : CompulsoryShareStatutoryReductionLimit.Review := ⟨applicable,.separatelyDecided (innerLoad 15000)⟩

def directive : CompulsoryShareTestamentaryAllocation.Directive :=
  ⟨.testament ordinaryLegacy.gift.will "Förmliche interne Begrenzung X305",right.identity,measured,.yes⟩

def bequestEndpoint : CompulsoryShareTestamentaryAllocation.Target :=
  .ordinaryLegacyOrChargeReduction ordinaryLegacy.key
def operativeModification : CompulsoryShareTestamentaryAllocation.Variation :=
  ⟨directive,.heir liable,.legatee ⟨ordinaryLegacy,.yes⟩ third .yes,bequestEndpoint,.differentReductionCap 6000,.yes⟩
def internalAssignment : CompulsoryShareTestamentaryAllocation.Assignment :=
  ⟨directive,liable,liable second,17500,.yes⟩

def beneficiaryMinimum : ProtectedPosition :=
  ⟨{claimant with beneficiary := living third},value "Eigener Pflichtteilswert" third 23000,
   value "Für Eigenpflichtteil anderweitig gesicherter Wert" third 0⟩

set_option maxRecDepth 54000
set_option maxHeartbeats 145000000

theorem a_secondary_charge_or_legacy_can_fill_only_the_compulsory_deficit_of_the_benefiting_party :
    charged.limit = some (mkRat 11000 1) ∧ charged.mayReduce.established ∧
    nested.limit = some (mkRat 11000 1) ∧ nested.mayReduce.established ∧
    ({charged with valueAfterFullyPerformingThisSecondaryBurden := netAfterCharge 35000}.mayReduce).established false ∧
    ({charged with secondaryFullValue.value := 6000}.limit) = some (mkRat 6000 1) ∧
    ({charged with noControllingAlternativeAllocation := .no}.mayReduce).established false := by decide +kernel

theorem the_advantage_and_the_old_operative_burden_follow_that_exact_disclaimer :
    ({charged with beneficiary.confirmedBy.atTime := 233}.mayReduce).established false ∧
    ({charged with beneficiary.confirmedBy.atTime := 415}.mayReduce).established false ∧
    ({charged with beneficiary.receiver := first}.mayReduce).established false ∧
    openGuard ({charged with secondary.sameSecondaryBurdenCarriedWithTheDisclaimedPosition := .unknown}.mayReduce) ∧
    ({charged with secondary.current := .charge {presentCharge with charge.scope.extent := "Fremder Ausschnitt X312"}}.mayReduce).established false :=
  by decide +kernel

theorem different_first_bearers_prevent_reducing_the_exact_same_secondary_charge :
    let another := {presentCharge with firstBearer := absentFromRoster}
    let conflicting := {charged with secondary.current := .charge another}
    originalCharge.firstBearer ≠ another.firstBearer ∧ (originalCharge.scope.key == another.scope.key) ∧
    (originalCharge.guard [CompulsoryShareSecondaryBurden.source]).established ∧
    (another.guard [CompulsoryShareSecondaryBurden.source]).established ∧
    disputed conflicting.mayReduce ∧ !conflicting.mayReduce.established ∧ conflicting.limit.isNone := by decide +kernel

theorem a_legacy_disclaimer_does_not_reduce_an_obligation_solely_imposed_on_its_actor_as_heir :
    let otherRole := nestedLegacy first .heir
    let conflicting := {nested with secondary.original := otherRole}
    ((underlying boundBurden first .heir).role .legatee [CompulsoryShareSecondaryBurden.source]).established false ∧
    !conflicting.mayReduce.established ∧ conflicting.limit.isNone := by decide +kernel

theorem the_same_event_cannot_date_disclaimer_receipt_and_later_confirmation_of_the_acquisition :
    let conflicting := {charged with beneficiary.confirmedBy.name := (declinedEvent).declaration.id}
    (declinedEvent).declaration.received.time = some 246 ∧
    conflicting.beneficiary.confirmedBy.atTime = 288 ∧
    disputed conflicting.mayReduce ∧ !conflicting.mayReduce.established ∧ conflicting.limit.isNone := by decide +kernel

theorem the_permitted_proportional_refusal_uses_only_the_actual_internal_amount_from_the_exact_case :
    actualPart.excludedLoad = some (mkRat 25000 1) ∧ actualPart.excludesAbove.established ∧
    (actualPart.adjustedOrdinary.bind (·.regularReduction)) = some (mkRat 3750 1) ∧
    (CompulsoryShareStatutoryReductionLimit.cashPart ⟨45000,40000,20000⟩).isNone ∧
    CompulsoryShareStatutoryReductionLimit.cashPart ⟨60000,40000,20000⟩ = some (mkRat 40000 1) ∧
    openGuard ({actualPart with applicableAllocation := .unknown}.excludesAbove) ∧
    disputed ({actualPart with ordinary.allocated.applicableInternalAllocationFullyDetermined := .yes}.excludesAbove) := by decide +kernel

theorem the_explicitly_disputed_internal_allocation_still_blocks_the_concrete_reduction_limit :
    let conflicting := {actualPart with ordinary.allocated.applicableInternalAllocationFullyDetermined := .disputed}
    disputed (conflicting.ordinary.allocated.bound (load) increases CompulsoryShareStatutoryReductionLimit.source) ∧
    disputed conflicting.excludesAbove ∧ !conflicting.excludesAbove.established ∧
    conflicting.excludedLoad.isNone ∧ conflicting.adjustedOrdinary.isNone ∧
    let unrelated := {conflicting with ordinary.allocated.right.id := "Andere Forderung außerhalb dieser Last Z314"}
    unrelated.excludedLoad = some (mkRat 25000 1) := by decide +kernel

theorem the_precise_internal_assignment_and_variation_follow_the_attested_will_and_preserve_the_others_floor :
    (internalAssignment.internallyAssigns (load)).established ∧
    ((internalAssignment.toAllocation (load)).map (·.amount)) = some (mkRat 17500 1) ∧
    (operativeModification.ordinaryReduction corroborated) = some (mkRat 6000 1) ∧
    (operativeModification.ordinaryReduction {corroborated with protection := .hasOwnMinimum beneficiaryMinimum}) = some (mkRat 2000 1) ∧
    ({operativeModification with replacement := .noOrdinaryWithholding}.ordinaryReduction corroborated) = some (mkRat 0 1) ∧
    (operativeModification.displaces (load) .postDivisionDefence).established false ∧
    (operativeModification.displaces (load) .legateeMinimum).established false ∧
    openGuard ({operativeModification with directive.lawfullyOperativeInThisPreciseScope := .unknown}.displaces (load) bequestEndpoint) ∧
    ({operativeModification with directive.affectedClaim.id := "Unverbundene Pflichtteilsforderung X317"}.ordinaryReduction corroborated).isNone :=
  by decide +kernel

theorem a_variation_with_a_different_legatee_leaves_the_actual_recipients_rights_unaffected :
    let unrelated := {operativeModification with second := .legatee ⟨ordinaryLegacy,.yes⟩ absentFromRoster .yes}
    applicable.subject.valueHolder = third ∧ unrelated.second.person ≠ third ∧
    (unrelated.displaces (load) bequestEndpoint).established ∧
    (unrelated.ordinaryReduction corroborated).isNone ∧
    (unrelated.reductionFinding corroborated).guard.established false ∧
    (operativeModification.reductionFinding corroborated).guard.established ∧
    let reversed := {operativeModification with first := operativeModification.second,second := operativeModification.first}
    reversed.ordinaryReduction corroborated = some (mkRat 6000 1) ∧
    let finding := operativeModification.finding (load) bequestEndpoint
    finding.subject = (directive.instrument.will.id ++ " · " ++ directive.instrument.clause ++
      " · " ++ bequestEndpoint.label ++ " · " ++ increases ++ " / " ++ third ++ " · " ++ right.identity.id) := by decide +kernel

#print axioms a_secondary_charge_or_legacy_can_fill_only_the_compulsory_deficit_of_the_benefiting_party
#print axioms the_advantage_and_the_old_operative_burden_follow_that_exact_disclaimer
#print axioms different_first_bearers_prevent_reducing_the_exact_same_secondary_charge
#print axioms a_legacy_disclaimer_does_not_reduce_an_obligation_solely_imposed_on_its_actor_as_heir
#print axioms the_same_event_cannot_date_disclaimer_receipt_and_later_confirmation_of_the_acquisition
#print axioms the_permitted_proportional_refusal_uses_only_the_actual_internal_amount_from_the_exact_case
#print axioms the_explicitly_disputed_internal_allocation_still_blocks_the_concrete_reduction_limit
#print axioms the_precise_internal_assignment_and_variation_follow_the_attested_will_and_preserve_the_others_floor
#print axioms a_variation_with_a_different_legatee_leaves_the_actual_recipients_rights_unaffected

end GermanLegalLean.IndependentSecondaryObligations
