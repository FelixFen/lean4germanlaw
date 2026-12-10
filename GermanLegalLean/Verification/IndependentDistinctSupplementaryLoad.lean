import GermanLegalLean.Verification.IndependentCompulsoryBurden

namespace GermanLegalLean.IndependentDistinctSupplementaryLoad

open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.IndependentCompulsoryBurden

def doneeBasis : CompulsoryShareClaimSuccession.Entitlement :=
  .reviewed (eligible).key debtorName "§ 2329 Abs. 1 · unabhängig als Beschenkter in Anspruch genommen" .yes
def doneeRight : CompulsoryShareClaimSuccession.Claim :=
  {right with basis := doneeBasis,identity.legalOrigin := doneeBasis.origin.getD ""}

def doneeBurden : CompulsoryShareTestamentaryBurden.Load :=
  {burdenAmount with right := doneeRight,debtCapacity := .personalLiabilityOfDonee}

def supplementBasis : CompulsoryShareClaimSuccession.Entitlement :=
  .reviewed (eligible).key debtorName "§ 2325 Abs. 1 · gesondert geprüfter Anspruch gegen den Erben" .yes
def supplementRight : CompulsoryShareClaimSuccession.Claim :=
  {right with basis := supplementBasis,identity.legalOrigin := supplementBasis.origin.getD ""}
def supplementBurden : CompulsoryShareTestamentaryBurden.Load :=
  {burdenAmount with right := supplementRight,debtCapacity := .separatelyVerifiedHeirLiability supplementRight.identity .yes}

set_option maxRecDepth 36000
set_option maxHeartbeats 94000000

theorem a_liability_as_donee_cannot_be_used_as_the_heirs_estate_burden_without_a_distinct_legal_basis :
    let subject := {regular with allocated.right := doneeRight.identity,load := doneeBurden}
    let afterPartition := {debtorReview with load := {doneeBurden with balance.value := 40000}}
    doneeRight.arises.established ∧ (doneeBurden.bound CompulsoryShareTestamentaryBurden.legacySource).established false ∧
    subject.regularReduction.isNone ∧ afterPartition.refusalCeiling.isNone := by decide +kernel

theorem a_separately_established_heir_liability_is_distinct_from_an_unexamined_or_foreign_capacity :
    let src := CompulsoryShareTestamentaryBurden.legacySource
    (supplementBurden.bound src).established ∧
    uncertain ({supplementBurden with debtCapacity := .fromOrdinaryCompulsoryEntitlement}.bound src) ∧
    ({supplementBurden with debtCapacity := .separatelyVerifiedHeirLiability doneeRight.identity .yes}.bound src).established false := by decide +kernel

#print axioms a_liability_as_donee_cannot_be_used_as_the_heirs_estate_burden_without_a_distinct_legal_basis
#print axioms a_separately_established_heir_liability_is_distinct_from_an_unexamined_or_foreign_capacity

end GermanLegalLean.IndependentDistinctSupplementaryLoad
