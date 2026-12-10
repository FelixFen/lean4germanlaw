import GermanLegalLean.Verification.IndependentInheritanceWaiverEffects

namespace GermanLegalLean.Verification.IndependentInheritanceWaiverQuota

open GermanLegalLean.BGB

open CompulsoryShareAssessment (Candidate Waiver CalculationInventory)
open CompulsoryShareBasics (estateKey)
open GermanLegalLean.Verification.IndependentInheritanceWaiverEffects (actual holder succession replacement)
open GermanLegalLean.Verification.IndependentInheritanceWaiverFormation (other)

set_option maxRecDepth 26000
set_option maxHeartbeats 115000000

def claimant := {holder "Mara" with legallyEffectiveWaiverUnder2346 := .no}
def person (name : String) : IntestateSuccession.Person := ⟨name,{atFall := .living}⟩
def beforeWaiver : IntestateSuccession.Family := {
  people := [person claimant.beneficiary.id,person other,person replacement.descendant]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line claimant.beneficiary.id .yes .yes [],.line other .yes .yes [.line replacement.descendant .yes .yes []]],.yes⟩}
def afterWaiver : IntestateSuccession.Family := {
  people := [person claimant.beneficiary.id]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line claimant.beneficiary.id .yes .yes []],.yes⟩}
def entry (id : String) (status : Evidence) (waiver : Waiver) : Candidate :=
  ⟨estateKey succession,id,status,.unaffected status,waiver⟩
def noWaiver : Waiver := .noneAfterReview .yes

def checkedFamily (f : IntestateSuccession.Family) : IntestateSuccession.Facts := ⟨succession,f,none,.yes,[],[]⟩
def starting : CalculationInventory := ⟨claimant,
  [entry claimant.beneficiary.id .yes noWaiver,entry other .yes noWaiver,entry replacement.descendant .no noWaiver],
  .yes,checkedFamily beforeWaiver⟩
def changed : Option CalculationInventory := do
  let first ← actual.exclusionForQuota other
  let second ← actual.exclusionForQuota replacement.descendant
  some ⟨claimant,[entry claimant.beneficiary.id .yes noWaiver,entry other .yes (.proven first),
    entry replacement.descendant .yes (.proven second)],.yes,checkedFamily afterWaiver⟩

theorem the_2310_census_confirmed_by_the_waiver_changes_the_legal_denominator :
    starting.certified.established && (starting.quotaBasis .yes).statutoryQuota claimant == some (1 / 2) &&
    changed.any (fun f => f.certified.established && (f.quotaBasis .yes).statutoryQuota claimant == some 1) &&
    changed.any (fun f => (({f with proposedLegalFamily := checkedFamily beforeWaiver}.quotaBasis .yes).statutoryQuota claimant).isNone) := by
  decide +kernel

#print axioms the_2310_census_confirmed_by_the_waiver_changes_the_legal_denominator

end GermanLegalLean.Verification.IndependentInheritanceWaiverQuota
