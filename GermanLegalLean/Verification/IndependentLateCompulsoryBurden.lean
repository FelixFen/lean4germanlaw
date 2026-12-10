import GermanLegalLean.Verification.IndependentCompulsoryBurden

namespace GermanLegalLean.IndependentLateCompulsoryBurden

open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.IndependentCompulsoryBurden
open CompulsoryShareBasics (QuotaBasis ExclusionByDisposition)
open CompulsoryShareTestamentaryBurden (Load legacySource)
open CompulsoryShareElections (Legatee ElectionFile)
open TestamentaryLegacyElection (ElectiveGift Declaration)
open Std.Internal (mkRat)

def excluded : ExclusionByDisposition := ⟨(eligible).key,"Ausgefertigtes Testament V107","Ausschluss Q108",.yes⟩
def giftToClaimant := order "Wahlvermächtnis Q142" "Sonderzahlung an die Pflichtteilsberechtigte"
def specified : ElectiveGift := ⟨⟨giftToClaimant,.yes⟩,claimantName,.yes⟩
def legatee : Legatee := ⟨eligible,specified,.ordinary excluded⟩
def datedBearer : TestamentaryLegacyAllocation.Burden.Facts :=
  let dated := {giftToClaimant with gift.will.review.asOf := 435}
  ⟨⟨dated,.yes⟩,debtorName,⟨dated.key,debtorName,.heir,435,.yes⟩,
    .noOtherInstruction ⟨dated.key,"Keine andere beschwerte Person für diese Ausschlagung",.yes⟩⟩

def declined : Declaration := {
  key := specified.key
  id := "Erst bei t435 zugegangene echte Ausschlagung Q145"
  actor := claimantName
  to := debtorName
  choice := .renunciation
  extent := .whole
  authority := .original .yes
  uttered := .at 420
  received := .at 435
  legalReceiptOfThisDeclaration := .yes
  condition := .no
  term := .no
  otherLegallyRelevantRequirements := .yes
  bearerAtReceipt := some datedBearer }

def election : TestamentaryLegacyElection.Facts :=
  ⟨specified,declined,some ⟨specified.key,declined.id,435,[],.yes⟩,none,none⟩

def electionFile : ElectionFile := {actualRenunciation := some election}
def alternativeBasis : CompulsoryShareClaimSuccession.Entitlement :=
  .afterLegacyDisclaimer legatee electionFile (.reviewed ⟨(eligible).key,mkRat 1 3,.yes⟩)
def electedRight : CompulsoryShareClaimSuccession.Claim :=
  {right with basis := alternativeBasis,identity.legalOrigin := alternativeBasis.origin.getD ""}

def electedLoad : Load := {burdenAmount with right := electedRight}

set_option maxRecDepth 44000
set_option maxHeartbeats 125000000

theorem a_later_legacy_disclaimer_is_not_a_burden_in_an_earlier_evaluation :
    let first := {regular with load := electedLoad, allocated.right := electedRight.identity}
    let second := {debtorReview with load := {electedLoad with balance.value := 40000}}
    let lateAccount := {electedLoad.account with measuredAt := 450}
    let later := {electedLoad with account := lateAccount,balance.account := lateAccount}
    (electionFile.disclaimed legatee).established ∧
    electedRight.arises.established ∧ electedRight.opening.atTime = 185 ∧
    declined.received.time = some 435 ∧ electedLoad.account.measuredAt = 370 ∧
    (electedLoad.bound legacySource).established false ∧
    first.regularReduction.isNone ∧
    second.mayRefuse.established false ∧
    (later.bound legacySource).established := by decide +kernel

#print axioms a_later_legacy_disclaimer_is_not_a_burden_in_an_earlier_evaluation

end GermanLegalLean.IndependentLateCompulsoryBurden
