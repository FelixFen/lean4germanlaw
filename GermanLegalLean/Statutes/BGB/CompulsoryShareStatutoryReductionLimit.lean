import GermanLegalLean.Statutes.BGB.CompulsoryShareHeirSubstitutionBurden
import GermanLegalLean.Statutes.BGB.CompulsoryShareLegacyDisclaimerBurden
import GermanLegalLean.Statutes.BGB.CompulsoryShareSecondaryBurden

namespace GermanLegalLean.BGB.CompulsoryShareStatutoryReductionLimit

open Std.Internal (Rat)
open CompulsoryShareBasics (fact gap emit positiveDifference)
open CompulsoryShareTestamentaryBurden (Load AllocatedLoad)

abbrev source := "bgb.2323.1.ordinary-withholding-excludes-compulsory-burden-not-owed-under-special-allocation"

def sameLoad (first second : Load) : Bool :=
  first.account == second.account && first.right.identity == second.right.identity && first.right.claimant.key == second.right.claimant.key &&
    first.right.opening.name == second.right.opening.name && first.right.opening.atTime == second.right.opening.atTime &&
    first.balance.value == second.balance.value && first.right.claimant.estate.asOf == second.right.claimant.estate.asOf

def cashPart (a : CompulsoryShareHeirSubstitutionBurden.Allocation) : Option Rat :=
  if a.maximumAggregate == 0 then some 0
  else if a.legacyWeight == 0 then some a.maximumAggregate
  else if a.maximumAggregate == a.cashWeight + a.legacyWeight then some a.cashWeight
  else none

inductive AllocationSource where
  | successor (input : CompulsoryShareHeirSubstitutionBurden.Review) (entireCashAllocationAccountedFor : Evidence)
  | legacyDisclaimer (input : CompulsoryShareLegacyDisclaimerBurden.Review) (entireCashAllocationAccountedFor : Evidence)
  | secondaryBurden (input : CompulsoryShareSecondaryBurden.Review)
  | separatelyDecided (allocation : AllocatedLoad)
  | unknown | disputed

private def acrossPair (p : Load) (otherHolder subject : String) (theirPart : Rat) : Rat :=
  if subject == otherHolder then theirPart else p.balance.value - theirPart

def AllocationSource.amount (q : AllocationSource) (p : Load) (subject : String) : Option Rat :=
  match q with
  | .successor d all => do
    if all != .yes || !sameLoad d.load p || (subject != d.substitute.person && subject != d.otherCoheir.person) then none else
      let allocation ← d.total
      let cash ← cashPart allocation
      pure (acrossPair p d.substitute.person subject cash)
  | .legacyDisclaimer d all => do
    if all != .yes || !sameLoad d.load p || (subject != d.benefitingParty.person && subject != d.otherParty.person) then none else
      let charged ← d.internallyOwed
      pure (acrossPair p d.benefitingParty.person subject charged)
  | .secondaryBurden d =>
    if sameLoad d.load p && d.beneficiary.receiver == subject && d.bound.established then some d.actualInternalLoad.amount else none
  | .separatelyDecided s => if (s.bound p subject source).established then some s.amount else none
  | _ => none

def AllocationSource.qualifies (q : AllocationSource) (p : Load) (subject : String) : Guard := .all [
  match q with
  | .successor d all => .all [d.base CompulsoryShareHeirSubstitutionBurden.cashSource,
      fact source "Für genau diese Last und diese beiden Rollen sind alle inneren Pflichtteilspositionen erfasst" all]
  | .legacyDisclaimer d all => .all [d.bound,
      fact source "Für genau diese Last und diese beiden Rollen sind alle inneren Pflichtteilspositionen erfasst" all]
  | .secondaryBurden d => d.bound
  | .separatelyDecided a => a.bound p subject source
  | .unknown => gap source "Die konkrete Pflichtteilslast nach §§ 2320 bis 2322 ist dem Erben vollständig zugeordnet"
  | .disputed => fact source "Die tatsächlich zu tragende Last ist für genau den Erben und Pflichtteilsumfang streitig" .disputed,
  match q.amount p subject with
  | some amount => .check "Die nach der Sonderzuordnung verbleibende Pflichtteilslast liegt innerhalb derselben konkreten Forderung"
      (0 ≤ amount && amount ≤ p.balance.value)
  | none => gap source "Ein ausschließlich auf den Pflichtteil bezogener Betrag aus der konkreten Sonderzuordnung ist beziffert"]

structure Review where
  ordinary : CompulsoryShareTestamentaryBurden.Review
  applicableAllocation : AllocationSource

def Review.allocates (r : Review) : Guard :=
  let c := r.ordinary
  let holder := c.subject.bearer
  .all [c.load.bound source,c.subject.bound c.load,
    .check "Die Einschränkung betrifft die Leistungsverweigerung des in der betreffenden Pflichtteilslast geprüften Erben"
      (holder == c.load.right.debtor.person),
    (match c.subject with
     | .legacy l .. => l.role .heir [source]
     | .charge _ => fact source "Die konkret bezeichnete Auflage betrifft den Miterben in seiner Erbenstellung" c.chargeBearsOnThisPersonAsHeir),
    r.applicableAllocation.qualifies c.load holder,
    (if c.allocated.account == c.load.account && c.allocated.right == c.load.right.identity &&
        c.allocated.holder == holder && c.allocated.applicableInternalAllocationFullyDetermined == .disputed then
      fact source "Die Ausgangszuordnung ist für genau dieselbe Forderung, Person und denselben Bewertungsstichtag bereits streitig" .disputed
     else match r.applicableAllocation.amount c.load holder with
      | some amount =>
        if (c.allocated.bound c.load holder source).established && c.allocated.amount != amount then
          fact source "Zwei abschließende Nachweise weisen derselben Person für dieselbe Pflichtteilslast verschiedene Beträge zu" .disputed
        else .top
      | none => .top)]

def Review.excludedLoad (r : Review) : Option Rat := do
  if !r.allocates.established then none else
    let amount ← r.applicableAllocation.amount r.ordinary.load r.ordinary.subject.bearer
    pure (positiveDifference r.ordinary.load.balance.value amount)

def Review.adjustedOrdinary (r : Review) : Option CompulsoryShareTestamentaryBurden.Review := do
  if !r.allocates.established then none else
    let c := r.ordinary
    let holder := c.subject.bearer
    let amount ← r.applicableAllocation.amount c.load holder
    pure {c with allocated := ⟨c.load.account,c.load.right.identity,holder,amount,.yes⟩}

def Review.excludesAbove (r : Review) : Guard := .all [r.allocates,
  r.excludedLoad.elim (gap source "Der nach der Sonderzuordnung nicht getragene Teil der Pflichtteilslast ist beziffert")
    (fun v => .check "Die besondere Lastenzuordnung nimmt dem Erben einen positiven Teil derselben Belastung ab" (0 < v))]

def Review.findings (r : Review) : List (Branch String) :=
  let c := r.ordinary
  let subject := c.subject.bearer ++ " · " ++ c.subject.scope.subject ++ " · " ++ c.load.right.identity.id
  let time := some c.load.account.measuredAt
  [emit "2323-no-ordinary-withholding-for-the-substantiated-part-of-the-load-not-borne" subject
     (r.excludedLoad.elim "Für den dem Erben gesetzlich nicht zugeordneten Teil der Last besteht keine Leistungsverweigerung nach § 2318 Absatz 1."
       (fun n => s!"Für {n} kleinere Währungseinheiten ({c.load.account.currency}) der Pflichtteilslast gibt § 2318 Absatz 1 diesem Erben kein Verweigerungsrecht."))
     source r.excludesAbove time] ++
  (r.adjustedOrdinary.elim [] (·.findings))

namespace Examples

open CompulsoryShareBasics.Examples (heir)
open CompulsoryShareTestamentaryBurden.Examples (account appraise basis load)
open CompulsoryShareSecondaryBurden.Examples (legacyReview)

private def draft : CompulsoryShareTestamentaryBurden.Review :=
  ⟨load,legacyReview.secondary.current,⟨account,basis.identity,heir.person,300000,.unknown⟩,
    appraise "Verbleibender Erbteil vor Pflichtteilslast" heir.person 800000,
    legacyReview.secondaryFullValue,[],.yes,.unknown,none,.yes⟩
private def decision : Review := ⟨draft,.secondaryBurden legacyReview⟩
private def noRetainedLoad : Review := ⟨draft,.separatelyDecided ⟨account,basis.identity,heir.person,0,.yes⟩⟩
private def allRetainedLoad : Review := ⟨draft,.separatelyDecided ⟨account,basis.identity,heir.person,300000,.yes⟩⟩
private def incompatibleFile : Review := {decision with ordinary.allocated.applicableInternalAllocationFullyDetermined := .yes}
private def disputedFile : Review := {decision with ordinary.allocated.applicableInternalAllocationFullyDetermined := .disputed}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 53000000
set_option maxRecDepth 19000

theorem the_outer_refusal_receives_only_the_identical_statutorily_allocated_inner_share :
    legacyReview.limit == some 140000 &&
    decision.excludedLoad == some 60000 &&
    (decision.adjustedOrdinary.bind (·.regularReduction)) == some 48000 &&
    decision.excludesAbove.established &&
    noRetainedLoad.excludedLoad == some 300000 &&
    (noRetainedLoad.adjustedOrdinary.bind (·.regularReduction)) == some 0 &&
    allRetainedLoad.excludesAbove.established false &&
    disputed incompatibleFile.excludesAbove &&
    disputed disputedFile.excludesAbove && disputedFile.adjustedOrdinary.isNone := by decide

theorem a_combined_cap_does_not_fabricate_the_allocation_to_the_compulsory_claim :
    cashPart ⟨200000,300000,50000⟩ = none &&
    cashPart ⟨350000,300000,50000⟩ = some 300000 &&
    cashPart ⟨200000,300000,0⟩ = some 200000 &&
    openGuard ({decision with applicableAllocation := .unknown}.excludesAbove) := by decide

private def row (id description : String) (outcomes : List (Branch String)) : PackageCase :=
  ⟨"CPSL-" ++ id,description,outcomes,some 400,[],
    ["Die Sperre betrifft den nach § 2318 Absatz 1 verweigerbaren Teil und verwendet den bezifferten Haftungsausschnitt derselben Forderung."]⟩

def cases : List PackageCase := [
  row "REVIEWED-SPECIAL-ALLOCATION-REDUCES-ORDINARY-WITHHOLDING" "Von 300000 Cent Pflichtteilslast treffen Beate aufgrund der geprüften Sonderzuordnung 240000 Cent. Auf die übrigen 60000 Cent kann sie keine verhältnismäßige Verweigerung stützen."
    decision.findings,
  row "ENTIRE-ORDINARY-WITHHOLDING-EXCLUDED" "Der in Anspruch genommene Erbe trägt im maßgeblichen Innenverhältnis keinen Teil der konkreten Pflichtteilslast."
    noRetainedLoad.findings,
  row "SAME-CLAIM-BEARS-FULL-LOAD" "Die einschlägige gesetzliche Lastenzuordnung belässt die konkreten 300000 Cent beim selben Erben."
    allRetainedLoad.findings,
  row "COMPETING-ALLOCATION-FILES" "Zwei als abschließend bestätigte Zuordnungen verteilen beim selben Erben dieselbe Last verschieden."
    incompatibleFile.findings,
  row "SAME-CLAIM-ORIGINAL-FILE-DISPUTED" "Die schon als streitig erfasste Zuweisung derselben vorher berechneten Pflichtteilslast steht einer neuen bezifferten Zuordnung gegenüber."
    disputedFile.findings,
  row "OPEN-CASH-ALLOCATION" "Der konkret auf die Pflichtteilsforderung entfallende Teil der Sonderzuordnung ist nicht ermittelt."
    ({decision with applicableAllocation := .unknown}.findings)]

end Examples

def package : Package := ⟨"compulsory-share-statutory-reduction-limit",
  "Grenze der gewöhnlichen Leistungsverweigerung nach § 2323 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareStatutoryReductionLimit
