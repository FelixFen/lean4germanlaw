import GermanLegalLean.Statutes.BGB.CompulsoryShareEqualization
import GermanLegalLean.Verification.IndependentCompulsoryEqualizationFixtures

namespace GermanLegalLean.IndependentCompulsoryShare2316

open GermanLegalLean GermanLegalLean.BGB
open Independent2316Fixtures
open CompulsoryShareBasics (EligibleClaimant LiableHeir estateKey)
open CompulsoryShareAssessment (Candidate CalculationInventory EstateInventory ValuedPosition)
open CompulsoryShareEqualization
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

def event (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩
def outside (g : Guard) : Bool := !g.established && !g.established false

def probate : IntestateSuccession.Context :=
  ⟨estate.id,estate.description,estate.decedent,estate.estate,fallAt,asOf,.yes,.yes,.no⟩
def person (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .living}⟩
def claimant (id : String := first) : EligibleClaimant := ⟨probate,person id,.descendant 1 .yes,.no,.no,.no⟩
def coheir : LiableHeir := ⟨estateKey probate,second,.yes⟩

def family (people : List String) : IntestateSuccession.Facts := ⟨probate,{
  people := people.map person
  legalRelationshipsReviewed := .yes
  descendants := ⟨people.map fun id => .line id .yes .yes [],.yes⟩
  parents := {noEligibleSecondOrder := .yes}
},none,.yes,[],[]⟩

def admitted (id : String) : Candidate := ⟨estateKey probate,id,.yes,.unaffected .yes,.noneAfterReview .yes⟩
def waived : Candidate :=
  let deed : CompulsoryShareAssessment.ContractualWaiver :=
    ⟨estateKey probate,third,"Erbverzichtsurkunde V01",event "Erbverzichtsvertrag V02" 144,.yes⟩
  {admitted third with waiver := .proven deed}
def assessedEstate (a : EligibleClaimant) : EstateInventory :=
  let money : ValuedPosition := ⟨a.key.estate,"Konkret nachgewiesenes Bankguthaben P01",fallAt,
    "EUR",1300000,.yes,.appraised .yes⟩
  ⟨a,"EUR",[⟨money,.otherwiseEstablished .no⟩],[],.yes⟩

def basis (people : List String) (a : EligibleClaimant := claimant) : CalculationInventory :=
  ⟨a,people.map admitted,.yes,family people⟩

def review (p : Plan := .gifts (gifts second 500000)) (a : EligibleClaimant := claimant)
    (candidates : List String := [first,second]) : Review :=
  ⟨a,assessedEstate a,basis candidates a,p,fallAt,"EUR",.yes,.yes,none⟩

def remainingHeir (a : EligibleClaimant := claimant) (retainedNet : Nat := 350000) : RetainedHeirship :=
  ⟨a.key,"Tatsächlich hinterlassener Anteil W01","EUR",fallAt,.yes,mkRat (Int.ofNat retainedNet) 1,.noneAfterReview .yes⟩

def credit (person : EligibleClaimant := claimant) (amount : Nat := 300000) : CompulsoryShareCredit.Review :=
  let donated : CompulsoryShareCredit.Transfer := ⟨person.key.estate,(gift person.beneficiary.id).id,
    "Abgrenzbare Zuwendungsurkunde V21",testator,person.beneficiary.id,"Bezeichneter Vorteil V22",
    event "Vollzug der Ausstattung V23" 115,event "Pflichtteilsanordnung V24" 104,.yes,.compulsoryShare .yes,.yes⟩
  let value : CompulsoryShareCredit.HistoricalValue := ⟨person.key.estate,donated.gift,donated.benefit,
    donated.conferred.name,115,amount,"EUR",.yes⟩
  ⟨person,donated,value,none,.yes⟩

def advancementExclusion : ExcludedAdvancement :=
  let excluded : EstatePartition.Advancement.Direction := ⟨.excludeEqualization,.at 104,.yes⟩
  ⟨(claimant first).key,⟨partition,(gift second).id,testator,second,.at 115,.advancement,
    .yes,.yes,.yes,⟨[excluded],some asOf,.yes⟩,some 500000,none,.yes⟩,second⟩

def surplusBranch := "2316-retained-heir-can-demand-the-value-deficit-from-the-specific-coheir"
def halfCreditBranch := "2316-identical-credit-for-already-equalized-transfer-is-limited-to-half"

set_option maxRecDepth 49000
set_option maxHeartbeats 120000000

theorem the_hypothetical_share_is_recomputed_and_the_retained_value_is_compared_to_it :
    (review).grossCompulsoryShare = some (mkRat 450000 1) ∧
    (remainingHeir).additional (review) coheir = some (mkRat 100000 1) ∧
    ((remainingHeir).moreOwed (review) coheir).established := by decide +kernel

theorem the_minimum_ordinary_half_does_not_erase_the_adjusted_surplus_and_equality_excludes_it :
    (remainingHeir).inheritedValue > mkRat 325000 1 ∧
    (remainingHeir).additional (review) coheir = some (mkRat 100000 1) ∧
    ((remainingHeir claimant 450000).moreOwed (review) coheir).established false ∧
    ((remainingHeir claimant 460000).additional (review) coheir) = some (mkRat 0 1) ∧
    ((remainingHeir).additional (review) {coheir with person := first}).isNone := by decide +kernel

theorem only_an_effective_legal_inheritance_waiver_removes_the_third_child :
    let normal := review (.gifts (gifts second 500000 (participants [first,second,third] 3))) claimant [first,second,third]
    let excluded := {(review) with participants.entries := [admitted first,admitted second,waived]}
    normal.grossCompulsoryShare = some (mkRat 300000 1) ∧
    excluded.grossCompulsoryShare = some (mkRat 450000 1) ∧
    (excluded.waiverOut ⟨waived,.yes⟩).established ∧
    (normal.waiverOut ⟨admitted third,.yes⟩).established false ∧
    outside (({waived with waiver := .unknown} : Candidate).waiverApplies claimant) := by decide +kernel

theorem the_prejudicial_exclusion_of_an_advancement_and_eligible_care_are_assessed_independently :
    (advancementExclusion.adverseEffect (review)).established ∧
    ({advancementExclusion with evidence.legallyQualifiedKind := .otherGift}.adverseEffect (review)).established false ∧
    (review (.services services)).grossCompulsoryShare = some (mkRat 375000 1) ∧
    (review (.services {services with assessments := [
      {appraisal with case.appropriateCompensationAgreed := .yes}]})).grossCompulsoryShare.isNone ∧
    (review (.gifts (gifts second 1600000))).grossCompulsoryShare = some (mkRat 650000 1) := by decide +kernel

theorem the_same_transfer_is_counted_on_both_legal_routes_only_at_half_of_its_historical_credit :
    let overlap := review (.gifts (gifts first 300000))
    overlap.grossCompulsoryShare = some (mkRat 250000 1) ∧
    overlap.halfCredit credit = some (mkRat 150000 1) ∧
    overlap.remainingAfterOverlap credit = some (mkRat 100000 1) ∧
    (overlap.halfCredit {credit with appraisal.valuedAt := fallAt}).isNone ∧
    (overlap.halfCredit {credit with transfer.gift := "Andere Zuwendung Q25",appraisal.gift := "Andere Zuwendung Q25"}).isNone ∧
    ({overlap with computationCurrency := "CHF"}.grossCompulsoryShare).isNone := by decide +kernel

theorem an_identical_credit_can_remove_the_surplus_or_expose_a_contradictory_no_credit_record :
    let overlap := review (.gifts (gifts first 300000))
    let retained := {remainingHeir claimant 150000 with credits := .soleOverlap credit .yes}
    let conflicting := remainingHeir claimant 150000
    let rows := overlap.findings none (some retained) (some coheir) none (some credit)
    overlap.remainingAfterOverlap credit = some (mkRat 100000 1) ∧
    retained.inheritedValue = mkRat 150000 1 ∧
    retained.additional overlap coheir (some credit) = some (mkRat 0 1) ∧
    rows.any (fun f => f.id == surplusBranch && f.guard.established false) ∧
    rows.any (fun f => f.id == halfCreditBranch && f.guard.established) ∧
    (conflicting.settledCredits overlap (some credit)).gaps.any (·.evidence == .disputed) ∧
    (conflicting.additional overlap coheir (some credit)).isNone := by decide +kernel

theorem a_definitely_eligible_third_child_may_not_be_omitted_from_an_equalization_pool :
    let valid := review (.gifts (gifts second 500000 (participants [first,second,third] 3))) claimant [first,second,third]
    let r := review (.gifts (gifts second 500000 (participants [first,second] 3))) claimant [first,second,third]
    (r.participants.participants.contains third) ∧
    !(r.plan.pool.people.any (·.name == third)) ∧
    valid.grossCompulsoryShare = some (mkRat 300000 1) ∧
    (r.amountFindingGuard).gaps.any (·.evidence == .disputed) ∧ r.grossCompulsoryShare.isNone := by decide +kernel

theorem an_assessed_single_combined_allocation_must_fit_in_the_netted_estate_pool :
    let oversized := Plan.combined (gifts second 500000) services (claimant).key (mkRat 3200000 1) .yes
    let normal := Plan.combined (gifts second 500000) services (claimant).key (mkRat 1000000 1) .yes
    let r := review oversized
    r.inventory.netAtDeath = some 1300000 ∧
    r.grossCompulsoryShare.isNone ∧ (r.amountFindingGuard).gaps.any (·.evidence == .disputed) ∧
    (review normal).grossCompulsoryShare = some (mkRat 500000 1) := by decide +kernel

#print axioms the_hypothetical_share_is_recomputed_and_the_retained_value_is_compared_to_it
#print axioms the_minimum_ordinary_half_does_not_erase_the_adjusted_surplus_and_equality_excludes_it
#print axioms only_an_effective_legal_inheritance_waiver_removes_the_third_child
#print axioms the_prejudicial_exclusion_of_an_advancement_and_eligible_care_are_assessed_independently
#print axioms the_same_transfer_is_counted_on_both_legal_routes_only_at_half_of_its_historical_credit
#print axioms an_identical_credit_can_remove_the_surplus_or_expose_a_contradictory_no_credit_record
#print axioms a_definitely_eligible_third_child_may_not_be_omitted_from_an_equalization_pool
#print axioms an_assessed_single_combined_allocation_must_fit_in_the_netted_estate_pool

end GermanLegalLean.IndependentCompulsoryShare2316
