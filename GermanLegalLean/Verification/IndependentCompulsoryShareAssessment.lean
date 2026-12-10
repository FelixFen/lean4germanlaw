import GermanLegalLean.Statutes.BGB.CompulsoryShareAssessment

namespace GermanLegalLean.Verification.IndependentCompulsoryShareAssessment

open GermanLegalLean GermanLegalLean.BGB CompulsoryShareBasics CompulsoryShareAssessment
open Std.Internal (mkRat)

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def probate : IntestateSuccession.Context := ⟨"Unabhängiges Pflichtteilsverfahren K305","Drei erbfähige Stämme",
  "Erblasser E310","Konkreter Nachlass N315",170,550,.yes,.yes,.no⟩
private def living (p : String) : IntestateSuccession.Person := ⟨p,{atFall := .living}⟩
private def stem (p : String) : IntestateSuccession.Tree := .line p .yes .yes []
private def recipient := "Pflichtteilsberechtigtes Kind J317"
private def other := "Andere eingesetzte Person B318"
private def alternative := "Weitere eingesetzte Miterbin B319"
private def family : IntestateSuccession.Family := {
  people := [living recipient,living other,living alternative]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[stem recipient,stem other,stem alternative],.yes⟩
  parents := {noEligibleSecondOrder := .yes}
  grandparents := {noEligibleThirdOrder := .yes,noLivingGrandparent := .yes}}
private def familyFacts : IntestateSuccession.Facts := ⟨probate,family,none,.yes,[],[]⟩
private def claimant : EligibleClaimant := ⟨probate,living recipient,.descendant 1 .yes,.no,.no,.no⟩
private def heir : LiableHeir := ⟨estateKey probate,other,.yes⟩
private def secondHeir : LiableHeir := ⟨estateKey probate,alternative,.yes⟩
private def quote : QuotaBasis := .fromIntestate familyFacts .yes .yes
private def valued : Valuation := ⟨claimant.key,probate.fallAt,60003,"EUR",.yes⟩
private def removed : ExclusionByDisposition := ⟨claimant.key,"Tatsächliches Testament K323","Ausschluss Klausel K324",.yes⟩
private def clause : GiftOfCompulsoryShare := ⟨claimant.key,removed.instrument,"Ausdrückliche Pflichtteilszuwendung K325",.yes,.yes⟩
private def retained : RetainedInheritanceShare := ⟨claimant.key,removed.instrument,"Hinterlassenes Zwölftel K326",mkRat 1 12,.yes,.yes⟩

private def first : Candidate := ⟨estateKey probate,recipient,.yes,.excludedByWill .yes,.noneAfterReview .yes⟩
private def second : Candidate := ⟨estateKey probate,other,.yes,.disclaimed .yes,.noneAfterReview .yes⟩
private def third : Candidate := ⟨estateKey probate,alternative,.yes,.unworthy .yes,.noneAfterReview .yes⟩
private def excludedName := "Weiteres Kind mit wirksamem vertraglichem Erbverzicht A462"
private def contract : ContractualWaiver := ⟨estateKey probate,excludedName,"Beurkundeter Erbverzicht A463",
  ⟨"Abschluss des konkret zugeordneten Erbverzichts A464",135,.yes⟩,.yes⟩
private def excluded : Candidate := ⟨estateKey probate,excludedName,.yes,.unaffected .yes,.proven contract⟩
private def population : CalculationInventory := ⟨claimant,[first,second,third,excluded],.yes,familyFacts⟩
private def earlierDeath := "Vorverstorbenes weiteres Kind mit zwei eigenen Abkömmlingen A465"
private def alternateTree : IntestateSuccession.Family := {family with
  people := ⟨earlierDeath,{atFall := .predeceased}⟩ :: family.people
  descendants := ⟨[stem other,.line earlierDeath .yes .yes [stem recipient,stem alternative]],.yes⟩}
private def alternatePopulation : CalculationInventory := {population with proposedLegalFamily.family := alternateTree}

private def wife : IntestateSuccession.Spouse := {
  id := "Tatsächliche überlebende Ehegattin A467"
  existingMarriageAtFall := .yes
  divorceRequirements := .no
  decedentEntitledToAnnulment := .no
  separationOfProperty := .no
  adjustmentUnder1371 := .noneEstablished}
private def married : IntestateSuccession.Facts := {familyFacts with
  context.intestacyApplies := .yes
  family.people := living wife.id :: family.people
  spouse := some wife}
private def spouse : EligibleClaimant := {claimant with
  beneficiary := living wife.id
  relation := .survivingSpouse married}
private def deposit : ValuedPosition := ⟨estateKey probate,"Bewertetes Guthaben A469",probate.fallAt,"EUR",80000,.yes,.appraised .yes⟩
private def household : IntestateSuccession.HouseholdItem := ⟨"Wohnungseinrichtung A470",.yes,.yes,.no,.no,.yes⟩
private def contribution : ValuedPosition := ⟨estateKey probate,household.id,probate.fallAt,"EUR",4000,.yes,.appraised .yes⟩
private def openDebt : ValuedPosition := ⟨estateKey probate,"Genau bezifferte Verbindlichkeit A471",probate.fallAt,"EUR",8000,.yes,.estimated .yes .yes⟩
private def assets : List Asset := [⟨deposit,.otherwiseEstablished .no⟩,⟨contribution,.fromIntestacy married household⟩]
private def regular : EstateInventory := ⟨claimant,"EUR",assets,[openDebt],.yes⟩
private def againstAdvance : Asset := ⟨contribution,.fromIntestacy married {household with inEstate := .no}⟩
private def uncertainAdvance : Asset := ⟨contribution,.fromIntestacy married {household with inEstate := .unknown}⟩
private def unavailableAdvance : Asset := ⟨contribution,.fromIntestacy married {household with neededForAppropriateHousehold := .no}⟩

set_option maxRecDepth 28000
set_option maxHeartbeats 100000000

theorem statutory_population_retains_the_three_distinct_reasons_and_respects_the_exact_waiver :
    (first.counted claimant).established ∧ (second.counted claimant).established ∧ (third.counted claimant).established ∧
    (excluded.waiverApplies claimant).established ∧ (excluded.counted claimant).established false ∧
    population.certified.established ∧ (population.quotaBasis .yes).statutoryQuota claimant = some (mkRat 1 3) ∧
    unresolved ({first with waiver := .unknown}.counted claimant) ∧
    unresolved ({excluded with waiver := .proven {contract with concluded.atTime := 179}}.counted claimant) ∧
    disputed ({population with entries := first :: population.entries}.certified) := by decide +kernel

theorem a_stem_consisting_only_of_a_grandchild_is_disputed_for_an_explicitly_established_child :
    claimant.role.established ∧ population.participants = alternatePopulation.participants ∧
    population.certified.established ∧ unresolved alternatePopulation.certified ∧ disputed alternatePopulation.certified ∧
    (population.quotaBasis .yes).statutoryQuota claimant = some (mkRat 1 3) ∧
    (alternatePopulation.quotaBasis .yes).statutoryQuota claimant = none := by decide +kernel

theorem genuine_advance_is_omitted_for_the_child_and_otherwise_included_on_the_verified_inventory :
    regular.netAtDeath = some 72000 ∧
    ( {regular with claimant := spouse}.netAtDeath) = some 76000 ∧
    ( {regular with assets := [⟨deposit,.otherwiseEstablished .no⟩,unavailableAdvance]}.netAtDeath) = some 76000 ∧
    ( {regular with assets := [⟨deposit,.otherwiseEstablished .no⟩,uncertainAdvance]}.netAtDeath) = none ∧
    (regular.forClaim.bind (claimant.halfValue (population.quotaBasis .yes))) = some (mkRat 12000 1) := by decide +kernel

theorem contradictory_ownership_evidence_prevents_valuation_for_the_child_and_spouse :
    let contradictory := {regular with assets := [⟨deposit,.otherwiseEstablished .no⟩,againstAdvance]}
    (againstAdvance.measured.bound claimant "EUR").established ∧
    disputed contradictory.complete ∧ contradictory.netAtDeath = none ∧
    disputed ({contradictory with claimant := spouse}.complete) ∧
    ({contradictory with claimant := spouse}.netAtDeath) = none := by decide +kernel

theorem valuation_uses_the_actual_valuation_basis_and_is_open_when_only_the_decedents_stipulation_exists :
    regular.complete.established ∧ (regular.forClaim.map Valuation.netMinorCurrencyUnits) = some 72000 ∧
    ( {regular with liabilities := [{openDebt with forFallAt := 171}]}.netAtDeath) = none ∧
    ( {regular with liabilities := [{openDebt with method := .estimated .yes .unknown}]}.netAtDeath) = none ∧
    unresolved ({regular with liabilities := [{openDebt with method := .setByDecedentOnly}]}.complete) ∧
    disputed ({regular with liabilities := [openDebt,openDebt]}.complete) := by decide +kernel

theorem a_legally_proved_additional_stem_contributes_to_the_share_when_the_childs_own_stem_is_proved :
    let lawfullyDifferentStems := {alternateTree with descendants := ⟨[stem recipient,stem other,
      .line earlierDeath .yes .yes [stem recipient,stem alternative]],.yes⟩}
    let calculation := {population with proposedLegalFamily.family := lawfullyDifferentStems}
    let hypothetical := {calculation.proposedLegalFamily with context.intestacyApplies := .yes}
    let positions := hypothetical.shares.getD []
    let beneficiaries := positions.filter (·.person == recipient)
    beneficiaries.map (·.stem.length) = [1,2] ∧
    IntestateSuccession.shareSum beneficiaries = mkRat 1 2 ∧
    calculation.certified.established ∧ (calculation.quotaBasis .yes).statutoryQuota claimant = some (mkRat 1 2) := by decide +kernel

#print axioms a_legally_proved_additional_stem_contributes_to_the_share_when_the_childs_own_stem_is_proved
#print axioms statutory_population_retains_the_three_distinct_reasons_and_respects_the_exact_waiver
#print axioms a_stem_consisting_only_of_a_grandchild_is_disputed_for_an_explicitly_established_child
#print axioms genuine_advance_is_omitted_for_the_child_and_otherwise_included_on_the_verified_inventory
#print axioms contradictory_ownership_evidence_prevents_valuation_for_the_child_and_spouse
#print axioms valuation_uses_the_actual_valuation_basis_and_is_open_when_only_the_decedents_stipulation_exists

end GermanLegalLean.Verification.IndependentCompulsoryShareAssessment
