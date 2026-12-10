import GermanLegalLean.Statutes.BGB.CompulsoryShareBasics

namespace GermanLegalLean.Verification.IndependentCompulsoryShareBasics

open GermanLegalLean GermanLegalLean.BGB CompulsoryShareBasics
open AccruedGainsAtTermination (DeathContext LegalShareReview NoInheritanceAndNoLegacy RenunciationReview)
open MarriageImpediments (Key)
open FamilySupport (Couple)
open MaritalPropertyAdministration (Regime EndOfRegime)
open Std.Internal (mkRat)

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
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

private def wife := "Überlebender Ehegatte T375"
private def key : Key := ⟨"Belegte Ehe T376",probate.decedent,wife⟩
private def establishedMarriage : Couple := ⟨key,130,probate.asOf,.yes,.yes,.no⟩
private def regime : Regime := ⟨establishedMarriage,90,130,.noEffectiveDifferentAgreement .yes⟩
private def termination : EndOfRegime := ⟨key,"Tod des Ehegatten T377",.known probate.fallAt,.yes⟩
private def death : DeathContext := ⟨regime,termination,probate,probate.decedent,wife,.yes,.yes⟩
private def wifeProof : IntestateSuccession.Spouse := {
  id := wife
  existingMarriageAtFall := .yes
  divorceRequirements := .no
  decedentEntitledToAnnulment := .no
  separationOfProperty := .no}
private def wifeFamily : IntestateSuccession.Facts := {familyFacts with
  family.people := living wife :: family.people
  spouse := some wifeProof}
private def opposite : EligibleClaimant := {claimant with
  beneficiary := living wife
  relation := .survivingSpouse wifeFamily}
private def shares : LegalShareReview := ⟨wifeFamily,key,probate.estate,.no,.unknown⟩
private def separation : NoInheritanceAndNoLegacy := ⟨key,probate.estate,wife,.no,.no⟩
private def route : GainsBasis := ⟨death,shares,.separateGainSettlement separation⟩
private def voluntaryRefusal : RenunciationReview := ⟨key,probate.estate,wife,.known 301,.yes,.absent .yes⟩
private def legalWaiver : RenunciationReview :=
  let deed : AccruedGainsAtTermination.WaiverAgreement := ⟨key,"Eigenständiger Vertrag nur über gesetzliches Erbrecht T380",wife,probate.decedent,.statutoryInheritance,.known 153,.yes⟩
  {voluntaryRefusal with waiver := .established deed .yes}

set_option maxRecDepth 27000
set_option maxHeartbeats 84000000

theorem actual_share_calculation_and_the_bare_claim_have_their_own_evidence_and_remain_exact :
    quote.statutoryQuota claimant = some (mkRat 1 3) ∧
    claimant.halfValue quote valued = some (mkRat 20001 2) ∧
    (claimant.claimAgainst removed heir).established ∧
    (claimant.claimAgainst removed {heir with person := recipient}).established false ∧
    ( {claimant with legallyEffectiveWaiverUnder2346 := .yes}.claimAgainst removed heir).established false ∧
    unresolved ({claimant with effectiveDeprivationOrUnworthiness := .unknown}.claimAgainst removed heir) ∧
    (claimant.halfValue quote {valued with atDeath := valued.atDeath+1}) = none := by decide +kernel

theorem testamentary_designation_of_the_compulsory_share_means_no_heirship_only_while_intent_is_doubtful :
    (clause.presumption claimant).established ∧
    ( {clause with stillDoubtfulWhetherHeirAppointment := .no}.presumption claimant).established false ∧
    unresolved ({clause with stillDoubtfulWhetherHeirAppointment := .unknown}.presumption claimant) ∧
    ( {clause with claim.beneficiary := "Andere bedachte Person"}.presumption claimant).established false := by decide +kernel

theorem small_retained_shares_use_the_exact_unburdened_difference_and_have_their_own_debtor :
    (retained.claimAgainst claimant heir quote).established ∧
    retained.difference claimant quote valued = some (mkRat 20001 4) ∧
    ( {retained with actualShare := mkRat 1 6}.claimAgainst claimant heir quote).established false ∧
    ( {retained with assessmentUsesShareWithout2306Burden := .unknown}.difference claimant quote valued) = none ∧
    (retained.claimAgainst claimant {heir with person := recipient} quote).established false := by decide +kernel

theorem the_actual_separate_gain_route_preserves_the_unraised_share_and_the_statutory_waiver_exception :
    opposite.eligible.established ∧
    (opposite.claimAgainst {removed with claim := opposite.key} heir).established ∧
    route.selectedSpouseShare opposite = some (mkRat 1 4) ∧
    opposite.halfValue (.usingGains route .yes) {valued with claim := opposite.key} = some (mkRat 60003 8) ∧
    (route.spousalRenunciationRight opposite voluntaryRefusal).established ∧
    (route.spousalRenunciationRight opposite legalWaiver).established false ∧
    ( {route with route := .separateGainSettlement {separation with legacy := .yes}}.applicable opposite).established false ∧
    (route.spousalRenunciationRight claimant voluntaryRefusal).established false := by decide +kernel

#print axioms actual_share_calculation_and_the_bare_claim_have_their_own_evidence_and_remain_exact
#print axioms testamentary_designation_of_the_compulsory_share_means_no_heirship_only_while_intent_is_doubtful
#print axioms small_retained_shares_use_the_exact_unburdened_difference_and_have_their_own_debtor
#print axioms the_actual_separate_gain_route_preserves_the_unraised_share_and_the_statutory_waiver_exception

end GermanLegalLean.Verification.IndependentCompulsoryShareBasics
