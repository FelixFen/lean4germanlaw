import GermanLegalLean.Verification.IndependentSecondaryObligations

namespace GermanLegalLean.IndependentInheritedSecondaryBurden

open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.IndependentInternalCompulsoryShare
open GermanLegalLean.IndependentSecondaryObligations
open CompulsoryShareElections (HeirElection BurdenKnowledge BurdenedAppointment)
open Std.Internal (mkRat)

private def order : BurdenedAppointment :=
  ⟨claimant.key,excluded.instrument,"Bezeichnete ursprünglich beschwerte Einsetzung P330",
    "Besondere Berufung G331","Eigenständig bezeichnetes Viertel",boundBurden.gift.clause,.legacyCharge,.yes⟩
private def knowledge : BurdenKnowledge :=
  ⟨claimant.key,order.callingGround,order.instrument,order.burdenClause,order.affectedExtent,
    occurred "Tatsächliche Kenntnis der weiterreichenden Anordnung P332" 214,.yes⟩
private def context : InheritanceAcceptance.Context :=
  ⟨probate.id,"Unabhängige Erbausschlagungsakte",probate.decedent,probate.estate,first,180,610,.yes,.yes⟩
private def ground : InheritanceAcceptance.Ground := {
  id := order.callingGround
  kind := .testament
  directlyCalled := .yes
  knewDevolution := .at 190
  knewBasis := .at 206
  courtNotificationOfThisDisposition := .at 210
  decedentLastDomicileOnlyAbroad := .no
  heirAbroadAtStart := .no
  stayAssessedAt := some 214
  deadline := {
    appliesFrom := some 214
    period := some .sixWeeks
    firstAfterRegularEnd := some 300
    regularBoundaryEstablished := .yes
    forceMajeureProtection := .no
    incapacityProtection := .no } }
private def disposition : InheritanceAcceptance.ActionEvent := {
  id := "Erbausschlagung vor Nachlassgericht R333"
  estate := probate.estate
  heir := first
  kind := .disclaim
  declaredAt := 233
  time := 240
  scope := .specified [ground.id]
  happened := .yes
  actor := .heir
  actorAuthorized := .yes
  conditioned := .no
  fixedToTime := .no
  toProbateCourt := .yes
  form := .probateRecord
  courtRecordUnderBeurkG := .yes }
private def choice : HeirElection :=
  ⟨claimant,order,⟨context,[ground],.yes,.no,[disposition],.yes⟩,knowledge,disposition.id⟩
private def inheritanceRoute : CompulsoryShareSecondaryBurden.Primary := .inheritance choice
private def inheritanceBasis : CompulsoryShareClaimSuccession.Entitlement := .afterHeirDisclaimer choice
private def inheritedLoad : CompulsoryShareTestamentaryBurden.Load :=
  {load with right := {right with basis := inheritanceBasis,identity.legalOrigin := inheritanceBasis.origin.getD ""}}
private def inheritedCase : CompulsoryShareSecondaryBurden.Review := {
  nested with
  load := inheritedLoad
  resigned := inheritanceRoute
  beneficiary.primary := inheritanceRoute.key
  secondary := ⟨inheritanceRoute.key,nestedLegacy first .heir,nestedLegacy increases .heir,.yes⟩
  actualInternalLoad.right := inheritedLoad.right.identity }

set_option maxRecDepth 54000
set_option maxHeartbeats 130000000

theorem the_specifically_encumbered_disclaimed_inheritance_also_supports_the_limited_reduction :
    choice.disclaimed.established ∧
    inheritedLoad.right.arises.established ∧ inheritedCase.mayReduce.established ∧
    inheritedCase.limit = some (mkRat 11000 1) ∧
    ({inheritedCase with beneficiary.confirmedBy.atTime := 231}.mayReduce).established false ∧
    ({inheritedCase with secondary.formerPrimary := primary.key}.mayReduce).established false := by decide +kernel

theorem an_heir_disclaimer_receipt_cannot_be_reused_as_a_later_acquisition_identity :
    let alias := {inheritedCase with beneficiary.confirmedBy.name := disposition.id}
    alias.beneficiary.confirmedBy.atTime ≠ disposition.time ∧
    disputed alias.mayReduce ∧ !alias.mayReduce.established ∧ alias.limit.isNone := by decide +kernel

#print axioms the_specifically_encumbered_disclaimed_inheritance_also_supports_the_limited_reduction
#print axioms an_heir_disclaimer_receipt_cannot_be_reused_as_a_later_acquisition_identity

end GermanLegalLean.IndependentInheritedSecondaryBurden
