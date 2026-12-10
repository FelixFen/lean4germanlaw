import GermanLegalLean.Statutes.BGB.TestamentaryExecutorCommitments

namespace GermanLegalLean.BGB.IndependentExecutorCommitments

open TestamentaryExecutorCommitments
open TestamentaryExecutorDuties (Administration AssetDisposition EstateAsset OfficeState)
open InheritanceAcceptance (Observed)

private def office : OfficeState :=
  let will : TestamentaryDesignations.Will := ⟨⟨"Kontrollfall P120","",235,.yes⟩,"Anordnung F7","Oskar",Observed.at 30⟩
  let ctx : TestamentaryExecutorAppointment.Context :=
    ⟨will,"Nachlass I3","§ 2206 Prüfabschnitt",80,Observed.at 80,.yes,"Nachlassgericht O3",.yes⟩
  ⟨ctx,⟨ctx.key,"Merve","Ernennung T4",Observed.at 107,.yes⟩,161,.yes⟩

private def differentOffice : OfficeState :=
  let ctx := {office.context with estate := "Nachlass I9"}
  {office with context := ctx, accepted.key := ctx.key}

private def assessed : EstateAsset := ⟨office.ref,"Ruderboot K5",.yes,.yes⟩
private def second : EstateAsset := {assessed with id := "Wohnung Q8"}
private def manage : Administration := ⟨office.ref,.asset assessed.id,.yes⟩
private def debt : EstateCommitment := ⟨office.ref,"Vereinbarung zum Ruderboot", "Vertragspartner T8",.yes,.noGiftPromise⟩
private def restriction : TestamentaryRestriction := ⟨office.ref,.enterCommitment,debt.id,.no⟩
private def need : CommitmentReview :=
  ⟨debt,manage,.asset assessed.id,.yes,.noneVerified,.noneVerified,restriction⟩
private def convey : AssetDisposition := ⟨assessed,"Übertragung K5",.forValue,.no⟩
private def dispose : CommitmentReview :=
  {need with necessaryForProperAdministration := .no, linkedDisposal := .linked debt.id convey .yes}
private def extension : Enlargement := ⟨office.ref,"Nachtrag B6",debt.id,.yes⟩
private def enlarged : CommitmentReview :=
  {need with necessaryForProperAdministration := .no, enlarged := .directed extension}
private def consent : HeirConsent := ⟨office.ref,debt.id,"Iman",.yes,.yes⟩
private def itemMandate : ItemLimitedAdministration := ⟨office.ref,[assessed.id,"Fotoalbum F2"],.yes⟩
private def implement : ImplementationRequest :=
  ⟨⟨office.ref,"Anordnung X4","Herausgabe des Fotoalbums",.yes,.no⟩,"Iman",.yes,.no⟩

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

theorem ordinary_authority_is_limited_to_necessary_commitments_for_the_same_estate_and_scope :
    (need.byAdministration office).established &&
    ({need with debt.undertakenForThisEstate := .no}.mayEnter office).established false &&
    ({need with administrationPurpose := .asset second.id}.mayEnter office).established false &&
    ({need with administrationPurpose := .entireEstate}.mayEnter office).established false &&
    unresolved (need.mayEnter differentOffice) &&
    unresolved ({need with debt.undertakenForThisEstate := .disputed}.mayEnter office) := by decide

theorem the_second_route_requires_the_exact_obligation_and_an_authorized_disposition :
    (dispose.byAdministration office).established false && (dispose.byDisposal office).established &&
    ({dispose with linkedDisposal := .linked debt.id {convey with asset := second} .yes}.mayEnter office).established false &&
    ({dispose with linkedDisposal := .linked debt.id {convey with asset.belongsToEstateAtReviewedTime := .no} .yes}.mayEnter office).established false &&
    ({dispose with linkedDisposal := .linked debt.id {convey with restrictedByTestament := .yes} .yes}.mayEnter office).established false &&
    unresolved ({dispose with linkedDisposal := .linked "Andere Schuld" convey .yes}.mayEnter office) &&
    unresolved ({dispose with linkedDisposal := .linked debt.id {convey with asset.office := differentOffice.ref} .yes}.mayEnter office) := by decide

theorem either_route_triggers_the_right_heirs_independent_consent_and_preserves_available_defences :
    (consent.required need office).established &&
    (consent.required dispose office).established &&
    (consent.defencePreserved dispose office).established &&
    ({consent with mayInvokeSpecificEstateLiabilityLimit := .no}.required dispose office).established &&
    ({consent with mayInvokeSpecificEstateLiabilityLimit := .no}.defencePreserved dispose office).established false &&
    unresolved ({consent with mayInvokeSpecificEstateLiabilityLimit := .unknown}.defencePreserved dispose office) &&
    ({consent with heir := office.context.will.testator}.required need office).established false &&
    unresolved ({consent with commitment := "Fremde Schuld"}.required dispose office) := by decide

theorem no_route_gives_commitment_authority_before_acceptance_or_after_termination :
    (need.mayEnter {office with atTime := 105}).established false &&
    (dispose.mayEnter {office with stillHoldsThisOfficeAtTime := .no}).established false &&
    (enlarged.mayEnter {office with stillHoldsThisOfficeAtTime := .no}).established false &&
    (consent.required dispose {office with atTime := 105}).established false := by decide

theorem even_authorized_extended_powers_respect_gift_limits_and_specific_restrictions :
    (enlarged.mayEnter office).established &&
    ({enlarged with debt.kind := .giftPromise .yes .no}.mayEnter office).established &&
    ({enlarged with debt.kind := .giftPromise .no .yes}.mayEnter office).established &&
    ({enlarged with debt.kind := .giftPromise .no .no}.mayEnter office).established false &&
    unresolved ({enlarged with debt.kind := .giftPromise .unknown .no}.mayEnter office) &&
    unresolved ({enlarged with enlarged := .directed {extension with office := differentOffice.ref}}.mayEnter office) &&
    ({enlarged with testamentaryRestriction.testatorWithheldThisPower := .yes}.mayEnter office).established false := by decide

theorem proved_item_limits_can_exclude_another_estate_asset_without_excluding_a_managed_asset :
    (itemMandate.excludes second office).established &&
    (itemMandate.excludes assessed office).established false &&
    (second.mayPossess manage office).established false &&
    ({convey with asset := second}.authorized manage office).established false &&
    unresolved (itemMandate.excludes {second with office := differentOffice.ref} office) &&
    unresolved ({itemMandate with listCoversTheEntireManagementMandate := .disputed}.excludes second office) := by decide

theorem missing_inventory_evidence_leaves_the_exclusion_of_an_unlisted_item_open :
    let incomplete := {itemMandate with listCoversTheEntireManagementMandate := .no}
    let noList := {itemMandate with items := [],listCoversTheEntireManagementMandate := .unknown}
    unresolved (incomplete.finding second office).guard &&
    unresolved (noList.finding second office).guard := by decide

theorem implementation_demands_require_assignment_outside_the_office_and_no_contrary_intent :
    (implement.mayDemand office).established &&
    ({implement with disposition.assignedToThisExecutorsImplementation := .yes}.mayDemand office).established false &&
    ({implement with heirResponsibleForThisDisposition := .no}.mayDemand office).established false &&
    ({implement with contraryTestamentaryIntent := .yes}.mayDemand office).established false &&
    unresolved ({implement with contraryTestamentaryIntent := .disputed}.mayDemand office) &&
    unresolved (implement.mayDemand differentOffice) := by decide

#print axioms ordinary_authority_is_limited_to_necessary_commitments_for_the_same_estate_and_scope
#print axioms the_second_route_requires_the_exact_obligation_and_an_authorized_disposition
#print axioms either_route_triggers_the_right_heirs_independent_consent_and_preserves_available_defences
#print axioms no_route_gives_commitment_authority_before_acceptance_or_after_termination
#print axioms even_authorized_extended_powers_respect_gift_limits_and_specific_restrictions
#print axioms proved_item_limits_can_exclude_another_estate_asset_without_excluding_a_managed_asset
#print axioms missing_inventory_evidence_leaves_the_exclusion_of_an_unlisted_item_open
#print axioms implementation_demands_require_assignment_outside_the_office_and_no_contrary_intent

end GermanLegalLean.BGB.IndependentExecutorCommitments
