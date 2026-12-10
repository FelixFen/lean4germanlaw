import GermanLegalLean.Statutes.BGB.PostDivorceReopening

namespace GermanLegalLean.Verification.IndependentPostDivorceReopening

open GermanLegalLean.BGB

open PostDivorceCare
open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe HW19", "Geschiedene Eheperson Beate Arndt", "Geschiedene Eheperson Tobias Umland"⟩
private def caseRecord : DivorceRequirements.Case := ⟨family,"Scheidungssache D71","Zuständiges Familiengericht",190,700,.unknown,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨family,caseRecord.proceeding,"Antrag A38",family.first,.known 330,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision := ⟨family,caseRecord.proceeding,caseRecord.familyCourt,petition.petition,
  "Scheidungsbeschluss GD7",.known 425,.known 470,.yes,.unknown,.unknown⟩
private def claim : ClaimKey := ⟨family,caseRecord.proceeding,family.first,family.second,"Exakt bezeichneter ungedeckter Teil U31"⟩
private def at530 : Review := ⟨claim,caseRecord,petition,ruling,530,.yes⟩
private def child : Child := ⟨claim,"Gemeinschaftliches Kind CN40",.known 390,.yes⟩
private def activeCare : CareFacts := ⟨child,530,.yes,.no,.yes⟩
private def pregnancyWindow : ThreeYearPeriod := ⟨child.child,claim,390,600,.yes⟩
private def minimumReview : ChildCareReview := ⟨activeCare,pregnancyWindow,none,none⟩

open PostDivorceReopening

private def pending (g : Guard) : Bool := !g.established && !g.established false
private def earlier : UnionRecord := ⟨.marriage,family,.known 190,.known 470,.yes,.yes,.unknown,.judicial ruling.judgment⟩
private def second : Key := ⟨"Spätere Ehe B41",claim.creditor,"Spätere andere Eheperson Dirk Flores"⟩
private def later : UnionRecord := ⟨.marriage,second,.known 491,.known 518,.yes,.yes,.unknown,.judicial "Tatsächlicher Auflösungsbeschluss der zweiten Ehe B41"⟩
private def current : PostDivorceReopening.Context := ⟨claim,earlier,later,530,.yes,.unknown,.unknown⟩
private def care : CareProof := .accordingTo1570 at530 minimumReview
private def rankOfLater : Priority :=
  ⟨claim.creditor,⟨second,"Gesetzlich qualifizierter paralleler Anspruch A23",claim.creditor,second.second,claim.portion⟩,530,.yes⟩

theorem revival_uses_the_specific_child_and_actual_legal_end_of_the_new_union :
    (current.revives care).established ∧
    (rankOfLater.prefersLater current care).established ∧
    pending ({rankOfLater with independentlyEstablishedComparableLaterMaintenanceForThisPortion := .unknown}.prefersLater current care) ∧
    pending ({current with newUnion.legalEffectOfEndingThisUnion := .unknown}.revives care) ∧
    ({current with newUnion.ending := .known 538}.revives care).established false ∧
    (current.revives (.accordingTo1570 at530 {minimumReview with facts.child.legallyCommonChild := .no})).established false ∧
    ({current with newUnion.formation := .known 469}.revives care).established false :=
  by decide

private def oldPartners : Key := ⟨"Frühere rechtlich zugeordnete eingetragene Partnerschaft AP5",claim.creditor,claim.debtor⟩
private def aPartnersClaim := {claim with marriage := oldPartners, proceeding := "Aufhebungs- und Unterhaltssache AP5"}
private def priorRegistered : UnionRecord := ⟨.registeredPartnership,oldPartners,.known 190,.known 470,.yes,.yes,.unknown,.judicial "Rechtskräftige Aufhebung der Lebenspartnerschaft AP5"⟩
private def partnershipContext := {current with claim := aPartnersClaim, previous := priorRegistered}
private def actualCare : PartnershipCare := ⟨aPartnersClaim,530,child.child,.known 390,.yes,.yes,.no,.yes,.initial 600 .yes⟩

theorem the_analogous_childcare_route_separately_uses_the_registered_prior_relationship :
    (partnershipContext.revives (.analogousForFormerPartner actualCare)).established ∧
    (rankOfLater.prefersLater partnershipContext (.analogousForFormerPartner actualCare)).established ∧
    (partnershipContext.revives (.analogousForFormerPartner {actualCare with childLegallyBelongsToTheEarlierPartnership := .no})).established false ∧
    pending (partnershipContext.revives (.analogousForFormerPartner {actualCare with ownMeansAreInsufficientInThisPortionBecauseOfCare := .unknown})) ∧
    (partnershipContext.revives (.analogousForFormerPartner {actualCare with period := .initial 525 .yes})).established false :=
  by decide

private def samePeople : Key := ⟨"Spätere tatsächlich erneut eingegangene Ehe H81",claim.creditor,claim.debtor⟩
private def remarriedAgain := {current with newUnion.parties := samePeople}
private def selfComparison := {rankOfLater with laterKey.marriage := samePeople, laterKey.debtor := claim.debtor}

private def deathOfNewPartner := {current with newUnion.ground := .death second.second}
private def deathOfNewClaimant := {current with newUnion.ground := .death claim.creditor}
private def oldPartnerDeath := {partnershipContext with previous.ground := .death claim.debtor}
private def oldPartnerEndingUnclassified := {partnershipContext with previous.ground := .unknown}

theorem revival_and_personal_priority_use_different_qualifying_relationship_histories :
    (remarriedAgain.revives care).established ∧
    selfComparison.laterKey.debtor = remarriedAgain.claim.debtor ∧
    (selfComparison.prefersLater remarriedAgain care).established false ∧
    (deathOfNewPartner.revives care).established ∧ (deathOfNewClaimant.revives care).established false ∧
    (oldPartnerDeath.revives (.analogousForFormerPartner actualCare)).established false ∧
    pending (oldPartnerEndingUnclassified.revives (.analogousForFormerPartner actualCare)) :=
  by decide

theorem the_later_partners_death_leaves_personal_priority_open_but_care_revival_supported :
    (deathOfNewPartner.revives care).established ∧
    pending (rankOfLater.prefersLater deathOfNewPartner care) :=
  by decide

#print axioms the_later_partners_death_leaves_personal_priority_open_but_care_revival_supported

#print axioms revival_uses_the_specific_child_and_actual_legal_end_of_the_new_union
#print axioms the_analogous_childcare_route_separately_uses_the_registered_prior_relationship
#print axioms revival_and_personal_priority_use_different_qualifying_relationship_histories

end GermanLegalLean.Verification.IndependentPostDivorceReopening
