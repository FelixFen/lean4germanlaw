import GermanLegalLean.Statutes.BGB.InheritanceWaiverEffects
import GermanLegalLean.Verification.IndependentInheritanceWaiverFormation

namespace GermanLegalLean.Verification.IndependentInheritanceWaiverEffects

open GermanLegalLean.BGB

open InheritanceWaiverEffects
open GermanLegalLean.Verification.IndependentInheritanceWaiverFormation (context other ev normal normalized reviewed baseline)

set_option maxRecDepth 23000
set_option maxHeartbeats 90000000

def succession : IntestateSuccession.Context :=
  ⟨context.id,"Der geprüfte Erbfall",context.testator,context.estate,600,context.asOf,.yes,.yes,.yes⟩
def release (formation : InheritanceWaiverFormation.Review) : Opening :=
  ⟨formation.contract.key,succession,ev "Erbfall X9" 600,.yes⟩
def base := release normal
def express (o : Opening) : Conditions := .express o.scope o.event.name .yes
def actualChild (o : Opening) : DescendantExtension :=
  ⟨o.scope,o.event.name,"Ida",1,"Vollständig erfasster gesetzlicher Anteil",.yes,.noContraryAgreementAfterReview⟩
def replacement := actualChild base
def actual : Review := ⟨normal,base,express base,some replacement⟩
def holder (name : String) : CompulsoryShareBasics.EligibleClaimant :=
  ⟨succession,⟨name,{atFall := .living}⟩,.descendant 1 .yes,.no,.unknown,.no⟩
def openGuard (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def specific : NamedBenefit := ⟨normal.contract.key,"Hagen","Die konkret gemeinte Auswirkung auf die Erbquote",.yes⟩
def evidenceOfHeirship : NamedHeirship :=
  ⟨specific.waiver,base.event.name,specific.beneficiary,specific.presumedBenefitExtent,
    .testamentary "Testament X97" "Berufung G2" .yes,.independentlyEstablished "Dem Verzicht nicht zugrunde liegender Erbeinsetzungstatbestand" .yes⟩
def family : FamilyBenefit :=
  ⟨base.scope,base.event.name,"Ida","Genau dieses konkrete Erbrecht der Ida",.otherDescendant .yes,.yes,.yes,
    .independentlyEstablished "Gesonderte ermittelte Rechtsposition dieses Abkömmlings nach Nora" .yes⟩

theorem exact_compulsory_share_claim_and_extension_keep_the_first_close_relative_separate :
    let narrowed := reviewed (normalized {baseline with interest := .compulsoryShare} 48 22)
    let o := release narrowed
    let limited : Review := ⟨narrowed,o,express o,some (actualChild o)⟩
    let outsider := holder "Rina"
    let alreadyNegative := {holder other with legallyEffectiveWaiverUnder2346 := .no}
    actual.waivesStatutoryInheritance.established && actual.waivesCompulsoryShare.established && (actual.extends replacement).established &&
    limited.waivesStatutoryInheritance.established false && limited.waivesCompulsoryShare.established &&
    (limited.extends (actualChild o)).established false && (actual.updateClaimant outsider).isNone &&
    (actual.updateClaimant (holder other)).any (·.legallyEffectiveWaiverUnder2346 == .yes) &&
    (actual.updateClaimant (holder replacement.descendant)).any (·.eligible.established false) &&
    (actual.updateClaimant alreadyNegative).any (·.legallyEffectiveWaiverUnder2346 == .disputed) := by
  decide +kernel

theorem a_corresponding_limited_family_exception_carries_no_waiver_for_the_excused_child :
    let spared := {replacement with terms := .expresslyExcludes}
    let alternative := {actual with descendant := some spared}
    let questioned := {replacement with legallyDescendedFromWaivingParty := .unknown}
    let outsider := {replacement with descendant := "Nicht abstammende Person", legallyDescendedFromWaivingParty := .no}
    (actual.extends replacement).established && (actual.extends spared).established false &&
    alternative.waivesStatutoryInheritance.established && (alternative.updateClaimant (holder spared.descendant)).isNone &&
    openGuard (actual.extends questioned) && (actual.extends outsider).established false := by
  decide +kernel

theorem the_named_other_person_must_actually_inherit_by_an_independently_supported_path :
    let r := {actual with terms := .named specific evidenceOfHeirship}
    let falseStatus := {evidenceOfHeirship with basis := .noneAfterCompleteReview}
    let foreign := {evidenceOfHeirship with namedPerson := "Kein benannter Ersatz"}
    let circular := {evidenceOfHeirship with legalBasisIndependence := .circularOrOpen}
    r.namedPresumption.established && r.waivesStatutoryInheritance.established &&
    ({r with terms := .named specific falseStatus}.waivesStatutoryInheritance).established false &&
    openGuard ({r with terms := .named specific foreign}.waivesStatutoryInheritance) &&
    openGuard ({r with terms := .named specific circular}.waivesStatutoryInheritance) := by
  decide +kernel

theorem the_family_presumption_requires_the_affected_descendant_and_the_exact_benefit :
    let good := {actual with terms := .family family}
    let notFamily := {good with terms := .family {family with role := .outside}}
    let strangerBenefit := {good with terms := .family {family with opening := "Ganz anderer Erbfall"}}
    let waivedBySpouse := reviewed normal.contract (.spouse "Geprüfte Ehe E14" .yes)
    let different := {good with agreement := waivedBySpouse}
    good.familyPresumption.established && good.waivesStatutoryInheritance.established &&
    notFamily.familyPresumption.established && notFamily.waivesStatutoryInheritance.established false &&
    strangerBenefit.waivesStatutoryInheritance.established false && different.familyPresumption.established false := by
  decide +kernel

theorem a_disputed_determination_reports_both_presumptions_as_disputed :
    let r := {actual with terms := .disputed}
    disputed r.waivesStatutoryInheritance && disputed r.namedPresumption && disputed r.familyPresumption := by
  decide +kernel

theorem the_construction_presumption_does_not_use_the_unproved_death_date :
    let alleged := {base with event.established := .no}
    let r := {actual with opening := alleged, terms := .named specific evidenceOfHeirship}
    r.waivesStatutoryInheritance.established false && r.namedPresumption.established &&
    r.findings.any (fun b => b.id == "2350-waiver-in-favour-of-named-beneficiary-presumed-conditioned-on-that-person-inheriting" &&
      b.supported && b.eventAt != some 600) := by
  decide +kernel

#print axioms exact_compulsory_share_claim_and_extension_keep_the_first_close_relative_separate
#print axioms a_corresponding_limited_family_exception_carries_no_waiver_for_the_excused_child
#print axioms the_named_other_person_must_actually_inherit_by_an_independently_supported_path
#print axioms the_family_presumption_requires_the_affected_descendant_and_the_exact_benefit
#print axioms a_disputed_determination_reports_both_presumptions_as_disputed
#print axioms the_construction_presumption_does_not_use_the_unproved_death_date


def candidate (person : String) (verified : CompulsoryShareAssessment.Waiver) : CompulsoryShareAssessment.Candidate :=
  ⟨CompulsoryShareBasics.estateKey succession,person,.yes,.unaffected .yes,verified⟩

theorem section_2310_receives_both_verified_statutory_exclusions_and_retains_the_other_counting_paths :
    let held := holder "Unabhängig verbleibende Pflichtteilsposition"
    let narrower := reviewed (normalized {baseline with interest := .compulsoryShare} 48 22)
    let o := release narrower
    let limited : Review := ⟨narrower,o,express o,some (actualChild o)⟩
    let retired := {actual with descendant := some {replacement with terms := .expresslyExcludes}}
    let againstOriginal := (actual.exclusionForQuota other).any fun proof =>
      let c := candidate other (.proven proof)
      (c.waiverApplies held).established && (c.counted held).established false
    let againstChild := (actual.exclusionForQuota replacement.descendant).any fun proof =>
      let c := candidate replacement.descendant (.proven proof)
      (c.waiverApplies held).established && (c.counted held).established false
    let unworthyButCounted := {candidate other (.noneAfterReview .yes) with currentStatus := .unworthy .yes}
    againstOriginal && againstChild && limited.waivesCompulsoryShare.established &&
    (limited.exclusionForQuota other).isNone && (retired.exclusionForQuota replacement.descendant).isNone &&
    (unworthyButCounted.counted held).established := by
  decide +kernel

#print axioms section_2310_receives_both_verified_statutory_exclusions_and_retains_the_other_counting_paths



theorem a_derived_partial_waiver_does_not_export_an_entire_exclusion_from_compulsory_share_or_quota :
    let partly := {replacement with claimedScope := "Nur der vertraglich zugeordnete Teil",terms := .explicitlyIncludes}
    let r := {actual with descendant := some partly}
    (r.extends partly).established && (r.updateClaimant (holder partly.descendant)).isNone &&
    (r.exclusionForQuota partly.descendant).isNone && (r.exclusionForQuota other).isSome := by
  decide +kernel

#print axioms a_derived_partial_waiver_does_not_export_an_entire_exclusion_from_compulsory_share_or_quota

end GermanLegalLean.Verification.IndependentInheritanceWaiverEffects
