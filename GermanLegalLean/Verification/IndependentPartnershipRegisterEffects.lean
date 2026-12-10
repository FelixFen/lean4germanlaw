import GermanLegalLean.Statutes.BGB.PartnershipRegisterEffects

namespace GermanLegalLean.Verification.IndependentPartnershipRegisterEffects

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipRegistration PartnershipRegisterEffects
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 15500
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Hafenmöbel-GbR K77", "Wirksamer Hafenmöbel-GbR-Vertrag K77"⟩
private def foreign : Ref := ⟨"Hafenbetrieb-GbR F5", "Anderer Hafenbetrieb-Vertrag F5"⟩
private def e (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def formation : Formation :=
  ⟨r,e "Wirksamer gemeinsamer Gründungsakt" 90,["Bo GmbH","Tischbau KG","Mia"],"Gemeinsame Hafenwerkstatt",400,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Wirksame Teilnahmefeststellung" 100,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨formation,.found (some will),.found none⟩
private def entry : Registration :=
  ⟨r,.society,"Gesellschaftsregister AG Köln","GsR 040",e "Tatsächliche Eintragung der Gesellschaft" 110,.yes,.found 400,.yes,.yes,.unknown⟩
private def reg : RegisterReview := .entered entry
private def knownUnregistered : RegisterReview := .notEntered r .society 190 .yes

private def rawName : NameUse := ⟨r,190,.found "Hafenmöbel GbR",.yes⟩
private def shortName := {rawName with nameUsed := .found "Hafenmöbel eGbR"}
private def longName := {rawName with nameUsed := .found "Hafenmöbel eingetragene Gesellschaft bürgerlichen Rechts"}
private def roster : Members := ⟨r,190,formation.founders,.yes⟩
private def ownResponsible : LiabilityRow := ⟨"Mia",.yes,.yes⟩
private def nonNaturals : List LiabilityRow := [⟨"Bo GmbH",.no,.yes⟩,⟨"Tischbau KG",.no,.yes⟩]
private def naming : LiabilityNameReview := ⟨shortName,roster,nonNaturals ++ [ownResponsible],.no⟩
private def unclearLiability := {naming with liabilities := nonNaturals ++ [{ownResponsible with liableAsThisCompanysPartner := .unknown}]}
private def noNaturalLiability := {naming with liabilities := nonNaturals ++ [{ownResponsible with liableAsThisCompanysPartner := .no}]}

theorem an_effective_entry_requires_the_legal_suffix_and_the_separate_liability_rule_uses_actual_natural_person_status :
    (rawName.mustCarrySuffix c reg).established ∧
    (rawName.usesCorrectSuffix c reg).established false ∧
    (shortName.usesCorrectSuffix c reg).established ∧ (longName.usesCorrectSuffix c reg).established ∧
    (rawName.mustCarrySuffix c knownUnregistered).established false ∧
    (naming.mustMark c reg).established false ∧
    unresolved (unclearLiability.mustMark c reg) ∧
    (noNaturalLiability.mustMark c reg).established ∧
    (noNaturalLiability.marksLiability c reg).established false :=
  by decide +kernel

private def request : MemberEntry := ⟨foreign,r,e "Unabhängige GbR trägt Hafenmöbel-GbR als Mitglied ein" 190,.yes,.yes⟩
private def otherEntry := {entry with ref := foreign}

theorem the_required_registration_belongs_to_the_company_that_will_be_entered_as_partner :
    (request.ordinaryRequirement c).established ∧
    ({request with hostIsSocietyUnderBgb := .no}.ordinaryRequirement c).established false ∧
    unresolved ({request with hostIsSocietyUnderBgb := .unknown}.ordinaryRequirement c) ∧
    (request.ownRegistrationCondition c reg).established ∧
    (request.ownRegistrationCondition c knownUnregistered).established false ∧
    unresolved (request.ownRegistrationCondition c (.entered otherEntry)) :=
  by decide +kernel

private def factualPhase (name : String) (atTime : Tick) : FactPhase := ⟨e name atTime,.yes,.unknown⟩
private def actualEntry: FactPhase := factualPhase "Eigenständiger Eintrag der neuen Vertretungsregelung" 145
private def actualRelease : FactPhase := factualPhase "Erstmalige rechtsmaßgebliche Abrufbarkeit der Vertretungsregelung" 148
private def pf : PublicityFacts := ⟨r,"Vertretungsänderung V17","Dritte Ria",.representation,e "Konkretes Drittgeschäft" 190,
  .found (some actualEntry),.found (some actualRelease),.yes,.yes,.yes,.yes,.no,.no,.no,.no,.no,.unknown⟩
private def noRelease := {pf with publication := .found none}
private def lateRelease := {pf with publication := .found (some {actualRelease with event := e actualRelease.event.name 197})}
private def uncertainEarly := {pf with publication := .found (some {actualRelease with
  event := e actualRelease.event.name 197
  definitelyFirstEffectiveEntryOrRelease := .unknown})}
private def falseEntry := {pf with entryMatchesReality := .no}

theorem the_three_hgb_publicity_paths_use_separately_proved_entry_publication_knowledge_and_correctness :
    (pf.mustAcceptPublishedFact c reg).established ∧
    (noRelease.mayNotInvokeUnpublishedFact c reg).established ∧
    (lateRelease.mayNotInvokeUnpublishedFact c reg).established ∧
    unresolved (uncertainEarly.mayNotInvokeUnpublishedFact c reg) ∧
    (pf.mayNotInvokeUnpublishedFact c reg).established false ∧
    ({noRelease with thirdKnewActualFact := .yes}.mayNotInvokeUnpublishedFact c reg).established false ∧
    (falseEntry.thirdMayRelyOnInaccuracy c reg).established ∧
    ({falseEntry with thirdKnewInaccuracy := .yes}.thirdMayRelyOnInaccuracy c reg).established false ∧
    unresolved ({falseEntry with thirdKnewInaccuracy := .unknown}.thirdMayRelyOnInaccuracy c reg) :=
  by decide +kernel

private def lacksMerchant := {pf with issue := .lackOfMerchantStatus}
private def insolvent := {pf with issue := .insolvency .yes}
private def commercialDuty : CommercialDuty := ⟨r,190,.yes⟩

theorem the_merchant_and_insolvency_exclusions_do_not_erase_a_distinct_commercial_registration_duty :
    (lacksMerchant.excludesMerchantAbsence c reg).established ∧
    (lacksMerchant.mustAcceptPublishedFact c reg).established false ∧
    (insolvent.thirdMayRelyOnInaccuracy c reg).established false ∧
    (insolvent.mayNotInvokeUnpublishedFact c reg).established false ∧
    (commercialDuty.maintained c reg).established ∧
    unresolved ({commercialDuty with specificDutyUnderHgb106 := .unknown}.maintained c reg) :=
  by decide +kernel

private def grace : PublicityFacts :=
  {pf with withinFifteenDaysLegallyCalculatedForPublicationAndAction := .yes, thirdProvesIgnoranceAndNoReasonToKnow := .yes}
private def contradictedGrace := {grace with thirdKnewActualFact := .yes, thirdKnewOrShouldHaveKnownActualFact := .yes}

theorem disputes_about_rightly_proved_ignorance_leave_the_applicable_protection_period_open :
    (grace.protectedWithinGrace c reg).established ∧
    (grace.mustAcceptPublishedFact c reg).established false ∧
    disputed (contradictedGrace.mustAcceptPublishedFact c reg) ∧
    ({contradictedGrace with withinFifteenDaysLegallyCalculatedForPublicationAndAction := .no}.mustAcceptPublishedFact c reg).established :=
  by decide +kernel

private def beforeExistence : PublicityFacts :=
  {pf with
    entry := .found (some (factualPhase "Unmöglich frühe Eintragung der Vertretungsänderung" 70))
    publication := .found (some (factualPhase "Unmöglich frühe Veröffentlichung der Vertretungsänderung" 76))}
private def beforeSocietyEntry : PublicityFacts :=
  {pf with
    entry := .found (some (factualPhase "Geänderte Vertretung im noch nicht eröffneten Gesellschaftsblatt" 106))
    publication := .found (some (factualPhase "Abruf der Daten im noch nicht eröffneten Gesellschaftsblatt" 107))}
private def aliasesSocietyEntry := {pf with entry := .found (some (factualPhase entry.entered.name 145))}

theorem impossible_times_for_entry_and_publication_do_not_establish_register_publicity :
    disputed (beforeExistence.mustAcceptPublishedFact c reg) ∧
    disputed (beforeSocietyEntry.mustAcceptPublishedFact c reg) ∧
    disputed (aliasesSocietyEntry.mustAcceptPublishedFact c reg) :=
  by decide +kernel

private def optOut : DeletionReview := ⟨r,e "Verlangen freiwillige Eintragung rückgängig zu machen" 210,.unknown,.unilateralOptOutOnly⟩
private def completedLiquidation := {optOut with ground := .underGeneralProvisions "§ 738 BGB" .yes}

theorem deletion_for_an_established_general_ground_is_distinct_from_withdrawal_of_the_original_request :
    (optOut.allowedGround c entry).established false ∧
    (completedLiquidation.allowedGround c entry).established ∧
    unresolved ({completedLiquidation with ground := .unknown}.allowedGround c entry) :=
  by decide +kernel

private def branchBase : HgbReferenceReview := ⟨r,.section13,.section13,190,"Anmeldung der Errichtung der konkret erfassten Zweigniederlassung"⟩
private def branch : BranchRegistration := ⟨branchBase,"Filiale Nord",.yes,.firstEntry⟩
private def movedBranch : BranchProcedure := .laterChange
  (e "Tatsächliche freiwillige Registereintragung der Filiale Nord" 155)
  (e "Rechtlich erhebliche Änderung der Filialadresse" 190) .yes .yes .unknown
private def branchChanged := {branch with procedure := movedBranch}
private def unknownBranch := {branch with procedure := .unknown}

theorem optional_first_admission_and_mandatory_changes_after_voluntary_registration_are_distinct :
    (branch.noDutyToApply c reg).established ∧
    (branchChanged.noDutyToApply c reg).established false ∧
    (branchChanged.laterChangeMustBeFiled c reg).established ∧
    unresolved (unknownBranch.laterChangeMustBeFiled c reg) :=
  by decide +kernel


private def releasedWithoutEntry := {pf with entry := .found none}

theorem asserted_positive_publication_and_explicit_absence_of_its_entry_leave_publicity_disputed :
    disputed (releasedWithoutEntry.mayNotInvokeUnpublishedFact c reg) :=
  by decide +kernel

private def impossibleOldBranch : BranchProcedure := .laterChange
  (e "Behaupteter Eintrag derselben Filiale vor Gesellschaftsgründung" 72)
  (e "Rechtlich erhebliche Änderung der Filialadresse" 190) .yes .yes .unknown
private def branchRegisteredBeforeFormation := {branchChanged with procedure := impossibleOldBranch}

theorem an_impossible_prior_entry_leaves_the_obligation_to_file_a_subsequent_change_disputed :
    disputed (branchRegisteredBeforeFormation.laterChangeMustBeFiled c reg) :=
  by decide +kernel

#print axioms asserted_positive_publication_and_explicit_absence_of_its_entry_leave_publicity_disputed
#print axioms an_impossible_prior_entry_leaves_the_obligation_to_file_a_subsequent_change_disputed

#print axioms an_effective_entry_requires_the_legal_suffix_and_the_separate_liability_rule_uses_actual_natural_person_status
#print axioms the_required_registration_belongs_to_the_company_that_will_be_entered_as_partner
#print axioms the_three_hgb_publicity_paths_use_separately_proved_entry_publication_knowledge_and_correctness
#print axioms the_merchant_and_insolvency_exclusions_do_not_erase_a_distinct_commercial_registration_duty
#print axioms disputes_about_rightly_proved_ignorance_leave_the_applicable_protection_period_open
#print axioms impossible_times_for_entry_and_publication_do_not_establish_register_publicity
#print axioms deletion_for_an_established_general_ground_is_distinct_from_withdrawal_of_the_original_request
#print axioms optional_first_admission_and_mandatory_changes_after_voluntary_registration_are_distinct

end GermanLegalLean.Verification.IndependentPartnershipRegisterEffects
