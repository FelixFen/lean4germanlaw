import GermanLegalLean.Statutes.BGB.PartnershipInformationAndAccounts

namespace GermanLegalLean.Verification.IndependentPartnershipInformation

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipMemberContributions
open PartnershipManagement PartnershipManagementReimbursement PartnershipInformationAndAccounts
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Time

set_option maxRecDepth 15000
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Schwanenstieg Holz-GbR","Wirksamer Gesellschaftsvertrag T43"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def built : Formation :=
  ⟨r,e "Tatsächliche wirksame Gründung im gemeinsamen Vertrag" 90,["Enya","Miro","Sahin"],"Gemeinsam betriebene Werkstatt",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Festgestellter Wille zur Teilnahme" 105,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨built,.found (some will),.found none⟩
private def inward := {will with participationAsSociety := .no, servesOnlyRelationsAmongMembers := .yes}
private def inner := {c with actual := .found (some inward)}
private def m (atTime : Tick) : Members := ⟨r,atTime,built.founders,.yes⟩
private def base (issue : ChapterProvision) (atTime : Tick) : DefaultReview :=
  .noOperativeDeviation r (.chapter issue) atTime .yes
private def access : AccessRequest := ⟨r,"Enya","I28 Werkstattkontoführung","Unterlagen zur gemeinsamen Werkstatt",
  .inspect,m 160,160,.toCapableSociety,.yes,.unknown⟩
private def extract := {access with kind := .extract}
private def supplementary := {access with kind := .supplementaryInformation, informationIsSupplementaryForThisIssue := .yes}
private def ordinary : AccessReview := .ordinary (base .section717Paragraph1 160)
private def internalAccess := {access with relation := .internalMembers "Miro" .yes}
private def restrictedClause : Restriction := ⟨r,access.id,.inspect,"Sperre der Kontoinspektion",
  e "Abrede zur bezeichneten Sperre" 134,.yes,.unknown⟩
private def rights : NeedForAccess := ⟨r,access.id,access.member,160,.yes,.no,.unknown⟩
private def fromIndication := {rights with
  neededForExerciseOfOwnMembershipRights := .unknown
  reasonableIndicationOfDishonestManagement := .yes
  scopeNeededToReviewThatIndication := .yes}
private def contrary := {fromIndication with neededForExerciseOfOwnMembershipRights := .no}

theorem the_specific_members_information_right_and_the_exception_from_a_qualifying_limit_depend_on_the_own_issue :
    (access.mayObtain c ordinary).established ∧ (extract.mayObtain c ordinary).established ∧
    (supplementary.mayObtain c ordinary).established ∧
    unresolved ({supplementary with informationIsSupplementaryForThisIssue := .unknown}.mayObtain c ordinary) ∧
    (internalAccess.mayObtain inner ordinary).established ∧
    (access.displacesRestriction c restrictedClause rights).established ∧
    (access.displacesRestriction c restrictedClause fromIndication).established ∧
    disputed (access.displacesRestriction c restrictedClause contrary) ∧
    unresolved ({access with id := "Unabhängige andere Anfrage"}.mayObtain c (.restricted restrictedClause rights)) :=
  by decide +kernel

private def group160 : ManagementAt := ⟨m 160,160,.statutoryAll (base .section715 160)⟩
private def management : ManagementInformation := ⟨r,"Miro","Materialausgaben zur Werkstatt",160,group160,.yes⟩
private def demand : CompanyDemand :=
  ⟨r,management.topic,r.company,management.manager,e "Auskunftsverlangen der Gesellschaft geht Miro zu" 150,.yes,.unknown⟩
private def fromMember := {demand with demandedBySociety := "Enya"}
private def otherManager := {demand with reachedManager := "Sahin"}
private def atSameMarker := {demand with access := e "Wirksames Verlangen bei derselben Zeitmarke" 160}
private def beforeFormation := {demand with access := e "Bindendes Auskunftsverlangen der noch nicht gegründeten Gesellschaft" 75}
private def cessation : EndOfManagement := ⟨r,"Miro",management.topic,e "Nachweislich wirksames Ende der konkreten Tätigkeit" 180,group160,.yes,.unknown⟩

theorem actually_owed_management_news_requested_answers_and_accounting_after_actual_end_are_distinct :
    (management.mustNotifyWithoutRequest c .yes).established ∧ unresolved (management.mustNotifyWithoutRequest c .unknown) ∧
    (management.mustAnswerDemand c demand).established ∧
    (management.mustAnswerDemand c fromMember).established false ∧
    (management.mustAnswerDemand c otherManager).established false ∧
    (management.mustAnswerDemand inner demand).established false ∧
    unresolved (management.mustAnswerDemand c atSameMarker) ∧
    (management.mustAnswerDemand c {atSameMarker with accessEffectiveAtReviewSharedMarker := .yes}).established ∧
    (cessation.mustAccount c 175).established false ∧
    (cessation.mustAccount c 190).established ∧
    unresolved ({cessation with actualEndOfThisManagementScope := .unknown}.mustAccount c 190) :=
  by decide +kernel

theorem an_alleged_demand_by_this_company_before_its_legal_existence_is_disputed :
    disputed (management.mustAnswerDemand c beforeFormation) :=
  by decide +kernel

private def excludeRecords : ReportingExclusion :=
  ⟨r,"Die Pflicht zur Rechenschaft wird ausgeschlossen.",
    e "Tatsächliche Vereinbarung der rechtswidrigen Ausschlussklausel" 120,.accountAfterEnd,.yes⟩
private def checkedAccounts : AnnualDefault := ⟨r,160,2026,.closeAccounts,base .section718 160⟩
private def accounts : AnnualReview := ⟨r,160,2026,checkedAccounts,.closeAccounts,.yes⟩
private def unreviewedDistribution := {accounts with task := .distributeProfit}
private def profits := {unreviewedDistribution with assumedDefault := {checkedAccounts with task := .distributeProfit}}
private def yearEnd : Deadlines.Date := ⟨2026,12,31,by decide⟩
private def boundary (expected : Deadlines.Date) : Deadlines.Date → Guard :=
  fun value => .check "Gesetzlicher Schluss des konkret bestätigten Kalenderjahres" (value == expected)

theorem mandatory_reporting_and_each_statutory_annual_boundary_remain_individually_justified :
    (excludeRecords.invalid c 160).established ∧
    ({excludeRecords with actuallyExcludesThisStatutoryDuty := .no}.invalid c 160).established false ∧
    (accounts.withAccountingBoundary c (boundary yearEnd)).established ∧
    (profits.withAccountingBoundary inner (boundary yearEnd)).established ∧
    unresolved (unreviewedDistribution.withAccountingBoundary c (boundary yearEnd)) ∧
    unresolved ({profits with assumedDefault := {profits.assumedDefault with termsReview := .unknown}}.withAccountingBoundary c (boundary yearEnd)) ∧
    (profits.withAccountingBoundary c (boundary ⟨2026,12,30,by decide⟩)).established false :=
  by decide +kernel

private def accountDemand : AccountingDemand :=
  ⟨r,management.topic,r.company,management.manager,e "Konkretes Verlangen nach Abschluss der Tätigkeit" 187,.yes,.unknown⟩
private def sharedEnd := {accountDemand with reached := e "Eigenständiger Rechenschaftswunsch am Ende" 180}
private def foreignDemand := {accountDemand with managementTopic := "Gesonderter Geschäftsführungsgegenstand"}
private def demandEarlierEffective := {accountDemand with
  reached := e "Verlangen vor Ende" 170
  existingDemandStillEffectiveAtEnd := .yes}

theorem accounting_readings_differ_for_the_same_ended_management_and_never_replace_the_effective_bound_demand :
    (cessation.mustAccountUnder c 190 .wording (.found none)).established ∧
    (cessation.mustAccountUnder c 190 .billRequiresDemand (.found none)).established false ∧
    unresolved (cessation.mustAccountUnder c 190 .billRequiresDemand .unknown) ∧
    (cessation.mustAccountUnder c 190 .billRequiresDemand (.found (some accountDemand))).established ∧
    unresolved (cessation.mustAccountUnder c 190 .billRequiresDemand (.found (some foreignDemand))) ∧
    (cessation.mustAccountUnder c 189 .billRequiresDemand
      (.found (some {accountDemand with reached := e "Verlangen erst später" 194}))).established false ∧
    (cessation.mustAccountUnder c 175 .billRequiresDemand
      (.found (some demandEarlierEffective))).established false ∧
    unresolved (cessation.mustAccountUnder c 190 .billRequiresDemand (.found (some sharedEnd))) ∧
    (cessation.mustAccountUnder c 190 .billRequiresDemand
      (.found (some {sharedEnd with existingDemandStillEffectiveAtEnd := .yes}))).established :=
  by decide +kernel

#print axioms accounting_readings_differ_for_the_same_ended_management_and_never_replace_the_effective_bound_demand

#print axioms the_specific_members_information_right_and_the_exception_from_a_qualifying_limit_depend_on_the_own_issue
#print axioms actually_owed_management_news_requested_answers_and_accounting_after_actual_end_are_distinct
#print axioms an_alleged_demand_by_this_company_before_its_legal_existence_is_disputed
#print axioms mandatory_reporting_and_each_statutory_annual_boundary_remain_individually_justified

end GermanLegalLean.Verification.IndependentPartnershipInformation
