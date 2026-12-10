import GermanLegalLean.Statutes.BGB.PartnershipMemberContributions

namespace GermanLegalLean.Verification.IndependentPartnershipContributions

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipMemberContributions
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

set_option maxRecDepth 14500
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Altenfeld Werkstatt-GbR","T08 Gesellschaftsvertrag aller Beteiligten"⟩
private def foreign : Ref := ⟨"Altenfeld Musik-GbR","T09 Unabhängige andere Gesellschaft"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def formation : Formation :=
  ⟨r,e "Tatsächlicher Vertrag" 90,["Inga","Lou","Bert"],"Gemeinsame Werkstatt",250,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Gemeinsamer Wille zur Teilnahme als GbR" 92,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨formation,.found (some will),.found none⟩
private def willInside : ActualWill := {will with
  participationAsSociety := .no
  servesOnlyRelationsAmongMembers := .yes}
private def inside := {c with actual := .found (some willInside)}
private def m : Members := ⟨r,170,formation.founders,.yes⟩
private def noVariation (actualIssue : DeviationIssue) : DefaultReview := .noOperativeDeviation r actualIssue 170 .yes
private def issue := DeviationIssue.allocation .profit

private def amendment : Deviation :=
  ⟨r,issue,"Eigenständig wirksame Vertragsklausel zur Gewinnverteilung",
  e "Wirksame Vereinbarung aller über Gewinnverteilung" 141,.yes,.yes,.unknown,.unknown,.noApplicableLimit .yes,.unknown,.unknown⟩
private def premature := {amendment with adopted := e "Vorbereitende konkrete Einigung später übernommene Klausel" 82}

theorem contractual_deviation_requires_the_precise_legal_issue_and_can_work_in_the_internal_company :
    (amendment.permitted c issue 170).established ∧
    (amendment.permitted inside issue 170).established ∧
    (amendment.permitted c issue 139).established false ∧
    unresolved (amendment.permitted c (.allocation .voting) 170) ∧
    unresolved ({amendment with ref := foreign}.permitted c issue 170) ∧
    ({amendment with limit := .precluded "Zwingende gesetzliche Grenze für diese Klausel" .yes}.permitted c issue 170).established false ∧
    ({amendment with limit := .disputed}.permitted c issue 170 |> disputed) :=
  by decide +kernel

theorem a_previously_agreed_clause_can_govern_when_its_effective_adoption_is_established :
    unresolved (premature.permitted c issue 170) ∧
    ({premature with clausePreviouslyAgreedButAdoptedInThisContract := .yes}.permitted c issue 170).established :=
  by decide +kernel

private def prohibitedEmergency : Deviation :=
  ⟨r,.excludeEmergencyManagement,"Alle Notgeschäftsführungsbefugnisse der Gesellschafter sind ausgeschlossen.",
    e "Wirksamkeitsbehauptung zur Notgeschäftsführungsklausel" 148,.yes,.yes,.unknown,.unknown,.noApplicableLimit .yes,.unknown,.unknown⟩

private def restrictedInfo := {prohibitedEmergency with
  issue := .restrictMemberInformation
  clause := "Einsicht darf nicht zur Wahrnehmung eigener Rechte begehrt werden"}
private def prohibitedAction := {prohibitedEmergency with issue := .denyPartnershipAction, clause := "Gesellschafterklage ausgeschlossen"}
private def prohibitedReporting := {prohibitedEmergency with issue := .excludeManagerReporting, clause := "Rechenschaft der Geschäftsführer fällt fort"}
private def vagueChapter := {prohibitedEmergency with issue := .chapter .section715a}

theorem express_statutory_prohibitions_limit_precise_contractual_deviations :
    (prohibitedEmergency.permitted c .excludeEmergencyManagement 170).established false ∧
    (prohibitedAction.permitted c .denyPartnershipAction 170).established false ∧
    (prohibitedReporting.permitted c .excludeManagerReporting 170).established false ∧
    unresolved (vagueChapter.permitted c (.chapter .section715a) 170) ∧
    unresolved (restrictedInfo.permitted c .restrictMemberInformation 170) ∧
    ({restrictedInfo with informationNeededForTheMembersOwnRights := .yes}.permitted c .restrictMemberInformation 170).established false :=
  by decide +kernel

private def service : Contribution := ⟨r,"Inga",e "Wirksame Leistungszusage" 130,.services "Wöchentliche Maschinenwartung",.yes,.yes,.unknown⟩
private def asset := {service with member := "Lou", kind := .asset "Säge Gerät Nummer 77"}
private def currency := {service with member := "Bert", kind := .money "EUR"}

theorem different_precise_promotions_may_be_contributions_in_same_society_with_own_legal_agreement :
    (service.canBeOwed c m 170).established ∧ (asset.canBeOwed c m 170).established ∧
    (currency.canBeOwed inside m 170).established ∧
    ({currency with ref := foreign}.canBeOwed c m 170).established false ∧
    unresolved ({service with obligationLegallyAgreedInThisForm := .unknown}.canBeOwed c m 170) ∧
    ({asset with jointlyAdvancesSpecifiedPurpose := .no}.canBeOwed c m 170).established false :=
  by decide +kernel

private def nothingOwed (o : Contribution) : Contribution := {o with obligationLegallyAgreedInThisForm := .no}
private def allYetUnfixed := [{currency with member := "Inga"}, {currency with member := "Lou"}, currency]
private def equality : ContributionEquality := ⟨m,170,noVariation (.chapter .section709),allYetUnfixed,.yes,.yes⟩
private def noContributions := {equality with adoptedObligations := allYetUnfixed.map nothingOwed}

theorem equal_contribution_obligations_require_previously_agreed_and_qualitatively_comparable_duties :
    (equality.owesEqualContributions c).established ∧
    (noContributions.owesEqualContributions c).established false ∧
    ({equality with comparableKindForThisEqualization := .no}.owesEqualContributions c).established false ∧
    unresolved ({equality with comparableKindForThisEqualization := .unknown}.owesEqualContributions c) ∧
    unresolved ({equality with genuineResidualDoubtHowMuchMembersOwe := .unknown}.owesEqualContributions c) :=
  by decide +kernel

private def stakes : WeightTable := ⟨r,e "Konkret vereinbarte Beteiligungsverhältnisse" 130,
  [⟨"Inga",.found (mkRat 1 2)⟩,⟨"Lou",.found (mkRat 1 3)⟩,⟨"Bert",.found (mkRat 1 6)⟩],.yes,.yes,.unknown,.unknown⟩
private def weights : WeightTable := ⟨r,e "Konkret vereinbarte Beitragswerte" 143,
  [⟨"Inga",.found 600⟩,⟨"Lou",.found 300⟩,⟨"Bert",.found 100⟩],.yes,.yes,.unknown,.unknown⟩
private def q : QuotaReview := ⟨m,170,.voting,noVariation (.allocation .voting),.found (some stakes),.found (some weights)⟩
private def ratio (value : Rat) : Rat → Guard := fun actual => .check "Konkretes errechnetes Beteiligungsverhältnis" (actual == value)
private def byContribution := {q with stakeAgreement := .found none}
private def byMember := {byContribution with agreedContributionValues := .found none}
private def conflictingWeights := {weights with rows := [⟨"Inga",.found 600⟩,⟨"Lou",.disputed⟩,⟨"Bert",.found 100⟩]}

theorem participation_weights_then_agreed_contribution_values_then_headcounts_are_distinct_with_negatives :
    (q.withStatutoryQuota c "Inga" (ratio (mkRat 1 2))).established ∧
    (q.withStatutoryQuota c "Inga" (ratio (mkRat 3 5))).established false ∧
    (byContribution.withStatutoryQuota c "Inga" (ratio (mkRat 3 5))).established ∧
    (byMember.withStatutoryQuota inside "Bert" (ratio (mkRat 1 3))).established ∧
    unresolved ({q with stakeAgreement := .unknown}.withStatutoryQuota c "Inga" (ratio (mkRat 3 5))) ∧
    unresolved ({byMember with agreedContributionValues := .unknown}.withStatutoryQuota c "Bert" (ratio (mkRat 1 3))) ∧
    disputed ({byContribution with agreedContributionValues := .found (some conflictingWeights)}.withStatutoryQuota c "Inga" (ratio (mkRat 3 5))) :=
  by decide +kernel

private def unrelatedStakes := {stakes with ref := foreign}
private def unrelatedAllocation := {q with stakeAgreement := .found (some unrelatedStakes)}

theorem a_filed_weight_table_from_another_society_cannot_exclude_a_legitimate_allocation :
    unresolved (unrelatedAllocation.withStatutoryQuota c "Inga" (fun _ => .top)) :=
  by decide +kernel

private def increase : Increase := ⟨r,"Inga","Eigene monatliche Einzahlung um 100 EUR erhöhen",e "Behauptete höhere Beitragspflicht" 170,.yes,.yes⟩
private def beforeConsent : IncreaseConsent := ⟨r,"Inga",increase.proposal,e "Rechtlich einschlägige antizipierte Zustimmung" 114,.yes,.unknown⟩
private def lateConsent := {beforeConsent with tookEffect := e "Spätere Zustimmung" 176}
private def otherConsent := {beforeConsent with member := "Bert"}
private def sameClock := {beforeConsent with tookEffect := e "Separater Zeitpunkt der Erklärung zur selben Marke" 170}

theorem increased_obligation_requires_the_affected_members_own_assigned_and_timely_consent :
    (increase.requiresConsent c m).established ∧
    (increase.effectiveWithConsent c m (.found (some beforeConsent))).established ∧
    (increase.effectiveWithConsent c m (.found none)).established false ∧
    unresolved (increase.effectiveWithConsent c m .unknown) ∧
    unresolved (increase.effectiveWithConsent c m (.found (some otherConsent))) ∧
    (increase.effectiveWithConsent c m (.found (some lateConsent))).established false ∧
    unresolved (increase.effectiveWithConsent c m (.found (some sameClock))) ∧
    (increase.effectiveWithConsent c m (.found (some {sameClock with givenBeforeEffectAtSharedMarker := .yes}))).established :=
  by decide +kernel

private def liquidDeficit : DeficitReview :=
  ⟨r,"Inga","Fehlbetrag 23",.inLiquidation,e "Eigenständiger festgestellter Liquidationsfehlbetrag" 195,.yes⟩
private def exitDeficit := {liquidDeficit with ground := .onExit}

theorem established_liquidation_and_exit_shortfalls_are_distinct_and_do_not_need_increased_contribution_consent :
    (liquidDeficit.unaffectedByIncreaseRule c .inLiquidation).established ∧
    (liquidDeficit.unaffectedByIncreaseRule c .onExit).established false ∧
    (exitDeficit.unaffectedByIncreaseRule c .onExit).established ∧
    unresolved ({exitDeficit with actuallyQualifiesUnderTheIdentifiedDeficitStatute := .unknown}.unaffectedByIncreaseRule c .onExit) :=
  by decide +kernel

#print axioms contractual_deviation_requires_the_precise_legal_issue_and_can_work_in_the_internal_company
#print axioms a_previously_agreed_clause_can_govern_when_its_effective_adoption_is_established
#print axioms express_statutory_prohibitions_limit_precise_contractual_deviations
#print axioms different_precise_promotions_may_be_contributions_in_same_society_with_own_legal_agreement
#print axioms equal_contribution_obligations_require_previously_agreed_and_qualitatively_comparable_duties
#print axioms participation_weights_then_agreed_contribution_values_then_headcounts_are_distinct_with_negatives
#print axioms a_filed_weight_table_from_another_society_cannot_exclude_a_legitimate_allocation
#print axioms increased_obligation_requires_the_affected_members_own_assigned_and_timely_consent
#print axioms established_liquidation_and_exit_shortfalls_are_distinct_and_do_not_need_increased_contribution_consent

end GermanLegalLean.Verification.IndependentPartnershipContributions
