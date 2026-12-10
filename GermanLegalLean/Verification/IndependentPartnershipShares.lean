import GermanLegalLean.Statutes.BGB.PartnershipSharesAndRights

namespace GermanLegalLean.Verification.IndependentPartnershipShares

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipMemberContributions PartnershipSharesAndRights
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

set_option maxRecDepth 14500
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Nordbogen Anlagetechnik-GbR","Vereinbarung zum Werkstattbetrieb A07"⟩
private def foreign : Ref := ⟨"Nordbogen Dachdecker-GbR","Anderer Vertrag A09"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩

private def foundation : Formation :=
  ⟨r,e "Wirksam vereinbarter Beginn" 100,["Anna","Bela","Lina"],"Werkzeugverleih",300,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Belegter Wille zur Teilnahme" 120,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨foundation,.found (some will),.found none⟩
private def m : Members := ⟨r,175,foundation.founders,.yes⟩
private def tx : Transfer := ⟨r,"X8 Anteilsverfügung","G17 Annas Anteil","Anna",.otherPerson "Vincent" .yes,
  e "Tatsächliche Anteilsverfügung an Vincent" 175,m,.yes,.yes,.yes⟩
private def earlyLou : PartnerConsent :=
  ⟨r,tx.id,tx.interest,"Bela",e "Wirksam vorab vereinbarte Einwilligung" 171,.beforeDisposition,.yes,.unknown,.unknown⟩
private def lateLina : PartnerConsent :=
  ⟨r,tx.id,tx.interest,"Lina",e "Nachweislich am Folgetag wirksam gewordene Genehmigung" 190,.afterDisposition,.yes,.unknown,.yes⟩
private def bela : ConsentEntry := ⟨"Bela",.consent earlyLou⟩
private def lina : ConsentEntry := ⟨"Lina",.consent lateLina⟩
private def file : ConsentFile := ⟨r,tx.id,[bela,lina]⟩
private def noDeviation : DefaultReview := .noOperativeDeviation r (.chapter .section711) 175 .yes
private def permissions (f : ConsentFile) : DispositionPermission := .statutory noDeviation f
private def duringPendence := {c with formation := {foundation with asOf := 182}}
private def absent := {file with entries := [bela,⟨"Lina",.affirmativelyNoEffectiveConsent .yes⟩]}
private def notLocated := {file with entries := [bela]}
private def notRetroactive : ConsentFile :=
  {file with entries := [bela,⟨"Lina",.consent {lateLina with retroactiveAsToThisTransfer := .no}⟩]}
private def wrongInterest : ConsentFile :=
  {file with entries := [bela,⟨"Lina",.consent {lateLina with interest := "G20 ganz anderer Anteil"}⟩]}
private def conflated : ConsentFile :=
  {file with entries := [bela,⟨"Lina",.consent {lateLina with consentEffective := e earlyLou.consentEffective.name 190}⟩]}

theorem transfer_needs_effective_consent_from_every_other_pertinent_partner_and_late_approval_has_own_occurrence :
    (tx.controllingDisposition c (permissions file)).established ∧
    !(tx.controllingDisposition duringPendence (permissions file)).established ∧
    (tx.controllingDisposition c (permissions absent)).established false ∧
    unresolved (tx.controllingDisposition c (permissions notLocated)) ∧
    unresolved (tx.controllingDisposition c (permissions wrongInterest)) ∧
    (tx.controllingDisposition c (permissions notRetroactive)).established false ∧
    disputed (tx.controllingDisposition c (permissions conflated)) ∧
    unresolved ({tx with necessaryOtherConditionsOfThisActualDisposition := .unknown}.controllingDisposition c (permissions file)) :=
  by decide +kernel

private def selfTransfer := {tx with buyer := .sameCompany r}
private def selfWithIncompleteRoster := {selfTransfer with priorContext := {m with completeCurrentMembership := .unknown}}
private def wrongObject := {selfTransfer with ownerHoldsSpecificShare := .no}

theorem fully_proved_consent_cannot_authorize_this_companys_acquisition_of_its_own_share :
    (file.allOthers tx c).established ∧
    (selfTransfer.ownShareAcquisitionExcluded c).established ∧
    (selfTransfer.allowedBySection711 c (permissions file)).established false ∧
    (wrongObject.ownShareAcquisitionExcluded c).established false ∧
    unresolved ({tx with buyer := .unknown}.allowedBySection711 c (permissions file)) :=
  by decide +kernel

theorem the_known_companys_own_share_cannot_be_acquired_even_if_the_entire_membership_roster_is_open :
    (selfWithIncompleteRoster.ownShareAcquisitionExcluded c).established :=
  by decide +kernel

private def repeated : ConsentFile := {file with entries := [bela,bela,lina]}

private def linaDenial : ConsentEntry := ⟨"Lina",.affirmativelyNoEffectiveConsent .yes⟩
private def contradictedLina := {repeated with entries := repeated.entries ++ [linaDenial]}

theorem repeated_identical_evidence_leaves_consent_established_but_opposed_evidence_is_disputed :
    (tx.controllingDisposition c (permissions repeated)).established ∧
    disputed (tx.controllingDisposition c (permissions contradictedLina)) :=
  by decide +kernel

private def death : Occurrence := e "Rechtlich bestätigter Tod der Gesellschafterin" 199
private def prior : Members := {m with atTime := 199}
private def clause : SuccessionClause :=
  ⟨r,e "Konkret im Gesellschaftsvertrag geschlossene Nachfolgeklausel" 144,.yes,.yes,.unknown,.unknown,.unknown⟩
private def f1 : Heir := ⟨"Nele",.yes,.found (mkRat 1 3)⟩
private def f2 : Heir := ⟨"Selina",.yes,.found (mkRat 2 3)⟩
private def estate : DeathShare := ⟨r,"Anna",tx.interest,death,prior,.yes,.yes,.found (mkRat 3 5),clause,[f1,f2],.yes⟩
private def quota (value : Rat) : Rat → Guard := fun answer => .check "Konkrete auf den Erben übergegangene Anteilsquote" (answer == value)

theorem each_identified_eligible_heir_receives_their_proved_ratios_of_the_decedents_share_directly :
    (estate.successor c "Nele").established ∧
    (estate.withAllocatedHeirQuota c "Nele" (quota (mkRat 1 5))).established ∧
    (estate.withAllocatedHeirQuota c "Selina" (quota (mkRat 2 5))).established ∧
    (estate.noJointEstateForInterest c "Nele").established ∧
    (estate.successor c "Unbeteiligter Nachlassbesucher").established false ∧
    ({estate with clause := {clause with stillAppliesAtDeath := .no}}.successor c "Nele").established false ∧
    ({estate with clause := {clause with ref := foreign}}.successor c "Selina").established false :=
  by decide +kernel

private def unfixedAmount := {estate with shareHeldAtDeath := .unknown}
private def unfixedRatio := {estate with heirs := [f1,{f2 with statutoryOrTestamentaryQuota := .unknown}]}

theorem justified_direct_special_succession_excludes_joint_estate_even_when_the_exact_proportion_is_unestablished :
    (unfixedAmount.successor c "Nele").established ∧
    (unfixedAmount.noJointEstateForInterest c "Nele").established ∧
    (unfixedRatio.successor c "Nele").established ∧
    (unfixedRatio.noJointEstateForInterest c "Nele").established ∧
    unresolved (unfixedRatio.withAllocatedHeirQuota c "Nele" (quota (mkRat 1 5))) :=
  by decide +kernel

private def vote : SeparateRight := ⟨r,"Anna","Stimmrecht bezüglich der Vermietung",175,m,.yes,
  .found (.membershipRight "Ausübung der eigenen Stimme"),.found none⟩
private def management := {vote with rightId := "M4 Aufwand für Geschäftsbesorgung", identifiedKind := .found (.managementClaim .yes .yes)}
private def profit := {vote with rightId := "P8 Eigenständiger Gewinnauszahlungsanspruch", identifiedKind := .found (.profitClaim .yes)}
private def distribution := {vote with rightId := "L3 Eigenständiger Liquidationserlösanspruch", identifiedKind := .found (.liquidationClaim .yes)}
private def assignPay : Assignment := ⟨profit,"Vincent",e "Wirksame Abtretung der Gewinnforderung" 175,.yes,.yes⟩
private def assignVote := {assignPay with right := vote}
private def formerlyBound : FormerMembership :=
  ⟨r,profit.rightId,"Anna",e "Wirksam nach dem Erwerb der Forderung ausgeschieden" 195,.yes,.unknown⟩
private def rightAfterExit : SeparateRight :=
  {profit with reviewAt := 205, former := .found (some formerlyBound)}
private def assignAfterExit := {assignPay with
  right := rightAfterExit
  agreement := e "Tatsächliche Abtretung einer im früheren Gesellschaftsverhältnis begründeten Gewinnauszahlungsforderung" 205}

theorem distinct_claim_exceptions_are_separate_from_the_merger_of_votes_into_an_interest_and_from_assignment_validity :
    (vote.barred c).established ∧ (vote.eligibleException c).established false ∧
    (management.eligibleException c).established ∧
    ({management with identifiedKind := .found (.managementClaim .yes .no)}.barred c).established ∧
    unresolved ({management with identifiedKind := .found (.managementClaim .yes .unknown)}.eligibleException c) ∧
    (profit.eligibleException c).established ∧ (distribution.eligibleException c).established ∧
    (assignPay.passesRight c).established ∧ (assignVote.passesRight c).established false ∧
    unresolved ({assignPay with validAssignmentOfThisPosition := .unknown}.passesRight c) :=
  by decide +kernel

theorem an_existing_independent_payment_claim_may_still_be_validly_assigned_after_confirmed_departure :
    (rightAfterExit.eligibleException c).established ∧
    (assignAfterExit.passesRight c).established ∧
    unresolved ({rightAfterExit with former := .unknown}.eligibleException c) ∧
    ({rightAfterExit with former := .found (some {formerlyBound with rightStayedWithThatPersonFromTheFormerMembership := .no})}.eligibleException c).established false :=
  by decide +kernel

#print axioms transfer_needs_effective_consent_from_every_other_pertinent_partner_and_late_approval_has_own_occurrence
#print axioms fully_proved_consent_cannot_authorize_this_companys_acquisition_of_its_own_share
#print axioms the_known_companys_own_share_cannot_be_acquired_even_if_the_entire_membership_roster_is_open
#print axioms repeated_identical_evidence_leaves_consent_established_but_opposed_evidence_is_disputed
#print axioms each_identified_eligible_heir_receives_their_proved_ratios_of_the_decedents_share_directly
#print axioms justified_direct_special_succession_excludes_joint_estate_even_when_the_exact_proportion_is_unestablished
#print axioms distinct_claim_exceptions_are_separate_from_the_merger_of_votes_into_an_interest_and_from_assignment_validity
#print axioms an_existing_independent_payment_claim_may_still_be_validly_assigned_after_confirmed_departure

end GermanLegalLean.Verification.IndependentPartnershipShares
