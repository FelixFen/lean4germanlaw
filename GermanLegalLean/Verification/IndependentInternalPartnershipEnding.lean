import GermanLegalLean.Statutes.BGB.PartnershipInternalEnding

namespace GermanLegalLean.Verification.IndependentInternalPartnershipEnding

open GermanLegalLean GermanLegalLean.BGB
open PartnershipFormationAndSeat PartnershipLiquidationBasis PartnershipInternalScope PartnershipInternalEnding
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open PartnershipQualifiedResolutions (Motion MajorityClause Weight MajorityReview)
open PartnershipManagement (BallotChoice Ballot Resolution)
open PartnershipMembershipTermination (Notice NoticeKey PrivateClaimKey)

set_option maxRecDepth 16000
set_option maxHeartbeats 110000000

private def undecided (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := undecided g && g.gaps.any (·.evidence == Evidence.disputed)
private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def ada := "Ada Lenz"
private def berit := "Berit Haye"
private def can := "Can Mert"
private def neighbors : Ref := ⟨"Innenverhältnis Hofgärten", "Gesonderte Pflegeabrede B7"⟩
private def fullPurpose := "Vollständige Pflege aller sieben vereinbarten Bäume"
private def anotherWork := "Pflege eines einzigen Baums"
private def created : Formation := ⟨neighbors,event "Rechtlich wirksame gemeinschaftliche Pflegeabrede" 30,[ada,berit,can],
  fullPurpose,106,.yes,.yes,.yes⟩
private def internalWill : ActualWill := ⟨neighbors,event "Festgestellter ausschließlich interner Zweck der Pflegeabrede" 32,
  .yes,.unknown,.no,.yes,.unknown⟩
private def internalCompany : Company := ⟨created,.found (some internalWill),.found none⟩
private def assessed : InternalContext := ⟨neighbors,88,.notEntered neighbors .society 88 .yes,.yes,.yes⟩
private def confirmedDeath : TerminationGround := .death ⟨neighbors,ada,88,.yes⟩ (event "Tatsächlicher Tod der Gesellschafterin Ada" 88)
private def deathCase : EndingCase := ⟨assessed,confirmedDeath,.found none,.yes⟩
private def clause : ContinuanceClause := ⟨deathCase.key,"Wirksamer Gesellschaftsvertrag mit Fortsetzung beim Tod der Ada",
  event "Die Partner vereinbaren die Fortsetzungsklausel" 38,.yes,.unknown,.unknown,.yes⟩
private def withClause : EndingCase := {deathCase with clause := .found (some clause)}
private def expiryDespiteClause : EndingCase := {deathCase with
  ground := .expiry (event "Ende vereinbarter Dauer" 88) .yes
  clause := .found (some clause)}

private def deathWithMembership (person : String) (status : Evidence) (description : String) : EndingCase :=
  {deathCase with ground := .death ⟨neighbors,person,88,status⟩ (event description 88)}

theorem a_valid_continuation_clause_displaces_only_the_exact_member_related_ending :
    (deathCase.endedOnThisGround internalCompany 96).established ∧
    (deathCase.memberLeavesInstead internalCompany 96 ada).established false ∧
    (withClause.endedOnThisGround internalCompany 96).established false ∧
    (withClause.memberLeavesInstead internalCompany 96 ada).established ∧
    (withClause.memberLeavesInstead internalCompany 96 berit).established false ∧
    (expiryDespiteClause.endedOnThisGround internalCompany 96).established ∧
    !(withClause.memberLeavesInstead internalCompany 85 ada).established := by decide +kernel

theorem different_contractual_consequences_and_unproven_membership_are_retained_in_the_case :
    (EndingCase.endedOnThisGround {withClause with clause := .found (some {clause with noDistinctReplacementForMembersExit := .no})}
      internalCompany 96).established false ∧
    (EndingCase.memberLeavesInstead {withClause with clause := .found (some {clause with noDistinctReplacementForMembersExit := .no})}
      internalCompany 96 ada).established false ∧
    undecided (EndingCase.memberLeavesInstead
      {withClause with clause := .found (some {clause with noDistinctReplacementForMembersExit := .unknown})} internalCompany 96 ada) ∧
    (EndingCase.endedOnThisGround (deathWithMembership "Ein nicht beteiligter Dritter" .no "Tatsächlicher Tod der dritten Person")
      internalCompany 96).established false ∧
    undecided (EndingCase.endedOnThisGround (deathWithMembership ada .unknown "Tatsächlicher Tod der Ada bei unklarer Rechtsstellung")
      internalCompany 96) := by decide +kernel

private def goalAt (goal : String) (achieved impossible : Evidence) (asksAboutAchievement := true)
    (change : Datum (Option PurposeChange) := .found none) : EndingCase :=
  ⟨assessed,.purpose (event "Tatsächlich und rechtlich geprüfter Zustand der Pflegearbeiten" 88) goal achieved impossible
    asksAboutAchievement .yes change,
    .found none,.yes⟩

theorem the_established_contractual_purpose_and_its_proven_outcome_are_necessary :
    ((goalAt fullPurpose .yes .no).endedOnThisGround internalCompany 96).established ∧
    ((goalAt fullPurpose .no .no).endedOnThisGround internalCompany 96).established false ∧
    ((goalAt fullPurpose .no .yes false).endedOnThisGround internalCompany 96).established ∧
    undecided ((goalAt fullPurpose .unknown .no).endedOnThisGround internalCompany 96) ∧
    disputed ((goalAt fullPurpose .yes .yes).endedOnThisGround internalCompany 96) := by decide +kernel

private def governingChange : PurposeChange := ⟨neighbors,fullPurpose,anotherWork,
  event "Rechtlich wirksame Änderung der Pflegeabrede auf einen Baum" 74,.yes,.unknown,.unknown⟩
private def onceRevised (r : PurposeChange) : EndingCase := goalAt anotherWork .yes .no true (.found (some r))

theorem a_single_completed_tree_counts_only_with_a_proven_applicable_amendment_to_the_purpose :
    ((goalAt anotherWork .yes .no).endedOnThisGround internalCompany 96).established false ∧
    undecided ((goalAt anotherWork .yes .no true .unknown).endedOnThisGround internalCompany 96) ∧
    ((onceRevised governingChange).endedOnThisGround internalCompany 96).established ∧
    ((onceRevised {governingChange with adopted.atTime := 89}).endedOnThisGround internalCompany 96).established false ∧
    undecided ((onceRevised {governingChange with adopted.atTime := 88}).endedOnThisGround internalCompany 96) ∧
    (EndingCase.endedOnThisGround (onceRevised {governingChange with adopted.atTime := 88, activeAtCauseAtSharedMarker := .yes})
      internalCompany 96).established := by decide +kernel

private def fourthMember := "Dariya Hahn"
private def fourNeighbors : Company := {internalCompany with formation.founders := [ada,berit,can,fourthMember]}
private def ballot (person : String) (answer : BallotChoice) (when : Tick) : Ballot :=
  ⟨person,.yes,answer,.found (event ("Tatsächliche Stimme von " ++ person) when),.yes,.unknown⟩
private def internalVote : Resolution := ⟨neighbors,"Abstimmung über Beendigung der Innenabrede B7",
  event "Beurteilte Beschlussfassung der vier Nachbarn" 88,⟨neighbors,88,fourNeighbors.formation.founders,.yes⟩,
  [ballot ada .yes 61,ballot berit .yes 62,ballot can .yes 63,ballot fourthMember .no 65],.yes⟩
private def internalMotion : Motion := ⟨internalVote,.dissolution,.yes⟩
private def votingClause : MajorityClause := ⟨neighbors,internalVote.motion,event "Rechtlich wirksame Mehrheitsabrede" 49,
  "Mehrheitsklausel erfasst nach bestätigter Auslegung den Beschluss zur Beendigung",.yes,.unknown,.unknown⟩
private def weight (person : String) (units : Nat) : Weight := ⟨person,"Tatsächliche Stimme von " ++ person,units,.yes⟩
private def voting (against : Nat) : MajorityReview :=
  ⟨votingClause,[weight ada 1, weight berit 1, weight can 1, weight fourthMember against],.yes,.yes,[]⟩
private def byResolution (weights : MajorityReview) : EndingCase := {deathCase with
  ground := .resolution internalMotion (.majority weights)}

theorem the_adapted_three_quarters_threshold_counts_valid_weighted_votes_in_the_internal_partnership :
    ((byResolution (voting 1)).endedOnThisGround fourNeighbors 96).established ∧
    ((byResolution (voting 5)).endedOnThisGround fourNeighbors 96).established false ∧
    undecided (EndingCase.endedOnThisGround (byResolution {voting 1 with ballotWeights := [weight ada 1,weight berit 1,weight can 1]})
      fourNeighbors 96) := by decide +kernel

private def claim : PrivateClaimKey := ⟨ada,"Tomke Anders","Persönlicher Zahlungsanspruch P9 gegen Ada"⟩
private def declaration : NoticeKey := ⟨⟨neighbors,ada,"Individuelle Mitgliedschaft von Ada in B7"⟩,claim.creditor,
  "Berit und Can als alle übrigen Mitglieder","Kündigung der Innenabrede B7 durch Tomke"⟩
private def legalNotice : Notice := ⟨declaration,event "Privatgläubigerin erklärt die Kündigung" 60,
  event "Erklärung geht den zuständigen Mitgliedern zu" 65,
  .separatelyEstablished declaration.declaration declaration.recipient 65 .yes,.unknown,.unknown⟩
private def inside : InternalNotice := ⟨assessed,⟨neighbors,ada,65,.yes⟩,legalNotice,
  event "Rechtlich bestimmtes Ende zum Ablauf des Kalenderjahrs" 88,.yes,.yes,.unknown⟩
private def failedEnforcement := event "Tatsächlich erfolgloser Vollstreckungsversuch in Adas bewegliches Vermögen" 40
private def attachmentOfClaim := event "Wirksame Pfändung von Adas eindeutig bezeichnetem Auseinandersetzungsanspruch" 51
private def creditorWay : InternalCreditorNotice := ⟨inside,claim,
  ⟨claim,"Rechtlich vollstreckbarer Titel gegen Ada",event "Vollstreckungstitel rechtlich erlangt" 37,.yes⟩,
  ⟨claim,failedEnforcement,.yes,.yes⟩,
  ⟨neighbors,claim,declaration.member.episode,"Adas konkreter privater Auseinandersetzungsanspruch A9",attachmentOfClaim,.yes,.yes⟩,
  ⟨claim,failedEnforcement.name,attachmentOfClaim.name,39,.yes⟩,⟨declaration,67,inside.result,.yes⟩,
  .yes,.unknown,.unknown,.unknown⟩
private def byPrivateCreditor (n : InternalCreditorNotice) : EndingCase := {deathCase with ground := .byCreditor n}

theorem internal_creditor_right_requires_the_private_settlement_claim_and_the_actual_timely_receipt :
    ((byPrivateCreditor creditorWay).endedOnThisGround internalCompany 96).established ∧
    (EndingCase.endedOnThisGround (byPrivateCreditor {creditorWay with attachment.validAttachmentForThisSettlementClaim := .no})
      internalCompany 96).established false ∧
    (EndingCase.endedOnThisGround (byPrivateCreditor {creditorWay with attachment.distributableRightsInThisInternalSettlement := .no})
      internalCompany 96).established false ∧
    undecided (EndingCase.endedOnThisGround (byPrivateCreditor {creditorWay with notice.notice.access := .unknown}) internalCompany 96) ∧
    (EndingCase.endedOnThisGround (byPrivateCreditor {creditorWay with window.deadlineForReceipt := 64}) internalCompany 96).established false ∧
    (EndingCase.endedOnThisGround (byPrivateCreditor {creditorWay with retrospective.firstIncluded := 41})
      internalCompany 96).established false := by decide +kernel

#print axioms a_valid_continuation_clause_displaces_only_the_exact_member_related_ending
#print axioms different_contractual_consequences_and_unproven_membership_are_retained_in_the_case
#print axioms the_established_contractual_purpose_and_its_proven_outcome_are_necessary
#print axioms a_single_completed_tree_counts_only_with_a_proven_applicable_amendment_to_the_purpose
#print axioms the_adapted_three_quarters_threshold_counts_valid_weighted_votes_in_the_internal_partnership
#print axioms internal_creditor_right_requires_the_private_settlement_claim_and_the_actual_timely_receipt

end GermanLegalLean.Verification.IndependentInternalPartnershipEnding
