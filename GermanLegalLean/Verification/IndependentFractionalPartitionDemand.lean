import GermanLegalLean.Statutes.BGB.FractionalPartitionDemand

namespace GermanLegalLean.Verification.IndependentFractionalPartitionDemand

open GermanLegalLean.BGB

open FractionalCommunity FractionalCommunityTransactions FractionalPartitionDemand
open OwnershipProtectionAndCoownership
open Obligations (Datum)
open PerformanceBreach (Occurrence)

private def key : CommunityKey := ⟨"Bruchteilsgemeinschaft an dem Grundstück HG19","Flurstück KG3"⟩
private def one := "Teilhaberin Pia Neumann"
private def two := "Teilhaber Alex Nagel"
private def newMember := "Sondernachfolgerin Frieda Mieth"
private def actual : Community := ⟨key,823,[one,two],.jointlyHeldRight .yes,.yes⟩
private def regime : StatutoryReview := ⟨key,823,.dissolution,.no,""⟩
private def gapIssue (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := gapIssue g && g.gaps.any (·.evidence == Evidence.disputed)
private def e (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def request : MemberDemand := ⟨key,823,one,"",.no⟩
private def important := {request with reason := "Konkret beurteilte Gefährdung der persönlichen Existenz",importantReasonForDemandAtThisTime := .yes}
private def exclusion : PartitionTerm :=
  ⟨key,"Ausschlussabrede T610",e "Vereinbart im Zusammentreffen E61" 745,.fixedExclusion (.found 855),.yes,.yes,.no⟩
private def permanently := {exclusion with kind := .unlimitedExclusion}
private def forbidden := {exclusion with purportsToOverrideTheClaimDespiteImportantReason := .yes}
private def underspecified : PartitionRecords := ⟨[],[],.unknown,.yes⟩
private def precise (terms : List PartitionTerm) (deaths : List ParticipantDeath := []) : PartitionRecords :=
  ⟨terms,deaths,.yes,.yes⟩
private def priorNotice : RequiredNotice := ⟨.found (some (e "Empfang Kündigung N98" 730)),.yes,.found 790,.yes,.unknown⟩
private def delayedNotice := {priorNotice with received := .found (some (e "Empfang Kündigung N98" 811)), firstPartitionTime := .found 851}
private def noticeClause := {exclusion with kind := .noticePeriod delayedNotice}
private def reportedDeath : ParticipantDeath :=
  ⟨key,exclusion.id,two,e "Tatsächlicher Todesfall M19" 807,.yes,.unknown,.residualDoubt .yes⟩

theorem the_claim_exists_independently_of_exercise_and_changes_by_clause_and_important_ground :
    (request.mayDemand actual regime (precise [])).established ∧
    gapIssue (request.mayDemand actual regime underspecified) ∧
    (request.mayDemand actual regime (precise [exclusion])).established false ∧
    (request.mayDemand actual regime (precise [noticeClause])).established false ∧
    (important.overrides actual regime (precise [exclusion]) .exclusion).established ∧
    (important.overrides actual regime (precise [noticeClause]) .noticePeriod).established ∧
    (important.mayDemand actual regime underspecified).established ∧
    (forbidden.impermissible actual).established ∧
    (request.mayDemand actual regime (precise [forbidden])).established ∧
    ({request with participant := "Unbeteiligte Person"}.mayDemand actual regime (precise [])).established false := by decide

theorem a_fixed_exclusion_ends_on_death_in_resolved_doubt_and_other_cases_are_distinct :
    (reportedDeath.endsFixedTerm exclusion actual).established ∧
    (request.mayDemand actual regime (precise [exclusion] [reportedDeath])).established ∧
    (request.mayDemand actual regime (precise [exclusion] [{reportedDeath with interpretation := .persistsThroughDeath .yes}])).established false ∧
    gapIssue (request.mayDemand actual regime (precise [exclusion] [{reportedDeath with interpretation := .unknown}])) ∧
    (request.mayDemand actual regime (precise [permanently] [reportedDeath])).established false ∧
    (request.mayDemand actual regime (precise [exclusion] [{reportedDeath with death.atTime := 841}])).established false :=
  by decide

private def creditor : AttachingCreditor := ⟨key,823,"Vollstreckungsgläubiger Emil Lit","Teilhaberin Pia Neumann","Quote von Pia A1",
  "Schuldtitel A9",e "Bekanntgegebene Anteilspfändung M15" 817,{actual with asOf := 817},.yes,.yes,.enforceableBeyondProvisional .yes⟩

theorem mere_negative_evidence_for_another_title_status_does_not_supply_the_qualified_title :
    (creditor.mayDemand actual regime).established ∧
    ({creditor with title := .provisionallyEnforceable .yes}.mayDemand actual regime).established false ∧
    ({creditor with title := .notEnforceable .yes}.mayDemand actual regime).established false ∧
    gapIssue ({creditor with title := .provisionallyEnforceable .no}.mayDemand actual regime) ∧
    gapIssue ({creditor with title := .notEnforceable .no}.mayDemand actual regime) ∧
    gapIssue ({creditor with exactFractionAttachedByCreditorUnderThisTitle := .unknown}.mayDemand actual regime) ∧
    ({creditor with attachment.atTime := 831}.mayDemand actual regime).established false := by decide

private def contestedContract := {exclusion with otherwiseOperative := .no}
private def deathOtherReview := {reportedDeath with interpretation := .persistsThroughDeath .yes}
private def earlyNotice := {exclusion with kind := .noticePeriod priorNotice}


private def cleanEarlier := {priorNotice with received := .found (some (e "Richtig zugegangene Kündigung K99" 760))}
private def agreementTimeNotice := {priorNotice with received := .found (some (e "Zeitlich naher Zugang K99" 745))}
private def separateRestriction := {exclusion with id := "Unabhängige Ausschlussabrede D85", agreed := e "Spätere eindeutig gültige Abrede D85" 798}
private def expressTermination := {reportedDeath with interpretation := .endWithDeath .yes}

theorem a_single_contested_clause_or_death_remains_open_and_a_precontract_notice_no_longer_suffices :
    disputed (request.mayDemand actual regime (precise [exclusion,contestedContract])) ∧
    disputed (request.mayDemand actual regime (precise [exclusion] [reportedDeath,deathOtherReview])) ∧
    (request.mayDemand actual regime (precise [exclusion,contestedContract,separateRestriction])).established false ∧
    (request.mayDemand actual regime (precise [earlyNotice])).established false ∧
    (request.mayDemand actual regime (precise [{exclusion with kind := .noticePeriod cleanEarlier}])).established ∧
    gapIssue (request.mayDemand actual regime (precise [{exclusion with kind := .noticePeriod agreementTimeNotice}])) ∧
    (expressTermination.endsFixedTerm exclusion actual).established ∧
    (expressTermination.endsByStatutoryDoubt exclusion actual).established false := by decide

private def parcel : Possession.Thing := ⟨key.subject,.land⟩
private def shareOfFirst := "Bruchteil von Pia AP1"
private def shareOfOther := "Bruchteil von Alex AU2"
private def initialOwnership : FractionalOwnership :=
  ⟨parcel,[⟨shareOfFirst,one,.yes⟩,⟨shareOfOther,two,.yes⟩],770,.yes,.yes⟩
private def heldByFirstAtReview := {initialOwnership with asOf := 823}
private def stillHasFirst : Community := {actual with title := .coownership heldByFirstAtReview}
private def changingToAcquirer : FractionalOwnership :=
  ⟨parcel,[⟨shareOfFirst,newMember,.yes⟩,⟨shareOfOther,two,.yes⟩],823,.yes,.yes⟩
private def previousGroup : Community := ⟨key,770,[one,two],.coownership initialOwnership,.yes⟩
private def subsequentGroup : Community := ⟨key,823,[newMember,two],.coownership changingToAcquirer,.yes⟩
private def earlierRegime := {regime with atTime := 770}
private def transfer := e "Tatsächlicher Transfer nur von Pia an Frieda" 804
private def priorTitle : ShareSuccession :=
  ⟨initialOwnership,823,key.subject,shareOfFirst,one,newMember,transfer,.particular,.yes⟩
private def registeredBurden : ShareRegistryEntry :=
  ⟨e "Grundbucheintragung der Aufhebungsabrede" 790,key.subject,shareOfFirst,.shareBurden exclusion.id,.yes⟩
private def register : CoownerTerm :=
  ⟨priorTitle,e exclusion.id exclusion.agreed.atTime,key.subject,shareOfFirst,.exclusionTemporarily,.yes,.yes,
    .unlimited,⟨some registeredBurden,.yes⟩⟩
private def boundSuccessor : PartitionSuccessor :=
  ⟨previousGroup,subsequentGroup,exclusion,one,newMember,shareOfFirst,transfer,.particular,.yes,[],.yes,.landCoownership register⟩
private def missingRegistry := {boundSuccessor with classification := .landCoownership {register with registry := ⟨none,.yes⟩}}
private def incoming (x : PartitionSuccessor) (side : EffectDirection) := x.effect earlierRegime regime side
private def justAttached : AttachingCreditor := {
  creditor with
  attachment.atTime := 823
  communityAtAttachment := stillHasFirst
  shareId := shareOfFirst
}
private def laterOwnership := {changingToAcquirer with asOf := 838}
private def afterSeparateTransfer : Community := {subsequentGroup with asOf := 838, title := .coownership laterOwnership}
private def there := {regime with atTime := 838}
private def continuingAttachment := {justAttached with reviewedAt := 838}


theorem title_and_effective_attachment_follow_the_right_historical_share :
    (heldByFirstAtReview.shareGuard one shareOfOther creditorSource).established false ∧
    (justAttached.mayDemand stillHasFirst regime).established ∧
    ({justAttached with shareId := shareOfOther}.mayDemand stillHasFirst regime).established false ∧
    (continuingAttachment.mayDemand afterSeparateTransfer there).established ∧
    gapIssue ({continuingAttachment with attachmentContinues := .unknown}.mayDemand afterSeparateTransfer there) ∧
    (incoming boundSuccessor .forSuccessor).established ∧ (incoming boundSuccessor .againstSuccessor).established ∧
    (incoming missingRegistry .forSuccessor).established ∧ (incoming missingRegistry .againstSuccessor).established false ∧
    (incoming {boundSuccessor with shareId := shareOfOther} .forSuccessor).established false := by decide

#print axioms title_and_effective_attachment_follow_the_right_historical_share

#print axioms the_claim_exists_independently_of_exercise_and_changes_by_clause_and_important_ground
#print axioms a_fixed_exclusion_ends_on_death_in_resolved_doubt_and_other_cases_are_distinct
#print axioms mere_negative_evidence_for_another_title_status_does_not_supply_the_qualified_title
#print axioms a_single_contested_clause_or_death_remains_open_and_a_precontract_notice_no_longer_suffices

end GermanLegalLean.Verification.IndependentFractionalPartitionDemand
