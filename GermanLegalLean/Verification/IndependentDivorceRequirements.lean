import GermanLegalLean.Statutes.BGB.DivorceRequirements

namespace GermanLegalLean.Verification.IndependentDivorceRequirements

open GermanLegalLean.BGB

open DivorceRequirements
open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe BV90", "Antragstellerin Rieke Heinz", "Antragsgegner Murat Song"⟩
private def file : Case := ⟨family,"Anhängige Scheidung FA12","Familiengericht A71",80,500,.yes,.yes⟩
private def application : Petition := ⟨family,file.proceeding,"Scheidungsantrag F42",family.first,.known 300,.yes,.yes⟩
private def willing : RespondentConsent := ⟨family,file.proceeding,application.petition,family.second,"Ausdrücklich erfasste Zustimmung",.known 355,.yes,.courtRegistry "Niederschrift der Stelle 155A" .yes,.unknown,.unknown⟩
private def livingApart : Separation := ⟨family,.known 110,.yes,.unknown,family.first,.yes⟩
private def countedYears (years : Nat) : SeparationPeriod := ⟨livingApart,.uninterrupted .yes,some ⟨family,110,500,years,.yes⟩,.unknown⟩
private def actualBreakdown : Breakdown := ⟨family,500,.yes,.no⟩
private def determined : Merits := ⟨file,application,countedYears 1,.consents willing,
  ⟨family,500,.unknown,.unknown⟩,none,.yes,⟨[],.yes,none,.yes⟩⟩
private def disputedFacts (g : Guard) : Bool := g.gaps.any (·.evidence == Evidence.disputed)
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

private def estrangedWithoutConsent : Merits := {determined with opposition := .affirmativelyNoSeparatePetitionOrEffectiveConsent .yes}
private def early : Merits := {estrangedWithoutConsent with period := countedYears 0,breakdown := actualBreakdown}
private def seriousGround : EarlyHardship :=
  ⟨family,family.first,family.second,application.petition,"Rechtlich konkret beurteilter Grund in Person des Antragsgegners",500,.yes,.yes⟩
private def trueDecision : DivorceRequirements.Decision :=
  ⟨family,file.proceeding,file.familyCourt,application.petition,"Scheidungsbeschluss ED6",.known 410,.known 470,.yes,.unknown,.unknown⟩
private def shortReconciliation : ReconciliationAttempt :=
  ⟨family,110,"Rechtlich kurzer Versöhnungsversuch U69",.known 150,.known 153,.yes,.yes,.unknown⟩
private def reconciledTemporarily : Merits :=
  {determined with period.continuity := .withReconciliation [shortReconciliation] .yes}

private def misplacedOpponent : RespondentException :=
  ⟨family,file.proceeding,application.petition,500,"Verfahrensbeobachter Milas",.yes,.no,.no⟩
private def childA : ChildException := ⟨family,500,"Tatsächlich bestimmtes Kind CW35",.yes,.yes,.yes⟩
private def contradictoryChild := {childA with underAgeAtTheExaminedTime := .no}
private def independentChild := {childA with child := "Gesondert belegtes Kind CX49"}
private def childhoodEvidence (children : List ChildException) : Obstacles := ⟨children,.yes,none,.yes⟩

theorem the_three_ways_to_establish_failure_and_the_substantive_time_threshold_are_separate :
    determined.yearlyPresumption.established ∧ determined.permitsDivorce.established ∧
    estrangedWithoutConsent.yearlyPresumption.established false ∧
    ({estrangedWithoutConsent with breakdown := actualBreakdown}.permitsDivorce).established ∧
    ({estrangedWithoutConsent with period := countedYears 3,breakdown.maritalCommunityNoLongerExists := .no}.permitsDivorce).established ∧
    early.permitsDivorce.established false ∧
    ({early with earlyHardship := some seriousGround}.permitsDivorce).established ∧
    ({early with earlyHardship := some {seriousGround with otherSpouse := family.first}}.permitsDivorce).established false := by decide

theorem final_divorce_and_temporary_reconciliation_are_distinct_legal_and_temporal_issues :
    (trueDecision.dissolves file application).established ∧
    ({trueDecision with legallyEffectiveFinality := .known 350}.dissolves file application).established false ∧
    openIssue ({trueDecision with legallyEffectiveFinality := .known 410}.dissolves file application) ∧
    ({trueDecision with legallyEffectiveFinality := .known 410,finalityAfterPronouncementWithinSameTick := .yes}.dissolves file application).established ∧
    reconciledTemporarily.yearlyPresumption.established ∧ openIssue reconciledTemporarily.permitsDivorce ∧
    ({reconciledTemporarily with period.sameCountingForSection1565DespiteReconciliationIndividuallyAssessed := .yes}.permitsDivorce).established := by decide

theorem current_separation_and_litigation_consent_respect_their_separate_timelines :
    disputedFacts ({livingApart with began := .known 600}.separated file) ∧
    openIssue ({livingApart with began := .known 600}.separated file) ∧
    ({livingApart with began := ⟨.unknown,none⟩}.separated file).established ∧
    ({willing with becameEffective := .known 70}.effective file application).established false ∧
    openIssue ({willing with becameEffective := .known 250}.effective file application) ∧
    ({willing with becameEffective := .known 250,legallyAppliesDespiteDeclarationBeforePetition := .yes}.effective file application).established ∧
    openIssue ({willing with becameEffective := .known 300}.effective file application) ∧
    ({willing with becameEffective := .known 300,petitionPrecedesConsentWithinSameTick := .yes}.effective file application).established ∧
    openIssue ({willing with recordedForm := .unknown}.effective file application) := by decide

theorem contradiction_between_actual_spouses_is_distinct_from_a_nonspouses_disagreement :
    (misplacedOpponent.bars file application).established false ∧
    ({determined with exceptions.respondent := some misplacedOpponent}.positionsConsistent).established ∧
    ({determined with exceptions.respondent := some misplacedOpponent}.permitsDivorce).established ∧
    disputedFacts ({determined with exceptions.respondent := some {misplacedOpponent with respondent := family.second}}.positionsConsistent) := by decide

theorem disputed_evidence_concerning_one_child_does_not_displace_an_independent_child_ground :
    disputedFacts ((childhoodEvidence [childA,contradictoryChild]).bars file application) ∧
    openIssue ((childhoodEvidence [childA,contradictoryChild]).bars file application) ∧
    ((childhoodEvidence [childA,contradictoryChild,independentChild]).bars file application).established := by decide

theorem direct_establishment_of_the_marital_breakdown_uses_the_normset_bound_to_the_case :
    (actualBreakdown.direct file).established ∧
    (actualBreakdown.direct {file with pinnedRulesApply := .no}).established false ∧
    openIssue (actualBreakdown.direct {file with pinnedRulesApply := .unknown}) := by decide

#print axioms the_three_ways_to_establish_failure_and_the_substantive_time_threshold_are_separate
#print axioms final_divorce_and_temporary_reconciliation_are_distinct_legal_and_temporal_issues
#print axioms current_separation_and_litigation_consent_respect_their_separate_timelines
#print axioms contradiction_between_actual_spouses_is_distinct_from_a_nonspouses_disagreement
#print axioms disputed_evidence_concerning_one_child_does_not_displace_an_independent_child_ground
#print axioms direct_establishment_of_the_marital_breakdown_uses_the_normset_bound_to_the_case

end GermanLegalLean.Verification.IndependentDivorceRequirements
