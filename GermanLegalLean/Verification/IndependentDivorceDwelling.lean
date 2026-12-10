import GermanLegalLean.Statutes.BGB.DivorceDwelling

namespace GermanLegalLean.Verification.IndependentDivorceDwelling

open GermanLegalLean.BGB

open DivorceDwelling
open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe WX26","Antragstellender Ehegatte Sam Kaur","Überlassungspflichtiger Ehegatte Steve Nowak"⟩
private def divorce : DivorceRequirements.Case := ⟨family,"Scheidungsdossier SD38","Familiengericht Brückner",80,500,.yes,.yes⟩
private def application : DivorceRequirements.Petition := ⟨family,divorce.proceeding,"Antrag auf Scheidung F36",family.first,.known 210,.yes,.yes⟩
private def decision : DivorceRequirements.Decision := ⟨family,divorce.proceeding,divorce.familyCourt,application.petition,
  "Scheidung durch Endentscheidung S60",.known 410,.known 470,.yes,.unknown,.unknown⟩
private def home : RequestKey := ⟨family,divorce.proceeding,"Ehewohnung Sachsenring K24",family.first,family.second⟩
private def question : Request := ⟨divorce,home,.yes⟩
private def weighting : Balance := ⟨home,500,.yes,.yes,.no⟩
private def normal : UsageReview := ⟨question,.yes,weighting,[],.yes,.no⟩
private def soleTitle : OpposingTitle := ⟨home,500,family.second,"Belegtes Grundstück QC4",.landOwnership,.sole,.yes⟩
private def negativeSameTitle := {soleTitle with firmlyEstablishedForTheSameDwelling := .no}
private def anotherTitle := {soleTitle with property := "Die eigenständige Wohnungseigentumsposition VS8", classification := .condominium}
private def bothSpousesAsTitleHolders := {soleTitle with holding := .togetherWithTheAskingSpouse}
private def lease : ExistingLease := ⟨"Zuordenbarer Vertrag MW29",home.object,"Marian Gerlach",.solelyByOtherSpouse,.yes,[(326,.yes),(470,.yes)]⟩
private def notice : JointNotice := ⟨home,lease.contract,lease.landlord,"Gemeinsam abgefasste Mitteilung",.known 310,.known 326,.yes,.yes,.unknown⟩
private def linked : ConnectionToDivorce := .linkedUnderFamFG ⟨application,decision⟩ .unknown
private def dwellingOrder : HousingJudgment :=
  ⟨home,lease.contract,"Eigene Zuweisungssache W56","Endentscheidung zur Wohnung W82",.known 340,.known 395,.yes,.unknown,linked⟩
private def year : YearLimit := ⟨⟨home,.enter lease.contract⟩,decision.judgment,470,870,.yes⟩
private def timeBar : TimeBar := ⟨⟨application,decision⟩,year,.explicitlyNoTimelyProceeding .yes⟩
private def existingLeaseChanges : ChangeReview := ⟨normal,lease,.yes,some notice,some dwellingOrder,.yes,.computed timeBar⟩
private def beforeFinal : ChangeReview := {existingLeaseChanges with
  usage.request.divorce.examinedAt := 450
  judgment := none
  timeBar := .beforeFinality ⟨family,divorce.proceeding,450,.yes⟩}
private def noNotice : ChangeReview := {existingLeaseChanges with notice := none}
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def disputedFacts (g : Guard) : Bool := g.gaps.any (·.evidence == Evidence.disputed)
private def formerLeaseEnded := {existingLeaseChanges with lease.existenceImmediatelyBefore := [(326,.yes),(470,.no)]}
private def clashingLeaseFacts := {existingLeaseChanges with lease.existenceImmediatelyBefore := [(326,.yes),(470,.yes),(470,.no)]}
private def noProofByLateEvent := {existingLeaseChanges with lease.existenceImmediatelyBefore := [(326,.yes)]}
private def sameClaimPending := {timeBar with pendency := .entered existingLeaseChanges.claim "Zuordenbares Wohnverfahren W18" (.known 869) .yes .unknown}
private def evaluatedAfterDeadline := {question with divorce.examinedAt := 900}

open LeaseObligationsAndRentReduction (LeaseRef)

private def proposedLease : LeaseRef := ⟨"Erst noch zu begründender Vertrag AR83",home.object,lease.landlord,home.asks⟩
private def employerAbsent := EmploymentHousing.linked family.first "Dritter Dienstwagen GmbH" "Belegter Dienstvertrag" .yes .no .no
private def independentFormation : NewLease := ⟨normal,proposedLease,.yes,.yes,employerAbsent,
  .computed {timeBar with year.claim := ⟨home,.establish proposedLease.landlord⟩}⟩
private def expiryPurpose : ResidentialFixedTerm.Purpose := ⟨"Eigenbedarfsmotiv EP33",home.object,
  "Der Vermieter will diese Wohnung nach dem vereinbarten Ende selbst beziehen",.personal lease.landlord .landlord .yes,.yes⟩
private def customaryTermination : RequestedFixedPeriod := ⟨proposedLease,670,.yes,some expiryPurpose,.yes,.no⟩
private def undeterminedRent : UnsettledRent := ⟨proposedLease,500,.yes,.inDoubt 69000 .yes .yes⟩
private def exitWindow : TerminationWindow := ⟨lease.contract,home.object,home.asks,lease.landlord,.known 380,410,
  .yes,.unknown,.yes,.yes,.yes⟩
private def exitAct : TerminationAct := ⟨lease.contract,lease.landlord,home.asks,"Ausgeübte Kündigung A11",.known 405,.yes,.yes⟩


theorem contractual_trigger_and_famfg_connection_are_checked_as_distinct_events :
    (existingLeaseChanges.change false).established ∧
    (existingLeaseChanges.change true).established false ∧
    existingLeaseChanges.earliestProved = some 326 ∧
    (noNotice.change false).established ∧ noNotice.earliestProved = some 470 ∧
    ({existingLeaseChanges with lease.recordedBeforeChange := .byBothSpouses}.change true).established ∧
    openIssue ({noNotice with judgment := none, notice := some {notice with landlord := "Der nicht beteiligte Dritte"}}.fromNotice) := by decide

theorem documented_legal_hardship_is_needed_only_for_a_positive_protected_third_party_title :
    normal.qualified.established ∧
    ({normal with possibleOpposingTitles := [soleTitle]}.qualified).established false ∧
    ({normal with possibleOpposingTitles := [soleTitle],necessaryToAvoidInequitableHardship := .yes}.qualified).established ∧
    ({normal with possibleOpposingTitles := [bothSpousesAsTitleHolders]}.qualified).established := by decide

theorem contradictions_for_one_title_preserve_a_separate_supported_title :
    disputedFacts ({normal with possibleOpposingTitles := [soleTitle,negativeSameTitle]}.protection) ∧
    openIssue ({normal with possibleOpposingTitles := [soleTitle,negativeSameTitle]}.qualified) ∧
    ({normal with possibleOpposingTitles := [soleTitle,negativeSameTitle,anotherTitle]}.protection).established := by decide

theorem evidence_of_nonfinality_and_the_separate_dated_lease_checks_allow_a_positive_result :
    beforeFinal.fromNotice.established ∧ (beforeFinal.change false).established ∧
    openIssue ({beforeFinal with timeBar := .unknown}.fromNotice) ∧
    formerLeaseEnded.fromNotice.established ∧ formerLeaseEnded.fromJudgment.established false ∧
    formerLeaseEnded.earliestProved = some 326 ∧
    clashingLeaseFacts.fromNotice.established ∧ disputedFacts clashingLeaseFacts.fromJudgment ∧
    openIssue noProofByLateEvent.fromJudgment := by decide

theorem lease_termination_knowledge_and_pendency_are_bound_to_the_correct_statutory_deadline :
    (exitWindow.availableAt existingLeaseChanges 405).established ∧
    (exitAct.effective exitWindow existingLeaseChanges).established ∧
    ({exitAct with delivered := .known 410}.effective exitWindow existingLeaseChanges).established false ∧
    ({exitWindow with learned := .known 315}.availableAt existingLeaseChanges 405).established false ∧
    (timeBar.lapsesAt evaluatedAfterDeadline existingLeaseChanges.claim 900).established ∧
    (sameClaimPending.lapsesAt evaluatedAfterDeadline existingLeaseChanges.claim 900).established false := by decide

theorem new_lease_formation_fixed_term_and_comparable_rent_have_separate_requirements :
    (independentFormation.formation true).established false ∧
    (independentFormation.formation false).established ∧
    ({independentFormation with
      employment := .linked family.first "Dritter Dienstwagen GmbH" "Belegter Dienstvertrag" .yes .no .yes}.formation true).established ∧
    (customaryTermination.allowed independentFormation).established ∧
    ({customaryTermination with specificReasonWillBeDisclosedInWritingOnFormation := .no}.allowed independentFormation).established false ∧
    ({customaryTermination with
      specificReasonWillBeDisclosedInWritingOnFormation := .no
      indefiniteLeaseIsInequitableAfterLandlordsJustifiedInterestsConsidered := .yes}.allowed independentFormation).established ∧
    (undeterminedRent.quantified independentFormation).established ∧
    openIssue ({undeterminedRent with amount := .inDoubt 69000 .unknown .yes}.quantified independentFormation) := by decide

#print axioms lease_termination_knowledge_and_pendency_are_bound_to_the_correct_statutory_deadline
#print axioms new_lease_formation_fixed_term_and_comparable_rent_have_separate_requirements

#print axioms contractual_trigger_and_famfg_connection_are_checked_as_distinct_events
#print axioms documented_legal_hardship_is_needed_only_for_a_positive_protected_third_party_title
#print axioms contradictions_for_one_title_preserve_a_separate_supported_title
#print axioms evidence_of_nonfinality_and_the_separate_dated_lease_checks_allow_a_positive_result

end GermanLegalLean.Verification.IndependentDivorceDwelling
