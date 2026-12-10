import GermanLegalLean.Statutes.BGB.ConsumerProgressSecurity
import GermanLegalLean.Statutes.BGB.ConsumerConstructionMandatory
import GermanLegalLean.Statutes.BGB.ConsumerConstructionWithdrawal

namespace GermanLegalLean.BGB.SupplementalConstructionRevision

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

def contract : ConsumerContractScope.Contract :=
  ⟨"Bauvorhaben V44","M. Remer","Küstenhaus GmbH",100,.yes,.yes,.given .yes,.given .yes,.yes⟩
def project : ConsumerConstructionContracts.Context :=
  ⟨contract,190,⟨"Wohnhaus V44",.main .buildingOrStructure,.yes⟩,"Vollständiger Neubau von Wohnhaus V44",
    .newBuilding .yes,.yes,.workOnly⟩
def developer : ConsumerConstructionContracts.Context :=
  {project with landComponent := .ownershipTransfer .yes}
def developerUnknown : ConsumerConstructionContracts.Context := {project with landComponent := .unknown}
def opened (g : Guard) : Bool := !g.established && !g.established false
def contested (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

namespace Payment
open ConsumerProgressSecurity

def remuneration (base : Nat) : Compensation := ⟨contract.id,⟨"Vergütungsabrede V44",100,.yes⟩,.found base,.yes⟩
def statutory : Demand := ⟨contract.id,⟨"Abschlagsforderung V44-2",138,.yes⟩,.yes⟩
def aggregate (base change total : Nat) : AggregateDemand :=
  ⟨statutory,remuneration base,.found change,.found total,.yes,.yes⟩
def installment (mark : Tick) (label : String) (amount : Nat) : Instalment :=
  ⟨contract.id,⟨label,mark,.yes⟩,.found amount,.yes⟩
def first : FirstSecurity := ⟨installment 120 "Erster Abschlag V44" 20000,remuneration 100000,.yes⟩
def raise (amount : Nat) : AdditionalSecurity :=
  ⟨contract.id,⟨"Nachtragsanordnung V44-3",140,.yes⟩,.consumerOrder .yes,remuneration 100000,.found amount,.yes,
    installment 150 "Nächster Abschlag V44" 12000,.yes⟩
def additional : AdditionalSecurity := raise 10001
def retention : Retention :=
  ⟨contract.id,⟨"Sicherungsverlangen V44",145,.yes⟩,.yes,installment 156 "Abschlag V44-5" 400,
    [.first first,.additional additional],.found 4700,.yes⟩
def securityInstrument : Instrument :=
  ⟨contract.id,⟨"Garantie V44-G",120,.yes⟩,contract.customer,(.first first : Entitlement).id,.guarantee,
    "Baufinanz Nord AG",.creditInstitution,.yes,.yes⟩
def securityClause (next security : Nat) : ConsumerSecurityAgreement :=
  ⟨contract.id,⟨"Sicherungsabrede V44-S",100,.yes⟩,.yes,.found security,.found statutory,.unknown,
    ⟨contract.id,"Abschlag V44-3",.found next,.yes⟩,remuneration 100000⟩

theorem cumulative_cap_is_exact_and_needs_the_statutory_path_and_project :
    ((aggregate 100001 0 90000).exceedsCeiling project).established false ∧
    ((aggregate 100001 0 90001).exceedsCeiling project).established ∧
    (aggregate 100000 10000 99000).ceilingNumerator project = some 9900000 ∧
    ((aggregate 100000 10000 99000).exceedsCeiling project).established false ∧
    ((aggregate 100000 10000 99001).exceedsCeiling project).established ∧
    opened ({aggregate 100000 10000 99001 with allInstallmentsCountedOnce := .unknown}.exceedsCeiling project) ∧
    ((aggregate 100000 10000 99001).exceedsCeiling developer).established false ∧
    opened ((aggregate 100000 10000 99001).exceedsCeiling developerUnknown) :=
  by decide

theorem first_security_and_additional_security_for_full_increase_have_distinct_dates :
    first.numerator project = some 500000 ∧
    first.numerator developer = some 500000 ∧
    ((raise 10000).passesThreshold project).established false ∧
    additional.numerator project = some 50005 ∧
    ({additional with nextInstalment.occasion.atTime := 137}.owed project).established false ∧
    ({additional with noInterveningInstalment := .no}.owed project).established false ∧
    opened ({additional with linkedNetIncreaseOfTheClaim := .unknown}.owed project) ∧
    ({additional with kind := .contractualChange .yes}.owed developer).established :=
  by decide

theorem withholding_is_limited_by_remainder_and_does_not_double_count :
    retention.outstanding project = some 80005 ∧
    retention.numeratorForThisInstalment project = some 40000 ∧
    ({retention with securedCentsBeforeThisInstalment := .found 6000}.byWithholding project).established false ∧
    ({retention with request.atTime := 157}.byWithholding project).established false ∧
    ({retention with debts := [.first first,.first first]}.outstanding project) = none ∧
    opened ({retention with actualRequestByContractor := .unknown}.byWithholding project) ∧
    (securityInstrument.qualifies (.first first) project).established ∧
    ({securityInstrument with authorizedInTerritorialScope := .no}.qualifies (.first first) project).established false :=
  by decide

theorem statutory_and_agreed_consumer_security_and_the_two_readings_are_distinct :
    let smallNext := securityClause 9000 15000
    let largeNext := securityClause 25000 23000
    let exceedsBoth := securityClause 25000 25001
    let agreed : AgreedInstalments := ⟨contract.id,⟨"Vereinbarte Abschläge V44",100,.yes⟩,.yes⟩
    let agreedOnly := {exceedsBoth with demand := .unknown,agreementOnInstalments := .found agreed}
    opened (smallNext.invalid project) ∧ opened (largeNext.invalid project) ∧
    (smallNext.invalid project .disjunctiveWording).established ∧
    (largeNext.invalid project .disjunctiveWording).established ∧
    (smallNext.invalid project .legislativeMaterial).established false ∧
    (largeNext.invalid project .legislativeMaterial).established false ∧
    (exceedsBoth.invalid project).established ∧
    (agreedOnly.invalid project).established ∧
    ((securityClause 20000 20000).invalid project).established false :=
  by decide

theorem developer_scope_excludes_only_the_statutory_order_path_of_additional_security :
    (additional.owed developer).established false ∧ additional.numerator developer = none ∧
    opened (additional.owed developerUnknown) ∧
    ({additional with kind := .contractualChange .yes}.owed developer).established ∧
    ({additional with kind := .contractualSupplement .yes}.owed developerUnknown).established ∧
    (additional.owed project).established :=
  by decide

theorem repeated_increase_or_retention_event_ids_at_other_times_are_disputed :
    let repeated := {additional with nextInstalment.occasion.name := additional.increase.name}
    let contemporaneous := {additional with nextInstalment.occasion.atTime := additional.increase.atTime}
    let repeatedRequest := {retention with instalment.occasion.name := retention.request.name}
    opened (repeated.owed project) ∧ contested (repeated.owed project) ∧
    opened (contemporaneous.owed project) ∧
    opened (repeatedRequest.byWithholding project) ∧ contested (repeatedRequest.byWithholding project) ∧
    repeatedRequest.numeratorForThisInstalment project = none :=
  by decide

#print axioms cumulative_cap_is_exact_and_needs_the_statutory_path_and_project
#print axioms first_security_and_additional_security_for_full_increase_have_distinct_dates
#print axioms withholding_is_limited_by_remainder_and_does_not_double_count
#print axioms statutory_and_agreed_consumer_security_and_the_two_readings_are_distinct
#print axioms developer_scope_excludes_only_the_statutory_order_path_of_additional_security
#print axioms repeated_increase_or_retention_event_ids_at_other_times_are_disputed
end Payment

namespace Documents
open ConsumerConstructionDocuments

def part : Part := ⟨contract.id,project.project.id,"Dachaufbau V44-D","Nachweis zur Wärmedämmung","Dachdämmung Nord"⟩
def otherPart : Part := {part with portion := "Kellerdecke Süd"}
def publicNeed (phase : Phase) : AuthorityNeeds := ⟨part,phase,"Bauaufsicht Hafenstadt","Anforderung Dachaufbau V44",.yes⟩
def planned : Duty := ⟨part,.preparation,.authority (publicNeed .preparation),.notCovered .yes,.yes,.found 131⟩
def plan (p : Part) (time : Tick) : PlanningAllocation :=
  .submitted p ⟨"Eigenplanung einbezogener Anteil V44",time,.yes⟩ (.consumer contract.customer) .yes .yes .yes
def future : Timing := .beforeExecution part (.found 140) (.found 131) .yes
def finish : Timing := .atCompletion contract.id part.work ⟨"Fertigstellung Wohnhaus V44",165,.yes⟩ .yes
def finalDocument : Duty := ⟨part,.completion,.authority (publicNeed .completion),plan part 112,.yes,.unknown⟩
def completed : Fulfilment :=
  ⟨part,contract.business,contract.customer,⟨"Erstellung Teil V44-D",124,.yes⟩,
    ⟨"Herausgabe Teil V44-D",131,.yes⟩,.yes⟩
def loanNeed : ThirdPartyNeeds :=
  ⟨part,.preparation,"Regionalförderbank","Förderkriterium Dachdämmung V44",⟨"Nachweisverlangen der Bank",115,.yes⟩,
    ⟨"Angabe des Unternehmers zur Fördereignung",108,.yes⟩,.yes,.yes,.yes⟩
def loanDuty : Duty := {planned with reason := .thirdParty loanNeed}

theorem advance_and_final_documentation_distinguish_planned_portion_and_dates :
    (planned.owed project).established ∧ (completed.onTime planned future project).established ∧
    ({completed with received.atTime := 132}.onTime planned future project).established false ∧
    ({planned with planning := plan part 112}.owed project).established false ∧
    opened ({planned with planning := plan otherPart 112}.owed project) ∧
    (finalDocument.owed project).established ∧
    ({completed with received.atTime := 165}.onTime finalDocument finish project).established ∧
    ({completed with received.atTime := 166}.onTime finalDocument finish project).established false :=
  by decide

theorem requirement_by_an_independent_third_party_uses_the_same_terms_and_phase :
    let openExpect := {loanNeed with contractorArousedLegitimateExpectationForThisCondition := .unknown}
    (loanDuty.owed project).established ∧
    ({loanDuty with reason := .thirdParty {loanNeed with demandedProofOfThisCondition := .no}}.owed project).established false ∧
    opened ({loanDuty with reason := .thirdParty openExpect}.owed project) ∧
    ({loanDuty with reason := .thirdParty {loanNeed with part := otherPart}}.owed project).established false ∧
    ({loanDuty with planning := plan part 112}.owed project).established false :=
  by decide

theorem creation_and_delivery_with_same_id_but_different_dates_are_disputed :
    let repeated := {completed with received.name := completed.created.name}
    opened (repeated.onTime planned future project) ∧ contested (repeated.onTime planned future project) ∧
    ({completed with received.atTime := completed.created.atTime}.onTime planned future project).established :=
  by decide

theorem distinct_third_party_roles_do_not_accept_reused_event_ids_at_different_dates :
    let repeated := {loanNeed with demand.name := loanNeed.expectation.name}
    let invalid := {loanDuty with reason := .thirdParty repeated}
    opened (invalid.owed project) ∧ contested (invalid.owed project) ∧ (loanDuty.owed project).established :=
  by decide

theorem late_consumer_design_does_not_erase_earlier_duty_or_compliance :
    let new := {planned with planning := plan part 150}
    let afterDueBeforeWork := {planned with planning := plan part 137}
    let onLast := {planned with planning := plan part 131}
    let openLast := {onLast with latestTimelyMomentForPlanningCriteria := .unknown}
    (new.owed {project with asOf := 145}).established ∧
    (new.exempted project).established false ∧
    (new.owed project).established ∧
    (completed.onTime new future project).established ∧
    (afterDueBeforeWork.owed project).established ∧
    (completed.onTime afterDueBeforeWork future project).established ∧
    (onLast.exempted project).established ∧
    (onLast.owed project).established false ∧ opened (openLast.owed project) :=
  by decide

#print axioms advance_and_final_documentation_distinguish_planned_portion_and_dates
#print axioms requirement_by_an_independent_third_party_uses_the_same_terms_and_phase
#print axioms creation_and_delivery_with_same_id_but_different_dates_are_disputed
#print axioms distinct_third_party_roles_do_not_accept_reused_event_ids_at_different_dates
#print axioms late_consumer_design_does_not_erase_earlier_duty_or_compliance
end Documents

namespace Mandatory
open ConsumerConstructionMandatory
open Std.Time

def protectiveClause (p : Provision) : Clause :=
  ⟨contract.id,contract.customer,p,⟨"Klausel V44-K",100,.yes⟩,"gesetzlich geschützte Position",
    "abweichende Schlechterstellung für genau diesen Vertrag",.yes,.yes,.separatelyAssessed .yes⟩
def separation : Arrangement :=
  ⟨contract.id,contract.customer,.constructionTextForm,⟨"Vertragsaufspaltung V44",101,.yes⟩,
    .formalSeparation,["Instrument V44-1","Instrument V44-2"],.yes,.yes,.separatelyAssessed .yes⟩
def ordinaryDay (d : Day.Ordinal) := WorkContracts.Examples.day 2034 4 d
def ordinaryWork : WorkContracts.Review :=
  ⟨⟨contract.id,contract.business,contract.customer,"Wiederherstellung einer einzelnen Wohnungstür"⟩,ordinaryDay 25,
    .occurred (ordinaryDay 2),.yes,.yes,.yes⟩
def ordinaryRoles : ConsumerContractScope.Contract :=
  {contract with atTime := (ordinaryDay 2).tick?.getD 0}
def ordinary : Setting := .consumerWork ordinaryWork ordinaryRoles
def ordinaryClause : Clause :=
  {protectiveClause .acceptanceWarning with agreed.atTime := ordinaryRoles.atTime}

theorem protection_follows_list_and_exception_scope_not_contract_label_alone :
    (ordinaryClause.barred ordinary).established ∧
    ((protectiveClause (.unlisted "§ 650m")).barred (.construction project)).established false ∧
    ((protectiveClause (.unlisted "§ 640 Abs. 2 Satz 1")).barred (.construction project)).established false ∧
    opened ({ordinaryClause with provision := .bindingCompletionTerms}.barred ordinary) ∧
    ((protectiveClause .descriptionIncorporation).barred (.construction developer)).established false ∧
    ((protectiveClause .withdrawalRight).barred (.construction developer)).established false ∧
    opened ((protectiveClause .withdrawalRight).barred (.construction developerUnknown)) ∧
    ((protectiveClause .descriptionInterpretation).barred (.construction developer)).established ∧
    ((protectiveClause .bindingCompletionTerms).barred (.construction developer)).established ∧
    ({protectiveClause .finalDocumentation with position := .dutyToSupply Documents.finalDocument}.barred
      (.construction developer)).established :=
  by decide

theorem circumvention_needs_qualified_structure_detriment_and_same_protection :
    (separation.protectionContinues (.construction project)).established ∧
    ({separation with instruments := ["Klausel X","Klausel X"]}.protectionContinues (.construction project)).established false ∧
    ({separation with stripsProtectedEffectInOperation := .no}.protectionContinues (.construction project)).established false ∧
    opened ({separation with plansTogetherConstituteThisProtectedTransaction := .unknown}.protectionContinues
      (.construction project)) ∧
    ({protectiveClause .constructionTextForm with worsensPositionOfThisConsumer := .no}.barred
      (.construction project)).established false :=
  by decide

def closedAtNotary : ConsumerConstructionWithdrawal.NotarialFile :=
  ⟨contract.id,contract.business,contract.customer,.conclusion contract.atTime,.yes⟩

def analysisOf (n : Evidence) : Clause :=
  {protectiveClause .withdrawalRight with position := .withdrawalAtConclusion {closedAtNotary with notarisation := n}}

def customerDeclaration : ConsumerBuildingDescription.ConsumerDeclaration :=
  ⟨contract.id,contract.customer,⟨"Verbrauchererklärung Remer",85,.yes⟩,.yes⟩
def intendedCourse (n : Evidence) : ConsumerConstructionWithdrawal.NotarialFile :=
  let occasion := ConsumerConstructionWithdrawal.NotarialOccasion.proposedCourse
    customerDeclaration.made.name customerDeclaration.made.atTime
  {closedAtNotary with occasion := occasion,notarisation := n}
def analysisOfAdvice (n : Evidence) : Clause :=
  {protectiveClause .withdrawalInstruction with position := .adviceBeforeDeclaration customerDeclaration (intendedCourse n)}

theorem checked_notarial_exception_prospective_route_and_remaining_scope_are_consistent :
    (ConsumerConstructionWithdrawal.rightAttaches project closedAtNotary).established false ∧
    ((analysisOf .yes).barred (.construction project)).established false ∧
    ((analysisOf .no).barred (.construction project)).established ∧
    opened ((analysisOf .unknown).barred (.construction project)) ∧
    opened ((protectiveClause .withdrawalRight).barred (.construction project)) ∧
    ((analysisOfAdvice .yes).barred (.construction project)).established false ∧
    ((analysisOfAdvice .no).barred (.construction project)).established ∧
    ((analysisOfAdvice .no).barred (.construction {project with contract.concluded := .no})).established :=
  by decide

theorem legal_duty_to_describe_and_supply_is_used_instead_of_a_section_name :
    let disclosure := protectiveClause .descriptionDisclosure
    let finalDocs := protectiveClause .finalDocumentation
    let ownDesign := ConsumerBuildingDescription.EssentialPlanning.byConsumer contract.id contract.customer .yes
    let partnerDesign := ConsumerBuildingDescription.EssentialPlanning.notByConsumerSide contract.id
    ({disclosure with position := .dutyToDescribe ownDesign}.barred (.construction project)).established false ∧
    ({disclosure with position := .dutyToDescribe partnerDesign}.barred (.construction project)).established ∧
    ({finalDocs with position := .dutyToSupply Documents.planned}.barred (.construction project)).established false ∧
    ({finalDocs with position := .dutyToSupply Documents.finalDocument}.barred (.construction project)).established ∧
    opened ({finalDocs with position := .unknown}.barred (.construction project)) :=
  by decide

#print axioms protection_follows_list_and_exception_scope_not_contract_label_alone
#print axioms circumvention_needs_qualified_structure_detriment_and_same_protection
#print axioms checked_notarial_exception_prospective_route_and_remaining_scope_are_consistent
#print axioms legal_duty_to_describe_and_supply_is_used_instead_of_a_section_name
end Mandatory

end GermanLegalLean.BGB.SupplementalConstructionRevision
