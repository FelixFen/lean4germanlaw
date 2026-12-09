import GermanLegalLean.Analysis.Search

namespace GermanLegalLean.Verification

open BGB Examples

inductive Expected where
  | effective | displaced | openBranch | absent | inputProblem
  deriving BEq, Repr

structure Expectation where
  caseId : String
  ruleId : String
  result : Expected := .effective
  deriving Repr

def caseHas (c : LegalCase) (ruleId : String) (result : Expected) : Bool :=
  let run := c.assess
  let effective := run.effective.any fun r => r.rule.id == ruleId
  match result with
  | .effective => effective
  | .displaced => run.displaced.any fun r => r.rule.id == ruleId
  | .openBranch => run.rules.any fun r => r.id == ruleId && run.isOpenRule r
  | .absent => !effective
  | .inputProblem =>
    !(c.structuralIssues.isEmpty) ||
      run.rules.any (fun r => r.guard.premises.any (·.evidence == .disputed))

def Expectation.checked (expected : Expectation) : Bool :=
  (allCases.find? (·.situation.id == expected.caseId)).any fun c =>
    caseHas c expected.ruleId expected.result

def ageChecks : List Expectation := [
  ⟨"A06", "incapacity-age", .effective⟩, ⟨"A06", "declaration-void-incapacity", .effective⟩,
  ⟨"A07", "capacity-limited", .effective⟩, ⟨"A17", "capacity-limited", .effective⟩,
  ⟨"A18", "capacity-adult", .effective⟩, ⟨"A18D", "adult", .effective⟩,
  ⟨"A18D", "incapacity-lasting", .effective⟩, ⟨"A18D", "declaration-void-incapacity", .effective⟩,
  ⟨"A18U", "incapacity-lasting", .openBranch⟩, ⟨"A18U", "capacity-adult", .openBranch⟩,
  ⟨"V1", "declaration-void-unconscious", .effective⟩,
  ⟨"V2", "declaration-void-transient", .effective⟩]

def consentChecks : List Expectation := [
  ⟨"B1", "consent-not-needed-advantage", .effective⟩, ⟨"B1", "valid-advantage", .effective⟩,
  ⟨"B2", "consent-required", .effective⟩, ⟨"B2", "contract-pending", .effective⟩,
  ⟨"B?", "consent-required", .openBranch⟩, ⟨"B?", "valid-advantage", .openBranch⟩,
  ⟨"B?", "contract-pending", .openBranch⟩, ⟨"E1", "valid-after-prior-consent", .effective⟩,
  ⟨"E1", "consent-required", .effective⟩, ⟨"E1", "consent-form", .effective⟩,
  ⟨"E0", "contract-pending", .effective⟩, ⟨"E?", "consent-required", .effective⟩,
  ⟨"E?", "valid-after-prior-consent", .openBranch⟩, ⟨"E?", "contract-pending", .openBranch⟩,
  ⟨"ER", "consent-revoked", .effective⟩, ⟨"ER", "contract-pending", .effective⟩,
  ⟨"EB", "valid-after-prior-consent", .effective⟩, ⟨"EL", "valid-after-prior-consent", .effective⟩]

def approvalChecks : List Expectation := [
  ⟨"G0", "contract-pending", .effective⟩, ⟨"G+", "contract-approved", .effective⟩,
  ⟨"G+", "contract-pending", .displaced⟩, ⟨"G?", "approval-effect-timing", .openBranch⟩,
  ⟨"G?", "contract-approved", .effective⟩, ⟨"G-", "contract-refusal", .effective⟩,
  ⟨"GS", "contract-approved", .effective⟩, ⟨"GX", "protected-intermediate-disposition", .effective⟩,
  ⟨"F+B", "contract-approved", .effective⟩, ⟨"F+", "approval-invalidated-by-request", .effective⟩,
  ⟨"F+", "contract-pending", .effective⟩, ⟨"F+", "approval-counterparty-only", .effective⟩,
  ⟨"F-B", "contract-refusal", .effective⟩, ⟨"F-", "approval-invalidated-by-request", .effective⟩,
  ⟨"F-", "contract-pending", .effective⟩, ⟨"FC", "contract-approved", .effective⟩,
  ⟨"FC", "approval-invalidated-by-request", .absent⟩,
  ⟨"FA0", "contract-pending", .effective⟩, ⟨"FA0", "contract-approved", .absent⟩,
  ⟨"FA1", "contract-approved", .effective⟩, ⟨"FF", "contract-deemed-refusal", .effective⟩,
  ⟨"FF?", "contract-deemed-refusal", .openBranch⟩, ⟨"FG", "contract-approved", .effective⟩,
  ⟨"FG", "contract-deemed-refusal", .absent⟩,
  ⟨"FT", "contract-deemed-refusal", .effective⟩, ⟨"FT", "contract-approved", .absent⟩,
  ⟨"FU", "contract-deemed-refusal", .openBranch⟩,
  ⟨"W0", "approval-by-person", .effective⟩, ⟨"W0", "contract-pending", .effective⟩,
  ⟨"W1", "contract-approved", .effective⟩, ⟨"W2", "contract-approved", .absent⟩,
  ⟨"W2", "contract-pending", .effective⟩]

def withdrawalChecks : List Expectation := [
  ⟨"RA", "withdrawal-available", .effective⟩, ⟨"RA", "withdrawal-to-minor", .effective⟩,
  ⟨"R0", "contract-withdrawn", .effective⟩, ⟨"R1", "contract-withdrawn", .effective⟩,
  ⟨"RK", "withdrawal-knowledge-bars", .effective⟩, ⟨"RK", "withdrawal-available", .displaced⟩,
  ⟨"RB", "withdrawal-available", .effective⟩, ⟨"RF", "withdrawal-knowledge-bars", .effective⟩,
  ⟨"R?", "withdrawal-available", .openBranch⟩, ⟨"RG", "contract-approved", .effective⟩,
  ⟨"RG", "contract-withdrawn", .absent⟩, ⟨"RG", "withdrawal-phase-ended", .effective⟩, ⟨"RV", "contract-withdrawn", .effective⟩,
  ⟨"RV", "contract-approved", .absent⟩]

def fundsChecks : List Expectation := [
  ⟨"LZ0", "contract-pending", .effective⟩, ⟨"LZ", "contract-own-means", .effective⟩,
  ⟨"LZ", "contract-pending", .displaced⟩, ⟨"LF", "contract-own-means", .effective⟩,
  ⟨"LR", "contract-own-means", .absent⟩, ⟨"LR", "contract-pending", .effective⟩,
  ⟨"LD+", "contract-own-means", .effective⟩, ⟨"LD-", "contract-pending", .effective⟩,
  ⟨"LD?", "contract-own-means", .openBranch⟩, ⟨"LU", "contract-pending", .effective⟩]

def unilateralChecks : List Expectation := [
  ⟨"U0", "invalid-unilateral-no-consent", .effective⟩, ⟨"U0", "contract-pending", .absent⟩,
  ⟨"U1", "valid-unilateral-prior-consent", .effective⟩, ⟨"U2", "invalid-unilateral-rejected", .effective⟩,
  ⟨"U3", "unilateral-rejection-blocked", .effective⟩,
  ⟨"U3Z", "unilateral-rejection-blocked", .effective⟩,
  ⟨"U3Z", "valid-unilateral-prior-consent", .effective⟩,
  ⟨"U4", "valid-unilateral-prior-consent", .effective⟩,
  ⟨"U?", "invalid-unilateral-rejected", .openBranch⟩,
  ⟨"U182", "unilateral-cross-rejected", .effective⟩, ⟨"U182V", "unilateral-cross-rejected", .absent⟩,
  ⟨"U182V", "valid-unilateral-prior-consent", .effective⟩]

def authorityChecks : List Expectation := [
  ⟨"X1", "valid-enterprise", .effective⟩, ⟨"X1", "consent-required", .displaced⟩,
  ⟨"X2", "contract-pending", .effective⟩, ⟨"XC", "contract-pending", .effective⟩,
  ⟨"XS", "112.court-exception", .effective⟩, ⟨"XS", "contract-pending", .effective⟩,
  ⟨"X?", "valid-enterprise", .openBranch⟩, ⟨"X?", "consent-required", .openBranch⟩,
  ⟨"XR", "valid-enterprise", .effective⟩, ⟨"XG", "112.withdrawal", .effective⟩,
  ⟨"XG", "contract-pending", .effective⟩, ⟨"XZ", "valid-enterprise", .effective⟩,
  ⟨"XZ", "112.withdrawal", .effective⟩,
  ⟨"Y1", "valid-employment", .effective⟩, ⟨"Y2", "valid-employment", .effective⟩,
  ⟨"Y3", "valid-employment", .effective⟩, ⟨"YP", "contract-pending", .effective⟩,
  ⟨"YS", "113.court-exception", .effective⟩, ⟨"YU", "valid-employment", .effective⟩,
  ⟨"YR", "113.withdrawal", .effective⟩, ⟨"YE", "113.restriction", .effective⟩,
  ⟨"YE", "contract-pending", .effective⟩, ⟨"YB", "valid-employment", .effective⟩,
  ⟨"YG0", "113.must-substitute", .effective⟩, ⟨"YG0", "valid-employment", .absent⟩,
  ⟨"YG1", "113.court-grant", .effective⟩, ⟨"YG1", "valid-employment", .effective⟩,
  ⟨"YG?", "valid-employment", .openBranch⟩, ⟨"YD", "113.presumption", .effective⟩,
  ⟨"YD", "valid-employment", .effective⟩, ⟨"YD-", "valid-employment", .absent⟩,
  ⟨"YDT", "valid-employment", .absent⟩]

def dailyChecks : List Expectation := [
  ⟨"T0", "daily-fiction-reciprocal", .absent⟩, ⟨"T0", "declaration-void-incapacity", .effective⟩,
  ⟨"T1", "daily-fiction-reciprocal", .effective⟩, ⟨"T1", "declaration-void-incapacity", .effective⟩,
  ⟨"TP", "daily-danger-excludes", .effective⟩, ⟨"TP", "daily-fiction-reciprocal", .displaced⟩,
  ⟨"TV", "daily-danger-excludes", .effective⟩, ⟨"TV", "daily-fiction-reciprocal", .displaced⟩,
  ⟨"TD?", "daily-fiction-reciprocal", .openBranch⟩, ⟨"TL", "daily-fiction-reciprocal", .absent⟩,
  ⟨"TM", "daily-fiction-reciprocal", .absent⟩, ⟨"TG", "daily-fiction-reciprocal", .absent⟩,
  ⟨"TG?", "daily-fiction-reciprocal", .openBranch⟩, ⟨"TØ", "daily-fiction-single", .effective⟩,
  ⟨"T1052", "declaration-void-unconscious", .effective⟩,
  ⟨"T1052", "daily-fiction-reciprocal", .absent⟩]

def boundaryChecks : List Expectation := [
  ⟨"I", "", .inputProblem⟩, ⟨"I", "contract-pending", .openBranch⟩,
  ⟨"M", "valid-after-prior-consent", .openBranch⟩, ⟨"Z", "", .inputProblem⟩]

def checkedGroups : List (String × List Expectation) := [
  ("ageCasesChecked", ageChecks), ("consentCasesChecked", consentChecks),
  ("approvalCasesChecked", approvalChecks), ("withdrawalCasesChecked", withdrawalChecks),
  ("fundsCasesChecked", fundsChecks), ("unilateralCasesChecked", unilateralChecks),
  ("authorityCasesChecked", authorityChecks), ("dailyCasesChecked", dailyChecks),
  ("boundaryCasesChecked", boundaryChecks)]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem ageCasesChecked : ageChecks.all Expectation.checked = true := by decide
theorem consentCasesChecked : consentChecks.all Expectation.checked = true := by decide
theorem approvalCasesChecked : approvalChecks.all Expectation.checked = true := by decide
theorem withdrawalCasesChecked : withdrawalChecks.all Expectation.checked = true := by decide
theorem fundsCasesChecked : fundsChecks.all Expectation.checked = true := by decide
theorem unilateralCasesChecked : unilateralChecks.all Expectation.checked = true := by decide
theorem authorityCasesChecked : authorityChecks.all Expectation.checked = true := by decide
theorem dailyCasesChecked : dailyChecks.all Expectation.checked = true := by decide
theorem boundaryCasesChecked : boundaryChecks.all Expectation.checked = true := by decide

theorem mutationWitness :
    conflictRuleIds (paid.assess .baseline .hypotheticalAmendment) =
      [("contract-own-means", "hypothesis110-invalidity")] := by decide

theorem baseAndCorrection :
    paid.assess.conflictPairs.isEmpty = true ∧
    (paid.assess .baseline .correctedHypothesis).conflictPairs.isEmpty = true ∧
    (paid.assess .baseline .correctedHypothesis).displaced.any
      (·.rule.id == "hypothesis110-invalidity") = true := by decide

theorem priorityCycleReported :
    priorityCycle.cyclic.map (·.rule.id) = ["cycle-a", "cycle-b"] ∧
    priorityCycle.unresolved.map (·.rule.id) = ["cycle-a", "cycle-b"] ∧
    priorityCycle.effective.map (·.rule.id) = ["cycle-independent"] := by decide

theorem profilesDiffer :
    profileCase.assess.effective.any (·.rule.id == "valid-advantage") = true ∧
    (profileCase.assess .hypotheticalObligation).effective.any (·.rule.id == "contract-pending") =
      true ∧ profileCase.assess.conflictPairs.isEmpty = true ∧
    (profileCase.assess .hypotheticalObligation).conflictPairs.isEmpty = true := by decide

def effectiveTime (c : LegalCase) (id : String) : Option (Option Tick × Option Tick) :=
  (c.assess.effective.find? (·.rule.id == id)).map fun r => (r.rule.eventAt, r.rule.fromAt)

theorem timingAndScope :
    effectiveTime (withHorizon paid 14) "contract-pending" = some (none, some 10) ∧
    effectiveTime paid "contract-own-means" = some (some 15, some 10) ∧
    effectiveTime dailyBase "daily-fiction-reciprocal" = some (none, some 15) ∧
    (dailyBase.assess.effective.any (·.rule.id == "declaration-void-incapacity")) = true ∧
    dailyBase.assess.conflictPairs.isEmpty = true := by decide

theorem approvalEffectDates :
    (decisionCases.find? (·.situation.id == "G+")).map
      (fun c => effectiveTime c "contract-approved") = some (some (some 15, some 10)) ∧
    (decisionCases.find? (·.situation.id == "GS")).map
      (fun c => effectiveTime c "contract-approved") = some (some (some 15, some 15)) ∧
    (decisionCases.find? (·.situation.id == "F+")).map
      (fun c => effectiveTime c "contract-pending") = some (some (some 15, some 15)) := by decide

def exceptionCaseIds := ["TP", "TV", "RK", "RF", "X1", "Y1", "F+", "F-"]

theorem exceptionNoConflict :
    exceptionCaseIds.all (fun id =>
      (allCases.find? (·.situation.id == id)).any conflictFree) = true := by decide

theorem finiteSearchChecked : finiteCases.length = 144 ∧ finiteCases.all conflictFree = true :=
  by decide

theorem noConflictInEnumeration {c : LegalCase} (membership : c ∈ finiteCases) :
    c.assess.conflictPairs = [] := by
  have checked := List.all_eq_true.mp finiteSearchChecked.2 c membership
  simpa [conflictFree] using checked

end GermanLegalLean.Verification
