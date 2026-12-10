import GermanLegalLean.Statutes.BGB.AccruedGainsAccounting

namespace GermanLegalLean.Independent.AccruedGainsAccounting

open GermanLegalLean.BGB
open FamilySupport AccruedGainsValuation AccruedGainsAccounting
open MaritalPropertyAdministration (Regime EndOfRegime)
open MarriageImpediments (Key)

private def key : Key := ⟨"Aktenzeichen G 17", "Samira Falk", "Niklas Stern"⟩
private def relationship : Couple := ⟨key, 20130701, 20321222, .yes, .yes, .no⟩
private def regime : Regime := ⟨relationship, 20130601, 20130701, .noEffectiveDifferentAgreement .yes⟩
private def terminated : EndOfRegime := ⟨key, "Beschluss 18", .known 20320902, .yes⟩
private def scope : Scope := ⟨key, key.first, "Vergleichseuro 2032"⟩
private def schedule : Schedule := ⟨scope, regime, terminated, 20130601, .yes, .termination .yes⟩

private def money (day number : Nat) : Amount := ⟨day, scope.comparisonUnit, some number, .yes⟩
private def asset (id : String) (day number : Nat) : Position :=
  ⟨scope, id, .asset (.ordinary (money day number)), .yes⟩
private def debt (id : String) (day number : Nat) : Position :=
  ⟨scope, id, .debt (money day number), .yes⟩
private def startBook : Ledger := ⟨scope, "Inventar im Juni 2013",
  [asset "Schreibtisch im Eigentum" 20130601 400, debt "Kreditsaldo vor der Ehe" 20130601 1000], .yes⟩
private def endBook : Ledger := ⟨scope, "Inventar im September 2032",
  [asset "Bankkonto" 20320902 250, debt "Reparaturrechnung" 20320902 400], .yes⟩
private def account : GainFile := ⟨schedule, startBook, [], .yes, endBook, [], .yes, none⟩

private def acquisition : PrivilegedAcquisition :=
  ⟨scope, "Nachlass Gül", 20160617, .onDeath, .yes, .yes,
    [⟨asset "Geerbtes Sparbuch" 20160617 900, .no⟩,
     ⟨debt "Verbindlichkeit im Nachlass" 20160617 600, .no⟩,
     ⟨asset "Einkünften zugerechneter Zufluss" 20160617 1200, .yes⟩], .yes⟩

private def age : TenYearsReview := ⟨scope, terminated.docket, 20320902, 20220902, .yes⟩
private def giftBasis : LossConduct := ⟨.yes, .no, .no, .no, .no, .no, .no⟩
private def lost (action day : Nat) : LossReview :=
  ⟨scope, "Zuwendung an ehemaliges Patenkind", action, day, .yes, giftBasis,
    money day 120, .yes, some age⟩
private def recentLoss : LossReview := lost 20220714 20220903
private def statement : SeparationDisclosure :=
  ⟨scope, "Auskunft September 2030", 20300901, .known 20301003, some 100, .yes, .yes⟩

private def farmReview : FarmReview :=
  ⟨scope, "Obstgut Fuchswinkel", "Ausgleichsforderung Niklas Stern", .yes, .unknown, .unknown, .yes,
    .byDescendant "Elif Falk" .yes .yes .no⟩
private def farmPosition (basis : FarmReview) (day market yield : Nat) : Position :=
  ⟨scope, basis.enterprise,
    .asset (.enterprise basis (money day market) ⟨money day yield, "Obstanbau", .yes⟩), .yes⟩
private def holdings : GainFile := {account with
  opening := ⟨scope, "Geprüfter landwirtschaftlicher Anfangsbestand",
    [farmPosition farmReview 20130601 6300 4200], .yes⟩
  closing := ⟨scope, "Geprüfter landwirtschaftlicher Endbestand",
    [farmPosition farmReview 20320902 8900 4900], .yes⟩}

private def legalFarmFinding (g : GainFile) (day : Nat) : Bool :=
  g.rules.any fun b =>
    b.id == "farm-uses-yield-in-accrued-gains-accounting" &&
    b.eventAt == some day && b.guard.established

set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem independently_computed_negative_balances_add_net_acquisition_and_single_loss :
    account.openingBalance = some (-600) ∧ account.closingBalance = some (-150) ∧
    {account with acquire := [acquisition], loss := [recentLoss]}.openingBalance = some (-300) ∧
    {account with acquire := [acquisition], loss := [recentLoss]}.closingBalance = some (-30) ∧
    {account with acquire := [acquisition], loss := [recentLoss]}.gain = some 270 ∧
    {account with closing.positions := [debt "Vollständig belegte Restschuld" 20320902 700]}.gain = some 0 := by
  decide

theorem closing_empty_with_explicit_completeness_differs_from_missing_file :
    {account with closing.positions := []}.closingBalance = some 0 ∧
    {account with closing.positions := [], closing.complete := .unknown}.closingBalance = none ∧
    {account with acquireComplete := .unknown}.openingBalance = none ∧
    {account with lossFileComplete := .unknown}.closingBalance = none := by
  decide

theorem each_privilege_is_net_and_only_in_scope :
    acquisition.contribution schedule = some 300 ∧
    {acquisition with ground := .prospectiveInheritance}.contribution schedule = some 300 ∧
    {acquisition with ground := .gift}.contribution schedule = some 300 ∧
    {acquisition with ground := .endowment}.contribution schedule = some 300 ∧
    {acquisition with ground := .outside}.contribution schedule = some 0 ∧
    {acquisition with acquiredAt := 20321001}.contribution schedule = some 0 ∧
    {acquisition with parts := [⟨asset "Beleg zur falschen Zeit" 20320902 900, .no⟩]}.contribution schedule = none ∧
    {acquisition with parts := [⟨asset "Zuordnung zu Einkünften ausstehend" 20160617 900, .unknown⟩]}.contribution schedule = none := by
  decide

theorem actual_loss_timestamp_controls_ten_year_mark_and_value :
    (lost 20220714 20220901).contribution schedule = some 0 ∧
    (lost 20220714 20220902).contribution schedule = some 0 ∧
    recentLoss.contribution schedule = some 120 ∧
    {recentLoss with loss := money 20220714 120}.contribution schedule = none ∧
    {recentLoss with amountMeasuresDepletionByThisAction := .unknown}.contribution schedule = none ∧
    {recentLoss with tenYears := some {age with terminationFile := "Fremde Ehesache"}}.contribution schedule = none := by
  decide

theorem consent_and_decency_remove_specific_gift_ground_not_independent_intent :
    {recentLoss with conduct.compliedWithDecency := .yes}.contribution schedule = some 0 ∧
    {recentLoss with conduct.otherSpouseConsentedToThisGift := .yes}.contribution schedule = some 0 ∧
    {recentLoss with conduct.otherSpouseConsentedToThisWaste := .yes}.contribution schedule = some 120 ∧
    {recentLoss with conduct.otherSpouseConsentedToThisGift := .yes,
                     conduct.intendedDisadvantage := .yes}.contribution schedule = some 120 := by
  decide

theorem separation_disclosure_changes_burden_without_creating_a_specific_loss :
    (statement.burden schedule endBook).established ∧
    ({statement with reportedNet := some (-150)}.burden schedule endBook).established false ∧
    !({statement with comparableToTheClosingAccount := .unknown}.burden schedule endBook).established ∧
    ({statement with separatedAt := 20321103}.burden schedule endBook).established false ∧
    {account with disclosed := some statement}.closingBalance = some (-150) := by
  decide

private def whilePending : Schedule := {schedule with cutoff := .divorceProceeding 20310108 .yes}
private def pendingSnapshot : Ledger :=
  ⟨scope, "Bestand bei Rechtshängigkeit", [asset "Verkauft im Oktober 2031" 20310108 330], .yes⟩

theorem possession_at_earlier_legal_cutoff_and_actual_regime_end_are_separate :
    {account with schedule := whilePending}.closingBalance = none ∧
    {account with schedule := whilePending, closing := pendingSnapshot}.closingBalance = some 330 ∧
    {acquisition with acquiredAt := 20320501}.contribution whilePending = some 0 := by
  decide

theorem qualifying_held_farm_uses_yield_at_each_date :
    holdings.openingBalance = some 4200 ∧ holdings.closingBalance = some 4900 ∧
    holdings.gain = some 700 ∧
    legalFarmFinding holdings 20130601 = true ∧ legalFarmFinding holdings 20320902 = true := by
  decide

theorem no_farm_ordinary_when_yield_evidence_missing_after_qualification :
    {holdings with closing.positions := [⟨scope, farmReview.enterprise, .asset
      (.enterprise farmReview (money 20320902 8900)
       ⟨money 20320902 4900, "Obstanbau", .unknown⟩), .yes⟩]}.closingBalance = none := by
  decide

theorem absent_closing_farm_allows_market_for_opening_asset :
    {holdings with closing.positions := [debt "Restdarlehen der Geschwister" 20320902 1400]}.openingBalance = some 6300 := by
  decide

private def misclassifiedEnd : GainFile := {holdings with
  closing.positions := [asset farmReview.enterprise 20320902 8900]}

theorem same_asset_requires_yield_even_if_only_the_market_value_is_entered_at_one_checkpoint :
    misclassifiedEnd.openingBalance = some 4200 ∧ misclassifiedEnd.closingBalance = none ∧ misclassifiedEnd.gain = none ∧
    legalFarmFinding misclassifiedEnd 20130601 = true ∧ legalFarmFinding misclassifiedEnd 20320902 = true := by
  decide

private def debtCollision : GainFile := {holdings with
  closing.positions := [debt farmReview.enterprise 20320902 1400]}

theorem an_ending_debt_is_not_ending_possession_of_that_farm :
    debtCollision.openingBalance = some 6300 ∧ debtCollision.closingBalance = some (-1400) ∧
    legalFarmFinding debtCollision 20130601 = false := by
  decide

private def inconsistentDebtor : GainFile := {holdings with
  closing.positions := [farmPosition {farmReview with ownerIsSubjectToClaimUnder1378_1 := .no} 20320902 8900 4900]}

theorem contradictory_debtor_status_for_the_same_claim_holds_both_balances_open :
    inconsistentDebtor.openingBalance = none ∧ inconsistentDebtor.closingBalance = none ∧
    inconsistentDebtor.gain = none ∧ inconsistentDebtor.rules.any (fun row =>
      row.id == "farm-uses-yield-in-accrued-gains-accounting" && row.guard.gaps.any (·.evidence == .disputed)) := by
  decide

#print axioms independently_computed_negative_balances_add_net_acquisition_and_single_loss
#print axioms closing_empty_with_explicit_completeness_differs_from_missing_file
#print axioms each_privilege_is_net_and_only_in_scope
#print axioms actual_loss_timestamp_controls_ten_year_mark_and_value
#print axioms consent_and_decency_remove_specific_gift_ground_not_independent_intent
#print axioms separation_disclosure_changes_burden_without_creating_a_specific_loss
#print axioms possession_at_earlier_legal_cutoff_and_actual_regime_end_are_separate
#print axioms qualifying_held_farm_uses_yield_at_each_date
#print axioms no_farm_ordinary_when_yield_evidence_missing_after_qualification
#print axioms absent_closing_farm_allows_market_for_opening_asset
#print axioms same_asset_requires_yield_even_if_only_the_market_value_is_entered_at_one_checkpoint
#print axioms an_ending_debt_is_not_ending_possession_of_that_farm
#print axioms contradictory_debtor_status_for_the_same_claim_holds_both_balances_open



private def missingInitialYield : GainFile := {holdings with
  opening.positions := [asset farmReview.enterprise 20130601 6300]}

theorem one_missing_yield_leaves_the_other_yield_intact_in_the_reverse_case :
    missingInitialYield.openingBalance = none ∧ missingInitialYield.closingBalance = some 4900 ∧
    legalFarmFinding missingInitialYield 20130601 = true ∧ legalFarmFinding missingInitialYield 20320902 = true := by
  decide

private def foreignYield : GainFile := {holdings with
  closing.positions := [⟨scope, farmReview.enterprise,
    .asset (.enterprise {farmReview with enterprise := "Unabhängiges Weingut"}
      (money 20320902 8900) ⟨money 20320902 9900, "Weinanbau", .yes⟩), .yes⟩]}

theorem a_value_document_for_another_farm_does_not_fill_the_missing_yield :
    foreignYield.openingBalance = some 4200 ∧ foreignYield.closingBalance = none ∧
    foreignYield.gain = none ∧ legalFarmFinding foreignYield 20320902 = true := by
  decide

private def conflictingClaim : GainFile := {holdings with
  closing.positions := [farmPosition {farmReview with claim := "Anderes Aktenzeichen zum Anspruch"} 20320902 8900 4900]}

theorem two_unreconciled_claim_identifiers_are_not_interchangeable :
    conflictingClaim.openingBalance = none ∧ conflictingClaim.closingBalance = none ∧
    conflictingClaim.gain = none := by
  decide

#print axioms one_missing_yield_leaves_the_other_yield_intact_in_the_reverse_case
#print axioms a_value_document_for_another_farm_does_not_fill_the_missing_yield
#print axioms two_unreconciled_claim_identifiers_are_not_interchangeable

private def afterRegime : PrivilegedAcquisition :=
  {acquisition with
    acquiredAt := 20321001
    parts := [⟨asset "Erbschaft nach festgestellter Beendigung" 20321001 900, .no⟩]}

theorem proven_actual_end_bounds_later_acquisition_even_without_an_indicated_legal_cutoff :
    (schedule.termination.equalizationApplies schedule.regime).established ∧
    afterRegime.contribution schedule = some 0 ∧
    afterRegime.contribution {schedule with cutoff := .unknown} = some 0 := by
  decide

private def afterOnlyAllegedCutoff : PrivilegedAcquisition :=
  {acquisition with
    acquiredAt := 20320501
    parts := [⟨asset "Erbschaft vor festgestellter Beendigung" 20320501 900, .no⟩]}

theorem earlier_alleged_cutoff_needs_statutory_applicability :
    afterOnlyAllegedCutoff.contribution schedule = some 900 ∧
    afterOnlyAllegedCutoff.contribution {schedule with cutoff := .divorceProceeding 20310108 .unknown} = none ∧
    afterOnlyAllegedCutoff.contribution {schedule with cutoff := .divorceProceeding 20310108 .no} = some 900 ∧
    afterOnlyAllegedCutoff.contribution {schedule with cutoff := .divorceProceeding 20310108 .yes} = some 0 := by
  decide


theorem acquisition_before_a_specific_earlier_candidate_does_not_depend_on_its_applicability :
    acquisition.contribution {schedule with cutoff := .divorceProceeding 20310108 .unknown} = some 300 ∧
    acquisition.contribution {schedule with cutoff := .divorceProceeding 20310108 .yes} = some 300 := by
  decide

theorem acquisition_between_an_unidentified_cutoff_candidate_and_actual_end_remains_open :
    afterOnlyAllegedCutoff.contribution {schedule with cutoff := .unknown} = none ∧
    afterOnlyAllegedCutoff.contribution {schedule with cutoff := .divorceProceeding 20310108 .yes} = some 0 ∧
    afterOnlyAllegedCutoff.contribution schedule = some 900 := by
  decide

#print axioms proven_actual_end_bounds_later_acquisition_even_without_an_indicated_legal_cutoff
#print axioms earlier_alleged_cutoff_needs_statutory_applicability
#print axioms acquisition_before_a_specific_earlier_candidate_does_not_depend_on_its_applicability
#print axioms acquisition_between_an_unidentified_cutoff_candidate_and_actual_end_remains_open


theorem ordinary_opening_inventory_remains_available_independently_of_unknown_end :
    {account with schedule.cutoff := .unknown}.openingBalance = some (-600) ∧
    {account with schedule.cutoff := .unknown, acquire := [acquisition]}.openingBalance = none ∧
    {account with schedule.cutoff := .unknown}.gain = none := by
  decide

#print axioms ordinary_opening_inventory_remains_available_independently_of_unknown_end

end GermanLegalLean.Independent.AccruedGainsAccounting
