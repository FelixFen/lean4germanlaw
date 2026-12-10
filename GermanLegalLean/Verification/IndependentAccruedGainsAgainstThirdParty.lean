import GermanLegalLean.Statutes.BGB.AccruedGainsThirdParty

namespace GermanLegalLean.Independent.AccruedGainsAgainstThirdParty

open GermanLegalLean.BGB
open FamilySupport MaritalPropertyAdministration AccruedGainsValuation AccruedGainsAccounting
open AccruedGainsAtTermination AccruedGainsClaim AccruedGainsJudicialRelief AccruedGainsThirdParty
open MarriageImpediments (Key)
open Std.Internal (mkRat)

set_option maxRecDepth 28000
set_option maxHeartbeats 40000000

private def family : Key := ⟨"Ehe U70", "Alexis Kern", "Tina Klee"⟩
private def couple : Couple := ⟨family,140,810,.yes,.yes,.no⟩
private def regime : Regime := ⟨couple,100,140,.noEffectiveDifferentAgreement .yes⟩
private def endRecord : EndOfRegime := ⟨family,"Güterstandsende X38",.known 460,.yes⟩
private def unit : String := "Vergleichseuro"
private def schedule (person : String) : Schedule :=
  ⟨⟨family,person,unit⟩,regime,endRecord,100,.yes,.termination .yes⟩
private def measure (atTime amount : Nat) : Amount := ⟨atTime,unit,some amount,.yes⟩
private def cash (s : Schedule) (id : String) (atTime amount : Nat) : Position :=
  ⟨s.scope,id,.asset (.ordinary (measure atTime amount)),.yes⟩
private def outflowId := "Überlassung C5"
private def loss (s : Schedule) (endAt : Nat) : LossReview :=
  ⟨s.scope,outflowId,360,365,.yes,⟨.yes,.no,.no,.no,.yes,.no,.no⟩,
    measure 365 160,.yes,some ⟨s.scope,endRecord.docket,endAt,230,.yes⟩⟩
private def ledger (s : Schedule) (endAt holding : Nat) : Ledger :=
  ⟨s.scope,"Endbestand G6",
    [cash s "Guthaben Anschaffungsrücklage" endAt holding,⟨s.scope,"Darlehen Z3",.debt (measure endAt 65),.yes⟩],.yes⟩
private def debtor (s : Schedule) (endAt holding : Nat) : GainFile :=
  ⟨s,⟨s.scope,"Anfangsbestand C1",[cash s "Barvermögen" 100 50],.yes⟩,[],.yes,
    ledger s endAt holding,[loss s endAt],.yes,none⟩
private def creditor (s : Schedule) (endAt : Nat) : GainFile :=
  ⟨s,⟨s.scope,"Anfangsbestand V5",[cash s "Barvermögen" 100 40],.yes⟩,[],.yes,
    ⟨s.scope,"Endbestand B3",[cash s "Guthaben" endAt 65],.yes⟩,[],.yes,none⟩
private def owes : ClaimReview := ⟨"Ausgleich G7",debtor (schedule family.first) 460 100,
  creditor (schedule family.second) 460,.terminationWhileBothLiving ⟨endRecord,.yes⟩,.clearCasesOnly⟩
private def third := "P. König"
private def gift : Conveyance :=
  ⟨family,owes.id,outflowId,family.first,third,"Goldbarren Z7",.known 360,.known 365,.yes,.yes,.gift .yes⟩
private def claim : ClaimAgainstThird := ⟨.basic owes,gift,.fromClosingLedger⟩
private def legalValuation : EnrichmentValue := ⟨outflowId,third,gift.benefit,unit,some (mkRat 20 1),.yes,none⟩
private def knownIntent : Knowledge := ⟨outflowId,third,360,.yes⟩
private def alt (knows : Knowledge) : ClaimAgainstThird := {claim with
  act.kind := .other .yes knows
  basis := .basic {owes with debtor.loss := [{loss (schedule family.first) 460 with conduct.unremuneratedGift := .no}]}}
private def early (person : String) : Schedule := {schedule person with cutoff := .divorceProceeding 398 .yes}
private def prior : ClaimAgainstThird := {claim with
  basis := .basic {owes with debtor := debtor (early family.first) 398 86,creditor := creditor (early family.second) 398}}
private def estate : IntestateSuccession.Context :=
  ⟨"Nachlassakte T3","Erbfall R3",family.first,"Konkreter Nachlass S29",460,810,.yes,.yes,.yes⟩
private def death : DeathContext := ⟨regime,endRecord,estate,family.first,family.second,.yes,.yes⟩
private def survivor (heir legacy : Evidence) : ClaimAgainstThird :=
  {claim with basis := .basic {owes with route := .deathOfDebtor death ⟨family,estate.estate,family.second,heir,legacy⟩}}
private def waiting : RenunciationDelay := ⟨owes.id,estate.estate,family.second,.inheritance,.yes⟩
private def row (rows : List (Branch String)) (id : String) (time : Tick) : Bool :=
  rows.any (fun r => r.id == id && r.eventAt == some time && r.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem available_net_not_the_accounting_addition_determines_the_shortfall :
    owes.availableNet = some 35 ∧ owes.addedBack = some 160 ∧
    owes.payable = some (mkRat 60 1) ∧ (claim.net.deficit claim.basis).2 = some (mkRat 25 1) ∧
    claim.qualified.established ∧
    ({claim with basis := .basic {owes with debtor := debtor (schedule family.first) 460 260}}.qualified).established false ∧
    openGuard ({claim with net := .unknown}.qualified) := by
  decide

theorem a_completed_gift_and_disadvantaging_intent_need_the_correct_people_and_case :
    row claim.rules "wertersatzanspruch-gegen-beschenkten-dritten" 460 ∧
    ({claim with act.obtained := ⟨.no,none⟩}.qualified).established false ∧
    ({claim with act.claim := "Forderung aus einer anderen Ehe"}.qualified).established false ∧
    ({claim with act.third := family.second}.qualified).established false ∧
    ({claim with act.intendedToDisadvantageThisCreditor := .no}.qualified).established false ∧
    openGuard ({claim with act.intendedToDisadvantageThisCreditor := .unknown}.qualified) := by
  decide

theorem an_other_act_uses_actual_knowledge_when_made_and_not_later_or_of_another_person :
    (alt knownIntent).qualified.established ∧
    row (alt knownIntent).rules "wertersatzanspruch-gegen-dritten-bei-anderer-rechtshandlung" 460 ∧
    !row (alt knownIntent).rules "wertersatzanspruch-gegen-beschenkten-dritten" 460 ∧
    (alt {knownIntent with checkedAt := 365}).qualified.established false ∧
    (alt {knownIntent with observer := "Andere Person"}).qualified.established false ∧
    (alt {knownIntent with knewTheDebtorsDisadvantagingIntentAtThatTime := .no}).qualified.established false ∧
    openGuard (alt {knownIntent with knewTheDebtorsDisadvantagingIntentAtThatTime := .unknown}).qualified := by
  decide

theorem the_special_claim_calculation_is_distinct_from_the_net_inventory_at_actual_termination :
    let later := {prior with net := .separateEndLedger owes.debtor.closing .yes}
    prior.basis.amount = some (mkRat 53 1) ∧
    openGuard prior.qualified ∧
    later.qualified.established ∧
    (later.net.deficit later.basis).2 = some (mkRat 18 1) ∧
    ({prior with net := .separateEndLedger prior.basis.review.debtor.closing .yes}.qualified).established false := by
  decide

theorem compensation_lets_a_bound_legal_resolution_supply_otherwise_open_extent_and_checks_upper_bounds :
    let large := {legalValuation with amount := some (mkRat 85 1)}
    let coherent := {large with combinedLegalLimit := some ⟨mkRat 25 1,.yes⟩}
    let excessive := {large with combinedLegalLimit := some ⟨mkRat 62 1,.yes⟩}
    (legalValuation.compensation claim).2 = some (mkRat 20 1) ∧
    openGuard (large.compensation claim).1 ∧
    (coherent.compensation claim).2 = some (mkRat 25 1) ∧
    (excessive.compensation claim).1.established false ∧
    (excessive.compensation claim).2 = none ∧
    ({coherent with third := "Fremde Person"}.compensation claim).1.established false ∧
    row claim.rules "zahlung-durch-herausgabe-des-erlangten-abwendbar" 460 := by
  decide

theorem the_two_debtors_cannot_be_required_to_pay_the_same_already_satisfied_portion_twice :
    let payment : MultipleObligors.Satisfaction :=
      ⟨claim.subject,"Tilgung des gemeinsamen Betrags P2",family.second,family.first,
        ⟨"Leistung auf den ganzen gemeinsamen Teil",557,.yes⟩,.found 557,.performance,.whole,.yes⟩
    (claim.jointDebt legalValuation).any (fun o =>
      (payment.forOther o third 600).supported &&
      (MultipleObligors.Dossier.outstanding ⟨o,600,[payment],.yes,.found 20,unit,.yes,none⟩).established false) ∧
    row claim.rules "ausgleichspflichtiger-und-dritter-sind-gesamtschuldner" 460 ∧
    owes.payable = some (mkRat 60 1) := by
  decide

theorem while_renunciation_is_pending_the_limit_warning_is_conditional_and_kind_specific :
    let waitingForInheritance := survivor .yes .no
    let waitingForLegacy := survivor .no .yes
    let eligible := survivor .no .no
    (waiting.noSuspension waitingForInheritance).established false ∧
    (waiting.conditional waitingForInheritance).established ∧
    row [waiting.conditionalRule waitingForInheritance] "bei-anspruch-nach-ausschlagung-keine-hemmung-durch-erforderliches-warten" 460 ∧
    (waiting.conditional waitingForInheritance).premises.any (·.basis == .interpretation) ∧
    ({waiting with kind := .legacy}.conditional waitingForInheritance).established false ∧
    ({waiting with kind := .legacy}.conditional waitingForLegacy).established ∧
    (waiting.noSuspension eligible).established ∧
    row eligible.rules "verjaehrung-des-drittanspruchs-beginnt-mit-gueterstandsende" 460 ∧
    ({waiting with estate := "Fremder Nachlass"}.conditional waitingForInheritance).established false := by
  decide

#print axioms available_net_not_the_accounting_addition_determines_the_shortfall
#print axioms a_completed_gift_and_disadvantaging_intent_need_the_correct_people_and_case
#print axioms an_other_act_uses_actual_knowledge_when_made_and_not_later_or_of_another_person
#print axioms the_special_claim_calculation_is_distinct_from_the_net_inventory_at_actual_termination
#print axioms compensation_lets_a_bound_legal_resolution_supply_otherwise_open_extent_and_checks_upper_bounds
#print axioms the_two_debtors_cannot_be_required_to_pay_the_same_already_satisfied_portion_twice
#print axioms while_renunciation_is_pending_the_limit_warning_is_conditional_and_kind_specific

end GermanLegalLean.Independent.AccruedGainsAgainstThirdParty
