import GermanLegalLean.Statutes.BGB.TortPropertyDamage

namespace GermanLegalLean.Verification.IndependentTortPropertyDamage

open GermanLegalLean.BGB

open TortFoundations TortSpecialGrounds TortAccountability TortEquitableCompensation
open PerformanceBreach (Occurrence)
open Obligations (Datum)

private def at150 : Tick := 150
private def conducted : Occurrence := ⟨"Tatsächlich geprüfter Eigentumseingriff E35",102,.yes⟩
private def key : IncidentKey :=
  ⟨"Ersatzprüfung P72",conducted.name,"Rudolf Heilmann","Inga Winter","Betroffenes Stück K14"⟩
private def harm : Harm :=
  ⟨key,conducted,⟨"Kausal zugeordneter Schaden S14",108,.yes⟩,.yes,.yes,.yes⟩
private def injury : RightInjury := ⟨key,.property,⟨"Rechtswidrige Schädigung am Stück K14",105,.yes⟩,.yes,.yes,.yes,.yes,.yes⟩
private def ground : TortGround := .right harm injury ⟨key,.right .property,102,.no,.no⟩
private def responsibility : Accountability :=
  ⟨⟨key,102,.no,.no,.no⟩,.disproved .yes,⟨key,102,.found 6,.unknown,.unknown⟩⟩

open TortMultipleDebtors TortPropertyDamage

private def adult := {responsibility with minor.completedYearsOfAge := .found 45}
private def tort : TortGround := .right harm injury ⟨key,.right .property,102,.no,.yes⟩
private def establishedTort : LiabilityPosition := .ordinary tort adult at150
private def item : ThingKey := ⟨.fromHarm harm,"Die entzogene Sache K14",conducted.name,key.responsible⟩
private def taking : TakenThing := ⟨item,conducted,.ordinary tort adult,.yes⟩
private def exposure : ReturnExposure := ⟨item,⟨"Nachweislich zufälliger Untergang Z51",117,.yes⟩,.destruction,
  .yes,.unknown,.yes,.yes,.no⟩
private def unboundEarlierAct := {taking with taking.atTime := 95}
private def sameMark := {exposure with incident.atTime := 102}
private def assessed : ValueDebt := ⟨item,.valueOfTakenThing,establishedTort,.found 7500,"EUR",.found 125,.yes,.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def amountUnknown (a : Datum Nat) : Bool := match a with | .unknown => true | _ => false
private def equalsMark (a : Datum Tick) (expected : Tick) : Bool := match a with | .found tick => tick == expected | _ => false

theorem three_accidental_events_and_the_precisely_established_same_outcome_are_separate :
    (exposure.compensation taking at150).established ∧
    ({exposure with outcome := .otherImpossibility "Rechtlich bestätigte Herausgabeunmöglichkeit"}.compensation taking at150).established ∧
    ({exposure with outcome := .deterioration}.compensation taking at150).established ∧
    ({exposure with wouldHaveOccurredEvenWithoutTaking := .yes}.compensation taking at150).established false ∧
    openIssue ({exposure with wouldHaveOccurredEvenWithoutTaking := .unknown}.compensation taking at150) ∧
    ({exposure with returnWasOwedWhenAccidentOccurred := .no}.compensation taking at150).established false ∧
    ({exposure with incident.atTime := 100}.compensation taking at150).established false ∧
    openIssue (sameMark.compensation taking at150) ∧
    ({sameMark with happenedAfterTakingAtEqualMark := .yes}.compensation taking at150).established := by decide

private def dispute (g : Guard) : Bool := g.premises.any (·.evidence == Evidence.disputed)

theorem the_same_act_cannot_be_independently_dated_twice :
    (taking.established at150 incidentalSource).established ∧
    openIssue (unboundEarlierAct.established at150 incidentalSource) ∧
    dispute (unboundEarlierAct.established at150 incidentalSource) ∧
    openIssue (exposure.compensation unboundEarlierAct at150) := by decide

theorem the_value_reference_date_and_the_amount_have_separate_checks :
    equalsMark (assessed.interestBegins at150) 125 ∧
    equalsMark ({assessed with moneyMeasured := .unknown}.interestBegins at150) 125 ∧
    amountUnknown ({assessed with moneyMeasured := .unknown}.interestPrincipal at150) ∧
    ({assessed with moneyMeasured := .found 0}.interestBasis at150).established false ∧
    ({assessed with underlying.maximum := some ("EUR",.found 0)}.interestBasis at150).established false ∧
    !equalsMark ({assessed with valuationDate := .unknown}.interestBegins at150) 125 ∧
    (assessed.statutoryRate at150 .no).established ∧
    (assessed.statutoryRate at150 .yes).established false := by decide

private def expense : TortExpense := ⟨item,⟨"Sicherung des konkreten Gegenstands E62",119,.yes⟩,.yes,.yes,.yes⟩
private def right : CorrespondingExpenseRight :=
  ⟨item,expense.spent.name,at150,"Befugnis wegen der belegten notwendigen Erhaltung",.yes,.yes⟩

theorem expense_requires_this_thing_this_spending_and_the_return_duty :
    (expense.correspondingRight taking right at150).established ∧
    ({expense with wasObligedToReturnWhenMakingTheExpense := .no}.correspondingRight taking right at150).established false ∧
    openIssue (expense.correspondingRight taking {right with spendingEvent := "Andere Ausgabe"} at150) ∧
    openIssue (expense.correspondingRight taking {right with wouldApplyToAPossessorAgainstAnOwner := .unknown} at150) ∧
    (expense.correspondingRight taking {right with extendsToThisParticularInjuredParty := .no} at150).established false := by decide

private def actualPhysicalChange : Occurrence := ⟨"Tatsächliche Beschädigung Z11 durch gelöste Last",105,.yes⟩
private def damagedItem : ThingKey := {item with relevantAct := actualPhysicalChange.name}
private def recoverRepairCosts : ReplacementDebt :=
  ⟨damagedItem,.independentlyAssessed establishedTort actualPhysicalChange .yes,.damage,.found 7500,"EUR",.yes⟩
private def holder : PossessionAtLoss := ⟨damagedItem,"Damals Besitzer Lars Döll",actualPhysicalChange,.yes,.yes⟩
private def paid : ReplacementPayment :=
  ⟨damagedItem,⟨"Ersatzleistung nach bestätigter Reparaturposition",142,.yes⟩,holder.possessor,item.debtor,3000,"EUR",.yes⟩
private def compensation : ReplacementAssessment := ⟨recoverRepairCosts,holder,paid,[],.yes⟩
private def noSeparateLossOfValue := {assessed with kind := .lossOfValueOfDamagedThing, genuineValueCompensationWasAssessed := .no}
private def mismatchedActTime := {compensation with former.relevantAct.atTime := 102}

theorem reparations_without_value_loss_can_discharge_against_the_actual_former_possessor :
    (noSeparateLossOfValue.interestBasis at150).established false ∧
    (compensation.discharges at150).established ∧
    equalsMark (compensation.dischargeAmount at150) 3000 ∧
    (compensation.debt.applies at150).established ∧
    openIssue (mismatchedActTime.discharges at150) ∧ dispute (mismatchedActTime.discharges at150) ∧
    ({compensation with payment.payment.established := .no}.discharges at150).established false ∧
    ({compensation with payment.payee := "Nur heutige Besitzerin"}.discharges at150).established false := by decide

private def unknownToPayer : ThirdPartyRight :=
  ⟨damagedItem,paid.payment.name,105,"Eigentümerin Viora Lange","Eigentumsposition",.yes,.no,.no⟩
private def knownToPayer : ThirdPartyRight :=
  ⟨damagedItem,paid.payment.name,105,"Pfandgläubiger Eliot Gass","Pfandrecht Position 25",.yes,.yes,.no⟩
private def duplicatedTitle := {knownToPayer with payerKnewAtPayment := .no}

theorem exceptions_for_third_party_rights_are_checked_separately_and_never_default_to_clearance :
    ({compensation with rights := [unknownToPayer]}.discharges at150).established ∧
    ({compensation with rights := [unknownToPayer,knownToPayer]}.discharges at150).established false ∧
    ({compensation with rights := [{unknownToPayer with payerUnawareBecauseOfGrossNegligence := .yes}]}.discharges at150).established false ∧
    openIssue ({compensation with rights := [unknownToPayer], allRelevantThirdPartyRightsExamined := .unknown}.discharges at150) ∧
    dispute ({compensation with rights := [knownToPayer,duplicatedTitle]}.discharges at150) := by decide

private def laterRight := {knownToPayer with assessedAtDeprivationOrDamage := 139}
private def atDamageNotExisting := {knownToPayer with existedForTheConcreteThing := .no}

theorem a_later_title_does_not_block_discharging_an_exhaustively_reviewed_original_position :
    ({compensation with rights := [atDamageNotExisting]}.discharges at150).established ∧
    ({compensation with rights := [atDamageNotExisting,laterRight]}.discharges at150).established ∧
    openIssue ({compensation with rights := [laterRight], allRelevantThirdPartyRightsExamined := .unknown}.discharges at150) := by decide

#print axioms a_later_title_does_not_block_discharging_an_exhaustively_reviewed_original_position
#print axioms three_accidental_events_and_the_precisely_established_same_outcome_are_separate
#print axioms the_same_act_cannot_be_independently_dated_twice
#print axioms the_value_reference_date_and_the_amount_have_separate_checks
#print axioms expense_requires_this_thing_this_spending_and_the_return_duty
#print axioms reparations_without_value_loss_can_discharge_against_the_actual_former_possessor
#print axioms exceptions_for_third_party_rights_are_checked_separately_and_never_default_to_clearance

end GermanLegalLean.Verification.IndependentTortPropertyDamage
