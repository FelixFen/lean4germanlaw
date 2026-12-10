import GermanLegalLean.Statutes.BGB.SuretyScopeAndDefences

namespace GermanLegalLean.BGB.IndependentSurety

open SuretyAgreement SuretyScopeAndDefences
open PerformanceBreach (Occurrence)
open LeaseNoticeEvidence (Access)

set_option maxRecDepth 23000
set_option maxHeartbeats 30000000

private def happened (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def secured : PrincipalKey := ⟨"Gekündigtes Darlehen 7X","Darlehensvertrag V26","Kreditgeberin Nord","Luis Adler"⟩
private def first : SuretyKey := ⟨"Bürgschaftsurkunde D58","Clara Geist",secured⟩
private def undertaking (key : SuretyKey := first) : Undertaking :=
  { key := key
    madeTo := key.forDebt.creditor
    accepted := happened ("Annahme der Bürgschaft von " ++ key.surety) 20
    atUndertaking := .existing .yes
    sameVersionAppliesToThisRelationship := .yes
    mutualAssentToCoverDebtAsSurety := .yes
    otherValidityRequirements := .yes }
private def delivered (document recipient : String) (sent received : Tick) : Access :=
  .assessed ⟨document,recipient,⟨sent,received,.yes,.yes⟩,.yes⟩
private def paper : Medium := .paper {actualDocument := .yes,handwrittenNameSignature := .yes}
private def document (key : SuretyKey := first) (mode : Medium := paper) : Declaration :=
  let id := "Erklärung D15 von " ++ key.surety
  { key := key
    issuer := key.surety
    recipient := key.forDebt.creditor
    issued := happened id 14
    access := some (delivered id key.forDebt.creditor 14 18)
    form := mode
    thisIsTheOperativeDeclaration := .yes }
private def review (key : SuretyKey := first) : Review := ⟨undertaking key,document key,.unknown⟩
private def note := document first (.electronic .yes)
private def dischargedCents : CurePayment :=
  { key := first
    paidBy := first.surety
    receivedBy := secured.creditor
    payment := happened "Erfüllung einer Hauptschuldposition" 41
    principalDischargedCents := .found 20000
    fulfillsExactlyThisPrincipalObligation := .yes }
private def privateSurety : CommercialCharacter := .nonCommercial .yes
private def otherInstrument : SuretyKey := ⟨"Anderes Sicherungsinstrument FK11",first.surety,secured⟩
private def sameDocumentCosurety : SuretyKey := {first with surety := "Peter Zahn"}
private def differentCosurety : SuretyKey := {sameDocumentCosurety with contract := "Separater Bürgschaftsvertrag VP3"}
private def foreignCosurety : SuretyKey := {differentCosurety with forDebt.obligation := "Andere Auszahlung C51"}

private def entry (id : String) (time : Tick) (kind : ComponentKind) (cents : Nat) : Component :=
  ⟨secured,id,happened ("Entstehung " ++ id) time,kind,.found cents,.yes,.yes⟩
private def principalBalance := entry "Noch offene Hauptleistung" 23 .principalBalance 60000
private def defaultLoss := entry "Belegter Schuldnerverzug" 39 .causedByDebtorDefault 7000
private def newExtension := entry "Erhöhung durch den Hauptschuldner" 34 (.debtorsLaterAgreement secured.debtor .yes .unknown) 50000
private def legalCost := entry "Erstattungsfähige Rechtsverfolgungskosten des Gläubigers" 45 .legalRecoveryCost 9000
private def ledger : LiabilityLedger :=
  ⟨first,60,.yes,[principalBalance,defaultLoss,newExtension,legalCost],.yes,.unlimitedInThisCalculation .yes⟩
private def voluntaryWaiver : Defence := ⟨secured,60,"Verjährungseinrede",.ordinary .yes,.yes⟩
private def benefit : Defence :=
  ⟨secured,60,"Allein die Haftungsbegrenzung der Erbin",.heirsLimitedLiability (happened "Tod des konkreten Hauptschuldners" 44) .yes,.no⟩
private def shared (second : SuretyKey) : SharedLiability :=
  ⟨first,second,"Derselbe offene Darlehensteil",.found 68000,.found 44000,.yes⟩
private def avoidance : AvoidanceRight := ⟨secured,secured.debtor,secured.relation,60,.yes⟩

private def offsetClaims : SetOff.Claims := ⟨
  ⟨secured.obligation,"Darlegung der Kreditrückzahlung","Euro",secured.debtor,secured.creditor⟩,
  ⟨"Fälliger Erstattungsanspruch des Hauptschuldners","Erstattung","Euro",secured.creditor,secured.debtor⟩⟩
private def offsetPosition : SetOff.Position := ⟨offsetClaims,60,.yes,.yes,.yes,.yes,.yes,.no,.no,.yes⟩
private def offsetAmount : SetOff.Amounts := ⟨offsetClaims,60,"Cent",.found 68000,.found 26000,.yes,.unknown⟩
private def offsetFacts : SetOff.Facts := ⟨"Aufrechnung K45","Aufrechenbarkeit zum Stichtag",offsetPosition,60,.yes,none,none,some offsetAmount⟩
private def offset : CreditorSetoff :=
  {reviewed := offsetFacts,debtorCounterclaimCurrentlyDue := .yes,amountsCoverTheSameMonetaryPart := .yes}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem undertaking_and_demand_on_a_principal_debt_are_separate :
    ((undertaking first).obligation 60).established ∧
    (({undertaking first with atUndertaking := .future .yes}).futureOrConditional 60).established ∧
    (({undertaking first with atUndertaking := .conditional "Erteilung der Betriebsgenehmigung" .yes}).futureOrConditional 60).established ∧
    (({undertaking first with madeTo := secured.debtor}).obligation 60).established false ∧
    openGuard (({undertaking first with atUndertaking := .unknown}).obligation 60) := by decide

theorem commercial_form_exception_requires_the_actual_surety_transaction :
    (validWithoutCure (undertaking first) (document first) .unknown 60).established ∧
    (electronicBar (undertaking first) note privateSurety 60).established ∧
    (validWithoutCure (undertaking first) note privateSurety 60).established false ∧
    (validWithoutCure (undertaking first) note (.commercial first .yes) 60).established ∧
    openGuard (validWithoutCure (undertaking first) note (.commercial otherInstrument .yes) 60) ∧
    openGuard (validWithoutCure (undertaking first) note .unknown 60) := by decide

theorem payment_by_the_surety_after_undertaking_cures_only_the_paid_part :
    (dischargedCents.extent (undertaking first) note privateSurety 60).2 = some 20000 ∧
    (dischargedCents.extent (undertaking first) note privateSurety 40).2 = none ∧
    ({dischargedCents with paidBy := secured.debtor}.extent (undertaking first) note privateSurety 60).2 = none ∧
    ({dischargedCents with key := otherInstrument}.extent (undertaking first) note privateSurety 60).2 = none ∧
    (dischargedCents.extent (undertaking first) (document first) privateSurety 60).2 = none := by decide

theorem legal_default_expenses_count_but_a_new_deal_does_not_expand_the_guarantee :
    (ledger.amount (review first) 60).2 = some 76000 ∧
    ({ledger with limits := .agreedCeiling (.found 67000) .yes}.amount (review first) 60).2 = some 67000 ∧
    (newExtension.additionExcluded (review first) 60).established ∧
    ({ledger with items := [principalBalance,defaultLoss,newExtension,{legalCost with legallyOwedAndOutstandingAtValuation := .no}]}.amount (review first) 60).2 = none ∧
    hasDispute (({ledger with items := [principalBalance,principalBalance]}.amount (review first) 60).1) := by decide

theorem ordinary_defence_survives_debtor_waiver_but_heir_only_benefit_stays_out :
    (voluntaryWaiver.available (review first) 60).established ∧
    (voluntaryWaiver.survivesDebtorWaiver (review first) 60).established ∧
    (benefit.excludedInheritanceBenefit (review first) 60).established ∧
    (benefit.available (review first) 60).established false ∧
    ({voluntaryWaiver with debt := foreignCosurety.forDebt}.available (review first) 60).established false := by decide

theorem cosureties_need_the_same_debt_and_the_same_legally_covered_part :
    ((shared differentCosurety).overlap (review first) (review differentCosurety) 60).2 = some 44000 ∧
    ((shared sameDocumentCosurety).overlap (review first) (review sameDocumentCosurety) 60).2 = some 44000 ∧
    ((shared foreignCosurety).overlap (review first) (review foreignCosurety) 60).2 = none ∧
    (({shared differentCosurety with sameUnderlyingCoveredPart := .unknown}).overlap (review first) (review differentCosurety) 60).2 = none := by decide

theorem current_avoidance_is_separate_from_other_transactions_and_later_exercise :
    (avoidance.withholds (review first) 60).established ∧
    ({avoidance with bearer := first.surety}.withholds (review first) 60).established false ∧
    ({avoidance with toAvoid := "Unabhängige Kaufvereinbarung"}.withholds (review first) 60).established false ∧
    openGuard ({avoidance with principalDebtorCanStillAvoidThisTransaction := .unknown}.withholds (review first) 60) := by decide

theorem declaration_and_bound_access_must_agree_on_when_it_was_issued :
    let original := document first
    let wrongDate := {original with access := some (delivered original.issued.name secured.creditor 16 18)}
    let foreignAccess := {original with access := some (delivered "Fremde Erklärung" secured.creditor 16 18)}
    hasDispute (validWithoutCure (undertaking first) wrongDate privateSurety 60) ∧
    openGuard (validWithoutCure (undertaking first) foreignAccess privateSurety 60) ∧
    (validWithoutCure (undertaking first) original privateSurety 60).established := by decide

theorem authorized_receipt_and_independently_proved_same_mark_payment_are_valid :
    let collectingAgent := {dischargedCents with receivedBy := "Rechtlich empfangsbevollmächtigte Zahlstelle"}
    let sameMark := {dischargedCents with payment.atTime := (undertaking first).accepted.atTime}
    openGuard ((collectingAgent.extent (undertaking first) note privateSurety 60).1) ∧
    ({collectingAgent with authorizedToReceiveForCreditor := .yes}.extent (undertaking first) note privateSurety 60).2 = some 20000 ∧
    ({collectingAgent with authorizedToReceiveForCreditor := .no}.extent (undertaking first) note privateSurety 60).2 = none ∧
    openGuard ((sameMark.extent (undertaking first) note privateSurety 60).1) ∧
    ({sameMark with paidAfterUndertakingAtSameTime := .yes}.extent (undertaking first) note privateSurety 60).2 = some 20000 := by decide

theorem later_agreement_at_the_same_mark_needs_an_explicit_sequence :
    let tied := {newExtension with event.atTime := (undertaking first).accepted.atTime}
    openGuard (tied.additionExcluded (review first) 60) ∧
    ({tied with kind := .debtorsLaterAgreement secured.debtor .yes .yes}.additionExcluded (review first) 60).established ∧
    hasDispute ({tied with event.name := (undertaking first).accepted.name}.additionExcluded (review first) 60) := by decide

private def foreignOffsetClaims : SetOff.Claims := {offsetClaims with passive.creditor := first.surety}

theorem setoff_requires_reciprocal_due_claim_and_preserves_qualitative_and_quantitative_levels :
    (offset.available (review first) 60).established ∧
    (offset.protectedExtent ledger (review first) 60).2 = some 26000 ∧
    (offset.protectedExtent {ledger with limits := .agreedCeiling (.found 15000) .yes} (review first) 60).2 = some 15000 ∧
    ({offset with reviewed.amounts := none}.available (review first) 60).established ∧
    openGuard (({offset with reviewed.amounts := none}.protectedExtent ledger (review first) 60).1) ∧
    ({offset with amountsCoverTheSameMonetaryPart := .unknown}.available (review first) 60).established ∧
    openGuard (({offset with amountsCoverTheSameMonetaryPart := .unknown}.protectedExtent ledger (review first) 60).1) ∧
    (({offset with amountsCoverTheSameMonetaryPart := .no}.protectedExtent ledger (review first) 60).1).established false ∧
    ({offset with reviewed.current.claims := foreignOffsetClaims}.available (review first) 60).established false ∧
    ({offset with debtorCounterclaimCurrentlyDue := .no}.available (review first) 60).established false ∧
    openGuard ({offset with debtorCounterclaimCurrentlyDue := .unknown}.available (review first) 60) := by decide

#print axioms undertaking_and_demand_on_a_principal_debt_are_separate
#print axioms commercial_form_exception_requires_the_actual_surety_transaction
#print axioms payment_by_the_surety_after_undertaking_cures_only_the_paid_part
#print axioms legal_default_expenses_count_but_a_new_deal_does_not_expand_the_guarantee
#print axioms ordinary_defence_survives_debtor_waiver_but_heir_only_benefit_stays_out
#print axioms cosureties_need_the_same_debt_and_the_same_legally_covered_part
#print axioms current_avoidance_is_separate_from_other_transactions_and_later_exercise
#print axioms declaration_and_bound_access_must_agree_on_when_it_was_issued
#print axioms authorized_receipt_and_independently_proved_same_mark_payment_are_valid
#print axioms later_agreement_at_the_same_mark_needs_an_explicit_sequence
#print axioms setoff_requires_reciprocal_due_claim_and_preserves_qualitative_and_quantitative_levels

end GermanLegalLean.BGB.IndependentSurety
