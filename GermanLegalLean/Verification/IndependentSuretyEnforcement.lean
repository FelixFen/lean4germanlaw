import GermanLegalLean.Statutes.BGB.SuretyEnforcement
import GermanLegalLean.Statutes.BGB.SuretyRecourse

namespace GermanLegalLean.Verification.IndependentSuretyEnforcement

open GermanLegalLean.BGB

open SuretyAgreement SuretyScopeAndDefences SuretyEnforcement SuretyRecourse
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
private def review (key : SuretyKey := first) : Review := ⟨undertaking key,document key,.nonCommercial .yes⟩
private def note := document first (.electronic .yes)
private def dischargedCents : CurePayment :=
  { key := first
    paidBy := first.surety
    receivedBy := secured.creditor
    payment := happened "Erfüllung einer Hauptschuldposition" 41
    principalDischargedCents := .found 20000
    fulfillsExactlyThisPrincipalObligation := .yes }
private def privateSurety : CommercialCharacter := .nonCommercial .yes
private def liveLedger (asOf : Tick) : LiabilityLedger :=
  ⟨first,asOf,.yes,[⟨secured,"Offener Rückzahlungsbetrag",happened "Entstehung des offenen Rückzahlungsbetrags" 23,
    .principalBalance,.found 100000,.yes,.yes⟩],.yes,.unlimitedInThisCalculation .yes⟩
private def statutoryLocations (asOf : Tick) : Locations :=
  ⟨secured,asOf,.found "Wohnsitz S24" .yes,.found "Niederlassung R72" .yes,.unknown⟩
private def requiredHome : Target := .movablePropertyAt "Wohnsitz S24"
private def requiredBranch : Target := .movablePropertyAt "Niederlassung R72"
private def attempt (id : String) (whereTo : Target) (time : Tick) (failed : Evidence := .yes) : Attempt :=
  ⟨secured,whereTo,happened id time,.yes,failed⟩
private def atHome := attempt "Vollstreckungsversuch Q63" requiredHome 88
private def atBranch := attempt "Vollstreckungsversuch D46" requiredBranch 94
private def noSecurity : SecurityFile := ⟨[],.yes,.yes⟩
private def beforeExecution (asOf : Tick) : BenefitFacts :=
  { review := review first
    liability := liveLedger asOf
    asOf := asOf
    performance := .money .yes (statutoryLocations asOf)
    execution := ⟨[],.yes⟩
    security := noSecurity
    waiver := .absent .yes
    relocation := .absentOrNotSubstantial .yes
    insolvency := .noneOperative .yes
    prospects := ⟨secured,asOf,.no⟩ }
private def failedInBoth := {beforeExecution 120 with execution.entries := [atHome,atBranch]}
private def inInsolvency := {beforeExecution 120 with insolvency := .opened secured.debtor "Insolvenzeröffnung I22" (happened "Beschluss I22" 81) .yes}
private def additional : PrincipalKey := ⟨"Weitere Kreditforderung K89","Anderes Darlehen C7",secured.creditor,secured.debtor⟩
private def pledged : MovableSecurity :=
  ⟨secured,secured.debtor,"Verpfändete Maschine S57",.pledge,120,.yes,.yes,.yes,
    .found 100000,.found 42500,.noneSecured .yes⟩
private def collateral (asset : MovableSecurity) : SecurityFile := ⟨[asset],.yes,.yes⟩
private def raised : RaisedBenefit := ⟨first,happened "Tatsächliche Erhebung der Einrede F6" 80,.yes,.yes,beforeExecution 80⟩
private def sameSecurityBoth (value : Nat) : MovableSecurity :=
  {pledged with realisableValueCents := .found value,other := .secured additional (.found 25000) .yes}
private def narrowLedger : LiabilityLedger := {liveLedger 120 with limits := .agreedCeiling (.found 54000) .yes}
private def timelyPay : PaymentTransition :=
  { consideration := dischargedCents
    coverageAtPayment := liveLedger dischargedCents.payment.atTime
    outstandingImmediatelyBefore := .found 100000
    valueAtPaymentIsCompleteForThisDebt := .yes
    actuallyPaidUnderThisGuaranteeCents := .found 20000
    paymentPortionLegallyAllocatedToThisSuretyship := .yes }
private def enforcement : AssertionOfAssignedClaim :=
  ⟨first,timelyPay.consideration.payment.name,first.surety,happened "Geltendmachung des übergegangenen Anspruchs C54" 57,
    .found 18000,.no,.unknown⟩
private def principalObjection : PrincipalDefenceAfterTransfer := ⟨first,120,secured.debtor,first.surety,"Eigenständiges Verhältnis H90",.yes⟩
private def isOpen (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem money_enforcement_requires_both_distinct_legal_places :
    ((statutoryLocations 120).required (review first) 120).2 = some ["Wohnsitz S24","Niederlassung R72"] ∧
    (({statutoryLocations 120 with business := .found "Wohnsitz S24" .yes}).required (review first) 120).2 = some ["Wohnsitz S24"] ∧
    (({statutoryLocations 120 with residence := .absent .yes,business := .absent .yes,stay := .found "Aufenthalt M4" .yes}).required (review first) 120).2 = some ["Aufenthalt M4"] ∧
    (({statutoryLocations 120 with residence := .unknown}).required (review first) 120).2 = none ∧
    ({failedInBoth with execution.entries := [atHome]}.unsuccessful).established false ∧ failedInBoth.unsuccessful.established := by decide

/-- Zwei entgegengesetzte Befunde zum gleichen Ereignis lassen dessen rechtliche Erschöpfung streitig. -/
theorem opposite_outcomes_for_one_attempt_leave_exact_exhaustion_open :
    let conflictingLog := {failedInBoth with execution.entries := [atHome,{atHome with actuallyFailedForThisOutstandingDebt := .no},atBranch]}
    isOpen conflictingLog.unsuccessful ∧ hasDispute conflictingLog.unsuccessful ∧
    isOpen conflictingLog.fullDefence := by decide

theorem discordant_dates_for_one_attempt_are_distinct_from_a_separate_legally_sufficient_attempt :
    let datedTwice := {atHome with attempt.atTime := 128}
    let secondActual := attempt "Ein davon getrennter tatsächlicher Versuch" requiredHome 99
    let impossible := {failedInBoth with execution.entries := [atHome,datedTwice,atBranch]}
    isOpen impossible.unsuccessful ∧ hasDispute impossible.unsuccessful ∧
    ({impossible with execution.entries := [atHome,datedTwice,atBranch,secondActual]}.unsuccessful).established := by decide

theorem prior_action_defence_and_its_suspension_need_distinct_facts :
    (beforeExecution 120).fullDefence.established ∧
    isOpen ({beforeExecution 120 with execution.completeForConcreteTargetsByReview := .unknown}.fullDefence) ∧
    (raised.suspendsAt (beforeExecution 120)).established ∧
    ({raised with legallyRaisedForTheExactClaim := .no}.suspendsAt (beforeExecution 120)).established false ∧
    (raised.suspendsAt failedInBoth).established false := by decide

theorem a_relocation_or_waiver_or_commercial_role_excludes_the_benefit_independently :
    let ordinary := beforeExecution 120
    let old := ChangeOfLocation.moved secured .residence "Ausgangsort J40" "Zuzugsort G53" (happened "Ortswechsel K21" 16) .yes
    let new := ChangeOfLocation.moved secured .residence "Ausgangsort J40" "Zuzugsort G53" (happened "Ortswechsel K22" 28) .yes
    ({ordinary with relocation := old}.fullDefence).established ∧
    ({ordinary with relocation := new}.fullDefence).established false ∧
    ({ordinary with waiver := .principalDebtorClause first (happened "Wirksamer Verzicht der Bürgin" 34) .yes}.fullDefence).established false ∧
    ({ordinary with review.commercial := .commercial first .yes}.fullDefence).established false := by decide

theorem statutory_reexception_uses_realizable_security_and_keeps_other_exclusions :
    inInsolvency.fullDefence.established false ∧
    ({inInsolvency with security := collateral pledged}.retainedDefence).2 = some 42500 ∧
    ({inInsolvency with security := collateral (sameSecurityBoth 125000),liability := narrowLedger}.retainedDefence).2 = some 54000 ∧
    ({inInsolvency with security := collateral (sameSecurityBoth 124999),liability := narrowLedger}.retainedDefence).2 = none ∧
    ({inInsolvency with security := collateral pledged,waiver := .waived first (happened "Verzicht Q73" 61) .yes}.retainedDefence).1.established false ∧
    ({beforeExecution 120 with security := collateral pledged,prospects.expectedNotToSatisfyThisCreditor := .yes}.retainedDefence).2 = some 42500 := by decide

theorem the_court_security_must_be_sought_when_the_applicable_security_rule_is_met :
    ({failedInBoth with security := collateral pledged}.unsuccessful).established false ∧
    ({failedInBoth with security := collateral pledged, execution.entries := [atHome,atBranch,attempt "Verwertung der Sicherheit V69" (.securedItem pledged.asset) 105]}.unsuccessful).established ∧
    ({failedInBoth with security := collateral (sameSecurityBoth 124999)}.unsuccessful).established := by decide

theorem actual_payment_part_transfers_claim_and_form_defect_can_be_cured_by_it :
    (timelyPay.transfers (review first) 120).2 = some 20000 ∧
    (timelyPay.transfers {review first with declaration := note} 120).2 = some 20000 ∧
    (timelyPay.transfers (review first) 40).2 = none ∧
    ({timelyPay with consideration.paidBy := secured.debtor}.transfers (review first) 120).2 = none ∧
    hasDispute (({timelyPay with outstandingImmediatelyBefore := .found 10000}.transfers (review first) 120).1) := by decide

/-- Der bloße Rollenbezeichner einer Person reicht nicht für die rechtliche Zuordnung der Leistung zur eigenen Bürgschaft. -/
theorem paid_portion_outside_the_guarantee_is_not_added_to_the_statutory_transfer :
    let largerPayment := {timelyPay with
      coverageAtPayment.limits := .agreedCeiling (.found 54000) .yes
      consideration.principalDischargedCents := .found 73000 }
    (largerPayment.coverageAtPayment.amount (review first) 41).2 = some 54000 ∧
    hasDispute (({largerPayment with actuallyPaidUnderThisGuaranteeCents := .found 73000}.transfers (review first) 120).1) ∧
    ({largerPayment with actuallyPaidUnderThisGuaranteeCents := .found 54000}.transfers (review first) 120).2 = some 54000 ∧
    isOpen (({largerPayment with paymentPortionLegallyAllocatedToThisSuretyship := .unknown}.transfers (review first) 120).1) := by decide

theorem enforcement_of_the_assigned_part_and_the_principal_debtors_own_defence_are_separate :
    (enforcement.allowedWithoutPrejudice timelyPay (review first) 120).established ∧
    ({enforcement with enforcementWouldPrejudiceOriginalCreditor := .yes}.allowedWithoutPrejudice timelyPay (review first) 120).established false ∧
    (timelyPay.transfers (review first) 120).2 = some 20000 ∧
    (principalObjection.retained timelyPay (review first) 120).established ∧
    ({principalObjection with surety := "Fremder Sicherungsgeber"}.retained timelyPay (review first) 120).established false := by decide

private def secondSurety := {first with contract := "Bürgschaft D4",surety := "Björn Stahl"}
private def common : SharedLiability :=
  ⟨first,secondSurety,"Genau der gemeinsame Kapitalteil M10",.found 54000,.found 36000,.yes⟩
private def jointRelation : MultipleObligors.JointDebt :=
  ⟨secured.obligation,secured.creditor,[first.surety,secondSurety.surety],common.part,
    happened "Zweite gesonderte Bürgschaft wird wirksam" 44,120,.yes,.yes,.yes,.yes⟩
private def contribution : CosuretyContribution :=
  let relation := JointDebtorContribution.RelationRef.of jointRelation
  let settlementTime := happened "Tatsächliche Zahlung auf den gemeinsamen Teil" 72
  ⟨common,
    ⟨jointRelation,
      ⟨relation,first.surety,secured.creditor,settlementTime,.ordinaryPerformance,.found ⟨45000,"Cent"⟩,.independent .yes .yes,.yes⟩,
      ⟨relation,settlementTime.name,first.surety,secondSurety.surety,72,.found ⟨23500,"Cent"⟩,.yes⟩⟩,
    .yes⟩

theorem recourse_against_a_cosurety_is_limited_to_the_jointly_covered_paid_part :
    (contribution.amount (review first) (review secondSurety) 120).2 = some 23500 ∧
    isOpen (({contribution with paymentLinkedToSameCoveredPart := .unknown}.amount (review first) (review secondSurety) 120).1) ∧
    (({contribution with common.part := "Nur der ersten Bürgschaft zugeordnete Position"}.amount (review first) (review secondSurety) 120).1).established false := by decide

#print axioms money_enforcement_requires_both_distinct_legal_places
#print axioms opposite_outcomes_for_one_attempt_leave_exact_exhaustion_open
#print axioms discordant_dates_for_one_attempt_are_distinct_from_a_separate_legally_sufficient_attempt
#print axioms prior_action_defence_and_its_suspension_need_distinct_facts
#print axioms a_relocation_or_waiver_or_commercial_role_excludes_the_benefit_independently
#print axioms statutory_reexception_uses_realizable_security_and_keeps_other_exclusions
#print axioms the_court_security_must_be_sought_when_the_applicable_security_rule_is_met
#print axioms actual_payment_part_transfers_claim_and_form_defect_can_be_cured_by_it
#print axioms paid_portion_outside_the_guarantee_is_not_added_to_the_statutory_transfer
#print axioms enforcement_of_the_assigned_part_and_the_principal_debtors_own_defence_are_separate
#print axioms recourse_against_a_cosurety_is_limited_to_the_jointly_covered_paid_part

end GermanLegalLean.Verification.IndependentSuretyEnforcement
