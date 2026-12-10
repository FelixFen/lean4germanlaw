import GermanLegalLean.Statutes.BGB.BusinessManagementBenefits

namespace GermanLegalLean.Verification.IndependentBusinessManagementBenefits

open GermanLegalLean GermanLegalLean.BGB
open BusinessManagementWithoutMandate BusinessManagementBenefits
open BusinessManagementSideDuties (AssetReceipt OwnUse)
open EnrichmentClaims (Benefit)
open ReimbursementAndRemoval (ExpenseKey OutstandingDebt ReleaseCase)
open PerformanceBreach (Occurrence)

set_option maxRecDepth 15000
set_option maxHeartbeats 85000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def site : Ref := ⟨"Notentwässerung auf Nachbarschaftsgrund", "Martin als tatsächlicher Inhaber", "Franziska als Helferin", "Nassraum gegen Rückstau freilegen"⟩
private def event (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def point (name : String) (atTime : Tick) : Point := ⟨site,event name atTime⟩
private def begun := event "Nachbarliche Fremdgeschäftsführung beginnt" 430
private def m : Management :=
  ⟨site,begun,850,.objectivelyForeign .yes,⟨.yes,.yes⟩,.forAnother (.found site.principal) .yes,.yes⟩
private def will : WillReview := ⟨site,site.principal,site.subject,430,.actual .yes,.agrees⟩
private def lawful : EntitlementReview := ⟨⟨site,site.principal,430,.yes⟩,will,.noRelevantDuty .yes⟩
private def opposed := {lawful with will.attitude := .opposes}
private def publicDuty : TimelyDuty :=
  ⟨site,site.principal,"Fristgebot für diese konkrete Sicherung der Kellerentwässerung",
    site.subject,430,.publicInterest .yes,.yes,.yes⟩
private def urgency := {opposed with specialDuty := .duty publicDuty}
private def payment : Outlay :=
  ⟨point "Betriebsmittel bezahlt" 510,"Unterlegmatten und Schlauch",
    site.manager,.paidOrExpendedAsset,.found 12500,.yes,.yes,.unknown⟩
private def noApproval : ApprovalReview := .noEffectiveApproval 850 .yes
private def demand : DemandIntention := .intended .yes
private def expense125 : Nat → Guard := fun n => .check "Verfahrensgegenständlich sind exakt 125 Euro" (n == 12500)
private def family : FamilyMaintenance :=
  ⟨site,site.manager,site.principal,event "Unterhalt als Sachzuwendung tatsächlich geleistet" 553,.yes,.yes,.yes⟩
private def relativesNotInDirectLine := {family with ancestorsOrDescendantsOfOneAnother := .no}

theorem expenses_require_actual_expenditure_and_ex_ante_necessity_as_well_as_the_concrete_takeover_ground :
    (lawful.regular m).established ∧
    (lawful.despiteOpposition m).established false ∧
    (opposed.entitledByTakeover m).established false ∧
    (urgency.despiteOpposition m).established ∧
    (payment.reimbursed m noApproval lawful demand expense125).established ∧
    (payment.reimbursed m noApproval urgency demand expense125).established ∧
    ({payment with reasonablyNecessaryWhenMade := .no}.reimbursed m noApproval lawful demand expense125).established false ∧
    unresolved ({payment with amountCents := .unknown}.reimbursed m noApproval lawful demand expense125) :=
  by decide +kernel

theorem household_support_presumption_does_not_prove_either_intention_outside_its_relationship :
    (family.presumedNoDemand m).established ∧
    (relativesNotInDirectLine.presumedNoDemand m).established false ∧
    ((DemandIntention.doubtfulMaintenance family).bars m).established ∧
    unresolved ((DemandIntention.doubtfulMaintenance relativesNotInDirectLine).bars m) ∧
    unresolved (payment.reimbursed m noApproval lawful (.doubtfulMaintenance relativesNotInDirectLine) expense125) ∧
    (payment.reimbursed m noApproval lawful (.didNotIntend .yes) expense125).established false ∧
    (payment.reimbursed m noApproval lawful demand expense125).established :=
  by decide +kernel

private def approval : Approval :=
  ⟨site,site.principal,.yes,event "Tatsächliche spätere Genehmigung" 615,.yes,.unknown,.found 615,.unknown,.unknown⟩
private def falseIssuer := {approval with issuerOrRepresentative := "Eine nicht vertretungsberechtigte dritte Person"}
private def datesContradict := {approval with approvalEffectivelyReached := event payment.point.event.name 615}

theorem later_approval_is_a_separate_entitlement_and_must_fit_the_earlier_expense_record :
    (payment.reimbursed m noApproval opposed demand expense125).established false ∧
    (payment.reimbursed m (.approved approval) opposed demand expense125).established ∧
    (opposed.entitledByTakeover m).established false ∧
    unresolved (payment.reimbursed m (.approved falseIssuer) opposed demand expense125) ∧
    disputed (payment.reimbursed m (.approved datesContradict) opposed demand expense125) ∧
    (payment.reimbursed m (.approved datesContradict) lawful demand expense125).established :=
  by decide +kernel

private def debtKey : ExpenseKey := ⟨payment.expense,site.manager,site.principal,site.subject⟩
private def debt : OutstandingDebt :=
  ⟨debtKey,"Kreditschuld an das Werkzeuggeschäft","Werkzeuggeschäft als Drittgläubiger",payment.point.event,.yes,.yes,.yes,.atTime 870 .yes⟩
private def notPaid := {payment with kind := .incurredLiability debt}

theorem effective_unpaid_debt_can_support_release_without_supporting_a_cash_reimbursement :
    (notPaid.releaseOwed m noApproval lawful demand).established ∧
    (notPaid.principalMayGiveSecurity m noApproval lawful demand).established ∧
    (notPaid.reimbursed m noApproval lawful demand expense125).established false ∧
    (payment.releaseOwed m noApproval lawful demand).established false ∧
    ({notPaid with kind := .incurredLiability {debt with legallyEffective := .no}}.releaseOwed m noApproval lawful demand).established false ∧
    ({notPaid with kind := .incurredLiability {debt with maturity := .atTime 845 .yes}}.principalMayGiveSecurity m noApproval lawful demand).established false :=
  by decide +kernel

private def gain : Benefit :=
  ⟨⟨site.operation,"Eigenständig erlangter Sachvorteil aus der Entwässerung",site.manager,site.principal⟩,
    .physicalThing,event "Tatsächlicher Zufluss des Vorteils" 575,.yes,.yes⟩
private def undue : Restitution := ⟨m,gain,.ordinary opposed noApproval demand,.yes,.unknown⟩

theorem restitution_tracks_the_actual_benefit_without_deriving_the_expense_amount_or_requiring_a_separate_812_claim :
    (undue.surrender m.asOf).established ∧
    (payment.reimbursed m noApproval opposed demand expense125).established false ∧
    ({undue with actuallyGainedThroughPreciselyThisManagement := .no}.surrender m.asOf).established false ∧
    ({undue with benefit.key.recipient := "Eigentümerin des Nachbargrundstücks"}.surrender m.asOf).established false ∧
    ({undue with route := .ordinary opposed .unknown demand}.surrender m.asOf).gaps.any (·.evidence == Evidence.unknown) ∧
    ({undue with route := .ordinary opposed (.approved approval) demand}.surrender m.asOf).established false ∧
    ({undue with route := .ordinary opposed noApproval (.didNotIntend .yes)}.surrender m.asOf).established false :=
  by decide +kernel

private def thought := "Vermutete andere Inhaberin bei der Übernahme"
private def mistaken := {m with intention := .forAnother (.found thought) .yes}
private def mistake : MistakenIdentity := ⟨site,thought,begun,.yes⟩
private def whollyOwn := {m with intention := .believedEntirelyOwn .yes}
private def actuallyOwn := {whollyOwn with relation := .entirelyOwn .yes}
private def presumedOwnerWill := {lawful with will.owner := thought}

theorem an_identity_mistake_retains_the_actual_other_principal_but_a_proved_mistake_of_own_business_excludes_goa :
    (mistake.truePrincipalPosition mistaken site.principal).established ∧
    (mistake.truePrincipalPosition mistaken thought).established false ∧
    unresolved (presumedOwnerWill.regular mistaken) ∧
    (Management.mistakenAsOwn whollyOwn).established ∧
    (Management.mistakenAsOwn actuallyOwn).established false ∧
    (payment.reimbursed whollyOwn noApproval lawful demand expense125).established false ∧
    ({undue with business := whollyOwn}.surrender m.asOf).established false :=
  by decide +kernel

private def appropriated := {m with intention := .treatedAsOwn .yes}
private def ownAsset : AssetReceipt :=
  ⟨point "Geschäftsführer empfängt eine bestimmte Sache" 550,"Zugeordneter Sperrschlüssel",site.manager,.acquiredFromManagement .yes,.unknown⟩
private def pressed : Assertion := ⟨"Herausgabe des Sperrschlüssels",site.principal,site.manager,
  point "Eigentümer macht konkrete Herausgabepflicht geltend" 650,.asset ownAsset,.yes,.unknown,.unknown⟩
private def reciprocal : Restitution := {undue with business := appropriated,route := .followingAssertion pressed}
private def incompatibleGain := {gain with received := event ownAsset.obtained.event.name 575}

theorem knowing_appropriation_links_the_principals_exercised_claim_and_the_actually_received_separate_benefit :
    (appropriated.genuine regularExpensesSource).established false ∧
    (appropriated.knowingAppropriation).established ∧
    (pressed.made appropriated).established ∧
    (reciprocal.surrender m.asOf).established ∧
    ({pressed with legallyAssertedExactlyThisClaim := .no}.made appropriated).established false ∧
    ({reciprocal with route := .followingAssertion {pressed with holder := "Eine nicht betroffene Person"}}.surrender m.asOf).established false ∧
    ({reciprocal with business.intention := .treatedAsOwn .no}.surrender m.asOf).established false ∧
    ({reciprocal with business.intention := .treatedAsOwn .unknown}.surrender m.asOf).gaps.any (·.evidence == Evidence.unknown) ∧
    (payment.reimbursed appropriated noApproval lawful demand expense125).established false :=
  by decide +kernel

theorem reciprocal_restitution_detects_disagreement_about_one_event_underlying_both_positions :
    (ownAsset.owed appropriated (.appropriation .ancillary681)).established ∧
    (reciprocal.surrender m.asOf).established ∧
    disputed ({reciprocal with benefit := incompatibleGain}.surrender m.asOf) ∧
    ({reciprocal with benefit.received := ownAsset.obtained.event}.surrender m.asOf).established :=
  by decide +kernel


private def trustCash : AssetReceipt :=
  ⟨point "Drittzahlung zur Ausführung" 552,"Ein für die Durchführung gebundener Geldbetrag",site.manager,
    .receivedForExecution .yes,.unknown⟩

private def privateCharge : OwnUse :=
  ⟨trustCash,point "Als eigener Geldbetrag verbucht" 568,"41 Euro",trustCash.asset,site.manager,.found 4100,
    .yes,.yes,.yes,.no,.unknown,.unknown,.yes⟩

private def interestInvocation : Assertion :=
  ⟨"Zinsanspruch für genau diese Geldverwendung",site.principal,site.manager,point "Konkreter Zinsanspruch ausgeübt" 645,
    .interest privateCharge,.yes,.unknown,.unknown⟩

theorem the_interest_position_under_681_and_668_can_itself_trigger_687_reciprocity :
    sameEvent (interestInvocation.ground.event appropriated) privateCharge.use.event ∧
    (interestInvocation.made appropriated).established ∧
    ({interestInvocation with invoked := point "Nur vor der tatsächlichen Eigenverwendung verlangt" 561}.made appropriated).established false ∧
    ({reciprocal with route := .followingAssertion interestInvocation}.surrender m.asOf).established :=
  by decide +kernel


private def unexamined := {lawful with will.mode := .unknown, will.attitude := .unknown}
private def statutorilyRequired := {unexamined with specialDuty := .duty publicDuty}

theorem an_established_interest_and_statutory_duty_can_support_expense_reimbursement_before_the_will_is_known :
    unresolved (unexamined.entitledByTakeover m) ∧
    (statutorilyRequired.entitledByTakeover m).established ∧
    (payment.reimbursed m noApproval statutorilyRequired demand expense125).established :=
  by decide +kernel

private def retroactiveApproval := {approval with effectiveFrom := .found 430, retroactiveEffectExpresslyEstablished := .yes}

theorem a_legal_retroactive_date_does_not_put_the_actual_approval_event_into_the_earlier_record :
    (payment.reimbursed m (.approved retroactiveApproval) opposed demand expense125).established ∧
    retroactiveApproval.approvalEffectivelyReached.atTime = 615 ∧
    (payment.reimbursed {m with asOf := 590} (.approved retroactiveApproval) opposed demand expense125).established false :=
  by decide +kernel

#print axioms an_established_interest_and_statutory_duty_can_support_expense_reimbursement_before_the_will_is_known
#print axioms a_legal_retroactive_date_does_not_put_the_actual_approval_event_into_the_earlier_record
#print axioms expenses_require_actual_expenditure_and_ex_ante_necessity_as_well_as_the_concrete_takeover_ground
#print axioms household_support_presumption_does_not_prove_either_intention_outside_its_relationship
#print axioms later_approval_is_a_separate_entitlement_and_must_fit_the_earlier_expense_record
#print axioms effective_unpaid_debt_can_support_release_without_supporting_a_cash_reimbursement
#print axioms restitution_tracks_the_actual_benefit_without_deriving_the_expense_amount_or_requiring_a_separate_812_claim
#print axioms an_identity_mistake_retains_the_actual_other_principal_but_a_proved_mistake_of_own_business_excludes_goa
#print axioms knowing_appropriation_links_the_principals_exercised_claim_and_the_actually_received_separate_benefit
#print axioms reciprocal_restitution_detects_disagreement_about_one_event_underlying_both_positions
#print axioms the_interest_position_under_681_and_668_can_itself_trigger_687_reciprocity

end GermanLegalLean.Verification.IndependentBusinessManagementBenefits
