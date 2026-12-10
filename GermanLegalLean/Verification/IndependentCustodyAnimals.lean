import GermanLegalLean.Statutes.BGB.IrregularCustody

namespace GermanLegalLean.Verification.IndependentCustodyAnimals

open GermanLegalLean GermanLegalLean.BGB
open CustodyAgreements CustodyReturn IrregularCustody
open PerformanceBreach (Occurrence)

set_option maxRecDepth 15000
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Vertrag über Aufbewahrung in der Tierpension", "Tatsächlich hinterlegende Person", "Inhaberin der Tierpension", "Einzelner als lebend belegter Hund N3"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def clockAt (expected : Tick) : Tick → Guard := fun t => .check "Tatsächlich maßgeblicher Zeitpunkt" (t == expected)
private def review (ref : Ref) (question : CustodyQuestion) (fromTime through : Tick)
    (other : OtherAnimalRule := .noDifferentRule .yes) : AnimalRuleReview := ⟨ref,question,fromTime,through,other⟩
private def dog (records : List AnimalRuleReview) : Contract :=
  ⟨r,e "Abschluss des konkret zugeordneten Verwahrungsvertrags" 120,300,.animal ⟨.yes,.yes,records⟩,.yes,.yes⟩
private def accepted : Deposit :=
  ⟨r,e "Hund wird tatsächlich zur konkret vereinbarten Aufbewahrung übergeben" 126,r.depositor,r.keeper,.yes,.unknown,.unknown,.unknown,.unknown⟩
private def propertyTreated := review r .safekeeping 120 139
private def returnTreated := review r .demandReturn 145 160
private def limitationTreated := review r .returnLimitation 151 165
private def asked : Demand :=
  ⟨r,.depositorReturns,r.depositor,r.keeper,e "Hinterleger erklärt das konkrete Rückgabeverlangen" 145,
    e "Erster wirksamer Zugang bei der Tierpension" 151,.yes,.yes,.unknown,.unknown,.unknown,.yes,.yes⟩
private def withRules := dog [propertyTreated,returnTreated,limitationTreated]

theorem the_same_living_animal_is_outside_the_literal_thing_category_but_has_the_concrete_analogous_custody_path :
    (withRules.objectKind.movable).established false ∧
    (accepted.safekeepingOwed withRules).established ∧
    (asked.returnOwed withRules accepted).established ∧
    (asked.withReturnLimitationStart withRules accepted (clockAt 151)).established ∧
    ({accepted with ref.object := "Ein anderer Hund"}.safekeepingOwed withRules).established false ∧
    ({accepted with handover.established := .no}.safekeepingOwed withRules).established false :=
  by decide +kernel

private def hypotheticalDifferent :=
  OtherAnimalRule.differentRule "Im Synthetikfall angenommene besondere Rückgaberegel für diese Tierposition" .yes
private def laterDifferent := review r .demandReturn 152 170 hypotheticalDifferent
private def nowDifferent := review r .demandReturn 149 160 hypotheticalDifferent
private def unrelated := review {r with object := "Anderes in Verwahrung befindliches Tier"} .demandReturn 145 160 hypotheticalDifferent
private def noApplicableSpecialButNotComplete :=
  review r .demandReturn 145 160 (.differentRule "§ 701 Abs. 4 BGB" .no)

theorem correspondence_proof_depends_on_the_particular_issue_animal_and_period :
    (asked.returnOwed (dog [propertyTreated,returnTreated,laterDifferent,unrelated]) accepted).established ∧
    (asked.returnOwed (dog [propertyTreated,nowDifferent]) accepted).established false ∧
    unresolved (asked.returnOwed (dog [propertyTreated,noApplicableSpecialButNotComplete]) accepted) ∧
    unresolved (asked.returnOwed (dog [propertyTreated,limitationTreated]) accepted) ∧
    unresolved (asked.withReturnLimitationStart (dog [propertyTreated,returnTreated]) accepted (clockAt 151)) ∧
    unresolved ({asked with reached := e "Späterer, außerhalb der Prüfung liegender Zugang" 161}.returnOwed withRules accepted) ∧
    disputed (asked.returnOwed (dog [propertyTreated,returnTreated,nowDifferent]) accepted) :=
  by decide +kernel

private def duplicatedWindow := review r .demandReturn 147 158

theorem concordant_overlapping_reviews_can_support_while_a_contrary_finding_remains_disputed :
    (asked.returnOwed (dog [propertyTreated,returnTreated]) accepted).established ∧
    (asked.returnOwed (dog [propertyTreated,returnTreated,returnTreated]) accepted).established ∧
    (asked.returnOwed (dog [propertyTreated,returnTreated,duplicatedWindow]) accepted).established ∧
    (asked.returnOwed (dog [propertyTreated,nowDifferent,nowDifferent]) accepted).established false ∧
    (asked.returnOwed (dog [propertyTreated,returnTreated,{duplicatedWindow with otherRule := .unknown}]) accepted).established ∧
    disputed (asked.returnOwed (dog [propertyTreated,returnTreated,nowDifferent]) accepted) :=
  by decide +kernel

private def eventInPension : CustodyAt :=
  ⟨⟨r,e "Tatsächlicher, rechtlich fortbestehender Umgang mit dem pensionierten Tier" 148⟩,.yes,.unknown,.unknown⟩
private def noAnimalAsMoney : MoneyUse := ⟨eventInPension,r.object,r.keeper,.found 5000,.yes⟩
private def moneyKey := {r with contract := "Tatsächlich gesonderter Vertrag über Geld", object := "Eigenständig hinterlegter Bargeldumschlag"}
private def cash : Contract := ⟨moneyKey,e "Rechtlich geschlossener Bargeld-Vertrag" 120,300,.cash "EUR" .yes,.yes,.yes⟩
private def cashAccepted : Deposit := {accepted with ref := moneyKey, handover := e "Tatsächliche separate Bargeldübergabe" 126}
private def cashUse : MoneyUse :=
  ⟨⟨⟨moneyKey,e "50 Euro des bestimmten Bargeldumschlags selbst verwendet" 148⟩,.yes,.unknown,.unknown⟩,moneyKey.object,moneyKey.keeper,.found 5000,.yes⟩

theorem animal_analogy_does_not_create_money_interest_for_the_differently_classified_item :
    (noAnimalAsMoney.interestOwed withRules accepted).established false ∧
    (cashUse.interestOwed cash cashAccepted).established ∧
    (cashUse.withInterestStart cash cashAccepted (clockAt 148)).established :=
  by decide +kernel

private def unitsKey : Ref :=
  { r with
    contract := "Gesonderte Verwahrung eines konkret rechtlich beurteilten Bestands"
    object := "Nach Akte rechtlich vertretbarer Tierbestand Z22" }
private def units (records : List AnimalRuleReview) : Contract :=
  ⟨unitsKey,e "Rechtlich geschlossener Bestands-Vertrag" 120,300,.animal ⟨.yes,.yes,records⟩,.yes,.yes⟩
private def unitsAccepted : Deposit := {accepted with ref := unitsKey, handover := e "Bestand tatsächlich übergeben" 126}
private def beginning := review unitsKey .safekeeping 120 135
private def fungible := review unitsKey .fungibility 170 190
private def titleRule := review unitsKey .ownershipTransferLoan 170 175
private def approprRule := review unitsKey .appropriationLoan 183 190
private def separateTime := review unitsKey .loanReturnTime 200 210
private def unitsTerms : Terms :=
  ⟨unitsKey,e "Rechtlich wirksame Abrede für den Bestand" 149,.yes,.yes,.yes,.unknown⟩
private def duringCustody := units [beginning,fungible,titleRule,approprRule,separateTime]
private def transferred : TitleTransfer :=
  ⟨unitsTerms,e "Eigentumsübergang und Rückgewähr von gleicher Art, Güte und Menge" 170,.yes,.yes,.unknown⟩
private def loan : Transition := .transferOwnership transferred
private def took : ConsumptionPermission :=
  ⟨unitsTerms,.yes,.found (some ⟨unitsKey,e "Rechtlich gestattete tatsächliche Aneignung" 185⟩),.yes,.unknown⟩
private def laterTransition : Transition := .appropriationAfterPermission took
private def returnQ : Point := ⟨unitsKey,e "Tatsächlich geprüfte Rückgabefrage des Bestands" 201⟩
private def ordinaryReturn : ReturnArrangement := .custodyRulesInResidualDoubt .yes

theorem commodity_loan_of_the_individually_fungible_stock_requires_the_separate_fungibility_and_transition_paths :
    (loan.commodityLoanAt duringCustody unitsAccepted 170).established ∧
    (loan.moneyLoanAt duringCustody unitsAccepted 170).established false ∧
    unresolved (loan.commodityLoanAt (units [beginning,titleRule]) unitsAccepted 170) ∧
    unresolved (loan.commodityLoanAt (units [beginning,fungible]) unitsAccepted 170) ∧
    (laterTransition.commodityLoanAt duringCustody unitsAccepted 184).established false ∧
    (laterTransition.commodityLoanAt duringCustody unitsAccepted 185).established ∧
    (ordinaryReturn.usesCustodyLaw loan duringCustody unitsAccepted .commodityLoan .time returnQ).established ∧
    unresolved (ordinaryReturn.usesCustodyLaw loan duringCustody unitsAccepted .commodityLoan .place returnQ) :=
  by decide +kernel

#print axioms the_same_living_animal_is_outside_the_literal_thing_category_but_has_the_concrete_analogous_custody_path
#print axioms correspondence_proof_depends_on_the_particular_issue_animal_and_period
#print axioms concordant_overlapping_reviews_can_support_while_a_contrary_finding_remains_disputed
#print axioms animal_analogy_does_not_create_money_interest_for_the_differently_classified_item
#print axioms commodity_loan_of_the_individually_fungible_stock_requires_the_separate_fungibility_and_transition_paths

end GermanLegalLean.Verification.IndependentCustodyAnimals
