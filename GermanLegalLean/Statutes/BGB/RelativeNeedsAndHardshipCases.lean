import GermanLegalLean.Statutes.BGB.RelativeNeedsAndHardship

namespace GermanLegalLean.BGB.RelativeNeedsAndHardshipCases

open RelativeNeedsAndHardship RelativeSupport

private def key : RelativeSupport.Key := ⟨"Akte VH24","Hedda Pfeil","Jakob Pfeil","Unterhaltsteil Z35"⟩
private def assessed : Review := ⟨key,620,790,.yes⟩
private def kin : Kinship := ⟨assessed.context,{
  first := key.creditor
  second := key.debtor
  straightPath := ⟨key.creditor,[⟨key.debtor,.yes⟩]⟩
  noStraightLine := .no
  mediatingPathVerified := .yes}⟩
private def means (n : Nat) : Measured := ⟨assessed.context,n,.yes⟩
private def standard : LivingStandard :=
  ⟨assessed.context,"Rechtlich festgestellte Lebensstellung der bedürftigen Person bei eigenem angemessenem Haushalt",.yes⟩
private def dayToDay : Cost := ⟨assessed.context,"Laufendes Wohnen und Lebenshaltung E55",.generalLiving,.yes,.unknown,some (means 100000)⟩
private def training : Cost := ⟨assessed.context,"Angemessene berufliche Vorbildung W52",.professionalPreparation,.yes,.yes,some (means 15000)⟩
private def education : Cost := ⟨assessed.context,"Rechtlich erforderliche zusätzliche Erziehung F35",.upbringing,.yes,.yes,some (means 14000)⟩
private def full : NeedBudget := ⟨standard,[dayToDay,training,education,dayToDay],.yes⟩
private def withoutTraining : NeedBudget := {full with entries := [dayToDay,{training with
  trainingAppropriateOrUpbringingNeededAsApplicable := .no,amount := none}]}
private def partialTraining : NeedBudget := {full with entries := [dayToDay,{training with amount := none}]}
private def opposingCosts : NeedBudget := {full with entries := [dayToDay,training,{training with amount := some (means 16000)}]}
private def valuationOpen : NeedBudget := {full with standard := {standard with legallyAppraisedStationOfThisRecipient := .unknown}}

private def uncoveredLivingNeed (b : NeedBudget) : Option Nat := do
  let gross ← b.assessedGross kin assessed
  let need : NeedReview :=
    ⟨assessed.context,gross,means 30000,means 0,means 0,some ⟨assessed.context,22,.yes,.unknown,.unknown,.unknown⟩,.unknown,.unknown⟩
  need.shortfall kin assessed

private def expense : InjuryExpense :=
  ⟨assessed.context,"Schadensbedingte Aufwendung M46",.yes,.yes,.yes,means 7400,none,.unknown⟩
private def rebutted : InjuryExpense := {expense with actualCosts := some (means 6100),contraryCostEstablishedAsFullLegalProof := .yes}
private def dubiousProof : InjuryExpense := {rebutted with contraryCostEstablishedAsFullLegalProof := .unknown}
private def insufficientProof : InjuryExpense := {rebutted with contraryCostEstablishedAsFullLegalProof := .no}
private def contradictoryProof : InjuryExpense := {rebutted with actualCosts := some (means 8000)}
private def disputedProof : InjuryExpense := {contradictoryProof with contraryCostEstablishedAsFullLegalProof := .disputed}
private def otherExpenseClaim : InjuryExpense := {expense with socialPayment := ⟨⟨{key with portion := "Fremde Aufwendung K32"},620⟩,7400,.yes⟩}
private def notUsed := {expense with socialPaymentUsedForThisExpense := .no}

private def adult : AgeEvidence := ⟨assessed.context,22,.yes,.unknown,.unknown,.unknown⟩
private def child : AgeEvidence := {adult with completedYears := 17}
private def moralFault : HardshipGround := .selfCausedNeed "Beurteilter ursächlicher Umstand GF" .yes .yes
private def notCausal : HardshipGround := .selfCausedNeed "Beurteilter ursächlicher Umstand GF" .yes .no
private def prior : AtClaim := ⟨⟨"Früherer Unterhalt DA6",key.debtor,key.creditor,"Früherer Anspruch Y5"⟩,490⟩
private def neglected : HardshipGround := .grossNeglect prior .yes .yes
private def wrongPerson : HardshipGround := .grossNeglect {prior with key := {prior.key with creditor := "Fremde Person"}} .yes .yes
private def severeWrong : HardshipGround :=
  .severeWrong "Beurteilter Vorfall V3" (.known 580) (.closeRelative "Tatsächlich nahe Angehörige Grazie" .yes) .yes .yes .yes
private def accidentalWrong : HardshipGround :=
  .severeWrong "Beurteilter Vorfall K4" (.known 580) .debtor .yes .no .yes
private def base : HardshipReview :=
  ⟨assessed.context,.yes,some (means 95000),some adult,[moralFault],.yes,.no,.yes,some (means 36000),.unknown⟩
private def excludes : HardshipReview := {base with claimingSupportWouldBeGrosslyUnfair := .yes,contribution := none}
private def minor : HardshipReview := {excludes with ageOfCreditor := some child}
private def possibleGross : HardshipReview := {base with claimingSupportWouldBeGrosslyUnfair := .unknown}
private def unmeasuredActualRestriction : HardshipReview := {base with
  sameClaimActuallyRestrictedUnderThisHardshipProvision := .yes
  contribution := none}
private def contraryRestriction : HardshipReview := {base with
  sameClaimActuallyRestrictedUnderThisHardshipProvision := .yes
  contribution := some (means 95000)}
private def excessiveContribution : HardshipReview := {contraryRestriction with contribution := some (means 100000)}
private def contractual : ProposedRecourse := ⟨assessed.context,"Anderer Verwandter WT72",.yes⟩
private def independentOther := {contractual with actuallyOnlyProposedOnAccountOfThisRestriction := .no}
private def openTest (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 50000
set_option maxHeartbeats 320000000

theorem appropriate_living_standard_covers_ordinary_costs_training_and_upbringing_between_same_people :
    (standard.bound kin assessed).established ∧ full.exactCents kin assessed = some 129000 ∧
    uncoveredLivingNeed full = some 99000 ∧
    withoutTraining.exactCents kin assessed = some 100000 ∧ partialTraining.exactCents kin assessed = none ∧
    partialTraining.floorCents kin assessed = some 100000 ∧ opposingCosts.exactCents kin assessed = none ∧
    valuationOpen.exactCents kin assessed = none :=
  by decide

theorem a_health_benefit_supports_a_minimum_and_only_a_bound_counterproof_defeats_it :
    expense.lowerBound assessed = some 7400 ∧ (rebutted.rebutted assessed).established ∧
    (rebutted.presumed assessed).established false ∧ rebutted.lowerBound assessed = none ∧
    openTest (dubiousProof.presumed assessed) ∧ insufficientProof.lowerBound assessed = some 7400 ∧
    disputed (contradictoryProof.presumed assessed) ∧ disputed (disputedProof.presumed assessed) ∧
    disputed (disputedProof.rebutted assessed) ∧
    openTest (otherExpenseClaim.presumed assessed) ∧ (notUsed.presumed assessed).established false :=
  by decide

theorem the_three_hardship_grounds_are_distinct_and_conflicting_evidence_does_not_create_a_special_case :
    (moralFault.holds assessed).established ∧ (neglected.holds assessed).established ∧
    (severeWrong.holds assessed).established ∧ (notCausal.holds assessed).established false ∧
    (wrongPerson.holds assessed).established false ∧ (accidentalWrong.holds assessed).established false ∧
    disputed ({base with grounds := [moralFault,notCausal]}.base kin assessed) ∧
    ({base with grounds := [moralFault,notCausal,neglected]}.base kin assessed).established :=
  by decide

theorem partial_or_full_inequity_minor_protection_and_unavailable_recoursing_remain_distinct :
    base.amount kin assessed = some 36000 ∧ excludes.amount kin assessed = some 0 ∧
    openTest (possibleGross.equity kin assessed) ∧
    (minor.parentException kin assessed).established ∧ minor.amount kin assessed = none ∧
    (minor.eliminated kin assessed).established false ∧
    (contractual.blocked base kin assessed).established ∧ (contractual.blocked excludes kin assessed).established ∧
    (contractual.blocked unmeasuredActualRestriction kin assessed).established ∧
    disputed (contractual.blocked contraryRestriction kin assessed) ∧
    disputed (contractual.blocked excessiveContribution kin assessed) ∧
    (independentOther.blocked excludes kin assessed).established false :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"UNTERHALTSBEMESSUNG-" ++ name,story,results,some 790,[],[]⟩

def cases : List PackageCase := [
  demo "LEBENSSTELLUNG-AUSBILDUNG-UND-ERZIEHUNG"
    "Rechtlich festgestellte Lebenshaltung von 100.000 Cent und einzeln belegte Kosten von 15.000 Cent für eine angemessene Berufsvorbereitung und 14.000 Cent für rechtlich erforderliche Erziehung ergeben einen Bedarf von 129.000 Cent. Dubletten, eindeutig ausgeschlossene Positionen und unbewertete Positionen haben unterschiedliche Folgen."
    ([full,withoutTraining,partialTraining,opposingCosts,valuationOpen].flatMap (·.rules kin assessed)),
  demo "GESUNDHEITSSCHADEN-VERMUTUNG-UND-GEGENBEWEIS"
    "Die für eine konkret festgestellte Schadensaufwendung in Anspruch genommenen Sozialleistungen von 7.400 Cent begründen eine Mindestvermutung. Ein bewiesener Aufwand von 6.100 Cent kann sie widerlegen. Bloße Behauptung, streitige Zahlen, fremder Aufwand und fehlende Inanspruchnahme werden getrennt geprüft."
    ([expense,rebutted,dubiousProof,insufficientProof,contradictoryProof,disputedProof,otherExpenseClaim,notUsed].flatMap (·.rules assessed)),
  demo "DREI-HAERTEGRUENDE-UND-BILLIGKEITSGRENZE"
    "Sittlich schuldhaft verursachte Bedürftigkeit, gröbliche Vernachlässigung einer früheren eigenen Pflicht und eine vorsätzliche schwere Verfehlung haben eigene Voraussetzungen. Der beurteilte Beitrag von 36.000 Cent und vollständiges Entfallen bei belegter grober Unbilligkeit werden gesondert ausgewiesen."
    ([base,{base with grounds := [neglected]},{base with grounds := [severeWrong]},
      {base with grounds := [notCausal,wrongPerson,accidentalWrong]},
      {base with grounds := [moralFault,notCausal]},excludes,possibleGross].flatMap (·.rules kin assessed)),
  demo "MINDERJAEHRIGENAUSNAHME-UND-KEINE-VERLAGERUNG"
    "Auch ein positiver Härtegrund führt bei Unterhalt der Eltern an ihr minderjähriges Kind nicht zur Beschränkung. Bei tatsächlich verringerter oder entfallener Pflicht ist der darauf gestützte alleinige Zugriff auf andere Verpflichtete gesperrt."
    (minor.rules kin assessed (some contractual) ++ base.rules kin assessed (some contractual) ++
      excludes.rules kin assessed (some contractual) ++ excludes.rules kin assessed (some independentOther) ++
      unmeasuredActualRestriction.rules kin assessed (some contractual) ++ contraryRestriction.rules kin assessed (some contractual) ++ excessiveContribution.rules kin assessed (some contractual))]

def package : Package := ⟨"relative-needs-hardship","Bedarf, Aufwandsvermutung und Härte nach §§ 1610–1611 BGB",cases⟩

end GermanLegalLean.BGB.RelativeNeedsAndHardshipCases
