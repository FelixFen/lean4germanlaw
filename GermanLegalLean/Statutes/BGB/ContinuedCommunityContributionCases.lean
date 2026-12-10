import GermanLegalLean.Statutes.BGB.ContinuedCommunityContribution
import GermanLegalLean.Statutes.BGB.ContinuedCommunitySharesCases

namespace GermanLegalLean.BGB.ContinuedCommunityContributionCases

open FamilySupport ContinuedCommunitySuccession ContinuedCommunitySettlement ContinuedCommunityDistribution
open ContinuedCommunityShares ContinuedCommunityContribution
open ContinuedCommunitySettlementCases (child survivorSide pointAt)
open ContinuedCommunityDistributionCases (distributed exact liabilityAtSplit secondDebtor allocated)
open ContinuedCommunitySharesCases (a b interestA interestB apportion)
open Std.Internal (mkRat)

private def oweA : AdditionalDebtor := {secondDebtor with party := .descendant interestA .yes}
private def oweB : AdditionalDebtor := {secondDebtor with party := .descendant interestB .yes}
private def childPosition : ContributionParticipant := ⟨secondDebtor,.partitionRecord child 590 (mkRat 1 4) .yes⟩
private def knownA : ContributionParticipant := ⟨oweA,.partitionRecord a 590 (mkRat 1 8) .yes⟩
private def knownB : ContributionParticipant := ⟨oweB,.partitionRecord b 590 (mkRat 1 8) .yes⟩
private def contributions : InteriorContribution := ⟨liabilityAtSplit,[childPosition,knownA,knownB],.yes,exact 9000,.yes⟩
private def fromInheritance : InteriorContribution := {contributions with
  holders := [childPosition,{knownA with share := .legallyTransferredFromSection1503Calculation apportion a .yes},knownB]}
private def priorLiabilityA : ContributionParticipant := {knownA with liable.alreadyLiableAtDivision := .yes}
private def wrongCreditorA : ContributionParticipant := {knownA with liable.matter.debt.key.creditor := "Unbeteiligte Gläubigerin H19"}
private def wrongPartitionA : ContributionParticipant := {knownA with share := .partitionRecord a 591 (mkRat 1 8) .yes}
private def weighingOpen : InteriorContribution := {contributions with holders := [childPosition,{knownA with share := .unknown},knownB]}
private def weighingDisputed : InteriorContribution := {contributions with holders := [childPosition,{knownA with share := .disputed},knownB]}
private def notLiableUnderThisRule : InteriorContribution := {contributions with holders := [childPosition,priorLiabilityA,knownB]}
private def otherCreditor : InteriorContribution := {contributions with holders := [childPosition,wrongCreditorA,knownB]}
private def otherPartition : InteriorContribution := {contributions with holders := [childPosition,wrongPartitionA,knownB]}
private def countOnlyClaimCohort : InteriorContribution := {contributions with holders := [knownA,knownB]}
private def allottedA : AllocatedAsset := {allocated with recipient := a, item := "Nur A zugeteilter/haftender Gegenstand D8"}
private def personalA : AllocatedAsset := {allottedA with preciselyThisItemAllocatedToThisParty := .no}
private def wrongItemFromOther : AllocatedAsset := {allottedA with recipient := b}
private def limited : InteriorShortage :=
  ⟨contributions,a,child,.insolvencyNotAppropriate,.yes,exact 1200,.known 607,.unknown,.yes,.yes⟩
private def moreAssets : InteriorShortage := {limited with legallyAvailableAllocatedObjects := exact 2400}
private def abilityStillOpen : InteriorShortage := {limited with legallyAvailableAllocatedObjects := ⟨1200,.unknown⟩}
private def noInvocation : InteriorShortage := {limited with actuallyExercisedAt := ⟨.no,none⟩}
private def sameMark : InteriorShortage := {limited with actuallyExercisedAt := .known 590}
private def contemporaneousRefutation : InteriorShortage := {moreAssets with
  actuallyExercisedAt := .known 630
  specifiedCostGroundAppliesToThisInteriorMass := .no}
private def sufferedEarlierButOngoingUnknown : InteriorShortage := {moreAssets with defenceRemainsRelevantAtCurrentReview := .unknown}
private def typicalSecurity : InteriorEffect := .laterSecurity allottedA "Sicherung R9" (.known 600) .yes .unknown
private def earlySecurity : InteriorEffect := .laterSecurity allottedA "Sicherung R9" (.known 585) .yes .unknown
private def nextJudgment : InteriorEffect := .laterJudgment "Urteil H02" "Anderer Gläubiger N9" (.known 610) .yes .unknown
private def creditorMistaken : InteriorEffect := .laterJudgment "Urteil H02" child (.known 610) .yes .unknown

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 60000
set_option maxHeartbeats 240000000

theorem relief_requires_same_creditor_debt_and_actual_1480_external_liability :
    (contributions.relationship a child).established ∧ (contributions.relationship b a).established ∧
    (notLiableUnderThisRule.relationship a child).established false ∧ openGuard (otherCreditor.relationship a child) ∧
    (contributions.relationship a a).established false ∧
    (contributions.relationship a child).established ∧ (weighingOpen.relationship a child).established ∧
    openGuard weighingOpen.weightEvidence ∧ openGuard weighingDisputed.weightEvidence :=
  by decide

theorem shares_of_liable_people_are_normalized_and_determine_exact_mutual_amount :
    contributions.quotaOf child = some (mkRat 1 2) ∧ contributions.quotaOf a = some (mkRat 1 4) ∧
    contributions.quotaOf b = some (mkRat 1 4) ∧
    contributions.amountOf a child = some 2250 ∧ contributions.amountOf child a = some 4500 ∧
    fromInheritance.amountOf a child = some 2250 ∧ otherPartition.amountOf a child = none ∧
    countOnlyClaimCohort.amountOf b a = some 4500 ∧ countOnlyClaimCohort.amountOf child a = none :=
  by decide

theorem only_assigned_objects_can_be_used_in_internal_recovery :
    (contributions.allocatedSecurity a child allottedA).established ∧
    (contributions.allocatedSecurity a child personalA).established false ∧
    openGuard (contributions.allocatedSecurity a child wrongItemFromOther) ∧
    limited.shortfall = some 1050 ∧ limited.mayRefuse.established ∧
    moreAssets.mayRefuse.established false ∧ openGuard abilityStillOpen.mayRefuse :=
  by decide

theorem shortage_analogy_distinguishes_exercise_and_timely_allocated_security :
    (limited.effect (.enforcementAsset allottedA)).established ∧
    (limited.effect (.enforcementAsset personalA)).established false ∧
    (noInvocation.effect .responsibilityAndExpenses).established false ∧
    openGuard (sameMark.effect .responsibilityAndExpenses) ∧
    ({sameMark with exercisedAfterDivisionWithinSameTick := .yes}.effect .responsibilityAndExpenses).established ∧
    (limited.effect typicalSecurity).established ∧ (limited.effect earlySecurity).established false ∧
    (limited.effect nextJudgment).established ∧ (limited.effect creditorMistaken).established false ∧
    contemporaneousRefutation.mayRefuse.established false ∧ openGuard contemporaneousRefutation.exercised ∧
    openGuard (contemporaneousRefutation.effect (.enforcementAsset allottedA)) ∧
    sufferedEarlierButOngoingUnknown.exercised.established ∧ openGuard sufferedEarlierButOngoingUnknown.currentlyEffective :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"FGIA-" ++ id,story,findings,some distributed.point.atTime,[],[]⟩

def cases : List PackageCase :=
  [demo "ANTEILE-AUS-EINER-GETEILTEN-MASSE-UND-AUSSENHAFTUNG" "Drei Abkömmlinge haften nach § 1480 demselben Gläubiger. Vom Gesamtgut sind ihnen je ein Viertel, ein Achtel und ein Achtel zugeteilt."
    (contributions.rules a child allottedA ++ contributions.rules child a allocated),
   demo "ANDERER-GLAEUBIGER-ODER-BEREITS-HAFTENDE-PERSON" "Verglichen werden eine Außenhaftung gegenüber einem anderen Gläubiger und eine Person, die dem Gläubiger im Zeitpunkt der Teilung bereits persönlich haftete."
    (otherCreditor.rules a child allottedA ++ notLiableUnderThisRule.rules a child allottedA),
   demo "ANTEILSGROESSE-DER-KONKRETEN-TEILUNG-OFFEN" "Der Abkömmling haftet bereits im Außenverhältnis. Eine rechtlich zugeordnete Quote oder die Abgrenzung zweier widersprechender Anteilsbelege bleibt offen."
    (weighingOpen.rules a child allottedA ++ weighingDisputed.rules a child allottedA),
   demo "NUR-DIE-AUSSENHAFTENDE-GRUPPE-NORMALISIEREN" "Für denselben konkreten Anspruch haften von den drei ursprünglichen Beteiligten nur die beiden mit je einem Achtel an der Masse."
    (countOnlyClaimCohort.rules a b allottedA),
   demo "ZUWEISUNG-BEGRENZT-DEN-INNENAUSGLEICH" "Ein Gegenstand wurde bei der Teilung dieser Person zugewiesen. Ein Vergleichsgegenstand gehört zu ihrem sonstigen Vermögen."
    (contributions.rules a child allottedA ++ contributions.rules a child personalA),
   demo "BESCHRAENKTER-INNENAUSGLEICH-VOLLSTRECKUNG" "Die über 2.250 Cent rechnerisch geschuldete Innenlast wird durch zugewiesene Werte von nur 1.200 Cent gedeckt. Eine konkret zugeordnete Einrede wurde wirksam geltend gemacht."
    (limited.rules (.enforcementAsset allottedA) ++ moreAssets.rules (.enforcementAsset personalA)),
   demo "SICHERUNG-UND-FREMDE-VERURTEILUNG" "Gesondert vorgelegt werden ein bei dieser Haftung nachträglich erworbenes Sicherungsrecht und eine Entscheidung zugunsten eines anderen Gläubigers aus genau derselben Masse."
    (limited.rules typicalSecurity ++ limited.rules nextJudgment),
   demo "EINREDE-IN-DERSELBEN-ZEITMARKE-WIE-TEILUNG" "Teilung und angebliche Ausübung werden auf dieselbe Zeitmarke datiert. Der Nachweis ihrer Reihenfolge wird variiert."
    (sameMark.rules .responsibilityAndExpenses ++ {sameMark with exercisedAfterDivisionWithinSameTick := .yes}.rules .responsibilityAndExpenses),
   demo "WIDERSPRUCH-ZWISCHEN-GLEICHZEITIGER-DECKUNG-UND-EINREDE" "Am selben Stichtag stehen ein ausdrücklich ausgeschlossener Kostengrund und ausreichende Deckung einem behaupteten positiven Wirksamkeitsbeleg gegenüber."
    (contemporaneousRefutation.rules (.enforcementAsset allottedA) ++ sufferedEarlierButOngoingUnknown.rules (.enforcementAsset allottedA))]

def package : Package :=
  ⟨"continued-community-contribution","Anteilige Innenhaftung der nach § 1480 haftenden Abkömmlinge (§ 1504 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityContributionCases
