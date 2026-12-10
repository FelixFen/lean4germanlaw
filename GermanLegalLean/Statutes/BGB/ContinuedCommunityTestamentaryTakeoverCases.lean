import GermanLegalLean.Statutes.BGB.ContinuedCommunityTestamentaryTakeover
import GermanLegalLean.Statutes.BGB.ContinuedCommunityDescendantExclusionCases

namespace GermanLegalLean.BGB.ContinuedCommunityTestamentaryTakeoverCases

open FamilySupport ContinuedCommunityTestamentaryTakeover
open ContinuedCommunityDescendantExclusionCases (active benefitedName unaffectedName matter)
open ContinuedCommunityTestamentaryConsentCases (clause)
open ContinuedCommunityTakeover (TakenObject TakeoverExercise)
open ContinuedCommunityDistribution (Distribution)
open ContinuedCommunitySettlementCases (declared retained pointAt)
open ContinuedCommunityEnding (SurvivorTermination)
open ContinuedCommunitySuccession (ContinuedInterest)

private def d := active.review.death
private def ended : SurvivorTermination := {declared with context.c := active}
private def accounts : Distribution := ⟨{retained with ending := .declarationOrAgreement ended},pointAt 560⟩
private def farm := "Landgut A72"
private def ordinaryAsset := "Gegenstand H49"
private def child : ContinuedInterest := ⟨active.continuedPool,benefitedName,"Anteil A65",.atFirstDeath,.yes⟩
private def another : ContinuedInterest := ⟨active.continuedPool,unaffectedName,"Anteil R72",.atFirstDeath,.yes⟩
private def farmAsset : TakenObject := .item farm .property .yes
private def appraisal (asset : String) (time : Tick) : FarmAppraisal := ⟨accounts.subject,asset,time,some 9500,.yes,some 95000,.yes⟩
private def orderFarm (isSpouse : Bool) (term : FarmTerm) : Order :=
  let actual := if isSpouse then Recipient.survivingSpouse d.survivor ⟨.yes,{}⟩ else Recipient.descendant child
  let directions := clause (if isSpouse then .takeoverLandBySurvivor else .takeoverByDescendant)
    (takeoverSubject farm actual.person)
  {matter := matter directions,distribution := accounts,designated := actual,object := farmAsset,
    term := .farm ⟨directions.key,farm,term,appraisal farm 560,.yes,.yes,.yes⟩,
    personNamedInThisTakeoverClause := actual.person,rightRefersToThisSpecificObjectInThisPartition := .yes,
    clauseAllowsOrdinaryDescendantsTakeoverAgainstValueIfSpecialAmountFails := .no}
private def atYield := orderFarm false .expresslyAtEarningsValue
private def atFloor := orderFarm false (.expresslyAtSetPrice 95000)
private def higherPrice := orderFarm false (.expresslyAtSetPrice 120000)
private def tooLow := orderFarm false (.expresslyAtSetPrice 90000)
private def ambiguous := orderFarm false .genuineDoubtAfterInterpretingTheWill
private def unknownTerm := orderFarm false .interpretationUnknown
private def spouseFarm := orderFarm true (.expresslyAtSetPrice 120000)
private def wrongFarm : FarmTakeover := ⟨atFloor.matter.clause.key,farm,.expresslyAtSetPrice 95000,appraisal "Fremde Hofstelle" 560,.yes,.yes,.yes⟩
private def noAppraisal : FarmTakeover := ⟨atYield.matter.clause.key,farm,.expresslyAtEarningsValue,
  {appraisal farm 560 with sustainablyObtainableNetIncome := none,earningsValueCents := none},.yes,.yes,.yes⟩
private def notFarm : FarmTakeover := {wrongFarm with legallyQualifiesAsLandgut := .no}
private def asset : TakenObject := .item ordinaryAsset .movable .yes
private def general (o : TakenObject) : Order := {
  matter := matter (clause .takeoverByDescendant (takeoverSubject o.id child.person))
  distribution := accounts
  designated := .descendant child
  object := o
  term := .ordinary (some ⟨accounts.subject,o.id,550,1200,.yes⟩)
  personNamedInThisTakeoverClause := child.person
  rightRefersToThisSpecificObjectInThisPartition := .yes}
private def regular := general asset
private def completeMass := general (.wholePool active.continuedPool .yes)
private def wrongOrdinarySpouse : Order := {
  regular with
  designated := .survivingSpouse d.survivor ⟨.yes,{}⟩
  matter := matter (clause .takeoverLandBySurvivor (takeoverSubject ordinaryAsset d.survivor))
  personNamedInThisTakeoverClause := d.survivor}
private def alternativeClause := clause .takeoverByDescendant (takeoverSubject ordinaryAsset another.person)
private def currentConsentCannotCoverNewRecipient : Order := {regular with
  designated := .descendant another
  personNamedInThisTakeoverClause := another.person
  matter.clause := alternativeClause}
private def separatelyConsentedRecipient : Order := {currentConsentCannotCoverNewRecipient with
  matter := matter alternativeClause}
private def valueFallback : Order := {tooLow with
  clauseAllowsOrdinaryDescendantsTakeoverAgainstValueIfSpecialAmountFails := .yes
  ordinaryFallbackValue := some ⟨accounts.subject,farm,560,135000,.yes⟩}
private def deed (o : Order) (date : Tick) : TakeoverExercise :=
  ⟨"Wirksame Ausübung J5",o.object.id,o.designated.person,.known date,.yes,.unknown,.unknown,.yes,.unknown,.unknown,.yes⟩
private def acted : Exercise := ⟨regular.matter.clause.key,deed regular 550,regular.designated⟩
private def actualSpouse : Exercise := ⟨spouseFarm.matter.clause.key,deed spouseFarm 560,spouseFarm.designated⟩
private def statusBeforeLaterDeath : Recipient := .survivingSpouse d.survivor ⟨.yes,.known 560⟩
private def sameMarkActualSpouse : Exercise := {actualSpouse with
  interestWhenExercised := statusBeforeLaterDeath
  event.survivorActedBeforeTheLaterDeathWithinSameTick := .yes}
private def premature : Exercise := {acted with event.exercisedAt := .known 515}
private def allocatedLater : Distribution := {accounts with
  point := pointAt 630
  phase.progress := .completed ⟨.known 590,.yes,.unknown⟩}
private def evaluatedAfterCompletion : Order := {regular with
  distribution := allocatedLater
  object := .item ordinaryAsset .movable .no}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 62000
set_option maxHeartbeats 280000000

theorem ordinary_offer_covers_both_specific_item_and_full_pool_only_for_this_descendant :
    regular.right.established ∧ completeMass.right.established ∧
    ({regular with designated := .descendant another}.right).established false ∧
    ({regular with object := .item ordinaryAsset .movable .no}.right).established false ∧
    wrongOrdinarySpouse.right.established false ∧
    ({atYield with term := .farm notFarm}.farmCase).established false :=
  by decide

theorem reused_notarial_consent_does_not_cover_a_different_beneficiary_for_the_same_item :
    currentConsentCannotCoverNewRecipient.object.id = regular.object.id ∧
    openGuard currentConsentCannotCoverNewRecipient.right ∧ separatelyConsentedRecipient.right.established :=
  by decide

theorem earnings_floor_clause_and_genuine_doubt_are_independently_checked :
    atYield.farmCase.established ∧ atYield.valuationAt 560 = some 95000 ∧
    atFloor.valuationAt 560 = some 95000 ∧ higherPrice.valuationAt 560 = some 120000 ∧
    tooLow.farmCase.established false ∧ tooLow.right.established false ∧ tooLow.valuationAt 560 = none ∧
    valueFallback.right.established ∧ valueFallback.valuationAt 560 = some 135000 ∧
    ambiguous.valuationAt 560 = some 95000 ∧ openGuard unknownTerm.farmCase ∧ unknownTerm.valuationAt 560 = none ∧
    openGuard ({atFloor with term := .farm wrongFarm}.farmCase) ∧
    ({atYield with term := .farm noAppraisal}.farmCase).established ∧ ({atYield with term := .farm noAppraisal}.valuationAt 560) = none :=
  by decide

theorem survivor_path_remains_specific_to_the_farm_and_a_proved_personal_timing :
    spouseFarm.right.established ∧ spouseFarm.valuationAt 560 = some 120000 ∧
    (actualSpouse.amount spouseFarm) = some 120000 ∧
    openGuard ({actualSpouse with interestWhenExercised := statusBeforeLaterDeath}.incursReplacement spouseFarm) ∧
    (sameMarkActualSpouse.amount spouseFarm) = some 120000 ∧
    wrongOrdinarySpouse.right.established false :=
  by decide

theorem compensation_follows_proven_historical_exercise_and_its_independently_measured_value :
    (acted.incursReplacement regular).established ∧ (acted.amount regular) = some 1200 ∧
    (premature.incursReplacement regular).established false ∧ evaluatedAfterCompletion.right.established false ∧
    (acted.incursReplacement evaluatedAfterCompletion).established ∧ (acted.amount evaluatedAfterCompletion) = some 1200 ∧
    (acted.incursReplacement {regular with term := .ordinary none}).established ∧
    (acted.amount {regular with term := .ordinary none}) = none :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"FGTU-" ++ id,story,findings,some d.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "EINZELSACHE-ODER-GANZES-GESAMTGUT-BEI-TEILUNG" "Der bezeichnete anteilsberechtigte Abkömmling darf je nach konkreter Klausel einen Gegenstand oder die ganze Masse gegen Wertersatz übernehmen."
    (regular.rules ++ completeMass.rules ++ {regular with designated := .descendant another}.rules),
  demo "ANDERER-BEGUENSTIGTER-BRAUCHT-PASSENDE-ZUSTIMMUNG" "Der Gegenstand bleibt gleich. Die notarielle Zustimmung zum Übernahmerecht des ersten Abkömmlings gehört zu genau dieser Auswahl. Erst eine passend zugeordnete Zustimmung trägt die Anordnung für eine andere Person."
    (currentConsentCannotCoverNewRecipient.rules ++ separatelyConsentedRecipient.rules),
  demo "LANDGUT-PREIS-ZWISCHEN-ERTRAGSWERT-UND-BELEGTER-ANORDNUNG" "Der bestätigte Ertragswert des konkreten Landguts beträgt 95.000 Cent. Eine Festlegung auf 120.000 Cent erfüllt die Mindestgrenze. 90.000 Cent genügen nicht."
    ([atYield,atFloor,higherPrice,tooLow,valueFallback].flatMap (fun r => r.rules)),
  demo "ERTRAGSWERT-BEI-ECHTEM-ZWEIFEL-UND-OFFENE-AUSLEGUNG" "Ein nach der Auslegung tatsächlich verbleibender Zweifel löst die Ertragswertregel aus. Eine noch nicht geprüfte Auslegung oder ein Befund zu einem fremden Landgut bleibt offen."
    (ambiguous.rules ++ unknownTerm.rules ++ {atFloor with term := .farm wrongFarm}.rules ++ {atYield with term := .farm noAppraisal}.rules),
  demo "UEBERLEBENDER-KANN-DAS-LANDGUT-UEBERNEHMEN" "Die speziell zugewiesene Landgutübernahme gilt für den konkret überlebenden Ehegatten. Der allgemeine Aufgriff einer anderen Sache steht ihm allein nach dieser testamentarischen Regel nicht zu."
    (spouseFarm.rules (some actualSpouse) ++ wrongOrdinarySpouse.rules),
  demo "WERTERSATZ-ENTSTEHT-DURCH-TATSAECHLICHE-AUSUEBUNG" "Der Wertersatz von 1.200 Cent entsteht durch die belegte Ausübung. Die spätere Teilung beseitigt die frühere Entstehung nicht. Ohne bisherige Bezifferung bleibt der rechtliche Grund bestehen."
    (regular.rules (some acted) ++ evaluatedAfterCompletion.rules (some acted) ++
      {regular with term := .ordinary none}.rules (some acted) ++ regular.rules (some premature))]

def package : Package := ⟨"continued-community-testamentary-takeover","Testamentarisches Übernahmerecht und Landgutbewertung nach § 1515 BGB",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityTestamentaryTakeoverCases
