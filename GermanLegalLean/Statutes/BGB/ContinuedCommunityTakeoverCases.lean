import GermanLegalLean.Statutes.BGB.ContinuedCommunityTakeover
import GermanLegalLean.Statutes.BGB.ContinuedCommunityDistributionCases

namespace GermanLegalLean.BGB.ContinuedCommunityTakeoverCases

open FamilySupport ContinuedCommunitySuccession ContinuedCommunitySettlement
open ContinuedCommunityDistribution ContinuedCommunityTakeover
open ContinuedCommunitySettlementCases (survivor child interest oldPool survivorSide retained divided pointAt)
open ContinuedCommunityDistributionCases (pendingDistribution exact judicialEnding)

private def earlier := oldPool.review.death
private def stored := "Erhaltenes Schmuckstück G8"
private def certainItem : TakenObject := .item stored .movable .yes
private def collectClaim : TakenObject := .item stored .receivable .yes
private def whole : TakenObject := .wholePool pendingDistribution.subject .yes
private def forItem : TakeoverContext := ⟨pendingDistribution,certainItem,exact 7500,.unknown⟩
private def forWhole : TakeoverContext := {forItem with target := whole}
private def direct : SurvivorTakeover := ⟨forItem,survivorSide,⟨.yes,{}⟩⟩
private def directsWhole : SurvivorTakeover := {direct with context := forWhole}
private def directValueUnclear : SurvivorTakeover := {direct with context.value := ⟨7500,.unknown⟩}
private def passedAway : SurvivorTakeover := {direct with history := ⟨.no,.known 550⟩}
private def disputedSurvival : SurvivorTakeover := {direct with history := ⟨.yes,.known 550⟩}
private def byHeir : HeirAssertion := ⟨"Spätere Erbin T9","Behauptetes Übernahmerecht J6",survivor,.yes,.yes,.known 550⟩
private def successorPretends : SurvivorTakeover := {passedAway with survivor := .estate byHeir.assertedBy "Späterer Nachlass M3" .yes}
private def actualOwnExercise : TakeoverExercise := ⟨"Eigene Übernahme H2",stored,survivor,.known 555,.yes,.unknown,.unknown,.yes,.yes,.unknown,.unknown⟩

private def subsequentDeathAndDelivery : SurvivorTakeover := {passedAway with
  history := ⟨.no,.known 580⟩
  context.target := .item stored .movable .no
  context.distribution := ⟨divided,pointAt 620⟩}
def fromCourt : Distribution := ⟨⟨.courtOrder judicialEnding,.stillUndivided .yes⟩,pointAt 570⟩
private def judicialItem : TakeoverContext := {forItem with distribution := fromCourt}
private def survivorAfterCourt : SurvivorTakeover := {direct with context := judicialItem}
private def judicialBeforeFinality : TakeoverContext := {judicialItem with distribution.point := pointAt 545}
private def wrongCourtAct := {judicialEnding with decision.application := "Unbeteiligter Antrag S8"}
private def unrelatedCourt : TakeoverContext := {judicialItem with distribution.phase.ending := .courtOrder wrongCourtAct}
private def differentOrigin : Ending := .establishedElsewhere judicialEnding.formal "Dokument X3 mit ungeklärter Rechtsgrundlage" .yes
private def otherwiseUndecided : TakeoverContext := {forItem with distribution.phase.ending := differentOrigin}

private def secondChild := "Anteilsberechtigter Abkömmling V5"
private def secondShare : ContinuedInterest := ⟨oldPool.continuedPool,secondChild,"Anteil L7",
  .earlierReplacement "Anteil L7" (.known 460) .yes,.yes⟩
private def participants : InterestRoster := ⟨[interest,secondShare],.yes⟩
private def exclusiveTitle : EarlierTitle := ⟨earlier.former.agreement.contract.id,stored,earlier.whoDied,.personalUse .yes,.unknown⟩
private def originalGift : EarlierTitle := {exclusiveTitle with basis := .acquired earlier.whoDied .gift (.known 333) .yes}
private def originalContribution : EarlierTitle := {exclusiveTitle with basis := .contributed earlier.whoDied .yes}
private def acquiredTooLate : EarlierTitle := {exclusiveTitle with basis := .acquired earlier.whoDied .inheritance (.known 435) .yes}
private def groupTakeover : DescendantTakeover := ⟨judicialItem,exclusiveTitle,participants⟩
private def act : TakeoverExercise := ⟨"Gemeinsame Übernahme B3",stored,fromCourt.subject,.known 565,.yes,.unknown,.unknown,.yes,.unknown,.unknown,.unknown⟩
private def joint : JointTakeoverAct := ⟨act,[
  ⟨child,act.document,stored,560,.yes⟩,⟨secondChild,act.document,stored,565,.yes⟩]⟩
private def singly : JointTakeoverAct := {joint with signatures := [
  ⟨child,act.document,stored,565,.yes⟩,⟨secondChild,act.document,stored,565,.no⟩]}
private def laterGroupDivision : DescendantTakeover := {groupTakeover with
  context.target := .item stored .movable .no
  context.distribution := ⟨⟨fromCourt.phase.ending,.completed ⟨.known 595,.yes,.unknown⟩⟩,pointAt 620⟩}
private def exactGroupValueOpen : DescendantTakeover := {laterGroupDivision with context.value := ⟨7500,.unknown⟩}
private def notSettledAllSignatures : JointTakeoverAct := {joint with signatures := [⟨child,act.document,stored,565,.yes⟩]}

private def bguard (entries : List (Branch String)) (id : String) : Guard :=
  (entries.find? (fun entry => entry.id == id)).map (·.guard) |>.getD .bottom
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 58000
set_option maxHeartbeats 230000000

theorem living_survivor_may_take_entire_mass_or_item_against_value_without_passage_to_heir :
    direct.applies.established ∧ directsWhole.applies.established ∧ directValueUnclear.applies.established ∧
    (bguard (direct.rules (some actualOwnExercise) none) "ueberlebender-schuldet-wertersatz-nach-ausuebung").established ∧
    openGuard (bguard (directValueUnclear.rules (some actualOwnExercise) none) "ueberlebender-schuldet-wertersatz-nach-ausuebung") ∧
    (bguard (directValueUnclear.rules (some actualOwnExercise) none) "wertersatzpflicht-entstand-aus-der-ausgeuebten-uebernahme").established ∧
    subsequentDeathAndDelivery.applies.established false ∧ (subsequentDeathAndDelivery.replacementArose actualOwnExercise).established ∧
    openGuard (passedAway.replacementArose actualOwnExercise) ∧
    passedAway.applies.established false ∧ openGuard disputedSurvival.applies ∧
    (byHeir.noTransfer forItem).established ∧ successorPretends.applies.established false :=
  by decide

theorem proper_final_order_switches_survivor_and_descendant_legal_routes :
    survivorAfterCourt.applies.established false ∧ groupTakeover.applies.established ∧
    ({groupTakeover with context := judicialBeforeFinality}.applies).established false ∧
    ({groupTakeover with context := unrelatedCourt}.applies).established false ∧
    openGuard ({direct with context := otherwiseUndecided}.applies) ∧
    openGuard ({groupTakeover with context := otherwiseUndecided}.applies) :=
  by decide

theorem only_particular_objects_that_would_have_been_available_to_deceased_can_be_taken :
    groupTakeover.applies.established ∧
    ({groupTakeover with earlier := originalGift}.applies).established ∧
    ({groupTakeover with earlier := originalContribution}.applies).established ∧
    ({groupTakeover with earlier := acquiredTooLate}.applies).established false ∧
    ({groupTakeover with context.target := collectClaim}.applies).established false ∧
    ({groupTakeover with context.target := whole, earlier.item := fromCourt.subject}.applies).established false :=
  by decide

theorem valid_group_exercise_proves_actual_value_only_with_all_parties :
    (groupTakeover.collectiveExercise joint).established ∧
    (groupTakeover.collectiveExercise singly).established false ∧
    openGuard (groupTakeover.collectiveExercise notSettledAllSignatures) ∧
    (bguard (groupTakeover.rules (some joint)) "wertersatz-nach-gemeinsam-ausgeuebter-uebernahme").established ∧
    laterGroupDivision.applies.established false ∧ (laterGroupDivision.collectiveExercise joint).established ∧
    (bguard (exactGroupValueOpen.rules (some joint)) "wertersatzpflicht-entstand-aus-der-gemeinschaftlichen-ausuebung").established ∧
    openGuard (bguard (exactGroupValueOpen.rules (some joint)) "wertersatz-nach-gemeinsam-ausgeuebter-uebernahme") :=
  by decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGUN-" ++ id,story,branches,some pendingDistribution.phase.lastReview,[],[]⟩

def cases : List PackageCase := [
  demo "UEBERLEBENDER-KANN-GANZES-GESAMTGUT-UEBERNEHMEN" "Der Überlebende lebt weiterhin und die Gemeinschaft wurde auf anderem wirksamen Weg als durch gerichtlichen §-1495-Beschluss beendet."
    (directsWhole.rules none none),
  demo "UEBERLEBENDER-UEBERNIMMT-BEZEICHNETEN-GEGENSTAND" "Das Schmuckstück gehört zum konkreten Gesamtgut. Der Überlebende übt das Recht auf dieses Stück aus. Der Wertersatz ist mit 7.500 Cent festgestellt."
    (direct.rules (some actualOwnExercise) none),
  demo "ERBE-HAELT-RECHT-FUER-VERERBLICH" "Der Überlebende starb später. Seine Erbin möchte das persönliche Recht durch Erbfolge erwerben."
    (successorPretends.rules none (some byHeir)),
  demo "DAMALIGE-UEBERNAHME-TROTZ-SPAETEREN-TODES" "Der Überlebende übernahm das Stück wirksam vor seinem späteren Tod. Die Masse ist später geteilt worden."
    (subsequentDeathAndDelivery.rules (some actualOwnExercise) none),
  demo "GEMEINSAME-UEBERNAHME-WERT-OFFEN-SPAETER-GETEILT" "Die Gruppe übernahm das Stück bereits wirksam. Die Masse ist inzwischen geteilt. Ob und in welcher Höhe heute noch ein Anspruch besteht, ist offen."
    (exactGroupValueOpen.rules (some joint)),
  demo "AUFHEBUNGSBESCHLUSS-ERLASSEN-NOCH-NICHT-RECHTSKRAEFTIG" "Der tatsächlich zugeordnete gerichtliche Beschluss ist erlassen. Gefragt wird für Tag 545, vor Rechtskraft an Tag 550."
    ({groupTakeover with context := judicialBeforeFinality}.rules none),
  demo "RECHTSKRAEFTIGER-BESCHLUSS-SCHLIESST-UEBERLEBENDEN-AUS" "Am späteren Stichtag ist derselbe konkret zugeordnete Aufhebungsbeschluss nach §§ 1495–1496 rechtskräftig. Das Schmuckstück wäre dem zuerst Verstorbenen zur Übernahme offen gestanden."
    (survivorAfterCourt.rules none none ++ groupTakeover.rules (some joint)),
  demo "BESCHLUSS-AUS-FREMDER-AKTE" "Ein als einschlägig behaupteter Gerichtsbeschluss stützt sich nachweislich auf einen anderen Antrag."
    ({groupTakeover with context := unrelatedCourt}.rules none),
  demo "ZWEI-BEGUENSTIGTE-FRUEHERE-ERWERBSWEGE" "Der zugeordnete Gegenstand wurde in einer Variante vom Verstorbenen eingebracht, in der anderen Variante während der ursprünglichen Gütergemeinschaft geschenkt."
    ({groupTakeover with earlier := originalContribution}.rules none ++ {groupTakeover with earlier := originalGift}.rules none),
  demo "EINZELNE-ODER-OFFENE-ZUSTIMMUNG" "Die gesetzliche Gruppenbefugnis ist belegt. Für die Ausübung fehlt in einer Variante die Mitwirkung der zweiten Person eindeutig, in der anderen ist ihre Mitwirkung offen."
    (groupTakeover.rules (some singly) ++ groupTakeover.rules (some notSettledAllSignatures))]

def package : Package :=
  ⟨"continued-community-takeover","Übernahme des Gesamtguts oder einzelner Gegenstände gegen Wertersatz (§ 1502 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityTakeoverCases
