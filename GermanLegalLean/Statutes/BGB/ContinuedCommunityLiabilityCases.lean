import GermanLegalLean.Statutes.BGB.ContinuedCommunityLiability
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases

namespace GermanLegalLean.BGB.ContinuedCommunityLiabilityCases

open FamilySupport CommunityAssetHoldings CommunityJointManagement ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets
open ContinuedCommunityLiability
open ContinuedCommunityEntryCases (fixture)
open CommunityLiquidationBalances (DebtKey)

private def survivor := fixture.death.survivor
private def deceased := fixture.death.whoDied
private def common := "Gemeinsames Kind C7"
private def other := "Kind aus anderer Beziehung T7"
private def estate := fixture.death.estateId
private def former := fixture.death.former
private def clock : RefusalClock := ⟨former.agreement.contract.id,survivor,.known 416,.known 420,
  .no,.no,some 420,none,.yes,⟨420,462,.sixWeeks,.yes,.no,none,.unknown⟩⟩
private def caseFile : RefusalReview := ⟨fixture,clock,.none .yes,.none .yes⟩
private def continuing : ActiveContinuation := ⟨caseFile,.none .yes,"Fortgesetztes Gesamtgut J8",.yes⟩
private def survivorKey : DebtKey := ⟨"Schuld des überlebenden Ehegatten T5",survivor,"Gläubigerin C4"⟩
private def deceasedKey : DebtKey := ⟨"Frühere Gesamtgutsschuld E9",deceased,"Gläubiger N3"⟩
private def oldJoint : JointManagement := ⟨former,.joint "Ehevertragliche gemeinsame Verwaltung S1" .yes⟩
private def oldReview : CommunityJointLiability.PoolReview := ⟨⟨oldJoint,deceasedKey.id,deceasedKey.debtor,deceasedKey.creditor,.yes⟩,
  .single (.other "Ehezeitlicher offener Anspruch aus einem erfassten anderen Haftungsgrund" .yes)⟩
private def survivingDebt : ContinuedDebtReview := ⟨continuing,survivorKey,.ofSurvivor "Rechtswirksamer eigener Anspruch" .yes,.yes⟩
private def deceasedDebt : ContinuedDebtReview := ⟨continuing,deceasedKey,.ofDeceased (.joint oldReview) .yes,.yes⟩
private def notPreviouslyPool : ContinuedDebtReview := {deceasedDebt with
  origin := .ofDeceased (.separatelyEstablished deceasedKey former.agreement.contract.id 350 .no) .yes}
private def unknownPreviouslyPool : ContinuedDebtReview := {deceasedDebt with origin := .ofDeceased .unknown .yes}
private def foreignDebtFile : ContinuedDebtReview := {deceasedDebt with
  origin := .ofDeceased (.joint {oldReview with debt.creditor := "Anderer Gläubiger"}) .yes}
private def childDebt : ContinuedDebtReview := {survivingDebt with debt.debtor := common,origin := .other .yes}

private def openedLand : InitialMember := ⟨"Grundstück der Anfangsmasse A31","Geprüfter Eigentumstitel Q3",.known 190,.yes⟩
private def purchasedLater : InitialMember := ⟨"Später gekaufte Maschine D5","Rechtsgeschäftlicher Eigentumserwerb H8",
  .known 485,.yes⟩
private def opened : OpeningPool := ⟨continuing.continuedPool,410,[openedLand],.yes⟩
private def narrowerLiability : SurvivorLiabilityReview :=
  ⟨deceasedDebt,survivor,.causedOnlyByEntry deceasedKey 410 .yes,opened⟩
private def independentlyLiable : SurvivorLiabilityReview :=
  ⟨survivingDebt,survivor,.simultaneousIndependentGround survivorKey "Eigenständiger Schuldgrund" .yes,opened⟩
private def wrongEntry : SurvivorLiabilityReview := {narrowerLiability with basis := .causedOnlyByEntry deceasedKey 420 .yes}
private def contradictoryEntry : SurvivorLiabilityReview := {independentlyLiable with basis := .causedOnlyByEntry survivorKey 410 .yes}
private def incorrectlyRecordedLaterAsset : OpeningPool := {opened with assets := [openedLand,purchasedLater]}
private def evaluatedLaterInventory : OpeningPool := {opened with fixedAt := 510}
private def incompleteOpening : OpeningPool := {opened with assets := [],listingOfInitialPoolIsComplete := .unknown}

private def ceasedContinuation : SurvivorLiabilityReview := {narrowerLiability with
  liability.context.continuedPoolStillExistsAtAssessment := .no}
private def disputedOpeningTitle : OpeningPool := {opened with
  assets := [openedLand,{openedLand with belongedToThisShareOfInitialPool := .no}]}
private def unrelatedWholeRight : InitialMember := {openedLand with
  title := "Eintragung eines fremden Vollrechts"
  belongedToThisShareOfInitialPool := .no}
private def twoIndependentTitles : OpeningPool := {opened with assets := [openedLand,unrelatedWholeRight]}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 48000
set_option maxHeartbeats 130000000

theorem both_statutory_debt_origins_need_correct_party_and_previous_pool_affiliation :
    survivingDebt.poolDebt.established ∧ deceasedDebt.poolDebt.established ∧
    notPreviouslyPool.poolDebt.established false ∧ childDebt.poolDebt.established false ∧
    openGuard unknownPreviouslyPool.poolDebt ∧ openGuard foreignDebtFile.poolDebt ∧
    ({deceasedDebt with obligationExistsInThisLegalContext := .no}.poolDebt).established false := by
  decide

theorem personal_liability_and_the_narrower_hereditary_analogy_are_different :
    narrowerLiability.personal.established ∧ narrowerLiability.onlyBecauseOfEntry.established ∧
    independentlyLiable.personal.established ∧ independentlyLiable.onlyBecauseOfEntry.established false ∧
    ({narrowerLiability with survivor := common}.personal).established false ∧
    openGuard wrongEntry.onlyBecauseOfEntry ∧ openGuard contradictoryEntry.onlyBecauseOfEntry ∧
    openGuard ceasedContinuation.personal ∧
    ({ceasedContinuation with liability.obligationExistsInThisLegalContext := .no}.personal).established false := by
  decide

theorem only_the_specific_historical_opening_assets_supply_the_analogous_liability_mass :
    (opened.hasItem continuing openedLand.item).established ∧
    (opened.hasItem continuing purchasedLater.item).established false ∧
    (incorrectlyRecordedLaterAsset.hasItem continuing purchasedLater.item).established false ∧
    openGuard (evaluatedLaterInventory.hasItem continuing openedLand.item) ∧
    openGuard (incompleteOpening.hasItem continuing openedLand.item) ∧
    ({opened with assets := [openedLand,openedLand]}.hasItem continuing openedLand.item).established ∧
    (twoIndependentTitles.hasItem continuing openedLand.item).established ∧
    (twoIndependentTitles.hasExactTitle continuing openedLand.item openedLand.title).established ∧
    (twoIndependentTitles.hasExactTitle continuing openedLand.item "Eintragung eines fremden Vollrechts").established false ∧
    openGuard (disputedOpeningTitle.hasItem continuing openedLand.item) ∧
    ((disputedOpeningTitle.hasItem continuing openedLand.item).gaps.any (fun premise => premise.evidence == .disputed)) = true := by
  decide

theorem descendants_are_not_personally_bound_by_continuation_but_the_survivor_and_ordinary_debtor_are_separate :
    (deceasedDebt.descendantNotPersonalFromContinuation common).established ∧
    (survivingDebt.descendantNotPersonalFromContinuation common).established ∧
    (deceasedDebt.descendantNotPersonalFromContinuation other).established false ∧
    (deceasedDebt.descendantNotPersonalFromContinuation survivor).established false ∧
    (childDebt.descendantNotPersonalFromContinuation common).established false ∧ narrowerLiability.personal.established := by
  decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGL-" ++ id,story,branches,some fixture.death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "EIGENE-VERBINDLICHKEIT-DES-UEBERLEBENDEN" "Kai hat eine eigenständig begründete persönliche Schuld. Geprüft werden die Zugehörigkeit zur fortgesetzten Masse und die eigene persönliche Haftung."
    (independentlyLiable.rules openedLand.item ++ [survivingDebt.descendantRule common]),
  demo "SCHULD-DES-VERSTORBENEN-BEREITS-GESAMTGUTSSCHULD" "Die konkret bezeichnete Schuld der Verstorbenen war in der früheren ehelichen Gütergemeinschaft eine Gesamtgutsverbindlichkeit. Kais persönliche Haftung beruht allein auf der Fortsetzung."
    (narrowerLiability.rules openedLand.item ++ [deceasedDebt.descendantRule common]),
  demo "SCHULD-DES-VERSTORBENEN-FRUEHER-NICHT-GESAMTGUTSSCHULD" "Die zugeordnete Verbindlichkeit der Verstorbenen war nach gesonderter Prüfung keine Verbindlichkeit der früheren ehelichen Gütergemeinschaft."
    [notPreviouslyPool.rule],
  demo "FRUEHERE-HAFTUNG-AUS-ANDERER-GLAEUBIGERAKTE" "Der vorgelegte frühere Befund zur Gesamtgutshaftung betrifft eine Forderung eines anderen Gläubigers."
    [foreignDebtFile.rule],
  demo "ALTERNATIVE-EIGENE-SCHULD-DES-ABKOEMMLINGS" "Das gemeinsame Kind handelt selbst und begründet eine eigene Verbindlichkeit. Diese wird getrennt von einer Verbindlichkeit des überlebenden Ehegatten oder der Verstorbenen bewertet."
    [childDebt.rule,childDebt.descendantRule common],
  demo "ANFANGSBESTAND-GEGEBEN" "Das Grundstück stand im rechtlich bestätigten Anfangsbestand an Tag 410."
    (narrowerLiability.rules openedLand.item),
  demo "ZWEI-TITEL-AM-SELBEN-GEGENSTAND" "Für denselben Gegenstand ist ein eigener Titel der Anfangsmasse belegt. Das behauptete fremde Vollrecht fällt dagegen nicht in die beschränkte Haftungsmasse."
    (let reviewed := {narrowerLiability with opening := twoIndependentTitles}
     reviewed.rules openedLand.item ++ [reviewed.titleRule openedLand.item openedLand.title,
       reviewed.titleRule openedLand.item "Eintragung eines fremden Vollrechts"]),
  demo "NACH-EINTRITT-ERWORBENES-OBJEKT" "Die Maschine wurde zwar in der Fortsetzung erworben, aber erst an Tag 485 und damit nach dem für die entsprechende Erbenhaftung maßgeblichen Anfangsbestand."
    (({narrowerLiability with opening := incorrectlyRecordedLaterAsset}).rules purchasedLater.item),
  demo "BESTANDSLISTE-AM-FALSCHEN-TAG" "Die vorgelegte Bestandsliste stammt von Tag 510. Der maßgebliche Eintritt war an Tag 410."
    (({narrowerLiability with opening := evaluatedLaterInventory}).rules openedLand.item),
  demo "ANFANGSLISTE-WIDERSPRUCH-ZUM-SELBEN-TITEL" "Die historischen Aufzeichnungen ordnen denselben Rechtstitel einmal der historischen Anfangsmasse zu und schließen ihn in einer anderen belastbaren Zeile ausdrücklich aus."
    (({narrowerLiability with opening := disputedOpeningTitle}).rules openedLand.item),
  demo "NACH-BEENDIGUNG-FORTBESTEHEN-DER-PERSOENLICHEN-HAFTUNG-OFFEN" "Die fortgesetzte Gütergemeinschaft ist inzwischen beendet. Die noch einschlägige persönliche Haftung für die konkrete Forderung ist nach Beendigung gesondert zu beurteilen."
    (ceasedContinuation.rules openedLand.item),
  demo "NACH-BEENDIGUNG-GEPRUEFTE-NICHTEXISTENZ-DER-SCHULD" "Die Masse ist beendet. Für die aktuelle Prüfung ist das Erlöschen genau der konkret bezeichneten Schuld nachgewiesen."
    (({ceasedContinuation with liability.obligationExistsInThisLegalContext := .no}).rules openedLand.item),
  demo "WIDERSPRUCH-PERSOENLICHE-HAFTUNGSGRUNDLAGEN" "Für dieselbe persönliche Schuld sind sowohl ein selbstständiger persönlicher Schuldgrund als auch der ausschließliche Eintritt durch die Fortsetzung ausdrücklich behauptet."
    (contradictoryEntry.rules openedLand.item),
  demo "NICHT-ANTEILSBERECHTIGTES-KIND" "Das Kind aus der anderen Beziehung hat für die konkrete Schuld keine anteilsberechtigte Stellung in der Fortsetzung."
    [deceasedDebt.descendantRule other]]

def package : Package :=
  ⟨"continued-community-liability","Gesamtgutsschulden und persönliche Haftung bei fortgesetzter Gütergemeinschaft (§§ 1488–1489 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityLiabilityCases
