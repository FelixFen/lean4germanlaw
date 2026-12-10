import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases

namespace GermanLegalLean.BGB.ContinuedCommunityAssetsCases

open FamilySupport CommunityAssetHoldings ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets
open ContinuedCommunityEntryCases (fixture)

private def survivor := fixture.death.survivor
private def sameChild := "Gemeinsames Kind C7"
private def grandchild := "Gemeinsames Enkelkind E3"
private def otherChild := "Kind aus anderer Beziehung T7"
private def estate := fixture.death.estateId
private def former := fixture.death.former
private def clock : RefusalClock := ⟨former.agreement.contract.id,survivor,.known 416,.known 420,
  .no,.no,some 420,none,.yes,⟨420,462,.sixWeeks,.yes,.no,none,.unknown⟩⟩
private def proceeding : RefusalReview := ⟨fixture,clock,.none .yes,.none .yes⟩
private def continuing : ActiveContinuation := ⟨proceeding,.none .yes,"Fortgesetzte Masse N18",.yes⟩

private def formerAsset (item : String) : Asset := ⟨former.marriage,former.agreement.contract.id,item,survivor,
  "Ursprünglicher Eigentumstitel " ++ item,.initial .yes,.yes,.yes,.yes⟩
private def formerlyCommon (item : String) : Classification := ⟨former,formerAsset item,[],.yes⟩

private def old : AssetReview := ⟨continuing,"Eheliches Grundstück A4","Eigentum Altbestand",survivor,
  .formerPool (formerlyCommon "Eheliches Grundstück A4") .yes (.none .yes),.none .yes,.none .yes,.yes,.unknown⟩
private def separateAward : OutsiderAward := ⟨old.item,estate,otherChild,.known 430,.yes,.yes⟩
private def awarded : AssetReview := {old with
  origin := .formerPool (formerlyCommon old.item) .yes (.awarded separateAward)}
private def awardForAnother : AssetReview := {old with
  origin := .formerPool (formerlyCommon old.item) .yes (.awarded {separateAward with item := "Anderes Objekt"})}
private def awardUncertain : AssetReview := {old with
  origin := .formerPool (formerlyCommon old.item) .yes .unknown}
private def incorrectAwardee : AssetReview := {old with
  origin := .formerPool (formerlyCommon old.item) .yes (.awarded {separateAward with descendant := sameChild})}

private def laterDisposed : AssetReview := {old with stillHeldWithThisTitle := .no}
private def laterEnded : AssetReview := {old with context.continuedPoolStillExistsAtAssessment := .no}

private def acquiredFromEstate : AssetReview := ⟨continuing,"Nachlassgegenstand A87","Durch Erwerb aus Nachlass",survivor,
  .inheritedBySurvivor estate (.known 420) .yes,.none .yes,.none .yes,.yes,.unknown⟩
private def acquiredLater : AssetReview := ⟨continuing,"Schiff T6","Rechtserwerb nach Eintritt",survivor,
  .laterForSurvivor (.known 435) .yes .unknown,.none .yes,.none .yes,.yes,.unknown⟩
private def laterAcquiredBeforeLaterEnd : AssetReview := {acquiredLater with
  context.continuedPoolStillExistsAtAssessment := .no
  sameContinuedPoolStillExistedAtAcquisition := .yes}
private def unknownEarlierContinuity : AssetReview := {acquiredLater with
  context.continuedPoolStillExistsAtAssessment := .no}
private def rightlyAcquiredTooLate : AssetReview := {laterAcquiredBeforeLaterEnd with sameContinuedPoolStillExistedAtAcquisition := .no}
private def laterButInTheSameTickAsEnding : AssetReview := {rightlyAcquiredTooLate with
  origin := .laterForSurvivor (.known 410) .yes .yes}
private def nearEntry : AssetReview := {acquiredLater with origin := .laterForSurvivor (.known 410) .yes .unknown}
private def merelyOldChildAsset : AssetReview := ⟨continuing,"Eigene Münzsammlung des Kindes","Eigener ursprünglicher Titel",sameChild,
  .childOwnsAtEntry .yes,.none .yes,.none .yes,.yes,.unknown⟩
private def childLaterAsset : AssetReview := {merelyOldChildAsset with
  item := "Später gekaufte Beteiligung des Kindes"
  origin := .childAcquiresLater (.known 475) .yes .unknown}

private def formerReservedAsset : Classification := {
  community := former
  asset := formerAsset "Früheres Vorbehaltsgut R71"
  reservations := [.transfer ⟨"Früheres Vorbehaltsgut R71",survivor,"Person A5",.known 160,.gift .yes .yes⟩]
  allReservationPathsReviewed := .yes}
private def previousReservation : AssetReview := {old with
  item := formerReservedAsset.asset.id
  reservations := .earlier formerReservedAsset .yes
  origin := .unknown}
private def fromTestament : AssetReview := {acquiredFromEstate with
  reservations := .testamentOrGift ⟨acquiredFromEstate.item,survivor,fixture.death.whoDied,.known 420,
    .testamentary "Letztwillige Bestimmung A48" .yes⟩ acquiredFromEstate.title .yes}
private def fromGift : AssetReview := {acquiredLater with
  reservations := .testamentOrGift ⟨acquiredLater.item,survivor,"Schenker L8",.known 435,.gift .yes .yes⟩ acquiredLater.title .yes}
private def giftWrongTime : AssetReview := {fromGift with
  reservations := .testamentOrGift ⟨acquiredLater.item,survivor,"Schenker L8",.known 430,.gift .yes .yes⟩ acquiredLater.title .yes}
private def giftTransferUncertain : AssetReview := {fromGift with
  reservations := .testamentOrGift ⟨acquiredLater.item,survivor,"Schenker L8",.known 435,.gift .yes .unknown⟩ acquiredLater.title .yes}
private def unrelatedTestator : AssetReview := {fromTestament with
  reservations := .testamentOrGift ⟨acquiredFromEstate.item,survivor,"Person aus einem anderen Erbfall",.known 420,
    .testamentary "Anderes Testament L23" .yes⟩ acquiredFromEstate.title .yes}
private def unrelatedTransferTitle : AssetReview := {fromGift with
  reservations := .testamentOrGift ⟨acquiredLater.item,survivor,"Schenker L8",.known 435,.gift .yes .yes⟩
    "Anderer Titel zur gleichen Zeitmarke" .yes}
private def reservedOriginal : ReservedOrigin := ⟨former.marriage,continuing.continuedPool,survivor,"Vorbehaltsobjekt E56",420,.yes⟩
private def successorOf (ground : SuccessorGround) : AssetReview := {acquiredLater with
  reservations := .successor ⟨acquiredLater.item,reservedOriginal,.known 420,.known 435,ground,.yes⟩ .yes}

private def reservedCrossingDeath : AssetReview := {acquiredLater with
  reservations := .successor ⟨acquiredLater.item,
    {reservedOriginal with communityContract := former.agreement.contract.id,atRelevantTime := 400},
    .known 400,.known 435,.replacementForDamage,.yes⟩ .yes}
private def wrongReservedOrigin : AssetReview := {acquiredLater with
  reservations := .successor ⟨acquiredLater.item,
    {reservedOriginal with communityContract := "Eine andere Gütergemeinschaft"},
    .known 420,.known 435,.exercisingAnExistingRight,.yes⟩ .yes}

private def formerSpecialAsset : Classification := {
  community := former
  asset := {formerAsset "Früheres Sondergut F2" with transferableThroughLegalTransaction := .no}
  reservations := []
  allReservationPathsReviewed := .yes}
private def previousSpecial : AssetReview := {previousReservation with
  item := formerSpecialAsset.asset.id
  reservations := .none .yes
  specialTreatment := .earlier formerSpecialAsset .yes}
private def newSpecial : AssetReview := {acquiredFromEstate with specialTreatment := .later .no}

private def land : ContinuedRegistryCorrection := ⟨continuing.continuedPool,old.item,"Berechtigung an Flurstück B7",
  survivor,sameChild,.land .no .yes,.yes,.yes⟩
private def vessel : ContinuedRegistryCorrection := {land with
  object := acquiredLater.item
  right := "Eigentumsrecht Schiff T6"
  register := .vessel .yes}
private def building : ContinuedRegistryCorrection := {vessel with register := .vesselUnderConstruction .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 52000
set_option maxHeartbeats 200000000

theorem former_assets_continue_but_confirmed_allotment_to_other_descendant_excludes_the_concrete_asset :
    old.common.established ∧ awarded.common.established false ∧
    (awarded.awardedToOther (.awarded separateAward)).established ∧
    openGuard awardForAnother.common ∧ openGuard awardUncertain.common ∧
    incorrectAwardee.common.established ∧
    ({old with context.continuedPoolStillExistsAtAssessment := .no}.common).established false := by
  decide

theorem surviving_spouse_acquisitions_and_child_owned_assets_follow_independent_routes :
    acquiredFromEstate.common.established ∧ acquiredLater.common.established ∧
    openGuard nearEntry.common ∧
    ({nearEntry with origin := .laterForSurvivor (.known 410) .yes .yes}.common).established ∧
    merelyOldChildAsset.childPrivate.established ∧ childLaterAsset.childPrivate.established ∧
    ({childLaterAsset with person := grandchild}.childPrivate).established ∧
    childLaterAsset.common.established false ∧
    ({childLaterAsset with person := otherChild}.childPrivate).established false := by
  decide

theorem earlier_and_new_reserved_properties_are_distinguished_from_ordinary_pool_acquisitions :
    previousReservation.reserved.established ∧ fromTestament.reserved.established ∧ fromGift.reserved.established ∧
    fromTestament.common.established false ∧ fromGift.common.established false ∧
    openGuard giftTransferUncertain.common ∧ openGuard giftWrongTime.reserved ∧
    openGuard unrelatedTestator.reserved ∧ openGuard unrelatedTestator.common ∧
    openGuard unrelatedTransferTitle.reserved := by
  decide

theorem substitution_supported_for_a_concretely_bound_prior_reserved_title_and_each_statutory_cause :
    ([.exercisingAnExistingRight,.replacementForDestruction,.replacementForDamage,.replacementForDeprivation,
      .legalTransactionRelatingToOriginal] : List SuccessorGround).all
      (fun ground => (successorOf ground).reserved.established) = true ∧
    (successorOf .replacementForDamage).common.established false ∧
    reservedCrossingDeath.reserved.established ∧ openGuard wrongReservedOrigin.reserved := by
  decide

theorem inherited_and_later_special_property_is_distinct_from_the_survivors_reservation :
    previousSpecial.special.established ∧ newSpecial.special.established ∧ newSpecial.common.established false ∧
    ({newSpecial with specialTreatment := .later .yes}.special).established false ∧
    openGuard ({newSpecial with specialTreatment := .later .unknown}.common) := by
  decide

theorem historical_legal_title_depends_on_acquisition_context_and_survives_later_disposal_or_ending :
    laterDisposed.becameCommon.established ∧ laterDisposed.common.established false ∧
    laterEnded.becameCommon.established ∧ laterEnded.common.established false ∧
    laterAcquiredBeforeLaterEnd.becameCommon.established ∧ laterAcquiredBeforeLaterEnd.common.established false ∧
    openGuard unknownEarlierContinuity.becameCommon ∧ rightlyAcquiredTooLate.becameCommon.established false ∧
    laterButInTheSameTickAsEnding.becameCommon.established false ∧
    (land.applies laterDisposed).established false := by
  decide

theorem analogous_register_correction_requires_identical_right_and_proper_continuing_roles :
    (land.applies old).established ∧ (vessel.applies acquiredLater).established ∧
    (building.applies acquiredLater).established ∧
    (land.applies awarded).established false ∧
    (land.applies childLaterAsset).established false ∧
    ({land with respondent := otherChild}.applies old).established false ∧
    openGuard ({land with rolesFitCorrespondingRegistryDuty := .unknown}.applies old) := by
  decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGV-" ++ id,story,branches,some fixture.death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "BISHERIGES-GESAMTGUT-SETZT-SICH-FORT" "Der zugeordnete Gegenstand gehörte bis zum ersten Todesfall zum ehelichen Gesamtgut. Er fällt keinem anderen Abkömmling besonders zu."
    (old.rules ++ [land.rule old]),
  demo "HISTORISCHER-TITEL-TROTZ-SPAETEREN-VERLUSTS" "Das Grundstück wurde beim Eintritt gemeinschaftlich und später wirksam aus der Masse veräußert. Geprüft werden getrennt der Erwerb, der aktuelle Massebestand und die Registermitwirkung."
    (laterDisposed.rules ++ [land.rule laterDisposed]),
  demo "HISTORISCHER-TITEL-TROTZ-SPAETERER-BEENDIGUNG" "Das Schiff wurde wirksam während der Fortsetzung erworben. Erst später wurde die Gütergemeinschaft beendet."
    laterAcquiredBeforeLaterEnd.rules,
  demo "KONKRETER-ZUFALL-AN-NICHT-ANTEILSBERECHTIGTES-KIND" "Der bezeichnete Gegenstand fällt bei der Nachlasszuordnung gerade dem Kind aus der anderen Beziehung zu, dessen Erbteil ohne Fortsetzung bestimmt ist."
    (awarded.rules ++ [land.rule awarded]),
  demo "ZUFALLSFESTSTELLUNG-BETRIFFT-ANDERES-OBJEKT" "Die vorgelegte Zuweisung betrifft einen anderen Gegenstand. Die konkrete Zuordnung des Grundstücks ist offen."
    awardForAnother.rules,
  demo "ERWERB-DES-UEBERLEBENDEN-AUS-DEM-NACHLASS" "Kai erwirbt den Titel nachweislich aus Hannas Nachlass. Vorbehalts- beziehungsweise Sondergutseigenschaft sind für diesen Gegenstand geprüft."
    acquiredFromEstate.rules,
  demo "SPAETERER-ERWERB-DES-UEBERLEBENDEN" "Kai erwirbt das Schiff nach Eintritt der Fortsetzung. Die zugehörige Berichtigung des Schiffsregisters wird mit dem berechtigten gemeinsamen Kind geprüft."
    (acquiredLater.rules ++ [vessel.rule acquiredLater,building.rule acquiredLater]),
  demo "ERWERB-GLEICHE-ZEITMARKE-WIE-EINTRITT" "Der spätere Erwerb des Überlebenden soll an derselben Zeitmarke wie der Eintritt der Fortsetzung stattgefunden haben. Die Reihenfolge innerhalb dieser Marke ist offen."
    nearEntry.rules,
  demo "EIGENES-VERMOEGEN-DES-KINDES-BEI-EINTRITT" "Die Münzsammlung gehörte schon bei Eintritt dem gemeinsamen Kind selbst."
    merelyOldChildAsset.rules,
  demo "SPAETERER-EIGENER-ERWERB-DES-KINDES" "Das gemeinsame Kind kauft nach Eintritt ein davon getrenntes eigenes Recht."
    childLaterAsset.rules,
  demo "VORBEHALTSGUT-HISTORISCH-FORTWIRKEND" "Kais früheres Vorbehaltsgut ist durch konkrete historische Beurteilung zugeordnet und verbleibt in dieser Eigenschaft bei ihm."
    previousReservation.rules,
  demo "VORBEHALTSGUT-DURCH-LETZTWILLIGE-BESTIMMUNG" "Der testamentarische Erwerb aus Hannas Nachlass wird in der wirksamen letztwilligen Verfügung ausdrücklich dem Vorbehaltsgut Kais zugeordnet."
    fromTestament.rules,
  demo "VORBEHALTSGUT-DURCH-ZUWENDUNG-EINES-DRITTEN" "Der Dritte wendet Kai einen Gegenstand unentgeltlich zu und bestimmt dabei die Vorbehaltseigenschaft."
    fromGift.rules,
  demo "GLEICHE-ZEITMARKE-ABER-FREMDER-ERBLASSER" "Für einen Gegenstand aus Hannas Nachlass ist nur eine Vorbehaltsbestimmung aus dem Testament einer anderen Person belegt. Beide konkreten Daten liegen an derselben Zeitmarke."
    unrelatedTestator.rules,
  demo "VORBEHALTSBESTIMMUNG-OFFEN" "Der konkrete unentgeltliche Erwerb steht fest. Die damalige Vorbehaltsbestimmung des Dritten ist noch nicht geprüft."
    giftTransferUncertain.rules,
  demo "VORBEHALTSGUT-ERSATZ-FUER-BESCHAEDIGUNG" "Die konkret bezeichnete Vorbehaltsposition des Überlebenden war bei der Beschädigung dem Vorbehaltsgut zugeordnet. Der spätere Ersatz ist genau diesem Ereignis zugeordnet."
    (successorOf .replacementForDamage).rules,
  demo "VORBEHALTSGUT-URSACHE-VOR-TOD-ERSATZ-DANACH" "Kais Vorbehaltsgut wurde noch in der ehelichen Gütergemeinschaft beschädigt. Der zugeordnete Ersatz wurde erst während der Fortsetzung erworben."
    reservedCrossingDeath.rules,
  demo "VORBEHALTSGUT-FREMDER-URSPRUNG" "Der vorgelegte historische Status betrifft eine andere Gütergemeinschaft."
    wrongReservedOrigin.rules,
  demo "SONDERGUT-HISTORISCH-FORTWIRKEND" "Die konkrete früher nicht durch Rechtsgeschäft übertragbare Rechtsposition bleibt dem Überlebenden als Sondergut zugeordnet."
    previousSpecial.rules,
  demo "SONDERGUT-AUS-ERWERB-DES-UEBERLEBENDEN" "Das in der Fortsetzung erworbene Recht ist nach der konkret geprüften gesetzlichen Regel nicht durch Rechtsgeschäft übertragbar."
    newSpecial.rules]

def package : Package :=
  ⟨"continued-community-assets","Gesamtgut, Vorbehaltsgut und Sondergut der fortgesetzten Gütergemeinschaft (§§ 1485–1486 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityAssetsCases
