import GermanLegalLean.Statutes.BGB.CommunitySoleManagement

namespace GermanLegalLean.BGB.CommunitySoleManagementCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe GV61","Lara Voß","Aslan Müller"⟩
private def marriage : Couple := ⟨spouses,200,600,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract := ⟨spouses,"Ehevertrag E19",.known 200,600,.existing marriage,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Vereinbarung der Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩
private def recording : JointRecording := ⟨contract.id,"Termin E8","Notar Kelm","Urkunde U9",
  ⟨spouses.first,spouses.first,"Termin E8",.known 200,.yes⟩,⟨spouses.second,spouses.second,"Termin E8",.known 200,.yes⟩,.yes⟩
private def side (name : String) : SpouseParticipation :=
  ⟨name,name,.personally,⟨some 45,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial recording,side spouses.first,side spouses.second,
  .noRestrictiveReferrals .yes,.known 200,.yes,.yes,.yes⟩
private def community : Community := ⟨agreement,400,.yes⟩
private def manager : SoleManagement :=
  ⟨community,.sole spouses.first "Verwaltungsklausel V18" .yes,spouses.first,spouses.second⟩

private def poolAsset (id title : String) : Classification :=
  ⟨community,⟨spouses,contract.id,id,spouses.second,title,.initial .yes,.yes,.yes,.yes⟩,[],.yes⟩
private def table := poolAsset "Tisch B52" "Beweglicher Vermögensgegenstand"
private def plot := poolAsset "Grundstück G47" "Grundstück der Gütergemeinschaft"
private def ship := poolAsset "Schiff S58" "Im Schiffsregister eingetragenes Seeschiff"
private def vesselWork := poolAsset "Schiffsbauwerk S31" "Bauregister eines Schiffsbauwerks"
private def taking : ManagementReview := ⟨manager,"Besitzergreifung B62",.possession table,.known 400,.yes,.yes⟩
private def alter : ManagementReview := ⟨manager,"Verfügung V49",.disposition table,.known 400,.yes,.yes⟩
private def courtCase : ManagementReview := ⟨manager,"Prozess P17",.litigation "Forderung des Gesamtguts",.known 400,.yes,.yes⟩
private def planned : ManagementReview := {taking with performed := {occurred := .no},performedByManagerForThisPool := .no}
private def original : OriginalPromise :=
  ⟨spouses,"Zusammenhang R51","Verpflichtung F12",spouses.first,.known 250,.entirePool,
    .inThisCommunity {manager with community.reviewedAt := 250},.yes⟩
private def premature : OriginalPromise := {original with
  promised := .known 180
  origin := .inThisCommunity {manager with community.reviewedAt := 180}}
private def massTransaction : Transaction :=
  ⟨manager,"Gesamte Veräußerung S7",original.series,"Gesamtes verwaltetes Vermögen",.undertaking,.yes,
    .outside .yes,.excludesGiftFromPool .yes,.yes⟩
private def finalWhole : Transaction := {massTransaction with
  id := "Vollzug der früheren Zusage"
  stage := .performance original .yes}
private def landPurchase : Transaction := {massTransaction with
  id := "Verpflichtung zum Grundstücksgeschäft"
  target := plot.asset.id
  protectedAsset := .land plot .yes
  wholePoolAffected := .no}
private def conveyance : Transaction := {landPurchase with id := "Vollzug des Grundstücksgeschäfts",stage := .disposition}
private def seagoing : Transaction := {conveyance with
  id := "Vollzug am eingetragenen Schiff"
  target := ship.asset.id
  protectedAsset := .ship ship .yes}
private def construction : Transaction := {landPurchase with
  id := "Verpflichtung zur Übertragung des Schiffsbauwerks"
  target := vesselWork.asset.id
  protectedAsset := .shipUnderConstruction vesselWork .yes}

private def gift : GratuitousDisposition := ⟨table,.yes,.no,.no⟩
private def gifting : Transaction := {conveyance with
  id := "Schenkung S81"
  target := table.asset.id
  protectedAsset := .outside .yes
  gift := .described gift}
private def moral := {gifting with gift := .described {gift with fulfillsMoralDuty := .yes}}
private def customary := {gifting with gift := .described {gift with fulfillsConsiderationOfDecency := .yes}}
private def plotGift := {conveyance with gift := .described ⟨plot,.yes,.yes,.no⟩}
private def fulfillGift : Transaction := {gifting with stage := .performance {original with content := .giftOfPoolAsset} .yes}
private def fulfillOutsidePromise : Transaction :=
  {gifting with stage := .performance {original with content := .giftNotAboutPool} .yes}

private def approval : PriorAssent := ⟨spouses,conveyance.id,spouses.second,.known 370,.yes⟩
private def request : CourtMotion := ⟨spouses,conveyance.id,spouses.first,spouses.second,
  "Familiengericht Berg","Ersatzantrag A43",.known 380,.yes,.yes,.yes,.yes,.neither,.no⟩

private def row (rows : List (Branch String)) (name : String) : Bool :=
  rows.any (fun b => b.id == name && b.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 28000
set_option maxHeartbeats 45000000

theorem authorised_manager_has_the_pool_powers_and_no_other_spouses_personal_debt_follows :
    row taking.rules "verwalter-kann-gesamtgut-in-besitz-nehmen" ∧
    row alter.rules "grundbefugnis-des-verwalters-zur-verfuegung" ∧
    row courtCase.rules "gesamtgutsprozess-durch-verwalter-im-eigenen-namen" ∧
    row alter.rules "anderer-ehegatte-durch-verwaltungshandlung-persoenlich-unverpflichtet" ∧
    row planned.rules "verwalter-kann-gesamtgut-in-besitz-nehmen" ∧
    (planned.relates noPersonalDebtSource).established false ∧
    ({courtCase with administrationConcernsThisPool := .no}.power ownLitigationSource).established false ∧
    ({taking with management.arrangement := .noProvision .yes}.relates possessionSource).established false ∧
    ({courtCase with performedByManagerForThisPool := .no}.relates ownLitigationSource).established false := by decide

theorem whole_pool_obligation_and_performance_need_distinct_consent_checks :
    massTransaction.wholeCommitment.established ∧ massTransaction.wholePerformance.established false ∧
    finalWhole.wholePerformance.established ∧ finalWhole.wholeCommitment.established false ∧
    ({finalWhole with stage := .performance premature .yes}.wholePerformance).established false ∧
    openGuard ({finalWhole with stage := .performance {original with origin := .unknown} .yes}.wholePerformance) ∧
    ({finalWhole with stage := .performance {original with enteredWithoutOtherSpousesConsent := .no} .yes}.wholePerformance).established false ∧
    openGuard ({finalWhole with stage := .performance {original with enteredWithoutOtherSpousesConsent := .unknown} .yes}.wholePerformance) := by decide

theorem land_ship_and_construction_registers_protect_their_exact_assets_and_stages :
    (landPurchase.assetCommitment plotCommitmentSource true).established ∧
    (landPurchase.assetDisposition plotDispositionSource true).established false ∧
    (conveyance.assetDisposition plotDispositionSource true).established ∧
    (seagoing.assetDisposition shipSource false).established ∧
    (construction.assetCommitment shipSource false).established ∧
    ({seagoing with protectedAsset := .ship ship .no}.assetDisposition shipSource false).established false ∧
    openGuard ({seagoing with protectedAsset := .ship plot .yes}.assetDisposition shipSource false) := by decide

theorem appropriate_consent_matches_this_spouse_this_transaction_and_the_earlier_time :
    conveyance.requiresConsent.established ∧
    (conveyance.clearOfConsentLimits (some approval)).established ∧
    ({approval with author := spouses.first}.covers conveyance plotDispositionSource).established false ∧
    ({approval with received := .known 420}.covers conveyance plotDispositionSource).established false ∧
    openGuard (conveyance.clearOfConsentLimits none) := by decide

theorem gifts_from_pool_and_performance_of_both_kinds_of_gift_promise_have_consultation_limits :
    gifting.giftConsent.established ∧
    (fulfillGift.giftPerformance true).established ∧
    (fulfillOutsidePromise.giftPerformance false).established ∧
    ({fulfillOutsidePromise with stage := .performance {original with
      content := .giftNotAboutPool
      promised := .known 190
      origin := .outsideThisCommunity .yes} .yes}.giftPerformance false).established ∧
    openGuard ({fulfillOutsidePromise with stage := .performance {original with
      content := .giftNotAboutPool
      promised := .known 190
      origin := .outsideThisCommunity .unknown} .yes}.giftPerformance false) ∧
    (fulfillOutsidePromise.giftPerformance true).established false ∧
    ({fulfillOutsidePromise with gift := .excludesGiftFromPool .yes}.giftPerformance false).established false ∧
    openGuard ({gifting with gift := .described {gift with fulfillsMoralDuty := .unknown}}.giftConsent) := by decide

theorem moral_duty_or_decency_exempts_gift_ground_and_does_not_remove_land_ground :
    moral.giftException.established ∧ customary.giftException.established ∧
    moral.giftConsent.established false ∧ customary.requiresConsent.established false ∧
    (customary.clearOfConsentLimits none).established ∧ plotGift.giftConsent.established false ∧
    (plotGift.assetDisposition plotDispositionSource true).established ∧ plotGift.requiresConsent.established := by decide

theorem replacement_needs_a_covered_necessary_transaction_and_refusal_or_impediment_with_danger :
    (request.available conveyance).established ∧
    ({request with familyCourtCompetentForMotion := .no}.available conveyance).established false ∧
    openGuard ({request with familyCourtCompetentForMotion := .unknown}.available conveyance) ∧
    ({request with necessaryForProperManagement := .no}.available conveyance).established false ∧
    ({request with refusedWithoutGoodReason := .no,prevented := .illness,dangerFromDelay := .yes}.available conveyance).established ∧
    ({request with refusedWithoutGoodReason := .no,prevented := .absence,dangerFromDelay := .no}.available conveyance).established false ∧
    openGuard ({request with refusedWithoutGoodReason := .no,prevented := .absence,dangerFromDelay := .unknown}.available conveyance) ∧
    ({request with transaction := gifting.id}.available gifting).established false := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"AV-" ++ id,description,rules,some contract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "BESITZERGREIFUNG-DURCH-ALLEINVERWALTER" "Die zur alleinigen Verwaltung berechtigte Ehefrau nimmt eine Sache des Gesamtguts in Besitz."
    taking.rules,
  demo "GEPLANTE-BESITZERGREIFUNG" "Die zur alleinigen Verwaltung berechtigte Ehefrau will eine Sache des Gesamtguts in Besitz nehmen. Die Handlung steht noch aus."
    planned.rules,
  demo "BESITZERGREIFUNG-OHNE-ALLEINVERWALTUNG" "Ein Ehegatte beruft sich bei bestehender gemeinsamer Verwaltung auf Alleinverwaltung."
    {taking with management.arrangement := .noProvision .yes}.rules,
  demo "VERFUEGUNG-AUS-VERWALTUNGSMACHT" "Die allein verwaltende Ehefrau verfügt über die zugeordnete Sache. Persönliche Bindung des anderen Ehegatten wird aus dieser Verwaltungshandlung gesondert geprüft."
    alter.rules,
  demo "GESAMTGUTSPROZESS-IM-EIGENEN-NAMEN" "Die allein verwaltende Ehefrau führt einen Rechtsstreit über das Gesamtgut."
    courtCase.rules,
  demo "VERPFLICHTUNG-UEBER-GESAMTGUT-IM-GANZEN" "Die Ehefrau verpflichtet sich zur Verfügung über das Gesamtgut im Ganzen."
    massTransaction.rules,
  demo "VOLLZUG-NACH-FEHLENDER-ZUSTIMMUNG" "Die Ehefrau hat die zugeordnete frühere Verpflichtung über das Gesamtgut ohne Zustimmung übernommen und beabsichtigt deren Erfüllung."
    finalWhole.rules,
  demo "VERPFLICHTUNG-VOR-GUETERGEMEINSCHAFT" "Die Verpflichtung liegt vor Beginn dieser Gütergemeinschaft. Die Akte behauptet gleichwohl, sie sei bereits in dieser Gütergemeinschaft eingegangen worden."
    ({finalWhole with stage := .performance premature .yes}.rules),
  demo "ZUSTIMMUNG-ZUR-FRUEHEREN-VERPFLICHTUNG-OFFEN" "Die frühere Verpflichtung ist der beabsichtigten Erfüllung zugeordnet. Der Befund zur damaligen Zustimmung fehlt."
    ({finalWhole with stage := .performance {original with enteredWithoutOtherSpousesConsent := .unknown} .yes}.rules),
  demo "GRUNDSTUECKSVERPFLICHTUNG" "Die Ehefrau verpflichtet sich zur Verfügung über ein Grundstück des Gesamtguts."
    landPurchase.rules,
  demo "GRUNDSTUECKSVERFUEGUNG" "Die Ehefrau will das konkret bezeichnete Grundstück des Gesamtguts übertragen."
    conveyance.rules,
  demo "EINGETRAGENES-SCHIFF" "Die Ehefrau will über ein eingetragenes Schiff des Gesamtguts verfügen."
    seagoing.rules,
  demo "SCHIFFSBAUWERK-VERPFLICHTUNG" "Die Ehefrau verpflichtet sich zur Verfügung über ein eingetragenes Schiffsbauwerk des Gesamtguts."
    construction.rules,
  demo "SCHIFF-EINTRAGUNG-FEHLT" "Das konkret bezeichnete Schiff ist im Schiffsregister nicht eingetragen."
    ({seagoing with protectedAsset := .ship ship .no}.rules),
  demo "SCHENKUNG-AUS-GESAMTGUT" "Die Ehefrau will eine Sache des Gesamtguts schenken. Die Voraussetzungen der Pflicht- oder Anstandsschenkung sind ausdrücklich ausgeschlossen."
    gifting.rules,
  demo "SITTLICHE-PFLICHT-NOCH-OFFEN" "Die beabsichtigte Schenkung aus dem Gesamtgut ist zugeordnet. Die Einordnung als Erfüllung einer sittlichen Pflicht ist offen."
    ({gifting with gift := .described {gift with fulfillsMoralDuty := .unknown}}.rules),
  demo "ZUVOR-GESAMTGUTSBEZOGENES-SCHENKUNGSVERSPRECHEN" "Die Ehefrau will das ohne Zustimmung abgegebene Schenkungsversprechen über die zugeordnete Sache aus dem Gesamtgut erfüllen."
    fulfillGift.rules,
  demo "ZUVOR-ANDERWEITIGES-SCHENKUNGSVERSPRECHEN" "Das frühere Versprechen hatte keinen Bezug zum Gesamtgut. Jetzt soll es durch Schenkung aus dem Gesamtgut erfüllt werden."
    fulfillOutsidePromise.rules,
  demo "ANSTANDSSCHENKUNG-VON-BEWEGLICHER-SACHE" "Die Schenkung der beweglichen Sache entspricht einer auf den Anstand zu nehmenden Rücksicht."
    customary.rules,
  demo "PFLICHTSCHENKUNG-EINES-GRUNDSTUECKS" "Die Schenkung des Grundstücks entspricht einer sittlichen Pflicht. Die Zustimmung für Grundstücksverfügungen ist separat zu prüfen."
    plotGift.rules,
  demo "ERSATZ-BEI-GRUNDLOSER-VERWEIGERUNG" "Der andere Ehegatte verweigert ohne ausreichenden Grund die Zustimmung zum für die Gesamtgutsverwaltung notwendigen Grundstücksgeschäft."
    [request.rule conveyance],
  demo "ERSATZ-ZUSTAENDIGKEIT-OFFEN" "Die Zuständigkeit des angerufenen Gerichts als Familiengericht für diese Ersetzung ist offen."
    [{request with familyCourtCompetentForMotion := .unknown}.rule conveyance],
  demo "ERSATZ-BEI-UNZUSTAENDIGEM-GERICHT" "Das angerufene Gericht ist für diesen Ersetzungsantrag nicht als Familiengericht zuständig."
    [{request with familyCourtCompetentForMotion := .no}.rule conveyance],
  demo "ERSATZ-BEI-ABWESENHEIT-OHNE-GEFAHR" "Der andere Ehegatte ist abwesend. Aufschub ist nach der Sachverhaltsprüfung ungefährlich."
    [{request with refusedWithoutGoodReason := .no,prevented := .absence,dangerFromDelay := .no}.rule conveyance],
  demo "ERSATZ-BEI-ABWESENHEIT-UND-OFFENER-GEFAHR" "Der andere Ehegatte ist abwesend. Folgen des Aufschubs sind noch zu klären."
    [{request with refusedWithoutGoodReason := .no,prevented := .absence,dangerFromDelay := .unknown}.rule conveyance],
  demo "ERSATZ-BEI-SCHENKUNG-ALLEIN" "Eine gewöhnliche Schenkung aus dem Gesamtgut erfordert Zustimmung. Ein gerichtlicher Ersetzungsantrag stützt sich allein auf diese Schenkungsregel."
    [{request with transaction := gifting.id}.rule gifting]]

def package : Package :=
  ⟨"community-sole-management","Alleinverwaltung, Zustimmung und mögliche gerichtliche Ersatzentscheidung (§§ 1422–1426 BGB)",cases⟩

end GermanLegalLean.BGB.CommunitySoleManagementCases
