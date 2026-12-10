import GermanLegalLean.Statutes.BGB.CommunityAssetAdministration

namespace GermanLegalLean.BGB.CommunityAssetCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe GG11","Miriam Mertens","Sven Lück"⟩
private def married : Couple := ⟨spouses,200,500,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract := ⟨spouses,"Ehevertrag G58",.known 200,500,.existing married,.yes,.yes⟩
private def property : Terms := ⟨contract.id,"Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩
private def recording : JointRecording := ⟨contract.id,"Termin S4","Notarin Kühn","Urkunde N17",
  ⟨spouses.first,spouses.first,"Termin S4",.known 200,.yes⟩,⟨spouses.second,spouses.second,"Termin S4",.known 200,.yes⟩,.yes⟩
private def participant (name : String) : SpouseParticipation :=
  ⟨name,name,.personally,⟨some 43,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,property,.jointNotarial recording,participant spouses.first,participant spouses.second,
    .noRestrictiveReferrals .yes,.known 200,.yes,.yes,.yes⟩
private def community : Community := ⟨agreement,400,.yes⟩
private def home : Asset :=
  ⟨spouses,contract.id,"Wohnhaus H23",spouses.first,"Eigentum am bezeichneten Grundstück",.initial .yes,.yes,.yes,.yes⟩
private def classify (asset : Asset) (reservations : List ReservationGround := []) : Classification :=
  ⟨community,asset,reservations,.yes⟩
private def built := classify home
private def equipment : Asset := {home with
  id := "Betriebsausstattung B6"
  title := "Erwerb der bezeichneten beweglichen Sachen"
  origin := .later (.known 270) .yes}
private def postAgreement := classify equipment
private def nontransferable := classify {home with
  id := "Höchstpersönliche Rechtsposition P14"
  title := "Unübertragbares Recht aus konkreter Rechtsbeziehung"
  transferableThroughLegalTransaction := .no}
private def byContract : ContractReservation :=
  ⟨agreement,home.id,home.spouse,"Zuordnung des bezeichneten Grundstücks in der Vertragsurkunde",.yes⟩
private def kept := classify home [.agreement byContract]
private def supplement : OperativeAgreement :=
  {agreement with
    contract := {contract with
      id := "Ergänzender Ehevertrag V27"
      signed := .known 310
      timing := .existing {married with atTime := 310}}
    terms := {property with contract := "Ergänzender Ehevertrag V27",changes := []}
    form := .jointNotarial {recording with
      contract := "Ergänzender Ehevertrag V27"
      first.presentAt := .known 310
      second.presentAt := .known 310}
    begins := .known 310}
private def laterReserved := classify home [.agreement {byContract with agreement := supplement}]
private def contestedAssignment := classify {home with transferableThroughLegalTransaction := .no} [.agreement byContract]
private def donation : TransferReservation :=
  ⟨equipment.id,equipment.spouse,"Dritte Person Greta",.known 270,.gift .yes .yes⟩
private def donated := classify equipment [.transfer donation]
private def rejectedDonation := classify equipment [.transfer {donation with basis := .gift .yes .no}]
private def inheritance : TransferReservation :=
  ⟨home.id,home.spouse,"Erblasserin Lena",.known 170,.testamentary "Testament E27" .yes⟩
private def inherited := classify home [.transfer inheritance]
private def foreignSuccession := classify home [.transfer {inheritance with acquiredBy := spouses.second}]
private def replacement : Asset := {home with
  id := "Ersatzleistung R88", title := "Ersatz für die zugeordnete Betriebsausstattung", origin := .later (.known 320) .yes}
private def priorDonated := {donated with community.reviewedAt := 290}
private def successor (ground : SuccessorGround) : Option Classification := do
  let earlier ← priorDonated.predecessor
  return classify replacement [.substitute ⟨replacement.id,earlier,.known 290,.known 320,ground,.yes⟩]

private def land : RegistryCorrection :=
  ⟨spouses,home.id,spouses.first,spouses.second,"Bezeichnetes Grundstücksrecht R47",.land .no .yes,.yes⟩
private def boatAsset := classify {home with id := "Schiff P13",title := "Eigentum im Schiffsregister"}
private def hullAsset := classify {home with id := "Schiffsbau L2",title := "Eigenes Schiffsbaurecht des Ehegatten"}
private def vessel : RegistryCorrection :=
  {land with asset := boatAsset.asset.id,register := .vessel .yes,right := "Zugeordnetes Schiffsrecht P13"}
private def buildingVessel : RegistryCorrection :=
  {land with asset := hullAsset.asset.id,register := .vesselUnderConstruction .yes,right := "Zugeordnetes Schiffsbaurecht L2"}
private def third := "Handelspartnerin K"
private def visibility : ReservedVisibility :=
  ⟨home.id,home.spouse,third,.notice 350 .yes .no,.transaction "Geschäft K88" (.known 350) .yes,.yes,.yes⟩
private def claim : Asset := {equipment with id := "Gesamtgutsforderung F92",title := "Anspruch auf die bezeichnete Zahlung"}
private def offsets : SetOff.Facts :=
  let pool := "Gemeinschaftliches Vermögen derselben Ehe"
  let participant := "Schuldner der Gesamtgutleistung X"
  let active : CreditorDefault.Performance := ⟨"Gegenforderung D8","Euroforderung","Konkrete Zahlung",pool,participant⟩
  let passive : CreditorDefault.Performance := ⟨claim.id,"Euroforderung","Konkrete Zahlung",participant,pool⟩
  ⟨"Aufrechnung G22","Die konkrete Gegenforderung kann aus dem Gesamtgut berichtigt werden.",
    ⟨⟨active,passive⟩,community.reviewedAt,.yes,.yes,.yes,.yes,.yes,.no,.no,.yes⟩,500,.yes,none,none,none⟩
private def jointOffset : JointOffset := ⟨classify claim,offsets,.yes,none⟩
private def privateDisposition : IndividualActionReview :=
  ⟨spouses.first,"Geplante eigene Anteilsverfügung",.disposeOfUnpartitionedPoolShare,.yes,.yes,none⟩
private def afterEnd : Community := {community with reviewedAt := 450,sameCommunityContinuesAtReview := .no}
private def remainingPool : UndividedPool := ⟨community,.known 420,.yes,.yes,some ⟨home.id,450,.yes⟩⟩
private def offsetAfterEnd : JointOffset := {jointOffset with
  offset.current.atTime := 450
  undivided := some {remainingPool with retained := some ⟨claim.id,450,.yes⟩}}
private def income : SupportBudget :=
  ⟨community,"Auf den Einkommensvergleich bezogener Unterhaltsbedarf M7","EUR",.income,some 60,some 30,some 40,.yes⟩
private def corpus : SupportBudget :=
  ⟨community,"Auf den Stammvergleich bezogener Unterhaltsbedarf M8","EUR",
    .capitalVersusReserved,some 130,some 100,some 45,.yes⟩

private def row (rows : List (Branch String)) (name : String) : Bool :=
  rows.any (fun b => b.id == name && b.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 29000
set_option maxHeartbeats 44000000

theorem initial_and_later_property_become_common_without_separate_acts_of_transfer :
    built.communityAsset.established ∧ postAgreement.communityAsset.established ∧
    row built.rules "vorhandener-vermoegensgegenstand-wird-gesamtgut" ∧
    row postAgreement.rules "spaeterer-erwerb-faellt-in-gesamtgut" ∧
    row postAgreement.rules "kein-einzelnes-uebertragungsgeschaeft-erforderlich" ∧
    (classify {equipment with origin := .later (.known 180) .yes}).communityAsset.established false ∧
    openGuard ({postAgreement with allReservationPathsReviewed := .unknown}).communityAsset := by decide

theorem only_this_common_property_and_the_proper_register_allow_the_correction_request :
    (land.qualified built).established ∧ (vessel.qualified boatAsset).established ∧ (buildingVessel.qualified hullAsset).established ∧
    ({vessel with register := .vessel .no}.qualified boatAsset).established false ∧
    (land.qualified kept).established false ∧
    (land.qualified {built with asset.legalAssetClassHasContinuedAtReview := .no}).established false ∧
    ({land with respondent := "Fremder"}.qualified built).established false := by decide

theorem nontransferable_special_asset_and_retained_asset_have_distinct_accounts :
    nontransferable.special.established ∧ nontransferable.communityAsset.established false ∧
    row nontransferable.rules "verwaltung-des-sonderguts-fuer-rechnung-des-gesamtguts" ∧
    kept.reserved.established ∧ kept.communityAsset.established false ∧
    row kept.rules "verwaltung-des-vorbehaltsguts-fuer-eigene-rechnung" ∧
    contestedAssignment.special.established ∧ contestedAssignment.reserved.established ∧
    openGuard (contestedAssignment.examinedAs specialAccountSource false) ∧
    openGuard (contestedAssignment.examinedAs reservedAccountSource true) := by decide

theorem later_contractual_reservation_changes_the_current_class_but_not_its_past_origin :
    laterReserved.communityAsset.established ∧ laterReserved.initiallyReserved.established false ∧
    laterReserved.reserved.established ∧ laterReserved.currentCommunityAsset.established false ∧
    (laterReserved.reservedAt 280).established false ∧
    (laterReserved.reservedAt 310).established ∧
    row laterReserved.rules "verwaltung-des-vorbehaltsguts-fuer-eigene-rechnung" ∧
    let gone := {laterReserved with asset.stillBelongsToThisCommunityOrSpouseAtReview := .no}
    gone.communityAsset.established ∧ gone.reserved.established false ∧
    !(row gone.rules "vorbehaltsgut-vom-gesamtgut-ausgeschlossen") := by decide

theorem antecedent_testamentary_direction_and_gratuitous_transfer_are_separate_reservations :
    donated.reserved.established ∧ inherited.reserved.established ∧
    foreignSuccession.reserved.established false ∧ rejectedDonation.communityAsset.established ∧
    (classify equipment [.transfer {donation with acquisition := .known 269}]).reserved.established false ∧
    (classify equipment [.transfer {donation with basis := .gift .no .yes}]).reserved.established false := by decide

theorem successor_carries_prior_reserved_classification_in_each_recognized_relationship :
    priorDonated.predecessor.isSome ∧
    ([SuccessorGround.exercisingAnExistingRight,.replacementForDestruction,.replacementForDamage,
      .replacementForDeprivation,.legalTransactionRelatingToOriginal].all (fun basis =>
        (successor basis).any (fun asset => asset.reserved.established))) ∧
    nontransferable.predecessor.isNone ∧
    (classify replacement [.substitute ⟨replacement.id,
      ⟨spouses,contract.id,spouses.second,equipment.id,290,.yes⟩,.known 290,.known 320,.replacementForDamage,.yes⟩]).reserved.established false ∧
    (classify replacement [.substitute ⟨replacement.id,
      ⟨spouses,"Anderer Gütergemeinschaftsvertrag",spouses.first,equipment.id,290,.yes⟩,
      .known 290,.known 320,.replacementForDamage,.yes⟩]).reserved.established false ∧
    (classify replacement [.substitute ⟨replacement.id,
      ⟨spouses,contract.id,spouses.first,equipment.id,280,.yes⟩,.known 290,.known 320,.replacementForDamage,.yes⟩]).reserved.established false := by decide

theorem effective_classification_does_not_settle_the_third_partys_knowledge :
    (visibility.effective kept).established ∧
    ({visibility with version := .notice 350 .no .yes}.effective kept).established ∧
    openGuard ({visibility with version := .notice 350 .unknown .no}.effective kept) ∧
    openGuard ({visibility with version := .notice 360 .yes .no}.effective kept) ∧
    (visibility.effective built).established false := by decide

theorem existing_status_and_knowledge_are_both_checked_at_the_relevant_event :
    let early := {visibility with
      situation := .transaction visibility.situation.id (.known 280) .yes
      version := .notice 280 .yes .no}
    let earlierAcquisition := {early with
      asset := equipment.id
      situation := .transaction visibility.situation.id (.known 250) .yes
      version := .notice 250 .yes .no}
    (visibility.effective laterReserved).established ∧ (early.effective laterReserved).established false ∧
    (earlierAcquisition.effective donated).established false := by decide

theorem restrictions_apply_to_personal_shares_and_partition_with_their_own_scope :
    (privateDisposition.barred community).established ∧
    ({privateDisposition with action := .disposeOfShareInOnePoolAsset built}.barred community).established ∧
    ({privateDisposition with action := .demandPartition}.barred community).established ∧
    ({privateDisposition with action := .disposeOfShareInOnePoolAsset kept}.barred community).established false ∧
    ({privateDisposition with actingPersonallyAsSpouseNotByOtherTitle := .no}.barred community).established false := by decide

theorem joint_debtor_needs_a_counterclaim_satisfiable_from_the_same_pool :
    jointOffset.qualified.established ∧
    ({jointOffset with canDemandSatisfactionOfCounterclaimFromThisPool := .no}.qualified).established false ∧
    openGuard ({jointOffset with canDemandSatisfactionOfCounterclaimFromThisPool := .unknown}.qualified) ∧
    ({jointOffset with offset.current.claims.passive.obligation := "Fremde Forderung"}.qualified).established false ∧
    ({jointOffset with offset.current.sameKind := .no}.qualified).established false := by decide

theorem after_termination_the_restriction_continues_while_the_pool_remains_undivided :
    (remainingPool.rule afterEnd).supported ∧
    ({privateDisposition with undivided := some remainingPool}.barred afterEnd).established ∧
    ({privateDisposition with action := .disposeOfShareInOnePoolAsset built,undivided := some remainingPool}.barred afterEnd).established ∧
    offsetAfterEnd.qualified.established ∧
    ({privateDisposition with undivided := some {remainingPool with unpartitionedPoolStillExists := .no}}.barred afterEnd).established false ∧
    (remainingPool.applies {afterEnd with sameCommunityContinuesAtReview := .disputed}).gaps.any (·.evidence == Evidence.disputed) ∧
    openGuard (privateDisposition.barred afterEnd) := by decide

theorem distinct_income_and_corpus_rankings_conserve_the_specified_need :
    income.allocate = some ⟨30,30,0⟩ ∧ corpus.allocate = some ⟨100,30,0⟩ ∧
    {corpus with kind := .capitalVersusSpecial,secondaryAvailable := some 12}.allocate = some ⟨100,12,18⟩ ∧
    {income with needWithinThisCategory := some 25}.allocate = some ⟨25,0,0⟩ ∧
    {income with preferredAvailable := none}.allocate = none := by decide

theorem default_joint_management_requires_the_full_contract_to_lack_a_designation :
    ManagementChoice.mode (.noProvision .yes) community = some .joint ∧
    ManagementChoice.mode (.sole spouses.first "Verwaltungsklausel" .yes) community = some (.sole spouses.first) ∧
    ManagementChoice.mode (.joint "Gemeinsame Verwaltungsklausel" .yes) community = some .joint ∧
    ManagementChoice.mode (.sole "Fremde Person" "Unpassende Klausel" .yes) community = none ∧
    ManagementChoice.mode .unknown community = none ∧
    ManagementChoice.mode (.noProvision .yes) {community with sameCommunityContinuesAtReview := .no} = none := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"GG-" ++ id,description,rules,some contract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "ANFANGSVERMOEGEN-WIRD-GESAMTGUT" "Das beim Güterstandswechsel vorhandene Grundstück gehört bei den geprüften Voraussetzungen der Gütergemeinschaft."
    (built.rules ++ [land.rule built]),
  demo "SPAETERER-ERWERB-GESAMTGUT" "Ein während der Gütergemeinschaft erworbener Vermögensgegenstand wird gemeinschaftlich."
    postAgreement.rules,
  demo "GESAMTGUT-WEGEN-OFFENER-VORBEHALTSAKTE" "Beim konkret erworbenen Gegenstand bleiben mögliche Vorbehaltsgründe offen."
    {postAgreement with allReservationPathsReviewed := .unknown}.rules,
  demo "SCHIFFSREGISTER-UND-SCHIFFSBAUREGISTER" "Die Mitwirkung wird bei eingetragenem Recht im jeweils zugeordneten Schiffs- oder Schiffsbauregister verlangt."
    [vessel.rule boatAsset,buildingVessel.rule hullAsset],
  demo "SCHIFFSREGISTER-EINTRAGUNG-FEHLT" "Für ein bezeichnetes Schiffsrecht liegt keine Eintragung im Schiffsregister vor."
    [{vessel with register := .vessel .no}.rule boatAsset],
  demo "SONDERGUT-IN-SELBSTSTAENDIGER-VERWALTUNG" "Die geprüfte Rechtsposition kann durch Rechtsgeschäft nicht übertragen werden."
    nontransferable.rules,
  demo "VERTRAGLICHES-VORBEHALTSGUT" "Der wirksame Vertrag weist das bezeichnete Grundstück dem Vorbehaltsgut eines Ehegatten zu."
    kept.rules,
  demo "SPAETERE-VERTRAGLICHE-ZUORDNUNG-ALS-VORBEHALTSGUT" "Der Gegenstand fiel zunächst in das Gesamtgut. Ein später wirksamer Ehevertrag weist ihn dem Vorbehaltsgut zu."
    laterReserved.rules,
  demo "VORMALIGES-VORBEHALTSGUT-NICHT-MEHR-VORHANDEN" "Die spätere Widmung war wirksam. Der Gegenstand gehört am aktuellen Prüfzeitpunkt nicht mehr zur ehelichen Vermögenszuordnung."
    {laterReserved with asset.stillBelongsToThisCommunityOrSpouseAtReview := .no}.rules,
  demo "VORBEHALTSGUT-AUS-ZUWENDUNG" "Der Dritte hat bei der unentgeltlichen Zuwendung des Gegenstands sein Vorbehaltsgut bestimmt."
    donated.rules,
  demo "VORBEHALTSGUT-ERBSTUECK" "Die Verfügung der Erblasserin bestimmt für den zugeordneten Erwerb das Vorbehaltsgut."
    inherited.rules,
  demo "ZUWEISUNG-DURCH-ZUWENDENDEN-FEHLT" "Der Dritte hat unentgeltlich zugewendet und die Zuordnung als Vorbehaltsgut ausdrücklich ausgeschlossen."
    rejectedDonation.rules,
  demo "VORBEHALTSGUT-DURCH-ZUGEORDNETEN-ERSATZ" "Die Ersatzleistung knüpft an eine bereits geprüfte Position des Vorbehaltsguts an."
    (((successor .replacementForDamage).map (·.rules)).getD []),
  demo "ZUORDNUNGEN-UEBERSCHNEIDEN-SICH" "Zum selben Gegenstand sind sowohl Nichtübertragbarkeit als auch eine ehevertragliche Vorbehaltsbestimmung dokumentiert. Die Rechnungszuordnung bedarf eines eigenen Befunds."
    contestedAssignment.rules,
  demo "VORBEHALTSGUT-GEGENUEBER-DRITTEM" "Der Dritte kannte im maßgeblichen Zeitpunkt den für die Wirksamkeit als Vorbehaltsgut relevanten Umstand."
    [visibility.rule kept],
  demo "KENNTNIS-UEBER-VORBEHALTSGUT-OFFEN" "Bei belegt fehlender grob fahrlässiger Unkenntnis fehlt ein Beleg zur tatsächlichen Kenntnis."
    [{visibility with version := .notice 350 .unknown .no}.rule kept],
  demo "DRITTGESCHAEFT-VOR-VORBEHALTSZUORDNUNG" "Zum Zeitpunkt des späteren Prüfstands ist das Grundstück Vorbehaltsgut. Die frühere Einwendung betrifft ein Geschäft vor dem wirksamen Ergänzungsvertrag."
    [{visibility with
      situation := .transaction visibility.situation.id (.known 280) .yes
      version := .notice 280 .yes .no}.rule laterReserved],
  demo "ANTEIL-UND-TEILUNGSVERLANGEN" "Ein Ehegatte beabsichtigt die Verfügung über Beteiligung am Gesamtgut und einem Einzelgegenstand und verlangt zusätzlich Teilung."
    [privateDisposition.rule community,
      {privateDisposition with id := "Anteilsverfügung Grundstück",action := .disposeOfShareInOnePoolAsset built}.rule community,
      {privateDisposition with id := "Teilungsverlangen",action := .demandPartition}.rule community],
  demo "AUFRECHNUNG-AUS-DEM-GESAMTGUT" "Der Schuldner kann die Gegenforderung aus demselben Gesamtgut befriedigen lassen."
    [jointOffset.rule],
  demo "AUFRECHNUNG-NUR-GEGEN-EINZELVERMOEGEN" "Für die Gegenforderung scheidet Berichtigung aus dem Gesamtgut nach Prüfung ausdrücklich aus."
    [{jointOffset with canDemandSatisfactionOfCounterclaimFromThisPool := .no}.rule],
  demo "BESCHRAENKUNGEN-NACH-ENDE-DER-GUETERGEMEINSCHAFT" "Die Gütergemeinschaft wurde beendet. Die konkrete Masse bleibt ungeteilt und die zugeordneten Sach- und Forderungsrechte gehören weiterhin dazu."
    [remainingPool.rule afterEnd,
      {privateDisposition with undivided := some remainingPool}.rule afterEnd,offsetAfterEnd.rule],
  demo "MASSE-BEREITS-AUSEINANDERGESETZT" "Die frühere Masse wurde nach der rechtlichen Beendigung der Gütergemeinschaft auseinandergesetzt."
    [{remainingPool with unpartitionedPoolStillExists := .no}.rule afterEnd,
      {privateDisposition with undivided := some {remainingPool with unpartitionedPoolStillExists := .no}}.rule afterEnd],
  demo "VORRANG-EINKUENFTE-DES-GESAMTGUTS" "Der festgestellte Bedarf von 60 Euro wird zuerst aus den 30 Euro gemeinschaftlichen Einkünften und sodann aus den zugeordneten weiteren Mitteln gedeckt."
    income.rules,
  demo "VORRANG-STAMM-DES-GESAMTGUTS" "Bei der Vergleichsrechnung der Stammvermögen wird gemeinschaftliches vor dem zusätzlich bezeichneten Vorbehaltsvermögen verwendet."
    corpus.rules,
  demo "GEMEINSAME-VERWALTUNG-OHNE-GEGENABREDE" "Der vollständig geprüfte Vertrag enthält keine Bestimmung über die Verwaltung des Gesamtguts."
    (ManagementChoice.rules (.noProvision .yes) community),
  demo "ALLEINVERWALTUNG-DURCH-VERTRAG" "Die beurkundete Vereinbarung bestimmt den bezeichneten Ehegatten wirksam zur alleinigen Verwaltung."
    (ManagementChoice.rules (.sole spouses.first "Verwaltungsklausel" .yes) community)]

def package : Package :=
  ⟨"community-assets","Gesamtgut, Sondergut, Vorbehaltsgut und Verwaltungsausgang (§§ 1416–1421 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityAssetCases
