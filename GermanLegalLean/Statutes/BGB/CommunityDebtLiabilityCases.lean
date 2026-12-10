import GermanLegalLean.Statutes.BGB.CommunityDebtLiability

namespace GermanLegalLean.BGB.CommunityDebtLiabilityCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunitySoleManagement CommunitySoleExceptionalPowers CommunityDebtLiability
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe GS19","Mathilda Khan","Enno Groß"⟩
private def couple : Couple := ⟨spouses,200,640,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag B18",.known 200,640,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft C3",.yes,[.chooseCommunity],.yes⟩
private def protocol : JointRecording := ⟨contract.id,"Termin C12","Notarin D6","Urkunde H22",
  ⟨spouses.first,spouses.first,"Termin C12",.known 200,.yes⟩,
  ⟨spouses.second,spouses.second,"Termin C12",.known 200,.yes⟩,.yes⟩
private def participation (name : String) : SpouseParticipation :=
  ⟨name,name,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,terms,.jointNotarial protocol,participation spouses.first,participation spouses.second,
    .noRestrictiveReferrals .yes,.known 220,.yes,.yes,.yes⟩
private def managerAt (t : Tick) : SoleManagement :=
  ⟨⟨agreement,t,.yes⟩,.sole spouses.first "Alleinverwaltung F31" .yes,spouses.first,spouses.second⟩
private def afterRoleSwitch : SoleManagement :=
  ⟨(managerAt 400).community,.sole spouses.second "Spätere Alleinverwaltung Z17" .yes,spouses.second,spouses.first⟩
private def debt (name : String) : Debt := ⟨managerAt 400,name,spouses.second,"Drittgläubiger S7",.yes⟩

private def contractDebt : TransactionDebt := ⟨"Vertrag K47",spouses.second,.known 380,.sole (managerAt 380),.yes,.no,.no⟩
private def unsupportedContract : PoolDebtReview := ⟨debt "Anspruch D72",.transaction contractDebt⟩
private def approved : PoolDebtReview := ⟨unsupportedContract.debt,
  .transaction {contractDebt with managerConsentedToThisTransaction := .yes}⟩
private def autonomous : PoolDebtReview := ⟨unsupportedContract.debt,
  .transaction {contractDebt with effectiveForPoolWithoutManagerConsent := .yes}⟩
private def byManager : PoolDebtReview := ⟨{unsupportedContract.debt with debtor := spouses.first},
  .transaction {contractDebt with party := spouses.first}⟩
private def originalManagerTransaction : PoolDebtReview := {byManager with debt.management := afterRoleSwitch}
private def ambiguousChangeOfManagement : PoolDebtReview :=
  {originalManagerTransaction with debt.management.community.reviewedAt := 380}
private def consentByOriginalManager : PoolDebtReview := {approved with debt.management := afterRoleSwitch}
private def preexisting : PoolDebtReview := ⟨unsupportedContract.debt,
  .transaction {contractDebt with undertaken := .known 215,roleAtAct := .unknown}⟩
private def uncertainConsent : PoolDebtReview := ⟨unsupportedContract.debt,
  .transaction {contractDebt with managerConsentedToThisTransaction := .unknown}⟩
private def personal : PersonalPoolDebt := ⟨approved,430,.stillContinues .yes,.yes⟩
private def termination : EndHistory := .ended contract.id (.known 460) .yes
private def discharged : PersonalPoolDebt := ⟨approved,480,termination,.yes⟩

private def lawsuit : LitigationCost := ⟨"Aktenzeichen R58",.known 395,.yes,.no⟩
private def judicialCosts : PoolDebtReview := ⟨debt "Gerichtskosten L9",.costs lawsuit⟩

private def inheritedRight : Asset := ⟨spouses,contract.id,"Nachlassposition Z19",spouses.second,
  "Beim Erbfall erfasster Vermögensgegenstand",.later (.known 360) .yes,.yes,.yes,.yes⟩
private def reservedOnDeath : TransferReservation :=
  ⟨inheritedRight.id,spouses.second,"Erblasser C61",.known 360,.testamentary "Verfügung A46" .yes⟩
private def inherited : Classification := ⟨(managerAt 360).community,inheritedRight,[.transfer reservedOnDeath],.yes⟩
private def acquisition : SuccessorDebt :=
  ⟨.estate,"Erwerb von Todes wegen A5",.known 360,.sole (managerAt 360),inherited,.yes,.yes⟩
private def inheritanceDebt : PoolDebtReview := ⟨debt "Nachlasserwerbskosten F12",.succession acquisition⟩
private def inheritanceSpecial : PoolDebtReview := ⟨inheritanceDebt.debt,
  .succession {acquisition with
    classification.reservations := []
    classification.asset.transferableThroughLegalTransaction := .no}⟩
private def legacyDebt : PoolDebtReview := ⟨debt "Vermächtnisverbindlichkeit K9",
  .succession {acquisition with kind := .legacy,succession := "Vermächtniserwerb J83"}⟩

private def separate : Classification := ⟨(managerAt 370).community,
  ⟨spouses,contract.id,"Recht T3",spouses.second,"Gesondert beurteiltes nicht übertragbares Recht",.initial .yes,.yes,.no,.yes⟩,[],.yes⟩
private def assetOrigin : AssetDebt :=
  ⟨.known 370,.sole (managerAt 370),separate.asset.id,separate,.right .yes,.ruledOut .yes,.no⟩
private def assetReview : PoolDebtReview := ⟨debt "Schuld aus Recht T3",.asset assetOrigin⟩
private def charging : PoolDebtReview := ⟨assetReview.debt,
  .asset {assetOrigin with belongsToUsuallyIncomeFundedSpecialCharges := .yes}⟩
private def reservedPossession : PoolDebtReview := ⟨debt "Schuld aus Besitz der Nachlassposition",
  .asset {assetOrigin with
    subject := inherited.asset.id
    classification := {inherited with community := (managerAt 370).community}
    causation := .possessionOfThing .yes
    belongsToUsuallyIncomeFundedSpecialCharges := .unknown}⟩
private def company : Enterprise :=
  ⟨managerAt 370,"Erwerbsgeschäft G48",spouses.second,"Hausverwaltungskommissariat",.known 270,.yes⟩
private def authorizedBusiness : BusinessReview := ⟨company,
  some ⟨spouses.first,company.id,"Erlaubnis N7",.known 260,.yes⟩,.yes,none,[],[],.yes⟩
private def businessAction : BusinessAction :=
  ⟨company.id,company.operator,assetReview.debt.creditor,"Liefergeschäft R21",.transaction,.yes⟩
private def creditor : CreditorContext := .governedBy1412 businessAction .yes
private def businessAsset : PoolDebtReview := ⟨assetReview.debt,
  .asset {assetOrigin with business := .assigned authorizedBusiness separate.asset.id .yes creditor}⟩
private def unknownConnection : PoolDebtReview := ⟨assetReview.debt,.asset {assetOrigin with business := .unknown}⟩
private def withdrawal : RestrictiveAct :=
  ⟨company.id,spouses.first,"Widerruf W51",.revocation,.known 342,.yes⟩
private def noThirdEffect : ExternalOpposition := ⟨withdrawal.id,businessAction.third,businessAction.id,
  .transaction businessAction.id (.known 370) .yes,.checked 370 .no .no,.excluded .yes,.yes⟩
private def withBusinessRestriction (proof : List ExternalOpposition) : PoolDebtReview :=
  let limited := {authorizedBusiness with restrictions := [withdrawal],publicity := proof}
  ⟨assetReview.debt,.asset {assetOrigin with business := .assigned limited separate.asset.id .yes creditor}⟩
private def overlappingDebt : PoolDebtReview := ⟨assetReview.debt,
  .concurrentTransactionAndAsset
    {contractDebt with undertaken := .known 370,roleAtAct := .sole (managerAt 370),managerConsentedToThisTransaction := .yes}
    assetOrigin⟩

private def row (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000

theorem both_creditor_roles_are_considered_with_real_transaction_conditions :
    byManager.supportedFromPool.established ∧ approved.supportedFromPool.established ∧
    unsupportedContract.supportedFromPool.established false ∧
    openGuard uncertainConsent.supportedFromPool ∧
    ({byManager with debt.independentlyEstablishedDebtAgainstExactlyThisSpouse := .no}.supportedFromPool).established false ∧
    row byManager.rules "glaeubiger-kann-befriedigung-aus-gesamtgut-verlangen" := by decide

theorem transaction_routes_apply_during_community_and_leave_preexisting_debt_separate :
    (contractDebt.managerAction unsupportedContract.debt).established false ∧
    (contractDebt.managerConsent unsupportedContract.debt).established false ∧
    row approved.rules "rechtsgeschaeft-mit-zustimmung-des-verwalters" ∧
    row autonomous.rules "rechtsgeschaeft-wirkt-auch-ohne-zustimmung-fuer-gesamtgut" ∧
    row byManager.rules "rechtsgeschaeft-vom-verwalter-begruendet" ∧
    autonomous.supportedFromPool.established ∧ preexisting.supportedFromPool.established ∧
    !(row preexisting.rules "rechtsgeschaeft-vom-verwalter-begruendet") ∧
    row originalManagerTransaction.rules "rechtsgeschaeft-vom-verwalter-begruendet" ∧
    originalManagerTransaction.creditorSource = creditorsOfOtherSource ∧
    consentByOriginalManager.supportedFromPool.established ∧
    openGuard ambiguousChangeOfManagement.supportedFromPool ∧
    openGuard ({approved with origin := .transaction {contractDebt with roleAtAct := .unknown}}.supportedFromPool) := by decide

theorem pool_covers_specific_litigation_cost_despite_judgments_lack_of_pool_effect :
    judicialCosts.supportedFromPool.established ∧
    row judicialCosts.rules "rechtsstreitskosten-auch-bei-gegen-gesamtgut-unwirksamem-urteil" ∧
    ({judicialCosts with origin := .costs {lawsuit with judgmentOperativeAgainstPool := .unknown}}.supportedFromPool).established ∧
    ({judicialCosts with origin := .costs {lawsuit with owedCostsFromExactlyThisSuit := .no}}.supportedFromPool).established false := by decide

theorem inheritance_and_legacy_exclusion_require_that_spouse_and_that_acquired_property :
    inheritanceDebt.supportedFromPool.established false ∧ legacyDebt.supportedFromPool.established false ∧
    inheritanceSpecial.supportedFromPool.established false ∧
    row inheritanceDebt.rules "keine-gesamtgutshaftung-fuer-diesen-erwerb-von-todes-wegen" ∧
    row legacyDebt.rules "keine-gesamtgutshaftung-fuer-diesen-erwerb-von-todes-wegen" ∧
    ({inheritanceDebt with debt.management := afterRoleSwitch}.supportedFromPool).established false ∧
    ({inheritanceDebt with origin := .succession {acquisition with
      classification.reservations := []}}.supportedFromPool).established ∧
    openGuard ({inheritanceDebt with origin := .succession {acquisition with
      classification.asset.origin := .later (.known 350) .yes}}.supportedFromPool) := by decide

theorem either_proven_exception_overcomes_the_private_asset_exclusion :
    (assetOrigin.excluded assetReview.debt).established ∧ assetReview.supportedFromPool.established false ∧
    row assetReview.rules "keine-gesamtgutshaftung-fuer-schuld-aus-vorbehalts-oder-sondergut" ∧
    row businessAsset.rules "ausnahme-selbststaendiges-erwerbsgeschaeft" ∧ businessAsset.supportedFromPool.established ∧
    row charging.rules "ausnahme-einkunftsfinanzierte-lasten-des-sonderguts" ∧ charging.supportedFromPool.established ∧
    reservedPossession.supportedFromPool.established false ∧
    row reservedPossession.rules "keine-gesamtgutshaftung-fuer-schuld-aus-vorbehalts-oder-sondergut" ∧
    ({assetReview with debt.management := afterRoleSwitch}.supportedFromPool).established false ∧
    openGuard unknownConnection.supportedFromPool ∧
    ({assetReview with origin := .asset {assetOrigin with
      classification.asset.stillBelongsToThisCommunityOrSpouseAtReview := .no}}.supportedFromPool).established := by decide

theorem creditor_specific_publicity_and_explicit_overlap_change_the_pool_finding :
    (withBusinessRestriction [noThirdEffect]).supportedFromPool.established ∧
    (withBusinessRestriction [{noThirdEffect with knowledge := .checked 370 .yes .no}]).supportedFromPool.established false ∧
    openGuard (withBusinessRestriction []).supportedFromPool ∧
    openGuard overlappingDebt.supportedFromPool ∧
    row overlappingDebt.rules "rechtsgeschaeft-mit-zustimmung-des-verwalters" ∧
    row overlappingDebt.rules "keine-gesamtgutshaftung-fuer-schuld-aus-vorbehalts-oder-sondergut" := by decide

theorem personal_joint_liability_ends_only_when_end_and_internal_allocation_support_discharge :
    personal.personallyLiable.established ∧ discharged.discharged.established ∧ discharged.personallyLiable.established false ∧
    ({discharged with chargedToOtherAmongSpouses := .no}.personallyLiable).established ∧
    openGuard ({discharged with chargedToOtherAmongSpouses := .unknown}.personallyLiable) ∧
    ({discharged with assessment := 450}.personallyLiable).established ∧
    ({personal with pool := byManager}.initialPersonalDebt).established false ∧
    ({personal with pool := unsupportedContract}.initialPersonalDebt).established false := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"GH-" ++ id,description,rules,some contract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "VERWALTER-BEGRUENDET-VERBINDLICHKEIT" "Die Alleinverwalterin schließt während der Gütergemeinschaft den Vertrag, der die Gläubigerforderung begründet."
    byManager.rules,
  demo "VERWALTERIN-STIMMT-KONKRETEM-VERTRAG-ZU" "Der andere Ehegatte schließt den Vertrag. Die Alleinverwalterin hat diesem Vertrag wirksam zugestimmt."
    approved.rules,
  demo "SCHULD-OHNE-ZUSTIMMUNG-UND-OHNE-SONSTIGE-WIRKUNG" "Der andere Ehegatte schließt den Vertrag ohne Zustimmung. Eine eigenständige Wirkung für das Gesamtgut ist ausdrücklich ausgeschlossen."
    unsupportedContract.rules,
  demo "ZUSTIMMUNG-DER-VERWALTERIN-OFFEN" "Der Vertrag und die daraus entstandene Verbindlichkeit sind bestimmt. Die Zustimmung der Verwalterin ist ungeklärt."
    uncertainConsent.rules,
  demo "VERTRAG-WIRKT-AUCH-OHNE-ZUSTIMMUNG" "Der Vertrag des anderen Ehegatten ist nach dem zugeordneten externen Befund ohne Zustimmung für das Gesamtgut wirksam."
    autonomous.rules,
  demo "VERTRAG-VOR-BEGINN-DER-GUETERGEMEINSCHAFT" "Der andere Ehegatte hat den Vertrag, aus dem die Forderung stammt, schon vor der Gütergemeinschaft abgeschlossen."
    preexisting.rules,
  demo "DAMALIGE-VERWALTERIN-HAT-DEN-VERTRAG-GESCHLOSSEN" "Die zuerst allein verwaltende Ehefrau schloss den Vertrag. Bei Bewertung ist der andere Ehegatte alleiniger Verwalter."
    originalManagerTransaction.rules,
  demo "VERWALTUNGSWECHSEL-AN-DERSELBEN-ZEITMARKE" "Für den Zeitpunkt des Geschäfts und der Bewertung sind verschiedene Alleinverwalter belegt. Es ist ungeklärt, welche Verwaltungsrolle bei Abschluss bestand."
    ambiguousChangeOfManagement.rules,
  demo "KOSTEN-TROTZ-URTEILS-OHNE-GESAMTGUTSWIRKUNG" "Die gesetzlich zugeordneten Prozesskosten sind geschuldet. Das Urteil ist dem Gesamtgut gegenüber unwirksam."
    judicialCosts.rules,
  demo "ERBSCHAFT-ALS-VORBEHALTSGUT" "Der andere Ehegatte erwirbt während der Gütergemeinschaft eine Erbschaft als Vorbehaltsgut. Die bezeichnete Verbindlichkeit entsteht aus genau diesem Erwerb."
    inheritanceDebt.rules,
  demo "ERBSCHAFT-ALS-SONDERGUT" "Die konkret erlangte Nachlassposition ist als rechtlich nicht übertragbares Sondergut beurteilt. Der andere Ehegatte schuldet die unmittelbar aus dem Erwerb entstandene Verbindlichkeit."
    inheritanceSpecial.rules,
  demo "VERMAECHTNIS-ALS-VORBEHALTSGUT" "Der andere Ehegatte erwirbt während der Gütergemeinschaft ein Vermächtnis als Vorbehaltsgut. Die Verbindlichkeit stammt aus dessen Erwerb."
    legacyDebt.rules,
  demo "ERWERB-VOR-WECHSEL-DER-VERWALTUNGSROLLE" "Beim Erwerb der Erbschaft als Vorbehaltsgut verwaltete der Erwerber das Gesamtgut nicht. Er ist erst später zur Verwaltung berufen worden."
    ({inheritanceDebt with debt.management := afterRoleSwitch}.rules),
  demo "ERBSCHAFT-FAELLT-INS-GESAMTGUT" "Die Erbschaft des anderen Ehegatten fällt nach abgeschlossener Prüfung ins Gesamtgut."
    ({inheritanceDebt with origin := .succession {acquisition with classification.reservations := []}}.rules),
  demo "SONDERGUTSVERBINDLICHKEIT-OHNE-AUSNAHME" "Die Verbindlichkeit des anderen Ehegatten entsteht aus seinem nicht übertragbaren Recht. Beide Ausnahmegründe sind für diese Verbindlichkeit ausgeschlossen."
    assetReview.rules,
  demo "SCHULD-AUS-DEM-BESITZ-EINER-SACHE-DES-VORBEHALTSGUTS" "Die Schuld des nicht verwaltenden Ehegatten entsteht infolge des Besitzes einer Sache seines Vorbehaltsguts."
    reservedPossession.rules,
  demo "SONDERGUTSRECHT-GEHOERT-ZU-ERWERBSGESCHAEFT" "Das Recht gehört zum selbständigen Erwerbsgeschäft des anderen Ehegatten, dem die Verwalterin wirksam zugestimmt hat."
    businessAsset.rules,
  demo "SONDERGUTSLAST-WIRD-UEBLICHERWEISE-AUS-EINKUENFTEN-BEGLICHEN" "Die Verbindlichkeit zählt nach der rechtlichen Zuordnung zu den Lasten des Sonderguts, die gewöhnlich aus seinen Einkünften beglichen werden."
    charging.rules,
  demo "BETRIEBLICHER-BEZUG-DER-SONDERGUTSSCHULD-OFFEN" "Der Ursprung der Schuld im Sondergut ist geklärt. Ein möglicher Bezug zum mit Zustimmung betriebenen Erwerbsgeschäft ist offen."
    unknownConnection.rules,
  demo "WIDERRUF-IST-DEM-GLAEUBIGER-NICHT-ENTGEGENHALTBAR" "Der Verwalter hat die Einwilligung zum selbständigen Geschäft widerrufen. Der Widerruf ist diesem Gläubiger beim geprüften Vorgang nicht entgegenhaltbar."
    (withBusinessRestriction [noThirdEffect]).rules,
  demo "DRITTWIRKUNG-DES-WIDERRUFS-OFFEN" "Der interne Widerruf ist festgestellt. Seine Drittwirkung für diesen konkreten Gläubiger bleibt offen."
    (withBusinessRestriction []).rules,
  demo "GLEICHZEITIGER-VERTRAGS-UND-SONDERGUTSBEZUG" "Die Verbindlichkeit hat einen Vertrags- und Sondergutsbezug. Die Einzelvoraussetzungen beider Vorschriften sind geprüft. Ihr Verhältnis für die konkrete Verbindlichkeit bleibt offen."
    overlappingDebt.rules,
  demo "PERSOENLICHE-GESAMTSCHULD-DER-VERWALTERIN" "Die Gütergemeinschaft besteht fort und die Verbindlichkeit des anderen Ehegatten ist eine Gesamtgutsverbindlichkeit."
    personal.rules,
  demo "PERSOENLICHE-HAFTUNG-ERLISCHT-BEIM-ENDE" "Die Gütergemeinschaft ist nach Prüfung beendet. Die bezeichnete Verbindlichkeit fällt im Innenverhältnis dem anderen Ehegatten zur Last."
    discharged.rules,
  demo "BEENDET-ABER-SCHULD-NICHT-INTERN-BEIM-ANDEREN" "Die Gütergemeinschaft ist beendet. Die Schuldenzuordnung im Innenverhältnis trifft den anderen Ehegatten für diese Verbindlichkeit ausdrücklich nicht."
    ({discharged with chargedToOtherAmongSpouses := .no}.rules),
  demo "BEENDET-INNENZUORDNUNG-OFFEN" "Die Beendigung ist bekannt. Die Innenzuordnung der Verbindlichkeit ist offen."
    ({discharged with chargedToOtherAmongSpouses := .unknown}.rules)]

def package : Package :=
  ⟨"community-debt-liability","Gesamtgutsverbindlichkeiten und persönliche Haftung der Alleinverwaltung (§§ 1437–1440 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityDebtLiabilityCases
