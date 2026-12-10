import GermanLegalLean.Statutes.BGB.CommunityJointLiability

namespace GermanLegalLean.BGB.CommunityJointLiabilityCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointLiability
open CommunityJointBusiness (JointEnterprise SpousalConsent BusinessReview)
open CommunitySoleExceptionalPowers (BusinessAction RestrictiveAct ExternalOpposition)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe A43","Piet Yilmaz","Iris Stein"⟩
private def couple : Couple := ⟨spouses,156,720,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag S22",.known 156,720,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft D11",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin Z12","Notarin Z1","Urkunde J7",
  ⟨spouses.first,spouses.first,"Termin Z12",.known 156,.yes⟩,⟨spouses.second,spouses.second,"Termin Z12",.known 156,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 37,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 195,.yes,.yes,.yes⟩
private def jointAt (date : Tick) : JointManagement := ⟨⟨agreement,date,.yes⟩,.joint "Gemeinsame Verwaltung U7" .yes⟩
private def creditor := "Gläubigerin F50"
private def debt (name : String) : Debt := ⟨jointAt 460,name,spouses.second,creditor,.yes⟩

private def business : TransactionDebt := ⟨"Werkvertrag E19",spouses.second,spouses.first,.known 365,
  .jointlyAdministered (jointAt 365),.yes,.no,.no⟩
private def unsupported : PoolReview := ⟨debt "Vertragsschuld J9",.single (.transaction business)⟩
private def approved : PoolReview :=
  {unsupported with origin := .single (.transaction {business with otherSpouseApprovedThisTransaction := .yes})}
private def independentEffect : PoolReview :=
  {unsupported with origin := .single (.transaction {business with legallyEffectiveForPoolWithoutApproval := .yes})}
private def reverseSpouses : PoolReview :=
  ⟨{unsupported.debt with debtor := spouses.first},
     .single (.transaction {business with actor := spouses.first,other := spouses.second,otherSpouseApprovedThisTransaction := .yes})⟩
private def priorDebt : PoolReview :=
  {unsupported with origin := .single (.transaction {business with undertaken := .known 180,historical := .unknown})}
private def uncertainConsent : PoolReview :=
  {unsupported with origin := .single (.transaction {business with otherSpouseApprovedThisTransaction := .unknown})}
private def wrongPastMode : PoolReview := {unsupported with origin := .single (.transaction {business with
  historical := .jointlyAdministered ((fun g : JointManagement => {g with arrangement := .sole spouses.second "Frühere Alleinverwaltung" .yes}) (jointAt 365))
  otherSpouseApprovedThisTransaction := .yes})}

private def suit : LitigationCost := ⟨"Verfahren N6",.known 420,.yes,.no⟩
private def procedural : PoolReview := ⟨debt "Kostenverbindlichkeit C7",.single (.litigation suit)⟩

private def transferred : Asset := ⟨spouses,contract.id,"Nachlass N22",spouses.second,
  "Nachlassbestand aus konkret beurteiltem Erbfall",.later (.known 346) .yes,.yes,.yes,.yes⟩
private def throughDeath : TransferReservation := ⟨transferred.id,spouses.second,"Erblasser J13",.known 346,
  .testamentary "Testament A5" .yes⟩
private def inheritanceTitle : Classification := ⟨(jointAt 346).community,transferred,[.transfer throughDeath],.yes⟩
private def succession : SuccessionDebt :=
  ⟨.estate,.known 346,transferred.id,.jointlyAdministered (jointAt 346),inheritanceTitle,.yes,.yes⟩
private def inheritanceDebt : PoolReview := ⟨debt "Nachlassverbindlichkeit T42",.single (.succession succession)⟩
private def legacyDebt : PoolReview :=
  ⟨debt "Vermächtnisverbindlichkeit L4",.single (.succession {succession with kind := .legacy})⟩
private def estateAsPoolAsset : PoolReview :=
  {inheritanceDebt with origin := .single (.succession {succession with classification.reservations := []})}

private def separate : Classification := ⟨(jointAt 370).community,
  ⟨spouses,contract.id,"Recht R3",spouses.second,"Gesondert zugeordnetes nicht übertragbares Recht",.initial .yes,.yes,.no,.yes⟩,[],.yes⟩
private def asset : AssetDebt :=
  ⟨.known 370,separate.asset.id,.jointlyAdministered (jointAt 370),separate,.right .yes,.ruledOut .yes,.no⟩
private def assetReview : PoolReview := ⟨debt "Verbindlichkeit aus Recht R3",.single (.privateAsset asset)⟩
private def paidFromIncome : PoolReview :=
  {assetReview with origin := .single (.privateAsset {asset with usuallyPaidOutOfSpecialPropertyIncome := .yes})}
private def reservedPossession : PoolReview := ⟨debt "Schuld aus genau zugeordnetem Sachbesitz",
  .single (.privateAsset {asset with
    asset := transferred.id
    classification := {inheritanceTitle with community := (jointAt 370).community}
    connection := .possessionOfThing .yes
    usuallyPaidOutOfSpecialPropertyIncome := .unknown})⟩

private def firm : JointEnterprise :=
  ⟨jointAt 370,"Erwerbsgeschäft F4","Warenlager G17",spouses.second,spouses.first,.known 215,.yes⟩
private def permission : SpousalConsent := ⟨spouses.first,firm.id,"Einwilligung Z4",.known 210,.yes⟩
private def authorized : BusinessReview :=
  {enterprise := firm,caseReview := 460,permission := some permission,permissionFileComplete := .yes,
   restrictionFileComplete := .yes}
private def commercialAct : BusinessAction := ⟨firm.id,spouses.second,creditor,"Lieferung K25",.transaction,.yes⟩
private def tradedAsset (review : BusinessReview) (act : BusinessAction) : PoolReview :=
  {assetReview with origin := .single (.privateAsset {asset with business := .byCreditorAction review act separate.asset.id .yes .yes})}
private def otherOperator : BusinessReview := {authorized with
  enterprise := {firm with operator := spouses.first,other := spouses.second}
  permission := some {permission with spouse := spouses.second}}
private def actionOfOther := {commercialAct with operator := spouses.first}
private def otherOperatorsAsset : PoolReview := tradedAsset otherOperator actionOfOther
private def withdrawn : RestrictiveAct := ⟨firm.id,spouses.first,"Widerruf C6",.revocation,.known 320,.yes⟩
private def notice : ExternalOpposition := ⟨withdrawn.id,creditor,commercialAct.id,
  .transaction commercialAct.id (.known 370) .yes,.checked 370 .yes .no,.excluded .yes,.yes⟩
private def afterWithdrawal (proof : List ExternalOpposition) : PoolReview :=
  tradedAsset {authorized with restrictions := [withdrawn],publicity := proof} commercialAct
private def overlapAct : TransactionDebt := {business with
  undertaken := .known 370,historical := .jointlyAdministered (jointAt 370),otherSpouseApprovedThisTransaction := .yes}
private def unresolvedOverlap : PoolReview :=
  {assetReview with origin := .combined (.transaction overlapAct) (.privateAsset asset) [] .unknown}
private def costOverlap : PoolReview :=
  {assetReview with origin := .combined (.litigation suit) (.privateAsset asset) [] .unknown}

private def personalWhileActive : PersonalReview :=
  ⟨approved,spouses.first,500,.continuesAt 500 .yes,.unknown⟩
private def ended : EndReview := .ended contract.id (.known 530) .yes .yes
private def personalAfterEnd : PersonalReview :=
  ⟨approved,spouses.first,560,ended,.individually spouses.second approved.debt.id 530 .yes⟩
private def endPremiseOtherTime : PersonalReview :=
  {personalAfterEnd with decisiveBurden := .individually spouses.second approved.debt.id 520 .yes}
private def endedWithoutPublicEffect : PersonalReview :=
  {personalAfterEnd with endHistory := .ended contract.id (.known 530) .yes .unknown}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)

set_option maxRecDepth 34000
set_option maxHeartbeats 60000000

theorem recovery_depends_on_the_actual_claim_and_its_independent_statutory_ground :
    approved.recoverable.established ∧ reverseSpouses.recoverable.established ∧
    ({approved with debt.claimAgainstThisSpouse := .no}.recoverable).established false ∧
    openGuard ({approved with origin := .unknown}.recoverable) ∧
    ({approved with origin := .single (.other "Rechtsgrund G3, außerhalb der Haftungsbeschränkungen" .yes)}.recoverable).established :=
  by decide

theorem qualified_transaction_needs_the_others_consent_or_independent_effect :
    unsupported.recoverable.established false ∧ approved.recoverable.established ∧ independentEffect.recoverable.established ∧
    openGuard uncertainConsent.recoverable ∧ priorDebt.recoverable.established ∧
    supported priorDebt.rules "vertrag-vor-guetergemeinschaft-als-altverbindlichkeit-beruecksichtigt" ∧
    !(supported priorDebt.rules "haftungsweg-bei-rechtsgeschaeft-gemeinschaftlicher-verwaltung-geprueft") ∧
    openGuard wrongPastMode.recoverable ∧
    supported independentEffect.rules "rechtsgeschaeft-wirkt-ohne-zustimmung-fuer-gemeinsam-verwaltetes-gesamtgut" :=
  by decide

theorem identified_litigation_costs_are_covered_even_without_operative_judgment :
    procedural.recoverable.established ∧
    supported procedural.rules "externe-haftung-fuer-rechtsstreitskosten-trotz-nichtbindenden-urteils" ∧
    ({procedural with origin := .single (.litigation {suit with judgmentEffectiveForPool := .unknown})}.recoverable).established ∧
    ({procedural with origin := .single (.litigation {suit with owedCostsFromThisSuit := .no})}.recoverable).established false :=
  by decide

theorem succession_exclusion_depends_on_this_acquisition_and_the_assets_contemporaneous_status :
    inheritanceDebt.recoverable.established false ∧ legacyDebt.recoverable.established false ∧
    supported inheritanceDebt.rules "keine-gesamtgutshaftung-fuer-zugeordneten-erwerb-von-todes-wegen" ∧
    estateAsPoolAsset.recoverable.established ∧
    openGuard ({inheritanceDebt with origin := .single (.succession {succession with acquiredAsset := "Fremder Nachlass"})}.recoverable) ∧
    openGuard ({inheritanceDebt with origin := .single (.succession {succession with
      classification.asset.origin := .later (.known 340) .yes})}.recoverable) := by decide

theorem private_rights_and_possession_are_excluded_subject_to_two_distinct_exceptions :
    assetReview.recoverable.established false ∧ reservedPossession.recoverable.established false ∧
    paidFromIncome.recoverable.established ∧ (tradedAsset authorized commercialAct).recoverable.established ∧
    otherOperatorsAsset.recoverable.established ∧
    openGuard ({assetReview with origin := .single (.privateAsset {asset with
      business := .separatelyReviewed otherOperator separate.asset.id .unknown .yes})}.recoverable) ∧
    openGuard ({assetReview with origin := .single (.privateAsset {asset with business := .unknown})}.recoverable) ∧
    supported paidFromIncome.rules "gesamtgut-haftet-fuer-einkunftsfinanzierte-lasten-des-sonderguts" ∧
    supported (tradedAsset authorized commercialAct).rules "gesamtgut-haftet-wegen-berechtigten-selbstaendigen-erwerbsgeschaefts" :=
  by decide

theorem business_consent_exception_evaluates_opposition_for_the_particular_creditor :
    (afterWithdrawal [notice]).recoverable.established false ∧
    (afterWithdrawal [{notice with knowledge := .checked 370 .no .no}]).recoverable.established ∧
    openGuard (afterWithdrawal []).recoverable ∧
    openGuard (tradedAsset authorized {commercialAct with third := "Andere Gläubigerin"}).recoverable ∧
    openGuard ({afterWithdrawal [] with debt.creditor := "Fremder Gläubiger"}.recoverable) :=
  by decide

theorem unresolved_overlap_does_not_turn_both_rule_paths_into_one_automatic_result :
    openGuard unresolvedOverlap.recoverable ∧
    supported unresolvedOverlap.rules "rechtsgeschaeft-fuer-gesamtgut-mit-zustimmung-des-anderen" ∧
    supported unresolvedOverlap.rules "gesamtgut-haftet-nicht-fuer-diese-schuld-aus-vorbehalts-oder-sondergut" ∧
    openGuard costOverlap.recoverable ∧
    supported costOverlap.rules "externe-haftung-fuer-rechtsstreitskosten-trotz-nichtbindenden-urteils" := by decide

theorem personal_joint_debt_ends_only_for_spouse_other_than_the_proven_internal_bearer :
    personalWhileActive.stillPersonallyLiable.established ∧ personalAfterEnd.initiallyJointlyLiable.established ∧
    personalAfterEnd.discharged.established ∧ personalAfterEnd.stillPersonallyLiable.established false ∧
    ({personalAfterEnd with spouseAssessed := spouses.second}.stillPersonallyLiable).established ∧
    openGuard endPremiseOtherTime.discharged ∧ openGuard endedWithoutPublicEffect.discharged ∧
    openGuard ({personalWhileActive with assessment := 540}.stillPersonallyLiable) ∧
    ({personalAfterEnd with pool := unsupported}.initiallyJointlyLiable).established false := by decide

private def creditorCase (id story : String) (review : PoolReview) : PackageCase :=
  ⟨"JGHD-" ++ id,story,review.rules,some review.debt.management.community.reviewedAt,[],[]⟩
private def personalCase (id story : String) (review : PersonalReview) : PackageCase :=
  ⟨"JGHD-" ++ id,story,review.rules,some review.assessment,[],[]⟩

def cases : List PackageCase := [
  creditorCase "RECHTSGESCHAEFT-MIT-ZUSTIMMUNG" "Der konkret zugeordnete Werkvertrag ist von einem Ehegatten begründet. Der andere Ehegatte hat ihm wirksam zugestimmt." approved,
  creditorCase "RECHTSGESCHAEFT-OHNE-ZUSTIMMUNG" "Für diesen Werkvertrag fehlen sowohl die Zustimmung des anderen Ehegatten als auch eine unabhängig davon bestehende Wirksamkeit für das Gesamtgut." unsupported,
  creditorCase "RECHTSGESCHAEFT-UNABHAENGIG-WIRKSAM" "Der Werkvertrag wirkt nach dem separat belegten Rechtsgrund für das bezeichnete Gesamtgut auch ohne Zustimmung." independentEffect,
  creditorCase "VERTRAG-VOR-DER-GUETERGEMEINSCHAFT" "Der Vertrag des Ehegatten wurde vor Beginn der konkret bezeichneten Gütergemeinschaft abgeschlossen." priorDebt,
  creditorCase "ZUSTIMMUNG-ZUM-WERKVERTRAG-OFFEN" "Für den bestehenden Werkvertrag ist offen, ob der andere Ehegatte zugestimmt hat." uncertainConsent,
  creditorCase "VERWALTUNGSWECHSEL-BEI-WERKVERTRAG" "Das Rechtsgeschäft wurde während belegt alleiniger Verwaltung vorgenommen. Die Haftung nach dem Wechsel zur gemeinschaftlichen Verwaltung bedarf einer eigenen Einordnung." wrongPastMode,
  creditorCase "KOSTEN-TROTZ-NICHTBINDENDEN-URTEILS" "Die festgestellten Kosten stammen genau aus dem bezeichneten Rechtsstreit. Das Urteil entfaltet gegenüber dem Gesamtgut keine Wirkung." procedural,
  creditorCase "ERBSCHAFT-ALS-VORBEHALTSGUT" "Der Ehegatte erwarb die konkret bestimmte Erbschaft in der laufenden Gütergemeinschaft als Vorbehaltsgut. Die Verbindlichkeit stammt aus genau diesem Erwerb." inheritanceDebt,
  creditorCase "VERMAECHTNIS-ALS-VORBEHALTSGUT" "Das konkrete Vermächtnis und die aus seinem Erwerb stammende Verbindlichkeit sind zugeordnet. Bei Erwerb war es Vorbehaltsgut." legacyDebt,
  creditorCase "ERBSCHAFT-MIT-EINBEZIEHUNG-IN-GESAMTGUT" "Die rechtsgeschäftlich übertragbare Erbschaft gelangte nach der Prüfung in das Gesamtgut." estateAsPoolAsset,
  creditorCase "RECHT-DES-SONDERGUTS" "Die Verbindlichkeit ist auf das nicht übertragbare Recht im Sondergut des Schuldners zurückzuführen. Beide Ausnahmegründe sind geprüft und ausgeschlossen." assetReview,
  creditorCase "BESITZ-DER-ZUM-VORBEHALTSGUT-GEHOERENDEN-SACHE" "Die Verbindlichkeit beruht auf dem Besitz der einzelnen Vorbehaltsgutsache durch den Ehegatten." reservedPossession,
  creditorCase "UEBLICHE-LASTEN-AUS-SONDERGUTSEINKUNFT" "Die konkrete Schuld ist eine Last des Sonderguts, die gewöhnlich aus seinen Einkünften beglichen wird." paidFromIncome,
  creditorCase "RECHT-GEHOERT-ZUM-BERECHTIGTEN-ERWERBSGESCHAEFT" "Das Recht gehört zum mit Einwilligung des anderen Ehegatten selbständig betriebenen Warenlager. Der zugeordnete Gläubigervorgang ist geprüft." (tradedAsset authorized commercialAct),
  creditorCase "RECHT-GEHOERT-ZUM-BETRIEB-DES-ANDEREN-EHEGATTEN" "Das Recht im Sondergut der Schuldnerin gehört nach der rechtlichen Fallprüfung zum Betrieb des anderen Ehegatten. Die Schuldnerin hat dem selbständigen Betrieb wirksam zugestimmt." otherOperatorsAsset,
  creditorCase "EINWILLIGUNG-GEGENUEBER-GLAEUBIGER-WIDERRUFEN" "Die Zustimmung zum selbständigen Betrieb wurde zuvor widerrufen. Die Gläubigerin hatte von dem Widerruf beim Geschäft Kenntnis." (afterWithdrawal [notice]),
  creditorCase "WIDERRUF-DEM-GLAEUBIGER-NICHT-ENTGEGENHALTBAR" "Die Gläubigerin kannte den Widerruf zum maßgeblichen Zeitpunkt ohne grobe Fahrlässigkeit nicht. Ein einschlägiger alter Registereintrag ist ausgeschlossen." (afterWithdrawal [{notice with knowledge := .checked 370 .no .no}]),
  creditorCase "DRITTWIRKUNG-DES-WIDERRUFS-OFFEN" "Der Widerruf ist belegt. Ob er dem Gläubiger für dieses Geschäft entgegengehalten werden kann, ist ungeklärt." (afterWithdrawal []),
  creditorCase "ZWEI-ENTSTEHUNGSGRUENDE-OHNE-VORRANGBEFUND" "Dieselbe Schuld ist einem zugestimmten Rechtsgeschäft und einem zum Sondergut gehörenden Recht zugeordnet. Die gemeinsame Haftungsbeurteilung ist offen." unresolvedOverlap,
  creditorCase "PROZESSKOSTEN-MIT-ZUSATZFRAGE-ZUR-HAFTUNG" "Die Forderung betrifft zugeordnete Prozesskosten und ist mit einem Sondergutsrecht verbunden. Das Verhältnis der Wege wird gesondert geprüft." costOverlap,
  personalCase "ZWEITER-EHEGATTE-HAFTET-PERSOENLICH" "Für die laufende Gütergemeinschaft steht die Gesamtgutsverbindlichkeit fest. Der andere Ehegatte wird als Gesamtschuldner persönlich in Anspruch genommen." personalWhileActive,
  personalCase "PERSOENLICHE-HAFTUNG-ERLOSCHEN" "Die Gütergemeinschaft endete zum festgestellten Zeitpunkt und die Beendigung ist der Gläubigerin entgegenhaltbar. Die Schuld fällt intern allein dem anderen Ehegatten zur Last." personalAfterEnd,
  personalCase "EIGENE-INNENLAST-NACH-BEENDIGUNG" "Der in Anspruch genommene Ehegatte trägt die Verbindlichkeit auch im Innenverhältnis selbst." {personalAfterEnd with spouseAssessed := spouses.second},
  personalCase "INNENLAST-NUR-FUER-FRUEHEREN-ZEITPUNKT" "Die interne Zuordnung ist für einen früheren Termin belegt. Eine Feststellung zum Ende der Gütergemeinschaft steht aus." endPremiseOtherTime,
  personalCase "BEENDIGUNG-GEGENUEBER-GLAEUBIGERIN-OFFEN" "Die Gütergemeinschaft ist beendet. Ob dies der konkreten Gläubigerin entgegengehalten werden kann, wurde noch nicht festgestellt." endedWithoutPublicEffect]

def package : Package :=
  ⟨"community-joint-liability","Gesamtgutsverbindlichkeiten und persönliche Haftung bei gemeinschaftlicher Verwaltung (§§ 1459–1462 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityJointLiabilityCases
