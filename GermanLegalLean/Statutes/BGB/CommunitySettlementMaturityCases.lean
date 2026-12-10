import GermanLegalLean.Statutes.BGB.CommunitySettlementMaturity

namespace GermanLegalLean.BGB.CommunitySettlementMaturityCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunitySoleManagement CommunityPropertyOffsets CommunitySettlementMaturity
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe GX41","Ines Koch","Melih Öz"⟩
private def couple : Couple := ⟨spouses,200,650,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag S6",.known 200,650,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Vereinbarung der Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩
private def instrument : JointRecording := ⟨contract.id,"Termin K30","Notarin A4","Urkunde D18",
  ⟨spouses.first,spouses.first,"Termin K30",.known 200,.yes⟩,⟨spouses.second,spouses.second,"Termin K30",.known 200,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 47,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,terms,.jointNotarial instrument,participates spouses.first,participates spouses.second,
    .noRestrictiveReferrals .yes,.known 220,.yes,.yes,.yes⟩
private def community (time : Tick) : Community := ⟨agreement,time,.yes⟩
private def manager : SoleManagement :=
  ⟨community 400,.sole spouses.first "Alleinverwaltung der Ehefrau E91" .yes,spouses.first,spouses.second⟩

private def common : EndowmentReview := ⟨manager,"Ausstattung G47","Sohn S7",.actualProvision,.known 400,.common .yes,
  10000,.yes,.yes,.yes,⟨6000,.yes⟩,.noneEstablished .yes,430⟩
private def onlyManager : EndowmentReview := {common with childOf := .ofOne spouses.first .yes,measure.assessedForThisPoolAndEndowment := .unknown}
private def onlyOther : EndowmentReview := {common with childOf := .ofOne spouses.second .yes}
private def partialConsent (amount : Nat) : AuthorizedExtent :=
  .consent "Zustimmung F28" spouses.second onlyOther.id (.known 395) amount .yes
private def someConsent : EndowmentReview := {onlyOther with consent := partialConsent 7000}
private def unusedConsent : EndowmentReview := {onlyOther with consent := .unknown}
private def entireConsent : EndowmentReview := {onlyOther with
  consent := partialConsent 10000
  measure.assessedForThisPoolAndEndowment := .unknown}

private def privateAssetAt (time : Tick) : Classification := ⟨community time,
  ⟨spouses,contract.id,"Recht G6",spouses.first,"Nicht übertragbares Recht der Verwalterin",
    .initial .yes,.yes,.no,.yes⟩,[],.yes⟩
private def toOwnAsset : AssetUse :=
  ⟨manager,"Verwendung B42",privateAssetAt 400,.poolForOwnPrivate,.known 400,7200,.yes,.yes,.yes,.yes⟩
private def toPool : AssetUse :=
  {toOwnAsset with useId := "Verwendung B43",privateAsset := privateAssetAt 390,direction := .ownPrivateForPool}

private def claimManager : PaymentClaim := ⟨manager,"Gesamtgutsschuld R11",.toPool spouses.first,.known 400,7200,.yes⟩
private def claimAgainstPool : PaymentClaim := {claimManager with debt := "Anspruch aus dem Gesamtgut R12",direction := .fromPool spouses.first}
private def claimOther : PaymentClaim :=
  {claimManager with debt := "Gesamtgutsschuld Z17",direction := .toPool spouses.second,owedCents := 10000}
private def claimToPrivate : PaymentClaim :=
  {claimOther with direction := .toOtherPrivate spouses.second spouses.first (privateAssetAt 400)}
private def beforeClose (claim : PaymentClaim) : MaturityReview := ⟨claim,430,.stillInForce .yes,none,.yes⟩
private def available : PrivateLiquidity := ⟨spouses.second,claimOther.debt,430,⟨5000,.yes⟩,⟨2500,.yes⟩,.yes⟩
private def partialPayment : MaturityReview := {beforeClose claimOther with available := some available}
private def unknownSpecial : MaturityReview := {partialPayment with available := some {available with special.establishedAvailable := .unknown}}
private def rejectedSpecial : MaturityReview := {partialPayment with available := some {available with special.establishedAvailable := .no}}
private def confirmedZeroSpecial : MaturityReview := {partialPayment with available := some {available with special := ⟨0,.yes⟩}}
private def verifiedEnd : ClosingReview := .ended contract.id (.known 460) .yes .unknown
private def afterClose (claim : PaymentClaim) : MaturityReview := ⟨claim,480,verifiedEnd,none,.yes⟩
private def contradictoryEnd : MaturityReview := {afterClose claimManager with
  closing := .ended contract.id ⟨.no,none⟩ .yes .unknown}

private def row (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 32500
set_option maxHeartbeats 55000000

theorem manager_bears_only_the_proven_excess_for_common_child_in_both_acts :
    common.common.established ∧ common.commonExcess = 4000 ∧
    row common.rules "mehrbetrag-der-ausstattung-gemeinsamen-kindes-traegt-verwalter" ∧
    row ({common with kind := .promise}.rules) "mehrbetrag-der-ausstattung-gemeinsamen-kindes-traegt-verwalter" ∧
    ({common with valuationCents := 5000}.commonExcess) = 0 ∧
    !(row ({common with valuationCents := 5000}.rules) "mehrbetrag-der-ausstattung-gemeinsamen-kindes-traegt-verwalter") := by decide

theorem non_common_child_uses_proven_parent_and_the_union_of_consented_and_suitable_amounts :
    row onlyManager.rules "alleiniger-elternteil-als-verwalter-traegt-ausstattung" ∧
    onlyOther.otherParentsShare = some 6000 ∧ someConsent.otherParentsShare = some 7000 ∧
    ({onlyOther with consent := partialConsent 5000}.otherParentsShare) = some 6000 ∧
    unusedConsent.otherParentsShare = none ∧ entireConsent.otherParentsShare = some 10000 ∧
    row unusedConsent.rules "nichtverwaltender-elternteil-traegt-angemessenen-umfang" ∧
    !(row unusedConsent.rules "bestimmter-gesamtbetrag-des-nichtverwaltenden-elternteils") := by decide

theorem asset_use_is_an_actual_valued_application_with_direction_and_own_private_property :
    toOwnAsset.applies.established ∧ toPool.applies.established ∧
    row [toOwnAsset.rule] "verwalter-ersetzt-wert-zum-gesamtgut" ∧
    row [toPool.rule] "verwalter-hat-ersatzanspruch-aus-dem-gesamtgut" ∧
    ({toOwnAsset with actualApplicationOfAssets := .no}.applies).established false ∧
    ({toPool with privateAsset.asset.spouse := spouses.second}.applies).established false ∧
    openGuard ({toPool with privateClassificationRelevantForThisUse := .unknown}.applies) := by decide

theorem both_manager_claim_directions_use_legal_termination_separately_from_debt_existence :
    row (beforeClose claimManager).rules "verwalter-leistet-zum-gesamtgut-erst-nach-beendigung" ∧
    row (beforeClose claimAgainstPool).rules "verwalter-kann-ersatz-aus-gesamtgut-erst-nach-beendigung-verlangen" ∧
    row (afterClose claimManager).rules "zeitliche-schranke-des-1446-nach-beendigung-abgelaufen" ∧
    row (afterClose claimAgainstPool).rules "zeitliche-schranke-des-1446-nach-beendigung-abgelaufen" ∧
    openGuard ({afterClose claimManager with assessment := 460}.beforeEnd managerPaysSource) ∧
    openGuard (contradictoryEnd.beforeEnd managerPaysSource) ∧
    openGuard ({beforeClose claimManager with rolesAtIncurrenceRemainApplicableToTiming := .unknown}.beforeEnd managerPaysSource) ∧
    !(row ({afterClose claimManager with claim.scopeOfCurrentClaimLegallyEstablished := .no}.rules)
      "zeitliche-schranke-des-1446-nach-beendigung-abgelaufen") := by decide

theorem own_private_means_pay_only_part_before_termination_and_missing_means_leave_balance_open :
    partialPayment.earlyRequired.established ∧ partialPayment.earlyLowerBound = 7500 ∧ partialPayment.waitsForRemainder.established ∧
    row partialPayment.rules "restschuld-des-nichtverwaltenden-ehegatten-zum-gesamtgut-erst-nach-ende" ∧
    row ({partialPayment with claim := claimToPrivate}.rules) "restschuld-des-nichtverwaltenden-ehegatten-zum-privatgut-erst-nach-ende" ∧
    unknownSpecial.earlyRequired.established ∧ unknownSpecial.earlyLowerBound = 5000 ∧ openGuard unknownSpecial.waitsForRemainder ∧
    rejectedSpecial.earlyRequired.established ∧ rejectedSpecial.earlyLowerBound = 5000 ∧ openGuard rejectedSpecial.waitsForRemainder ∧
    confirmedZeroSpecial.earlyLowerBound = 5000 ∧ confirmedZeroSpecial.waitsForRemainder.established ∧
    ({partialPayment with available := some {available with reserved.cents := 10000}}.earlyLowerBound) = 10000 ∧
    ({partialPayment with available := some {available with reserved.cents := 10000}}.waitsForRemainder).established false ∧
    (afterClose claimOther).earlyRequired.established false := by decide

theorem available_means_never_increase_early_payment_above_the_outstanding_debt (r : MaturityReview) :
    r.earlyLowerBound ≤ r.claim.owedCents := by
  unfold MaturityReview.earlyLowerBound
  split
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"FA-" ++ id,description,rules,some contract.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "AUSSTATTUNG-GEMEINSAMES-KIND" "Die Verwalterin gewährt dem gemeinsamen Kind 100 Euro aus dem Gesamtgut. Das angemessene Maß beträgt in diesem Fall 60 Euro."
    common.rules,
  demo "AUSSTATTUNG-GEMEINSAMES-KIND-ZUGESAGT" "Die Ausstattung des gemeinsamen Kindes wurde in bestimmter Höhe versprochen. Der Überschuss über das maßgebliche Gesamtgutsmaß ist beziffert."
    ({common with kind := .promise}.rules),
  demo "AUSSTATTUNG-GEMEINSAMES-KIND-IM-MASS" "Die Ausstattung beträgt 50 Euro und liegt vollständig im für diesen Fall festgestellten Maß von 60 Euro."
    ({common with valuationCents := 5000}.rules),
  demo "ALLEINIGER-ELTERNTEIL-VERWALTET" "Die Verwalterin gewährt ihrem nicht gemeinsamen Kind eine Ausstattung aus dem Gesamtgut."
    onlyManager.rules,
  demo "NICHTVERWALTENDER-ELTERNTEIL-OHNE-ZUSTIMMUNG" "Die Verwalterin gewährt dem Kind des anderen Ehegatten 100 Euro. Das rechtlich festgestellte Maß beträgt 60 Euro. Der Elternteil hat nicht zugestimmt."
    onlyOther.rules,
  demo "TEILZUSTIMMUNG-UND-ANGEMESSENES-MASS" "Der nicht verwaltende Elternteil stimmt bis zu 70 Euro zu. Das maßgebliche Maß beträgt 60 Euro. Die Ausstattung beträgt 100 Euro."
    someConsent.rules,
  demo "ZUSTIMMUNG-OFFEN-ANGEMESSENER-ANTEIL-BERECHENBAR" "Das maßgebliche Maß beträgt 60 Euro. Eine mögliche weitergehende Zustimmung des Elternteils bleibt offen."
    unusedConsent.rules,
  demo "VOLLE-ZUSTIMMUNG-MASS-OFFEN" "Der nicht verwaltende Elternteil stimmt der vollen Ausstattung zu. Das angemessene Maß wurde noch nicht rechtlich bestimmt."
    entireConsent.rules,
  demo "GESAMTGUT-FUER-EIGENES-SONDERGUT-VERWENDET" "Die Verwalterin verwendet 72 Euro aus dem Gesamtgut für das konkret zugeordnete eigene Sondergut."
    [toOwnAsset.rule],
  demo "EIGENES-SONDERGUT-FUER-GESAMTGUT-VERWENDET" "Die Verwalterin verwendet einen Wert von 72 Euro aus ihrem der Verwendung vorausgehend zugeordneten Sondergut für das Gesamtgut."
    [toPool.rule],
  demo "BLOSS-BEABSICHTIGTE-VERWENDUNG" "Es ist ausdrücklich festgestellt, dass die vorbereitete Vermögensverwendung noch nicht vorgenommen wurde."
    [{toOwnAsset with actualApplicationOfAssets := .no}.rule],
  demo "VERWENDUNG-PRIVATZUORDNUNG-ZUM-EREIGNIS-OFFEN" "Der Vermögensvorgang ist zugeordnet. Die rechtliche Zuordnung des Privatguts unmittelbar vor der Verwendung ist offen."
    [{toPool with privateClassificationRelevantForThisUse := .unknown}.rule],
  demo "VERWALTERIN-VOR-BEENDIGUNG-SCHULDET-ZUM-GESAMTGUT" "Die Verwalterin schuldet den festgestellten Betrag zum Gesamtgut. Die Gütergemeinschaft besteht fort."
    (beforeClose claimManager).rules,
  demo "VERWALTERIN-VOR-BEENDIGUNG-FORDERT-AUS-DEM-GESAMTGUT" "Die Verwalterin hat eine zugeordnete Forderung aus dem Gesamtgut. Die Gütergemeinschaft besteht fort."
    (beforeClose claimAgainstPool).rules,
  demo "TEILZAHLUNG-AUS-EIGENEN-MITTELN-VOR-ENDE" "Von der Schuld des anderen Ehegatten über 100 Euro sind vor Beendigung 75 Euro aus seinem eigenen Vorbehalts- und Sondergut aufzubringen."
    partialPayment.rules,
  demo "TEILZAHLUNG-AN-PRIVATGUT-VOR-ENDE" "Der nicht verwaltende Ehegatte schuldet 100 Euro zum eindeutig zugeordneten Sondergut der Verwalterin. 75 Euro stehen aus seinen eigenen Mitteln bereit."
    ({partialPayment with claim := claimToPrivate}.rules),
  demo "TEILZAHLUNG-BEI-OFFENEM-SONDERGUT" "Aus dem Vorbehaltsgut stehen 50 Euro für die Tilgung bereit. Über das verfügbare Sondergut fehlen belastbare Angaben."
    unknownSpecial.rules,
  demo "BEHAUPTETER-SONDERGUTSBETRAG-NICHT-VERFUEGBAR" "Der behauptete Sondergutsbetrag steht nicht für die Zahlung zur Verfügung. Ob weiteres Sondergut verfügbar ist, bleibt offen."
    rejectedSpecial.rules,
  demo "VOLLSTAENDIG-GEPRUEFTES-SONDERGUT-NULL" "Das Vorbehaltsgut trägt 50 Euro. Vollständig geprüftes verfügbares Sondergut ist mit null Euro festgestellt."
    confirmedZeroSpecial.rules,
  demo "VOLLE-ZAHLUNG-AUS-EIGENEN-MITTELN-VOR-ENDE" "Das eigene, für diese Tilgung verfügbare Vorbehaltsgut reicht für die gesamte Schuld vor Beendigung."
    ({partialPayment with available := some {available with reserved.cents := 10000}}.rules),
  demo "FRIST-NACH-BEENDIGUNG-ABGELAUFEN" "Die zugeordnete Gütergemeinschaft ist wirksam beendet. Der bereits bestimmte Anspruch der Verwalterin wird danach beurteilt."
    (afterClose claimAgainstPool).rules,
  demo "BEENDIGUNG-AN-DERSELBEN-ZEITMARKE-OFFEN" "Für die Beendigung und den Bewertungszeitpunkt ist dieselbe Zeitmarke belegt. Ihre Reihenfolge bleibt offen."
    ({afterClose claimManager with assessment := 460}.rules),
  demo "BEENDIGUNG-WIDERSPRICHT-AUSGEBLIEBENEM-EREIGNIS" "Das für die Beendigung angeführte Ereignis ist ausdrücklich ausgeblieben. Trotzdem behauptet die Akte aus diesem Ereignis den Eintritt der Beendigung."
    contradictoryEnd.rules]

def package : Package :=
  ⟨"community-settlement-maturity","Ausstattung, Vermögensausgleich und Fälligkeit (§§ 1444–1446 BGB)",cases⟩

end GermanLegalLean.BGB.CommunitySettlementMaturityCases
