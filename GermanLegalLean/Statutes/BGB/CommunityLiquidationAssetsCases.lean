import GermanLegalLean.Statutes.BGB.CommunityLiquidationAssets

namespace GermanLegalLean.BGB.CommunityLiquidationAssetsCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunityLiquidation CommunityLiquidationAssets
open AssignmentDebtorProtection
open ClaimReleaseAndAssignment (PartRef ClaimFrame)
open PerformanceBreach (Occurrence)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe E42","Lina Beck","Amir Hoffmann"⟩
private def couple : Couple := ⟨spouses,155,730,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag T91",.known 155,730,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft F4",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin A72","Notar G17","Urkunde C6",
  ⟨spouses.first,spouses.first,"Termin A72",.known 155,.yes⟩,⟨spouses.second,spouses.second,"Termin A72",.known 155,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 41,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 190,.yes,.yes,.yes⟩
private def former : Community := ⟨agreement,355,.yes⟩
private def remaining : UndividedPool := ⟨former,.known 410,.yes,.yes,none⟩
private def phaseNow : SettlementContext := ⟨⟨agreement,640,.no⟩,remaining,.formerSpouses .yes⟩

private def formerAsset (id : String) : Classification := ⟨former,
  ⟨spouses,contract.id,id,spouses.first,"Bis zur Beendigung als Gesamtgut zugeordneter Gegenstand",
    .initial .yes,.yes,.yes,.yes⟩,[],.yes⟩
private def priorPosition (id : String) (atTime : Tick) : ExistingAsset :=
  ⟨contract.id,id,atTime,.heldBeforeEnd (formerAsset id),.yes⟩
private def fromRight : Acquisition :=
  ⟨phaseNow,"Leistung aus einem Gesamtgutsrecht",.asset,.known 460,.heldRight (priorPosition "Recht P16" 460) .yes,.yes,.yes⟩
private def paidForLoss (kind : LossKind) : Acquisition :=
  ⟨phaseNow,"Ersatz für die Maschine E39",.asset,.known 485,
    .compensation (priorPosition "Maschine E39" 452) kind (.known 452) .yes,.yes,.yes⟩
private def debtor := "Schuldner K13"
private def byContract : Acquisition :=
  ⟨phaseNow,"Kaufpreisforderung V23",.receivable debtor,.known 435,
    .transaction "Verkaufsvertrag J72" (.known 430) .yes,.yes,.yes⟩
private def unknownOriginOfEarlierRight : Acquisition := {fromRight with
  basis := .heldRight {priorPosition "Recht P16" 460 with
    title := .laterAcquisition (.known 445) "Früherer Ersatzfall E29" .unknown} .yes}
private def earlyDamage : Acquisition := {(paidForLoss .destroyed) with
  obtained := .known 450}
private def laterAware : DebtorReview :=
  ⟨byContract,debtor,.observed byContract.id debtor (.known 520) .yes⟩
private def noKnowledge : DebtorReview := {laterAware with knowledge := .noneThrough byContract.id debtor 640 .yes}
private def earlyKnowledge : DebtorReview := {laterAware with knowledge := .observed byContract.id debtor (.known 423) .yes}

private def apparent := spouses.first
private def collective := "Gemeinsame Gläubigerstellung der ungeteilten Masse"
private def portion : PartRef := ⟨⟨byContract.id,"Verkauf für die ungeteilte Masse J72",debtor,apparent⟩,.whole⟩
private def claim : ClaimFrame := ⟨portion,640,.yes,.yes⟩
private def roles : CreditorRoles := ⟨"Zuordnung G6",apparent,collective,.yes⟩
private def protection : DebtorProtection := ⟨laterAware,claim,roles⟩
private def key : TransferKey := ⟨portion,roles.transferId,apparent,collective⟩
private def occurred (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩

private def setoffPosition : SetOff.Position := {
  claims := ⟨⟨"Gegenforderung F2","Erstattung","gewöhnliche Geldleistung",apparent,debtor⟩,
    ⟨byContract.id,"Kaufpreis","gewöhnliche Geldleistung",debtor,apparent⟩⟩,
  atTime := 610,activeExists := .yes,passiveExists := .yes,sameKind := .yes,
  mayDemandActiveApartFromDefenses := .yes,mayDischargePassive := .yes}
private def setoff : SetOffEvidence := {
  attribution := key,attributedAt := 435,current := setoffPosition,counterclaimAcquired := occurred "Erwerb der Gegenforderung" 470,
  counterclaimAcquisitionCorrectlyBound := .yes,counterclaimMaturity := .found 540,assignedClaimMaturity := .found 560,
  heldCounterclaimAgainstFormer := .yes,otherSetOffRequirements := .yes}
private def laterMaturity : SetOffEvidence := {setoff with assignedClaimMaturity := .found 510}
private def acquisitionAfterLearning : SetOffEvidence := {setoff with counterclaimAcquired.atTime := 525}
private def pay : DebtorAction :=
  {transfer := key,id := "Zahlung J91",debtor,other := apparent,kind := .performance,
   performedOrPending := occurred "Tatsächlich bewirkte Leistung" 480,legallyAssignedAct := .yes}
private def legalTransaction : DebtorAction := {pay with id := "Erlass G11",kind := .transaction}
private def judgment : DebtorAction := {pay with
  id := "Verfahren A21"
  kind := .courtJudgment
  filing := some ⟨key,"Verfahren A21",occurred "Anhängigkeit" 462,.yes⟩
  judgment := some ⟨key,"Verfahren A21","Urteil R6",occurred "Rechtskraft" 580,.yes,.yes⟩}
private def payAfterLearning : DebtorAction := {pay with performedOrPending.atTime := 530}
private def payAtCommonTime : DebtorAction := {pay with performedOrPending.atTime := 520}
private def third := "Dritte Person X8"
private def later (kind : LaterBasis) : LaterAct :=
  ⟨key,"Spätere Zuordnung J56",third,if kind == .judicialTransfer then "Zuständiges Gericht" else apparent,
    kind,occurred "Späterer Vorgang" 455,.yes,.unknown⟩
private def paidToThird : DebtorAction := {pay with other := third}
private def thirdJudgment : DebtorAction := {judgment with other := third}

private def standardPlan : SettlementPlan := ⟨phaseNow,.paymentOfPoolLiabilities,.noDeparture .yes⟩
private def privatePlan : SettlementAgreement :=
  ⟨"Abweichende Vereinbarung A4",contract.id,.known 470,[.paymentOfPoolLiabilities],.yes,.yes⟩
private def contractedPlan : SettlementPlan := {standardPlan with alternatives := .identified privatePlan .yes}
private def outsideAgreement : SettlementPlan := {contractedPlan with issue := .divisionOfSurplus}
private def uncertainAgreement : SettlementPlan :=
  {outsideAgreement with alternatives := .identified {privatePlan with coversListedAreasCompletely := .unknown} .yes}

private def coveredDebt : SettlementSubject := .poolDebt "Schuld A12" spouses.second "Gläubigerin N7"
private def differentDebt : SettlementSubject := .poolDebt "Schuld A12" spouses.second "Gläubiger N8"
private def partialPlan : SettlementPlan := {standardPlan with
  alternatives := .limitedTo privatePlan [coveredDebt] .yes}
private def uncertainPartialPlan : SettlementPlan := {partialPlan with
  alternatives := .limitedTo privatePlan [coveredDebt] .unknown}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 36000
set_option maxHeartbeats 60000000

theorem each_confirmed_acquisition_route_places_its_result_in_the_identified_undivided_pool :
    fromRight.addsToPool.established ∧ (paidForLoss .destroyed).addsToPool.established ∧
    (paidForLoss .damaged).addsToPool.established ∧ (paidForLoss .takenAway).addsToPool.established ∧
    byContract.addsToPool.established ∧ earlyDamage.addsToPool.established false ∧
    openGuard unknownOriginOfEarlierRight.addsToPool ∧
    ({byContract with settlement.undivided.unpartitionedPoolStillExists := .no}.addsToPool).established false ∧
    ({byContract with basis := .transaction "Vertrag zu Privatvermögen" (.known 430) .no}.addsToPool).established false :=
  by decide

theorem attribution_of_the_receivable_and_the_debtors_actual_knowledge_are_separate :
    noKnowledge.acquisition.addsToPool.established ∧ noKnowledge.opposable.established false ∧
    laterAware.opposable.established ∧ openGuard earlyKnowledge.opposable ∧
    openGuard ({laterAware with knowledge := .observed byContract.id "Fremder Schuldner" (.known 520) .yes}.opposable) ∧
    ({laterAware with acquisition.basis := .heldRight (priorPosition "Poolrecht Q3" 435) .yes}.opposable).established false :=
  by decide

theorem analogous_setoff_uses_both_knowledge_and_relative_maturity_requirements :
    (protection.setOffProtected setoff .unknown).established ∧
    (protection.setOffProtected laterMaturity .unknown).established false ∧
    (protection.setOffProtected acquisitionAfterLearning .unknown).established false ∧
    openGuard ({protection with review.knowledge := .unknown}.setOffProtected setoff .unknown) ∧
    openGuard ({protection with review.knowledge := .disputed}.setOffProtected setoff .unknown) :=
  by decide

theorem analogous_action_protection_uses_the_same_claim_and_event_with_its_own_knowledge_time :
    (protection.actionProtected pay .unknown).established ∧
    (protection.actionProtected legalTransaction .unknown).established ∧
    (protection.actionProtected judgment .unknown).established ∧
    (protection.actionProtected payAfterLearning .unknown).established false ∧
    openGuard (protection.actionProtected payAtCommonTime .unknown) ∧
    (protection.actionProtected payAtCommonTime .yes).established false ∧
    openGuard ({protection with review.knowledge := .disputed}.actionProtected pay .unknown) ∧
    (protection.actionProtected {judgment with filing := none} .unknown).established false = false :=
  by decide

theorem later_disposition_protection_uses_each_analogous_route_for_the_exact_debtor_action :
    (protection.laterActionProtected (later .secondAssignmentByFormer) paidToThird .unknown).established ∧
    (protection.laterActionProtected (later .judicialTransfer) paidToThird .unknown).established ∧
    (protection.laterActionProtected (later .acknowledgementOfLegalTransfer) thirdJudgment .unknown).established ∧
    (protection.laterActionProtected (later .secondAssignmentByFormer) pay .unknown).established false ∧
    (protection.laterActionProtected (later .secondAssignmentByFormer) {paidToThird with performedOrPending.atTime := 555}
      .unknown).established false :=
  by decide

theorem a_valid_agreement_overrides_statutory_procedure_only_for_its_proven_scope :
    standardPlan.statutoryProcedure.established ∧ contractedPlan.departure.established ∧
    contractedPlan.statutoryProcedure.established false ∧ outsideAgreement.statutoryProcedure.established ∧
    openGuard uncertainAgreement.statutoryProcedure ∧
    openGuard ({standardPlan with alternatives := .unknown}.statutoryProcedure) :=
  by decide

theorem a_partial_agreement_preserves_statutory_procedure_for_the_other_debt :
    (partialPlan.departureFor (some coveredDebt)).established ∧
    (partialPlan.statutoryFor (some coveredDebt)).established false ∧
    (partialPlan.statutoryFor (some differentDebt)).established ∧
    openGuard partialPlan.statutoryProcedure ∧
    openGuard (uncertainPartialPlan.statutoryFor (some differentDebt)) := by
  decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"RAG-" ++ id,story,findings,some phaseNow.review.reviewedAt,[],[]⟩

def cases : List PackageCase := [
  demo "ERWERB-AUF-GRUNDEINES-GESAMTGUTSRECHTS" "Die Leistung wurde aufgrund eines bereits dem ungeteilten Gesamtgut zugeordneten Rechts erworben." [fromRight.rule],
  demo "ERSATZ-FUER-ZERSTOERTE-SACHE" "Die Maschine gehörte unmittelbar vor der Zerstörung zur ungeteilten Masse. Für den zugeordneten Schaden wurde Ersatz erworben." [(paidForLoss .destroyed).rule],
  demo "ERSATZ-FUER-BESCHAEDIGUNG" "Der konkrete Ersatz beruht auf der Beschädigung des damals zur Masse gehörenden Gegenstands." [(paidForLoss .damaged).rule],
  demo "ERSATZ-FUER-ENTZIEHUNG" "Der konkrete Ersatz beruht auf der rechtlich zugeordneten Entziehung eines Gegenstands der Masse." [(paidForLoss .takenAway).rule],
  demo "FRUEHERER-ERWERB-DES-ERSATZES" "Der bezeichnete Ersatz ist bereits vor dem angeblich auslösenden Schaden erworben worden." [earlyDamage.rule],
  demo "KONKRETE-ZUGEHOERIGKEIT-ALTEN-RECHTS-OFFEN" "Der wirtschaftliche Ausgangsvorgang ist bekannt. Ob das vorher erworbene Recht unmittelbar vor dem neuen Erwerb bereits Teil der ungeteilten Masse war, ist offen."
    [unknownOriginOfEarlierRight.rule],
  demo "FORDERUNG-AUS-VERTRAG-UEBER-GESAMTGUT" "Der Vertrag betrifft die ungeteilte Masse. Die Kaufpreisforderung wurde dadurch rechtlich erworben. Der Schuldner kennt die Zuordnung bei der Bewertung." [byContract.rule,laterAware.rule],
  demo "FORDERUNG-GEHOERT-ZUR-MASSE-BEI-UNWISSEN-DES-SCHULDNERS" "Die aufgrund eines zugeordneten Vertrags entstandene Forderung gehört der Masse. Dem Schuldner war diese Zugehörigkeit nachweislich unbekannt." [byContract.rule,noKnowledge.rule],
  demo "KENNTNIS-VOR-ERWERB-DER-FORDERUNG" "Die früheste tatsächliche Kenntnis der bereits erfolgten Zuordnung wird vor dem belegten Erwerb der konkreten Forderung behauptet." [earlyKnowledge.rule],
  demo "AUFRECHNUNG-ERFASST-DIE-MASSE" "Die Aufrechnungslage ist festgestellt. Der Schuldner erwarb die Gegenforderung vor Kenntnis. Sie wurde auch vor der Hauptforderung fällig."
    [protection.setOffRule setoff .unknown],
  demo "SPAETERE-FAELLIGKEIT-SPERRT-AUFRECHNUNG" "Die Gegenforderung wurde sowohl nach Erlangung der Kenntnis als auch nach der Hauptforderung fällig."
    [protection.setOffRule laterMaturity .unknown],
  demo "ZAHLUNG-VOR-KENNTNIS-AN-SCHEINBAREN-GLAEUBIGER" "Der Schuldner leistete dem nach der Fallprüfung vergleichbar betroffenen Beteiligten nach Erwerb der Forderung und vor Kenntnis ihrer Massezugehörigkeit."
    [protection.actionRule pay .unknown],
  demo "RECHTSGESCHAEFT-VOR-KENNTNIS" "Die Beteiligten vereinbarten den konkret zugeordneten Erlass. Der Schuldner kannte die Zugehörigkeit der Forderung damals nicht."
    [protection.actionRule legalTransaction .unknown],
  demo "ZAHLUNG-NACH-KENNTNIS" "Der Schuldner leistete erst nach nachgewiesener Kenntnis von der Zugehörigkeit der Forderung zur Masse."
    [protection.actionRule payAfterLearning .unknown],
  demo "KENNTNIS-UND-ZAHLUNG-GLEICHE-ZEITMARKE" "Der Kenntniserwerb und die Leistung liegen an derselben Zeitmarke. Ihre Reihenfolge innerhalb der Marke ist noch offen."
    [protection.actionRule payAtCommonTime .unknown],
  demo "KENNTNISBELEGE-ZUR-KONKRETEN-ZUORDNUNG-STREITIG" "Die Beteiligten streiten darüber, ob der Schuldner bei seinem Vorgang die Zugehörigkeit gerade dieser Forderung zum Gesamtgut kannte."
    [({protection with review.knowledge := .disputed}).actionRule pay .unknown],
  demo "RECHTSKRAEFTIGES-URTEIL-KENNTNIS-NACH-RECHTSHAENGIGKEIT" "Das Urteil ist rechtskräftig. Der Schuldner erlangte Kenntnis von der Massezugehörigkeit erst nach Eintritt der Rechtshängigkeit."
    [protection.actionRule judgment .unknown],
  demo "SPAETERE-ABTRETUNG-UND-LEISTUNG-AN-DRITTEN" "Die konkret veräußerte Forderung wurde nach ihrer Zuordnung zur ungeteilten Masse weiter abgetreten. Der Schuldner leistete dem Dritten vor Kenntnis der Massezuordnung."
    [protection.laterActionRule (later .secondAssignmentByFormer) paidToThird .unknown],
  demo "SPAETERE-GERICHTLICHE-UEBERWEISUNG" "Die nachfolgende gerichtliche Überweisung derselben Forderung und die konkrete Leistung an den Dritten sind rechtlich verbunden."
    [protection.laterActionRule (later .judicialTransfer) paidToThird .unknown],
  demo "SPAETERES-ANERKENNTNIS-UND-URTEIL" "Ein Anerkenntnis des weiteren gesetzlichen Übergangs betrifft genau diese bereits der Masse zugeordnete Forderung. Das Urteil im späteren Verfahren mit dem Dritten ist rechtskräftig."
    [protection.laterActionRule (later .acknowledgementOfLegalTransfer) thirdJudgment .unknown],
  demo "GESETZLICHER-WEG-OHNE-ABWEICHUNG" "Die beteiligten Ehegatten treffen keine abweichende Regelung zur Berichtigung der Gesamtgutsverbindlichkeiten."
    standardPlan.rules,
  demo "VEREINBARUNG-ZUR-SCHULDENBERICHTIGUNG" "Die wirksame abweichende Vereinbarung betrifft die Berichtigung der Gesamtgutsverbindlichkeiten."
    contractedPlan.rules,
  demo "GESETZLICHER-WEG-NEBEN-TEILVEREINBARUNG" "Die Vereinbarung zur Berichtigung der Verbindlichkeiten ist vollständig geprüft. Für die Aufteilung des Überschusses enthält sie keine abweichende Regelung."
    outsideAgreement.rules,
  demo "UMFANG-DER-VEREINBARUNG-OFFEN" "Für die Teilvereinbarung fehlt eine vollständige Prüfung, ob sie auch die Aufteilung des Überschusses erfasst."
    uncertainAgreement.rules,
  demo "TEILABREDE-FUER-KONKRETEN-GLAEUBIGER" "Die wirksame Abrede nennt genau Schuld A12 und Gläubigerin N7. Für die gleich bezeichnete Schuld von Gläubiger N8 gilt nach vollständiger Prüfung der gesetzliche Weg."
    (partialPlan.rulesFor (some coveredDebt) ++ partialPlan.rulesFor (some differentDebt)),
  demo "TEILABREDE-VOLLSTAENDIGKEIT-OFFEN" "Für die Abrede zugunsten Gläubigerin N7 fehlt die Vollständigkeitsprüfung zur Schuld des Gläubigers N8."
    (uncertainPartialPlan.rulesFor (some differentDebt))]

def package : Package :=
  ⟨"community-liquidation-assets","Unmittelbare Ersetzung und Vereinbarungen zur Auseinandersetzung (§§ 1473–1474 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityLiquidationAssetsCases
