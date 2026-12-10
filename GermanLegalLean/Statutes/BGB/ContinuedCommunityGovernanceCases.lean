import GermanLegalLean.Statutes.BGB.ContinuedCommunityGovernance
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases

namespace GermanLegalLean.BGB.ContinuedCommunityGovernanceCases

open FamilySupport CommunityAssetHoldings CommunityJointManagement ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets
open ContinuedCommunityGovernance
open CommunitySoleApproval (ThirdKnowledge Change SubstituteOrder)
open MaritalPropertyApproval (Notice Demand)
open ContinuedCommunityEntryCases (fixture)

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
private def outsider := "Dritte Käuferin T7"
private def land : ScopeObject := ⟨continuing,"Vertrag über Grundstück X7","Grundstück X7",.yes,.yes⟩
private def ordinaryObject : ScopeObject := ⟨continuing,"Anschaffung M7","Maschine M7",.yes,.yes⟩
private def intangible : ScopeObject := ⟨continuing,"Rechtlicher Anspruch K1","Kontoguthaben B7",.yes,.no⟩
private def landSale : ActReview := ⟨land,survivor,.known 450,.yes,.landOrVessel .land .commitment .yes⟩
private def landTransfer : ActReview := {landSale with issue := .landOrVessel .land .disposition .yes}
private def vesselSale : ActReview := {landSale with issue := .landOrVessel .registeredVessel .commitment .yes}
private def priorCommitment : EarlierPromise := ⟨"Verpflichtung S2",continuing.continuedPool,land.relevantAssetOrDebt,
  survivor,.known 430,.yes,.yes⟩
private def promisedWhole : ActReview := {landSale with issue := .fulfilWholePoolObligation priorCommitment}
private def whole : ActReview := {landSale with issue := .wholePoolObligation}
private def gift : ActReview := {landSale with issue := .giftFromPool .no}
private def freelyPermittedGift : ActReview := {gift with issue := .giftFromPool .yes}
private def fulfilAllegedGift : ActReview := {gift with issue := .fulfilGiftPromise priorCommitment .no}
private def ordinary : ActReview := ⟨ordinaryObject,survivor,.known 495,.yes,.ordinary .yes⟩
private def noAssent : ConsentAtAct := ⟨continuing.continuedPool,land.subject,450,.no⟩
private def confirmedAssent : ConsentAtAct := {noAssent with allLegallyRequiredConsentsPresent := .yes}
private def permissionOtherCase : ConsentAtAct := {noAssent with act := "Fremdes Geschäft T5"}
private def demandToCourt : CourtRequest := ⟨"Ersetzungsantrag G3","Familiengericht M9","Akte D2",survivor,common,.known 440,.yes,.yes,
  .yes,.no,.no,.no,.yes⟩
private def validOrder : SubstituteOrder := ⟨former.marriage,land.subject,"Familiengericht M9","Ersetzungsbeschluss B2",
  .known 465,.yes,.yes⟩
private def provenOrderLink : OrderConnection := ⟨demandToCourt.application,demandToCourt.docket,validOrder.order,
  demandToCourt.docket,.yes,.unknown,.unknown⟩
private def externalKnowledge : ThirdKnowledge := ⟨land.subject,outsider,450,.no,.no,.no⟩
private def asContract : LaterApproval := {
  act := landSale
  initial := noAssent
  otherParty := outsider
  authorizedOtherRole := common
  procedurallyRepresentsNecessaryPositions := .yes
  outsidePartyHasThisProtectedPosition := .yes
  contractEstablished := .yes
  demand := .noneTraced .yes
  knowledge := some externalKnowledge
  allLegallyRelevantEventsKnown := .yes}
private def note (id sender recipient : String) (time : Tick) : Notice :=
  ⟨land.subject,id,sender,recipient,Stamp.known time,.yes⟩
private def deadline : Demand := ⟨note "Aufforderung L2" outsider survivor 460,.yes,some 480,.yes⟩
private def dayWithoutApproval : LaterApproval := {asContract with demand := .recorded deadline}
private def confirmedLater : LaterApproval := {dayWithoutApproval with
  notices := [.spousesDeclaration .approval (note "Genehmigung P5" common outsider 473)]}
private def trueKnowledge : LaterApproval := {asContract with
  knowledge := some {externalKnowledge with
    knewOperativeCommunity := .yes
    managerFalselyClaimedOtherSpousesConsent := .yes
    knewRequiredConsentAbsent := .yes}}
private def noRepresentation : LaterApproval := {asContract with procedurallyRepresentsNecessaryPositions := .unknown}

private def managementLoss : LossReview := ⟨landTransfer,noAssent,50000,40000,.yes,.no,.yes,.no⟩
private def uncertaintyOfAmount : LossReview := {managementLoss with calibratedNetAssetsAndLinkedLoss := .unknown}
private def faultDistinctFromAssent : LossReview := {managementLoss with
  consent := confirmedAssent
  causedAndAtFault := .yes}
private def omission : LossReview := {faultDistinctFromAssent with
  act := {ordinary with legallyActuallyUndertaken := .no}
  causedByThisUnauthorizedAct := .no}
private def instruction : CareOfManagement := ⟨continuing,common,survivor,.yes,.yes⟩
private def usedOut : ValueUse := ⟨ordinary,.outToReserved,14000,.yes,.yes⟩
private def usedIn : ValueUse := ⟨ordinary,.fromSpecial,9000,.yes,.yes⟩

private def debtInternal : InteriorMaturity := ⟨continuing,"Ersatz W7",survivor,.survivorOwesPool,
  "Konkrete Verwendung aus der Masse",.yes,.stillExists .yes⟩
private def directUseWithoutLegalTransaction : ValueUse := {usedOut with
  act.legallyActuallyUndertaken := .no}
private def amountOfUseStillOpen : ValueUse := {usedIn with concreteValueEstablished := .unknown}
private def creditInternal : InteriorMaturity := ⟨continuing,"Ersatz W8",survivor,.survivorClaimsFromPool,
  "Konkrete Verwendung zugunsten der Masse",.yes,.stillExists .yes⟩
private def ended : InteriorMaturity := {creditInternal with
  c.continuedPoolStillExistsAtAssessment := .no
  ended := .ended (.known 600) .yes}
private def conflictingEnd : InteriorMaturity := {ended with c.continuedPoolStillExistsAtAssessment := .yes}
private def conflictingStaying : InteriorMaturity := {debtInternal with c.continuedPoolStillExistsAtAssessment := .no}

private def status (rows : List (Branch String)) (id : String) : Guard :=
  (rows.find? (fun b => b.id == id)).map (·.guard) |>.getD .bottom
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 52000
set_option maxHeartbeats 230000000

theorem survivor_and_eligible_descendants_have_distinct_corresponding_roles_and_powers :
    (ActiveContinuation.manager continuing survivor).established ∧
    (ActiveContinuation.otherRole continuing common).established ∧
    (ActiveContinuation.otherRole continuing other).established false ∧
    (land.individualRestriction common .disposeShare).guard.established ∧
    (land.individualRestriction survivor .demandDivision).guard.established ∧
    (land.setOffRestriction .no).guard.established ∧ (land.setOffRestriction .yes).guard.established false ∧
    (status (land.ordinaryAdministration survivor .possession .no) "ueberlebender-hat-verwaltungsmacht-im-bezeichneten-sachbereich").established ∧
    (status (land.ordinaryAdministration survivor .possession .no) "verwaltungshandlung-verpflichtet-abkoemmlinge-nicht-persoenlich").established false :=
  by decide

theorem consent_scope_distinguishes_whole_assets_registered_rights_gifts_and_court_substitution :
    landSale.requiresConsent.established ∧ vesselSale.requiresConsent.established ∧
    whole.requiresConsent.established ∧ promisedWhole.requiresConsent.established ∧
    gift.requiresConsent.established ∧ fulfilAllegedGift.requiresConsent.established ∧
    freelyPermittedGift.requiresConsent.established false ∧ ordinary.requiresConsent.established false ∧
    (demandToCourt.eligible landSale).established ∧ (demandToCourt.eligible gift).established false ∧
    ({demandToCourt with filedBy := outsider}.eligible landSale).established false ∧
    (provenOrderLink.bound demandToCourt validOrder).established ∧
    (provenOrderLink.bound {demandToCourt with made := .known 475} validOrder).established false ∧
    openGuard ({provenOrderLink with orderDocket := "Andere Akte"}.bound demandToCourt validOrder) ∧
    openGuard ({demandToCourt with competentFamilyCourtForThisMotion := .unknown}.eligible landSale) := by
  decide

theorem reused_approval_procedure_checks_actual_collective_role_and_deadline_separately :
    (asContract.process 450).pending.established ∧ (dayWithoutApproval.process 450).deemedRefused.established ∧
    (confirmedLater.process 450).deemedRefused.established false ∧
    (confirmedLater.process 450).pending.established false ∧
    openGuard (noRepresentation.process 450).pending ∧
    (trueKnowledge.process 450).knowledgeGuard.established false ∧
    (landTransfer.unilateral noAssent .yes).guard.established ∧
    (landTransfer.unilateral confirmedAssent .yes).guard.established false ∧
    openGuard (landTransfer.unilateral permissionOtherCase .yes).guard := by
  decide

theorem an_unapproved_disposition_carries_assertion_and_enrichment_only_after_the_respective_proofs :
    (landTransfer.rightAssertion noAssent common .yes .yes).guard.established ∧
    (landTransfer.rightAssertion noAssent other .yes .yes).guard.established false ∧
    openGuard (landTransfer.rightAssertion noAssent common .yes .unknown).guard ∧
    (landTransfer.restitutionOfEnrichment noAssent .yes .yes).guard.established ∧
    (landTransfer.restitutionOfEnrichment noAssent .no .yes).guard.established false ∧
    openGuard (landTransfer.restitutionOfEnrichment noAssent .yes .unknown).guard := by
  decide

theorem proper_administration_fault_and_value_use_give_separate_protection :
    (properAdministration continuing survivor).guard.established ∧ managementLoss.obligation.established ∧
    managementLoss.amount = 10000 ∧ faultDistinctFromAssent.obligation.established ∧ omission.obligation.established ∧
    openGuard uncertaintyOfAmount.obligation ∧ instruction.rule.guard.established ∧
    ({instruction with officialAppointmentAndAssignedScope := .no}.rule).guard.established false ∧
    usedOut.rule.guard.established ∧ usedIn.rule.guard.established ∧
    directUseWithoutLegalTransaction.rule.guard.established ∧
    amountOfUseStillOpen.rule.guard.established ∧ openGuard amountOfUseStillOpen.valueRule.guard := by
  decide

theorem maturity_of_both_internal_directions_is_postponed_without_negating_existence :
    debtInternal.existsInterior.established ∧ creditInternal.existsInterior.established ∧
    debtInternal.termination.established false ∧ creditInternal.termination.established false ∧
    (status ended.rules "gesetzlicher-aufschub-nach-beendigung-entfallen").established ∧
    (status ended.rules "interne-leistung-vor-beendigung-aufgeschoben").established false ∧
    openGuard conflictingEnd.termination ∧ openGuard conflictingStaying.termination ∧
    ({debtInternal with ended := .unknown}.termination).established false ∧
    ({debtInternal with confirmedAsInteriorDebtOrClaim := .no}.existsInterior).established false := by
  decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGR-" ++ id,story,branches,some fixture.death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "NUR-UEBERLEBENDER-VERWALTET" "Kai hat die Stellung des Alleinverwalters. Das gemeinsame Kind ist anteilsberechtigt. Eine bloß beabsichtigte Besitzergreifung wird getrennt von einer tatsächlichen Handlung geprüft."
    (roleRules continuing survivor common ++ land.ordinaryAdministration survivor .possession .no),
  demo "KONTOFORDERUNG-KEINE-SACHE" "Kai will an einer reinen Kreditforderung Besitz ergreifen. Die eingeordnete Rechtsposition ist keine Sache."
    (intangible.ordinaryAdministration survivor .possession .no),
  demo "ANTEIL-NICHT-EINZELN-VERFUEGBAR" "Der anteilsberechtigte Abkömmling möchte innerhalb der noch fortgesetzten Gütergemeinschaft allein über seinen Anteil verfügen oder Teilung verlangen."
    [land.individualRestriction common .disposeShare,land.individualRestriction common .demandDivision],
  demo "AUFRECHNUNG-OHNE-GESAMTGUTSHAFTUNG" "Die Hauptforderung gehört zur fortgesetzten Masse. Die Gegenforderung kann nach ausdrücklicher Beurteilung nicht aus der Masse berichtigt werden."
    [land.setOffRestriction .no],
  demo "VERFUEGUNG-UEBER-GESAMTGUT-IM-GANZEN" "Kai will sich zur Verfügung über das gesamte fortgesetzte Gesamtgut verpflichten."
    [whole.consentRule,promisedWhole.consentRule],
  demo "BESONDERER-GRUNDBESITZ-UND-REGISTRIERTES-SCHIFF" "Die von Kai beabsichtigten Geschäfte betreffen das konkret bezeichnete Grundstück oder ein eingetragenes Schiff."
    [landSale.consentRule,vesselSale.consentRule,demandToCourt.rule landSale],
  demo "GUTSGESCHENK-UND-ANSTANDSAUSNAHME" "Eine gewöhnliche Schenkung aus dem Gesamtgut und die tatsächlich als sittlich gebotene Schenkung beurteilte Alternative haben getrennte gesetzliche Voraussetzungen."
    [gift.consentRule,freelyPermittedGift.consentRule,fulfilAllegedGift.consentRule,demandToCourt.rule gift],
  demo "VERTRAG-OHNE-EINWILLIGUNG-GENEHMIGUNGSABHAENGIG" "Der Grundstücksvertrag wurde ohne die erforderliche Einwilligung geschlossen. Der gemeinsame Abkömmling ist für alle im Verfahren rechtlich erforderlichen Positionen eingeordnet."
    asContract.rules,
  demo "AUFFORDERUNG-UND-ABLAUF" "Der Überlebende hat die Aufforderung des Dritten empfangen. Die rechtlich berechnete Zweiwochenfrist ist abgelaufen. Eine wirksame Genehmigung fehlt ausdrücklich."
    dayWithoutApproval.rules,
  demo "GENEHMIGUNG-NACH-AUFFORDERUNG" "Die Genehmigung ist aufgrund belegter Verfahrenszuordnung und richtiger Empfängerstellung beim Dritten innerhalb der Frist eingegangen."
    confirmedLater.rules,
  demo "VERTRETUNG-IM-GENEHMIGUNGSVERFAHREN-OFFEN" "Ein Beteiligter ist anteilsberechtigt. Ob er die gesamte für die Genehmigung erforderliche geklärte Stellung innehat, bleibt offen."
    noRepresentation.rules,
  demo "EINSEITIG-UND-GERICHTLICHE-GELTENDMACHUNG" "Kai verfügt einseitig ohne erforderliche Einwilligung über ein konkret bezeichnetes Recht. Die eigenständige gerichtliche Geltendmachung durch den konkret berechtigten Abkömmling ist für das Recht festgestellt."
    [landTransfer.unilateral noAssent .yes,landTransfer.rightAssertion noAssent common .yes .yes],
  demo "HERAUSGABE-KONKRETER-BEREICHERUNG" "Das Geschäft ohne die erforderliche Einwilligung führte nachweislich zu einer bestimmten Bereicherung der Masse; der konkrete Herausgabegrund ist geprüft."
    [landTransfer.restitutionOfEnrichment noAssent .yes .yes],
  demo "VERWALTUNGSPFLICHT-UND-KONKRETER-NETTOVERLUST" "Der Überlebende hat ordnungsgemäß zu verwalten. Durch die konkrete nicht genehmigte Verfügung tritt nach Bewertung aller eingegangenen Gegenwerte ein Nettogesamtgutsverlust von 100 Euro ein."
    [properAdministration continuing survivor,managementLoss.rule],
  demo "VERSCHULDETE-UNTERLASSUNG-OHNE-RECHTSGESCHAEFT" "Der Überlebende unterließ schuldhaft eine konkret zugeordnete Erhaltungsmaßnahme. Daraus entstand der belegte Nettogesamtgutsverlust auch ohne Rechtsgeschäft."
    [omission.rule],
  demo "BETREUER-IM-EINSCHLAEGIGEN-AUFGABENKREIS" "Der rechtswirksam bestellte und für die Verwaltung zuständige Betreuer ist selbst der anteilsberechtigte Abkömmling."
    [instruction.rule],
  demo "WERTERSATZ-BEI-VERWENDUNG-IN-BEIDEN-RICHTUNGEN" "Eine Verwendung aus der Masse in eigenes Vorbehaltsgut und eine eigenständige Verwendung aus Sondergut zugunsten der Masse werden getrennt beziffert geprüft."
    [usedOut.rule,usedOut.valueRule,usedIn.rule,usedIn.valueRule],
  demo "TATSAECHLICHER-EINBAU-OHNE-RECHTSGESCHAEFT" "Der Überlebende hat Material aus dem fortgesetzten Gesamtgut tatsächlich in eine eigene private Anlage eingebaut. Ein davon getrenntes Rechtsgeschäft wurde ausdrücklich nicht vorgenommen."
    [directUseWithoutLegalTransaction.rule,directUseWithoutLegalTransaction.valueRule],
  demo "VERWENDUNG-ERWIESEN-WERT-OFFEN" "Der konkrete Vermögenseinsatz für das Gesamtgut und der gesetzliche Ersatzgrund stehen fest. Der maßgebliche Wert ist noch ungeklärt."
    [amountOfUseStillOpen.rule,amountOfUseStillOpen.valueRule],
  demo "BEIDE-INTERNEN-LEISTUNGEN-VOR-BEENDIGUNG-AUFGESCHOBEN" "Kai schuldet der fortgesetzten Masse Ersatz und hat aufgrund eines anderen belegten Vorgangs auch eine Innenforderung. Die Fortsetzung besteht weiterhin."
    (debtInternal.rules ++ creditInternal.rules),
  demo "AUFSCHUB-ENDET-BEI-TATSAECHLICHER-BEENDIGUNG" "Die gesetzlich zugeordnete Fortsetzung ist rechtswirksam beendet. Der zuvor bestehende besondere Zahlungsaufschub entfällt."
    ended.rules,
  demo "WIDERSPRUCH-ENDE-UND-FORTBESTAND" "Zur selben Bewertung sind rechtswirksame Beendigung und der Fortbestand derselben konkreten Fortsetzung belegt."
    conflictingEnd.rules,
  demo "WIDERSPRUCH-FORTBESTAND-UND-FESTGESTELLTES-ENDE" "Die rechtlich maßgebliche Akte bezeichnet die Fortsetzung zum selben Zeitpunkt als bestehend und beendet."
    conflictingStaying.rules]

def package : Package :=
  ⟨"continued-community-governance","Rechtsstellung, Verwaltung und Ablauf intern geschuldeter Leistungen bei Fortsetzung (§ 1487 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityGovernanceCases
