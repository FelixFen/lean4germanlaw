import GermanLegalLean.Statutes.BGB.ContinuedCommunitySettlement
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases

namespace GermanLegalLean.BGB.ContinuedCommunitySettlementCases

open FamilySupport ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets ContinuedCommunitySuccession
open ContinuedCommunityEnding ContinuedCommunitySettlement
open ContinuedCommunityEntryCases (fixture)
open ClaimReleaseAndAssignment (PartRef ClaimFrame)
open PerformanceBreach (Occurrence)
open AssignmentDebtorProtection (Transfer TransferKey LaterAct)
open CommunityLiquidationAssets (SetOffEvidence DebtorAction)

def survivor := fixture.death.survivor
def child := "Gemeinsames Kind C7"
private def firstContract := fixture.death.former.agreement.contract.id
private def refClock : RefusalClock := ⟨firstContract,survivor,.known 416,.known 420,
  .no,.no,some 420,none,.yes,⟨420,462,.sixWeeks,.yes,.no,none,.unknown⟩⟩
private def caseFile : RefusalReview := ⟨fixture,refClock,.none .yes,.none .yes⟩
def oldPool : ActiveContinuation := ⟨caseFile,.none .yes,"Fortgesetztes Gesamtgut J8",.no⟩
def endContext : EndContext := ⟨oldPool,survivor,.known 520,.yes,.unknown⟩
def declared : SurvivorTermination := ⟨endContext,.declaration
  ⟨"Aufhebung Q8",survivor,fixture.death.estateId,"Zuständiges Nachlassgericht",.known 520,.yes,.yes,.yes,.unknown⟩,
  .personally .yes⟩
def retained : SettlementPhase := ⟨.declarationOrAgreement declared,.stillUndivided .yes⟩
def divided : SettlementPhase := {retained with progress := .completed ⟨.known 590,.yes,.unknown⟩}
private def wouldPrematurelyDivide : SettlementPhase := {retained with progress := .completed ⟨.known 510,.yes,.unknown⟩}
private def uncertainRetained : SettlementPhase := {retained with progress := .unknown}
private def unresolvedTermination : SettlementPhase := {retained with
  ending := .declarationOrAgreement {declared with representation := .unknown}}
def pointAt (time : Tick) : PhasePoint := ⟨time,.unknown,.unknown⟩

def interest : ContinuedInterest := ⟨oldPool.continuedPool,child,"Anteil J6",.atFirstDeath,.yes⟩
def descendantSide : SettlementActor := .descendant interest .yes
def survivorSide : SettlementActor := .survivor survivor .yes
private def survivorEstateSide : SettlementActor := .estate "Nachlassvertreter B9" "Späterer Nachlass A4" .yes
private def foreignDescendant : SettlementActor := .descendant {interest with pool := "Andere Gemeinschaft"} .yes
private def withLaterDeath : SettlementPhase := {retained with ending := .survivorsDeath ⟨endContext,.observedDeath .yes⟩}

private def barrier : CounterclaimReview := ⟨"Hauptforderung K2","Schuldner R8","Gegenforderung Z6",.yes,.no⟩
private def takeMeasure : ManagementMatter := ⟨pointAt 530,"Sturmschaden X8",survivorSide,.yes,.yes,.yes,.no⟩
private def otherLearns : RelianceAct := ⟨"Dritter G5","Vertrag H7",takeMeasure.matter,530,.yes,.yes,.yes,.unknown⟩
private def otherDoesNotKnow : RelianceAct := {otherLearns with thirdPartyKnewOrHadToKnowAboutEnd := .no}
private def actorKnows : ManagementMatter := {takeMeasure with actorKnewOrHadToKnowAboutEndAtThisTime := .yes}
private def distinctDrittwirkung : RelianceAct := {otherDoesNotKnow with protectionDespiteLossOfPriorManagersInternalPower := .yes}
private def notReallyThird : RelianceAct := {distinctDrittwirkung with isLegallyOutsideBothSettlementSides := .no}
private def earlierAlone : DeathCare := ⟨{takeMeasure with actor := descendantSide},survivor,"Erbe A8",
  .yes,.no,.yes,.unknown⟩
private def urgentDuty : DeathCare := {earlierAlone with
  deceasedWasSoleManagerOfThisPool := .no, equivalentPersonalDutyIsApplicableToThisActor := .yes}

private def fromRight : InterimAcquisition := ⟨"Erwerb H3",pointAt 560,.yes,.poolRight "Gesamtgutsrecht A8" (.known 500) .yes,.unknown⟩
private def compensation : InterimAcquisition :=
  ⟨"Geldersatz B7",pointAt 560,.yes,.replacesPoolAsset "Zerstörtes Fahrzeug R9" (.known 550) .yes,.unknown⟩
private def transaction : InterimAcquisition :=
  ⟨"Kaufpreisforderung V23",pointAt 560,.yes,.poolTransaction "Verkauf T6" (.known 550) .yes,.unknown⟩
private def obligation : InterimClaim := ⟨transaction,"Schuldner K13",.yes,
  .observed transaction.acquired "Schuldner K13" (.known 575) .yes⟩
private def doesNotKnow : InterimClaim := {obligation with
  knowledgeTimeline := .noneThrough transaction.acquired obligation.debtor 640 .yes}
private def wrongKnow : InterimClaim := {obligation with
  knowledgeTimeline := .observed transaction.acquired "Anderer Schuldner" (.known 575) .yes}
private def knewWhenPaying : InterimClaim := {obligation with
  knowledgeTimeline := .observed transaction.acquired obligation.debtor (.known 563) .yes}
private def disputedKnowledge : InterimClaim := {obligation with knowledgeTimeline := .disputed}

private def portion : PartRef := ⟨⟨transaction.acquired,"Kaufpreis für die ungeteilte Masse",obligation.debtor,survivor⟩,.whole⟩
private def key : TransferKey := ⟨portion,"Forderungszuordnung V1",survivor,oldPool.continuedPool⟩
private def occurred (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def attribution : Transfer :=
  .byAttribution ⟨(⟨portion,640,.yes,.yes⟩ : ClaimFrame),key,occurred transaction.acquired 560,"§ 1473 Absatz 2 Satz 2 BGB",.yes⟩
private def setoff : SetOffEvidence := {
  attribution := key
  attributedAt := 560
  current := {
    claims := ⟨⟨"Gegenforderung F2","Erstattung","Gewöhnliche Geldleistung",survivor,obligation.debtor⟩,
      ⟨transaction.acquired,"Kaufpreis","Gewöhnliche Geldleistung",obligation.debtor,survivor⟩⟩
    atTime := 580, activeExists := .yes, passiveExists := .yes, sameKind := .yes
    mayDemandActiveApartFromDefenses := .yes, mayDischargePassive := .yes}
  counterclaimAcquired := occurred "Erwerb der Gegenforderung" 546
  counterclaimAcquisitionCorrectlyBound := .yes
  counterclaimMaturity := .found 577, assignedClaimMaturity := .found 580
  heldCounterclaimAgainstFormer := .yes, otherSetOffRequirements := .yes}
private def pay : DebtorAction := {
  transfer := key, id := "Zahlung J91", debtor := obligation.debtor, other := survivor, kind := .performance
  performedOrPending := occurred "Tatsächlich bewirkte Leistung" 565, legallyAssignedAct := .yes}
private def third := "Weitere Gläubigerin X8"
private def payThird : DebtorAction := {pay with other := third}
private def further : LaterAct :=
  ⟨key,"Spätere Zuordnung J56",third,survivor,.secondAssignmentByFormer,occurred "Erwerb der weiteren Gläubigerin" 562,.yes,.unknown⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def bguard (branches : List (Branch String)) (id : String) : Guard :=
  (branches.find? (fun b => b.id == id)).map (·.guard) |>.getD .bottom

set_option maxRecDepth 54000
set_option maxHeartbeats 200000000

theorem only_actual_end_and_unpartitioned_mass_create_the_settlement_phase :
    (retained.duty (pointAt 550) survivorSide descendantSide .yes).guard.established ∧
    (divided.duty (pointAt 550) survivorSide descendantSide .yes).guard.established ∧
    (divided.duty (pointAt 610) survivorSide descendantSide .yes).guard.established false ∧
    (retained.duty (pointAt 500) survivorSide descendantSide .yes).guard.established false ∧
    (wouldPrematurelyDivide.completedAt (pointAt 610) settlementSource).established false ∧
    (retained.duty (pointAt 550) survivorSide foreignDescendant .yes).guard.established false ∧
    openGuard (uncertainRetained.duty (pointAt 550) survivorSide descendantSide .yes).guard ∧
    openGuard (unresolvedTermination.duty (pointAt 550) survivorSide descendantSide .yes).guard :=
  by decide

theorem individual_bans_and_setoff_require_their_own_defined_subject :
    (retained.individualRestriction (pointAt 555) descendantSide (.disposeOfPoolShare interest.share)).guard.established ∧
    (retained.individualRestriction (pointAt 555) descendantSide (.disposeOfItemShare "Objekt A2" "Teil S1" .yes)).guard.established ∧
    (retained.individualRestriction (pointAt 555) descendantSide (.demandPartitionAlone .yes)).guard.established ∧
    (retained.individualRestriction (pointAt 555) descendantSide (.demandPartitionAlone .no)).guard.established false ∧
    (retained.setOffBarrier (pointAt 555) barrier).guard.established ∧
    openGuard (retained.setOffBarrier (pointAt 555) {barrier with canDemandSatisfactionOfCounterclaimFromSamePool := .unknown}).guard :=
  by decide

theorem individual_continuation_preservation_and_third_party_reliance_have_separate_conditions :
    (retained.jointAdministration (pointAt 530)).guard.established ∧
    (takeMeasure.individualContinuance retained).established ∧
    (takeMeasure.thirdPartyReliance retained otherDoesNotKnow).established ∧
    (takeMeasure.thirdPartyReliance retained otherLearns).established false ∧
    (actorKnows.individualContinuance retained).established false ∧
    openGuard (actorKnows.thirdPartyReliance retained otherDoesNotKnow) ∧
    (actorKnows.thirdPartyReliance retained distinctDrittwirkung).established ∧
    (actorKnows.thirdPartyReliance retained notReallyThird).established false ∧
    (bguard (takeMeasure.rules retained otherLearns) "mitwirkung-an-erforderlicher-massnahme").established ∧
    (bguard (takeMeasure.rules retained otherLearns) "erhaltungsmassnahme-darf-allein-vorgenommen-werden").established :=
  by decide

theorem personal_emergency_management_can_be_excluded_after_sole_management_by_the_deceased :
    (withLaterDeath.duty (pointAt 530) survivorEstateSide descendantSide .yes).guard.established ∧
    (withLaterDeath.duty (pointAt 530) survivorSide descendantSide .yes).guard.established false ∧
    (bguard (earlierAlone.rules withLaterDeath) "keine-notverwaltungspflicht-bei-vorheriger-alleinverwaltung-des-verstorbenen").established ∧
    (bguard (earlierAlone.rules withLaterDeath) "dringende-verwaltung-nach-tod-entsprechend-verpflichtend").established false ∧
    (bguard (urgentDuty.rules withLaterDeath) "dringende-verwaltung-nach-tod-entsprechend-verpflichtend").established :=
  by decide

theorem historic_acquisition_remains_distinct_from_subsequent_insight_and_later_partition :
    (fromRight.addsToPool retained).established ∧ (compensation.addsToPool retained).established ∧
    (transaction.addsToPool retained).established ∧ (transaction.addsToPool divided).established ∧
    ({transaction with point := pointAt 595}.addsToPool divided).established false ∧
    ({compensation with cause := .replacesPoolAsset "Zerstörtes Fahrzeug R9" (.known 561) .yes}.addsToPool retained).established false ∧
    (obligation.opposability retained 575 .yes).guard.established ∧
    (doesNotKnow.opposability retained 575 .yes).guard.established false ∧
    openGuard (wrongKnow.opposability retained 575 .yes).guard :=
  by decide

theorem claim_attribution_uses_executable_knowledge_setoff_and_successive_relations :
    (obligation.protectedSetOff retained attribution setoff .unknown).guard.established ∧
    (obligation.protectedSetOff retained attribution {setoff with assignedClaimMaturity := .found 574} .unknown).guard.established false ∧
    (obligation.protectedAction retained attribution pay .unknown).guard.established ∧
    (knewWhenPaying.opposability retained 565 .unknown).guard.established ∧
    (knewWhenPaying.protectedAction retained attribution pay .unknown).guard.established false ∧
    openGuard (disputedKnowledge.protectedAction retained attribution pay .unknown).guard ∧
    (obligation.protectedLaterAction retained attribution payThird further .unknown).guard.established ∧
    (obligation.protectedLaterAction retained attribution pay further .unknown).guard.established false :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"FGLI-" ++ id,story,findings,some retained.lastReview,[],[]⟩

def cases : List PackageCase := [
  demo "AUFHEBUNG-WIRKSAM-MASSE-UNGETEILT" "Nach tatsächlich wirksamer Aufhebung führen der Überlebende und der beteiligte Abkömmling die Auseinandersetzung über die ungeteilte Masse."
    [retained.duty (pointAt 550) survivorSide descendantSide .yes,retained.jointAdministration (pointAt 550)],
  demo "AUSEINANDERSETZUNG-BEREITS-VOLLZOGEN" "Vor der konkreten Zeitfrage ist die Teilung inzwischen vollständig vollzogen. Frühere Verwaltungs- und Teilungsfragen werden weiterhin am damaligen Zeitpunkt geprüft."
    [divided.duty (pointAt 550) survivorSide descendantSide .yes,divided.duty (pointAt 610) survivorSide descendantSide .yes,
      divided.jointAdministration (pointAt 610)],
  demo "WIRKSAMKEIT-DER-AUFHEBUNG-OFFEN" "Die konkrete Erklärung ist dem Gericht zugegangen. Ihre rechtliche Wirksamkeit ist bislang offen."
    [unresolvedTermination.duty (pointAt 550) survivorSide descendantSide .yes,unresolvedTermination.jointAdministration (pointAt 550)],
  demo "EINZELVERFUEGUNGEN-UND-PARTIKULARTEILUNG" "Der Abkömmling versucht über seinen Anteil an der Gesamtheit oder an einem Einzelgegenstand zu verfügen und verlangt daneben isolierte Teilung."
    [retained.individualRestriction (pointAt 555) descendantSide (.disposeOfPoolShare interest.share),
     retained.individualRestriction (pointAt 555) descendantSide (.disposeOfItemShare "Objekt A2" "Teil S1" .yes),
     retained.individualRestriction (pointAt 555) descendantSide (.demandPartitionAlone .yes)],
  demo "GEGENFORDERUNG-NICHT-AUS-GESAMTGUT" "Der Schuldner kann ausdrücklich keine Befriedigung seiner Gegenforderung aus dem ungeteilten Gesamtgut verlangen."
    [retained.setOffBarrier (pointAt 555) barrier],
  demo "DRITTER-KENNT-DAS-ENDE" "Der bisherige Verwalter kennt das Ende weder tatsächlich noch muss er es kennen. Der Dritte des konkreten Geschäfts weiß dagegen von der Beendigung."
    (takeMeasure.rules retained otherLearns),
  demo "DRITTER-KENNT-DAS-ENDE-EBENFALLS-NICHT" "Der bisherige Verwalter und der Dritte haben zum zugeordneten Geschäftszeitpunkt ohne pflichtwidrige Unkenntnis das Ende noch nicht erkannt."
    (takeMeasure.rules retained otherDoesNotKnow),
  demo "DRITTWIRKUNG-TROTZ-KENNTNIS-DES-VERWALTERS" "Der Handelnde kennt das Ende bereits. Der Dritte kennt es nachweislich nicht. Die Fortwirkung ihm gegenüber hängt dann von der gesonderten rechtlichen Beurteilung ab."
    (actorKnows.rules retained otherDoesNotKnow ++ actorKnows.rules retained distinctDrittwirkung),
  demo "NOTMASSNAHME-NACH-TOD-DES-ALLEINVERWALTERS" "Der Überlebende war bei seinem Tod Alleinverwalter. Daneben wird die besondere Notverwaltungsfrage und die nachgewiesene Vertretung des späteren Nachlasses geprüft."
    (earlierAlone.rules withLaterDeath ++ [withLaterDeath.duty (pointAt 530) survivorEstateSide descendantSide .yes]),
  demo "NOTMASSNAHME-ENTSPRECHENDER-ADRESSAT" "In einer geprüften Sonderkonstellation war der Überlebende zuvor nicht Alleinverwalter. Die Notpflicht der konkret bestimmten Partei ist rechtlich entsprechend zugeordnet."
    (urgentDuty.rules withLaterDeath),
  demo "ERWERB-AUS-RECHT-ERSATZ-ODER-GESCHAEFT" "Drei konkrete Erwerbe stammen jeweils aus einem Recht des Gesamtguts, einer Ersatzleistung und einem hierauf bezogenen Rechtsgeschäft."
    [fromRight.rule retained,compensation.rule retained,transaction.rule retained],
  demo "ERWERB-ERST-NACH-TEILUNG" "Der konkret bezeichnete Rechtserwerb liegt nach dem Vollzug der Teilung."
    [{transaction with point := pointAt 595}.rule divided],
  demo "SCHULDNER-KENNT-FORDERUNGSZUGEHOERIGKEIT" "Nach rechtswirksamem Erwerb erlangt der konkrete Schuldner belegte Kenntnis der Massezugehörigkeit."
    [obligation.opposability retained 575 .yes],
  demo "SCHULDNER-UNKENNTNIS-UND-FREMDE-KENNTNISAKTE" "Die ausdrückliche Unkenntnis des konkreten Schuldners und ein auf einen anderen Schuldner bezogener Kenntnisbeleg werden getrennt ausgewertet."
    [doesNotKnow.opposability retained 575 .yes,wrongKnow.opposability retained 575 .yes],
  demo "SCHULDNERSCHUTZ-ENTSPRECHEND-406-407-408" "Drei getrennte Belegkonstellationen prüfen die Aufrechnung, die Leistung an den bisherigen Gläubiger und die Leistung an die spätere Gläubigerin."
    [obligation.protectedSetOff retained attribution setoff .unknown,obligation.protectedAction retained attribution pay .unknown,
     obligation.protectedLaterAction retained attribution payThird further .unknown],
  demo "KENNTNIS-BEI-LEISTUNG-SCHLIESST-SCHUTZ-AUS" "Der Schuldner wusste bei der Leistung an den bisherigen Gläubiger bereits von der konkret belegten Forderungszuordnung."
    [knewWhenPaying.opposability retained 565 .unknown,knewWhenPaying.protectedAction retained attribution pay .unknown]]

def package : Package :=
  ⟨"continued-community-settlement","Auseinandersetzung und Verwaltung der noch ungeteilten fortgesetzten Gütergemeinschaft (§ 1497 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunitySettlementCases
