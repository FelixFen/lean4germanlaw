import GermanLegalLean.Statutes.BGB.CommunityLiquidation

namespace GermanLegalLean.BGB.CommunityLiquidationCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunityLiquidation
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe N47","Nina Koch","Emil Peters"⟩
private def couple : Couple := ⟨spouses,154,720,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag V7",.known 154,720,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft G39",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin P51","Notarin N46","Urkunde F8",
  ⟨spouses.first,spouses.first,"Termin P51",.known 154,.yes⟩,⟨spouses.second,spouses.second,"Termin P51",.known 154,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 47,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 200,.yes,.yes,.yes⟩
private def former : Community := ⟨agreement,350,.yes⟩
private def remaining : UndividedPool := ⟨former,.known 410,.yes,.yes,none⟩
private def phaseNow : SettlementContext := ⟨⟨agreement,500,.no⟩,remaining,.formerSpouses .yes⟩
private def beforeEnd : SettlementContext := {phaseNow with review.reviewedAt := 400,review.sameCommunityContinuesAtReview := .yes}
private def fullyLiquidated : SettlementContext := {phaseNow with undivided.unpartitionedPoolStillExists := .no}

private def soleBefore : PreviousArrangement := ⟨former,.sole spouses.first "Frühere Alleinverwaltung V29" .yes,.yes⟩
private def jointlyBefore : PreviousArrangement := ⟨former,.joint "Frühere gemeinschaftliche Verwaltung R17" .yes,.yes⟩
private def action := "Verwaltungsgeschäft T27"
private def actorIgnorance : EndAwareness := ⟨contract.id,action,spouses.first,500,.no,.no⟩
private def third := "Dritter G4"
private def thirdIgnorance : EndAwareness := ⟨contract.id,action,third,500,.no,.no⟩
private def continued : TemporaryReview := ⟨phaseNow,action,spouses.first,soleBefore,some actorIgnorance,.yes,.yes⟩
private def actorKnows : TemporaryReview := {continued with awareness := some {actorIgnorance with knewOfTermination := .yes}}
private def thirdCanRely : ThirdReliance := ⟨continued,third,.known 500,some thirdIgnorance,.yes,.unknown⟩
private def thirdShouldKnow : ThirdReliance :=
  {thirdCanRely with awareness := some {thirdIgnorance with legallyShouldHaveKnown := .yes}}
private def partyAwareButThirdUnaware : ThirdReliance := {thirdCanRely with temporary := actorKnows}

private def preservative : NecessaryMeasure :=
  ⟨phaseNow,"Sicherung der Maschine K72",spouses.first,spouses.second,.yes,.yes⟩
private def forProperAdministration : NecessaryMeasure :=
  {preservative with measure := "Notwendige Verwaltungsabrechnung R6",neededToConserveTheUndividedPool := .no}
private def noCooperationYet : NecessaryMeasure :=
  {preservative with requiredForProperAdministration := .unknown}

private def estate := "Nachlassvertretung R60"
private def deathContext : SettlementContext :=
  {phaseNow with parties := .survivorAndEstate spouses.first spouses.second estate .yes}
private def urgent : AfterDeathReview := ⟨deathContext,spouses.second,spouses.first,.known 410,
  "Sofortige Sicherung des undichten Lagerdachs J7",jointlyBefore,.noneCanActYet 500 .yes,.yes,.yes,.yes⟩
private def deathRolesSwapped : AfterDeathReview := {urgent with deceased := spouses.first,survivor := spouses.second}
private def withoutEstateRepresentative : AfterDeathReview :=
  {urgent with settlement.parties := .survivorAndEstate spouses.first spouses.second "" .unknown}
private def deceasedAlone : AfterDeathReview :=
  {urgent with prior.mode := .sole spouses.second "Alleinverwaltung des Verstorbenen P7" .yes}
private def heirAvailable : AfterDeathReview :=
  {urgent with heirCare := .firstAbleSince "Erbin L53" (.known 470) .yes}
private def candidateDenied : AfterDeathReview :=
  {urgent with heirCare := .firstAbleSince "Angenommener Erbe E36" (.known 470) .no}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)

set_option maxRecDepth 36000
set_option maxHeartbeats 60000000

theorem termination_of_the_identified_pool_starts_settlement_and_joint_management_until_partition :
    phaseNow.settlementObligation.established ∧ phaseNow.jointAdministration.established ∧
    beforeEnd.settlementObligation.established false ∧ fullyLiquidated.jointAdministration.established false ∧
    !((beforeEnd.phase settlementSource).premises.any (fun p => p.evidence == .disputed)) ∧
    deathContext.settlementObligation.established ∧
    openGuard ({phaseNow with undivided.unpartitionedPoolStillExists := .unknown}.jointAdministration) ∧
    openGuard ({phaseNow with review.sameCommunityContinuesAtReview := .yes}.settlementObligation) :=
  by decide

theorem previous_authority_requires_a_linked_former_power_and_absence_of_actual_or_normative_knowledge :
    continued.mayContinue.established ∧ actorKnows.mayContinue.established false ∧
    ({continued with awareness := some {actorIgnorance with legallyShouldHaveKnown := .yes}}.mayContinue).established false ∧
    openGuard ({continued with awareness := some {actorIgnorance with atTime := 510}}.mayContinue) ∧
    ({continued with exactActWithinEarlierPowersOfThisSpouse := .no}.mayContinue).established false ∧
    openGuard ({continued with prior.appliedImmediatelyBeforeTermination := .unknown}.mayContinue) :=
  by decide

theorem third_party_rule_turns_on_this_partys_knowledge_when_the_transaction_is_concluded :
    thirdCanRely.canInvoke.established ∧ thirdShouldKnow.excluded.established ∧ thirdShouldKnow.canInvoke.established false ∧
    openGuard ({thirdCanRely with awareness := some {thirdIgnorance with observer := "Fremde Person"}}.canInvoke) ∧
    ({thirdShouldKnow with undertaken := .known 510}.excluded).established false ∧
    openGuard partyAwareButThirdUnaware.canInvoke ∧
    ({partyAwareButThirdUnaware with protectionDespiteLossOfActualPriorPower := .yes}.canInvoke).established :=
  by decide

theorem cooperation_duty_and_necessary_conservation_authority_are_independent :
    preservative.cooperationDuty.established ∧ preservative.mayConserveAlone.established ∧
    forProperAdministration.cooperationDuty.established ∧ forProperAdministration.mayConserveAlone.established false ∧
    openGuard noCooperationYet.cooperationDuty ∧ noCooperationYet.mayConserveAlone.established ∧
    ({preservative with settlement := fullyLiquidated}.mayConserveAlone).established false :=
  by decide

theorem urgent_administration_after_death_ends_at_heir_ability_or_is_excluded_by_deceased_sole_management :
    urgent.survivorMustAct.established ∧ deceasedAlone.survivorExcused.established ∧
    openGuard deathRolesSwapped.survivorMustAct ∧
    deathRolesSwapped.survivorMustAct.premises.any (fun p => p.evidence == .disputed) ∧
    withoutEstateRepresentative.survivorMustAct.established ∧
    deceasedAlone.survivorMustAct.established false ∧ heirAvailable.survivorMustAct.established false ∧
    openGuard candidateDenied.survivorMustAct ∧
    ({urgent with heirCare := .firstAbleSince "Erbin L53" (.known 520) .yes}.survivorMustAct).established ∧
    ({urgent with delayCausesDanger := .no}.survivorMustAct).established false ∧
    openGuard ({urgent with heirCare := .noneCanActYet 470 .yes}.survivorMustAct) ∧
    openGuard ({urgent with death := .known 415}.survivorMustAct) :=
  by decide

private def demo (id story : String) (rules : List (Branch String)) (atTime : Tick := 500) : PackageCase :=
  ⟨"AGV-" ++ id,story,rules,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "GESAMTGUT-NACH-ENDE-NOCH-UNGETEILT" "Die Gütergemeinschaft ist beendet. Das Gesamtgut ist bei der Bewertung noch ungeteilt. Beide früheren Ehegatten sind für die Auseinandersetzung rechtlich beteiligt."
    phaseNow.rules,
  demo "BEENDIGUNG-ERST-NACH-BEWERTUNG" "Die konkret bezeichnete Gütergemeinschaft wird erst nach dem gewählten Prüfzeitpunkt beendet."
    beforeEnd.rules 400,
  demo "MASSE-BEREITS-VOLLSTAENDIG-AUSEINANDERGESETZT" "Die konkret zugeordnete Masse ist nach der Fallprüfung vollständig auseinandergesetzt."
    fullyLiquidated.rules,
  demo "AUSEINANDERSETZUNG-MIT-NACHLASSVERTRETUNG" "Ein Ehegatte ist verstorben. Die bezeichnete wirksame Nachlassvertretung ist für die konkrete ungeteilte Masse festgestellt."
    deathContext.rules,
  demo "VORHERIGE-BEFUGNIS-OHNE-KENNTNIS" "Der früher allein verwaltende Ehegatte durfte den genau bezeichneten Vorgang vor der Beendigung in dieser Form vornehmen. Kenntnis und Kennenmüssen bei diesem Vorgang sind ausgeschlossen."
    [continued.rule],
  demo "EHEGATTE-KENNT-BEENDIGUNG" "Der vormals zur Maßnahme befugte Ehegatte kennt bei dem konkret bezeichneten Vorgang die wirksame Beendigung."
    [actorKnows.rule],
  demo "KENNTNIS-FUER-ANDERE-ZEIT" "Die Kenntnislage wurde nur für einen späteren Zeitpunkt geprüft. Die Lage beim konkreten Vorgang bleibt offen."
    [({continued with awareness := some {actorIgnorance with atTime := 510}}.rule)],
  demo "DRITTKENNTNIS-FEHLT-BEI-VORNAHME" "Beim konkret zugeordneten Geschäft kannten weder der im bisherigen Umfang befugte Ehegatte noch der Dritte die Beendigung oder mussten sie kennen."
    thirdCanRely.rules,
  demo "DRITTER-MUSS-BEENDIGUNG-KENNEN" "Der Dritte hätte die Beendigung der Gütergemeinschaft bei der konkreten Vornahme kennen müssen."
    thirdShouldKnow.rules,
  demo "DRITTVERTRAUEN-BEI-KENNTNIS-DES-EHEGATTEN-OFFEN" "Der Dritte kennt die Beendigung bei Vornahme nicht. Der Ehegatte kennt sie. Eine gesonderte Beurteilung des Drittvertrauens unter dieser Voraussetzung liegt noch nicht vor."
    partyAwareButThirdUnaware.rules,
  demo "NOTWENDIGE-ERHALTUNGSMASSNAHME" "Die Sicherung ist zum konkreten Erhalt der ungeteilten Masse notwendig. Die notwendige ordnungsmäßige Verwaltung ist ebenfalls belegt."
    preservative.rules,
  demo "NOTWENDIGE-MITWIRKUNG-BEI-VERWALTUNGSABRECHNUNG" "Die Abrechnung ist zur ordnungsmäßigen Verwaltung erforderlich. Sie ist nach der konkreten Beurteilung keine notwendige Erhaltungsmaßnahme."
    forProperAdministration.rules,
  demo "DRINGENDE-UEBERGANGSVERWALTUNG-NACH-TOD" "Der Tod beendete die Gütergemeinschaft. Das undichte Dach muss ohne gefährlichen Aufschub gesichert werden. Ein Erbe kann noch nicht anderweit Fürsorge treffen."
    urgent.rules,
  demo "TODESROLLEN-STREITIG" "Nachlassakte und Bericht zur konkreten Verwaltung weisen für denselben Todesfall widersprüchlich zu, welcher Ehegatte verstorben ist und welcher überlebt hat."
    deathRolesSwapped.rules,
  demo "DRINGENDE-MASSNAHME-OHNE-BESTIMMTE-NACHLASSVERTRETUNG" "Der Überlebende und der dringende Erhaltungsbedarf sind eindeutig belegt. Die rechtliche Nachlassvertretung ist noch ungeklärt, und eine Erbenfürsorge ist vorläufig ausgeschlossen."
    withoutEstateRepresentative.rules,
  demo "VERSTORBENER-WAR-ALLEINVERWALTER" "Der verstorbene Ehegatte verwaltete das Gesamtgut unmittelbar vor der Beendigung nachweislich allein."
    deceasedAlone.rules,
  demo "ERBE-KANN-ANDERWEIT-FUERSORGE-TREFFEN" "Die für die konkrete Dachmaßnahme rechtlich zuständige Erbin kann bis zum Bewertungszeitpunkt hinreichend anderweit Fürsorge treffen."
    heirAvailable.rules,
  demo "FUERSORGE-DURCH-ERBEN-OFFEN" "Der genannte Kandidat ist für die Fürsorge nicht befugt. Ob jemand anderes zum maßgeblichen Zeitpunkt als Erbe handeln kann, ist ungeklärt."
    candidateDenied.rules,
  demo "AUFSCHUB-DER-MASSNAHME-UNGEFAEHRLICH" "Die Maßnahme ist zur ordnungsmäßigen Verwaltung erforderlich. Sie kann ohne Gefahr verschoben werden."
    ({urgent with delayCausesDanger := .no}.rules)]

def package : Package :=
  ⟨"community-liquidation","Beginn der Auseinandersetzung und Verwaltung der ungeteilten Masse (§ 1471 Absatz 1 und § 1472 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityLiquidationCases
