import GermanLegalLean.Statutes.BGB.ContinuedCommunityEnding
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases

namespace GermanLegalLean.BGB.ContinuedCommunityEndingCases

open FamilySupport CommunityAssetHoldings CommunityJointManagement ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets
open ContinuedCommunitySuccession ContinuedCommunityEnding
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
private def grandchild := "Gemeinsames Enkelkind E3"
private def otherParticipant := "Gemeinsame anteilsberechtigte Person R2"
private def initialShare : ContinuedInterest := ⟨continuing.continuedPool,common,"Anteil J6",.atFirstDeath,.yes⟩
private def remainingShare : ContinuedInterest := ⟨continuing.continuedPool,otherParticipant,"Anteil M1",
  .earlierReplacement "Anteil M1" (.known 465) .yes,.yes⟩
private def ended : EndContext := ⟨{continuing with continuedPoolStillExistsAtAssessment := .no},survivor,.known 520,.yes,.unknown⟩
private def declaration : SurvivorTerminationDeclaration := ⟨"Aufhebung Q8",survivor,estate,"Zuständiges Nachlassgericht",
  .known 520,.yes,.yes,.yes,.unknown⟩
private def personal : SurvivorTermination := ⟨ended,.declaration declaration,.personally .yes⟩
private def futurePower : SurvivorTermination := ⟨⟨continuing,survivor,{},.yes,.unknown⟩,.unknown,.personally .yes⟩
private def receivedBeforeFirstDeath : SurvivorTermination := {personal with
  choice := .declaration {declaration with delivered := .known 400}}
private def incorrectPlace : SurvivorTermination := {personal with
  choice := .declaration {declaration with competentCourtForOriginalEstate := .no}}
private def noPublicForm : SurvivorTermination := {personal with
  choice := .declaration {declaration with publiclyCertified := .no}}
private def wrongEffectiveDate : SurvivorTermination := {personal with context.effectsAt := .known 518}
private def conflictingState : SurvivorTermination := {personal with context.c.continuedPoolStillExistsAtAssessment := .yes}
private def pendingCare : SurvivorTermination := {personal with representation := .carer "Betreuer A4" .yes none .unknown}
private def laterApproval : CareApprovalOrder := ⟨"Betreuungsgericht R4","Beschluss Q6",.known 530,.known 545,
  .subsequent (.known 521),.yes,.yes,.yes⟩
private def delayedEnd : SurvivorTermination := {pendingCare with
  representation := .carer "Betreuer A4" .yes (some laterApproval) .unknown
  context.effectsAt := .known 545}
private def prematurelyEffected : SurvivorTermination := {delayedEnd with context.effectsAt := .known 530}

private def jointly : SurvivorTerminationContract := ⟨"Notarielle Vereinbarung K2",continuing.continuedPool,.known 520,
  ⟨[initialShare,remainingShare],.yes⟩,
  [⟨common,"Notarielle Vereinbarung K2",505,"Frühere Notarurkunde M44",.yes⟩,
   ⟨otherParticipant,"Notarielle Vereinbarung K2",520,"Notariell beurkundete Annahme X23",.yes⟩],.yes,.yes⟩
private def contractEnd : SurvivorTermination := {personal with choice := .contract jointly}
private def refusesOwn : SurvivorTermination := {contractEnd with
  choice := .contract {jointly with signatures := [⟨common,jointly.id,505,"Frühere Notarurkunde M44",.yes⟩,
    ⟨otherParticipant,jointly.id,520,"Geprüfte Erklärung X23",.no⟩]}}
private def unknownOtherMembers : SurvivorTermination := {contractEnd with
  choice := .contract {jointly with roster.allRemainingLegallyIdentified := .unknown}}

private def lawfulWedding : LaterUnion := ⟨{ended with effectsAt := .known 601},.remarries "Eheschließung A32" .yes⟩
private def lawfulPartnership : LaterUnion := ⟨{ended with effectsAt := .known 610},.partnership "Im Inland anerkannte ausländische Lebenspartnerschaft R7" .yes⟩
private def plannedOnly : LaterUnion := {lawfulWedding with route := .remarries "Angemeldete spätere Eheschließung" .no}
private def lacksLegalRecognition : LaterUnion := {lawfulPartnership with route := .partnership "Beabsichtigte neue Lebenspartnerschaft" .unknown}

private def byMinor : RemarriageIntent := ⟨continuing,initialShare,survivor,"Wiederverheiratungsabsicht M33",.known 510,.yes,.yes,
  .minor .yes "Familiengericht A8"⟩
private def byAdult : RemarriageIntent := {byMinor with protection := .adultInCare .yes "Betreuungsgericht B4"}
private def unrelatedCare : RemarriageIntent := {byAdult with protection := .adultInCare .no "Betreuungsgericht B4"}
private def postponed : DefermentOrder := ⟨byMinor.recipient,"Richterliche Gestattung D2",byMinor.plan,.known 555,.known 560,.yes,.yes,.yes,.yes⟩
private def partitionOnly : DefermentOrder := {postponed with postponesEndingUntilMarriage := .no}
private def careOrder : DefermentOrder := {postponed with court := byAdult.recipient}
private def futureOrder : DefermentOrder := {postponed with operative := .known 680}
private def registered : MarriageRegistration := ⟨continuing,survivor,"Standesamt W7","Anmeldung H8",.known 520,.yes,.yes⟩

private def deathInFact : SurvivorDeath := ⟨{ended with effectsAt := .known 600},.observedDeath .yes⟩
private def declarationOfDeath : MissingPersonDecision := ⟨"Zuständiges Gericht K8","Todeserklärung S53",survivor,
  .known 616,.known 630,565,.declaredDead,.yes,.no⟩
private def missingPerson : SurvivorDeath := ⟨{ended with effectsAt := .known 565},.judicialMissingPerson declarationOfDeath⟩
private def onlyFixedTime : SurvivorDeath := {missingPerson with
  basis := .judicialMissingPerson {declarationOfDeath with kind := .fixedTimeOfDeath}}
private def onJudgmentDay : SurvivorDeath := {missingPerson with context.effectsAt := .known 630}
private def finalityUncertain : SurvivorDeath := {missingPerson with
  basis := .judicialMissingPerson {declarationOfDeath with becameOperative := {}}}

private def status (branches : List (Branch String)) (id : String) : Guard :=
  (branches.find? (fun b => b.id == id)).map (·.guard) |>.getD .bottom
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 54000
set_option maxHeartbeats 190000000

theorem ability_and_actual_termination_require_court_and_public_form_for_the_exact_same_case :
    futurePower.ordinaryAbility.established ∧ openGuard futurePower.ends ∧
    personal.byDeclaration.established ∧ personal.ends.established ∧
    incorrectPlace.ends.established false ∧ noPublicForm.ends.established false ∧
    wrongEffectiveDate.ends.established false ∧ openGuard conflictingState.ends := by
  decide

theorem court_notification_is_distinct_from_later_approval_and_final_effect_for_the_carer :
    (personal.notification (.participant initialShare)).guard.established ∧
    (personal.notification (.familyCourt "Familiengericht T4" initialShare .yes)).guard.established ∧
    (personal.notification (.supervisoryCourt "Betreuungsgericht B5" .yes)).guard.established ∧
    (personal.notification (.familyCourt "Familiengericht T4" initialShare .no)).guard.established false ∧
    (pendingCare.notification (.participant initialShare)).guard.established ∧
    (receivedBeforeFirstDeath.notification (.participant initialShare)).guard.established false ∧
    openGuard pendingCare.ends ∧ delayedEnd.ends.established ∧ prematurelyEffected.ends.established false := by
  decide

theorem separate_notarial_participation_must_cover_all_entitled_descendants :
    contractEnd.byAgreement.established ∧ refusesOwn.byAgreement.established false ∧
    openGuard unknownOtherMembers.byAgreement ∧
    ({contractEnd with choice := .contract {jointly with notarialInstrumentsSufficient := .no}}.byAgreement).established false := by
  decide

theorem only_valid_marriage_or_legally_recognized_partnership_merits_automatic_termination :
    lawfulWedding.ends.established ∧ lawfulPartnership.ends.established ∧
    plannedOnly.ends.established false ∧ openGuard lacksLegalRecognition.ends ∧ registered.rule.guard.established := by
  decide

theorem only_the_correct_protective_court_may_limit_the_separate_preparation_dates :
    byMinor.protected.established ∧ byAdult.protected.established ∧ unrelatedCare.protected.established false ∧
    (status (byMinor.rules (some postponed)) "gericht-gestattet-aufhebung-bis-zur-eheschliessung-aufzuschieben").established ∧
    (status (byMinor.rules (some partitionOnly)) "gericht-gestattet-aufhebung-bis-zur-eheschliessung-aufzuschieben").established false ∧
    (status (byMinor.rules (some partitionOnly)) "gericht-gestattet-spaetere-auseinandersetzung").established ∧
    (status (byAdult.rules (some postponed)) "gericht-gestattet-spaetere-auseinandersetzung").established false ∧
    (status (byAdult.rules (some careOrder)) "gericht-gestattet-spaetere-auseinandersetzung").established ∧
    (status (byMinor.rules (some futureOrder)) "gericht-gestattet-spaetere-auseinandersetzung").established false ∧
    (status (byMinor.rules (some postponed)) "verzeichnis-des-fortgesetzten-gesamtguts-einreichen").established := by
  decide

theorem judicial_proof_and_legally_determined_death_time_are_different_inputs :
    deathInFact.ends.established ∧ missingPerson.ends.established ∧ onlyFixedTime.ends.established ∧
    missingPerson.rule.eventAt = some 565 ∧ onJudgmentDay.ends.established false ∧
    openGuard finalityUncertain.ends ∧
    ({missingPerson with basis := .judicialMissingPerson {declarationOfDeath with evidenceAgainstThePresumedTime := .yes}}.ends).established false :=
  by decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGEF-" ++ id,story,branches,some fixture.death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "UEBERLEBENDER-KANN-JEDERZEIT-AUFHEBEN" "Der Überlebende lebt weiterhin in der fortgesetzten Gütergemeinschaft. Ob er die Aufhebung bereits wirksam erklärt hat, ist noch nicht festgestellt."
    futurePower.rules,
  demo "BEGLAUBIGTE-AUFHEBUNGSERKLAERUNG-BEIM-NACHLASSGERICHT" "Der Überlebende gibt beim für den konkreten ursprünglichen Nachlass zuständigen Gericht eine öffentlich beglaubigte Aufhebungserklärung ab."
    (personal.rules ++ [personal.notification (.participant initialShare)]),
  demo "ERKLAERUNG-ERREICHT-NACHLASSGERICHT-VOR-DEM-TODESFALL" "Der gerichtliche Eingang liegt an Tag 400. Der ursprüngliche Todesfall, an den die Fortsetzung anknüpft, trat erst an Tag 410 ein."
    (receivedBeforeFirstDeath.rules ++ [receivedBeforeFirstDeath.notification (.participant initialShare)]),
  demo "AUFHEBUNG-GERICHT-NICHT-ZUSTAENDIG" "Die tatsächlich entgegengenommene Erklärung wurde nachweisbar nicht gegenüber dem zuständigen Nachlassgericht abgegeben."
    incorrectPlace.rules,
  demo "NACHLASSGERICHT-MELDUNG-BEI-RECHTLICHER-VERTRETUNG-UND-BETREUUNG" "Die Aufhebungserklärung ist tatsächlich eingegangen. Ein betroffenes Kind wird vom Überlebenden gesetzlich vertreten. Eine rechtlich zugeordnete Betreuung ist ebenfalls festgestellt."
    (personal.rules ++ [personal.notification (.familyCourt "Familiengericht T4" initialShare .yes),
      personal.notification (.supervisoryCourt "Betreuungsgericht B5" .yes)]),
  demo "BETREUER-AUFHEBUNG-GENEHMIGUNG-OFFEN" "Eine öffentlich beglaubigte Aufhebungserklärung des Betreuers liegt beim Nachlassgericht. Die wirksame Genehmigung ist noch ungeklärt."
    (pendingCare.rules ++ [pendingCare.notification (.participant initialShare)]),
  demo "BETREUER-AUFHEBUNG-WIRKSAM-MIT-RECHTSKRAFT" "Die Betreuererklärung geht an Tag 520 ein. Die nachträgliche gerichtliche Genehmigung ist an Tag 530 erlassen und ab Tag 545 rechtskräftig."
    delayedEnd.rules,
  demo "NOTARIELLER-VERTRAG-MIT-ALLEN-ANTEILSBERECHTIGTEN" "Der Überlebende und die beiden konkret anteilsberechtigten Abkömmlinge sind bei Vertragsabschluss wirksam gebunden. Eine notarielle Erklärung erfolgte bereits zuvor."
    contractEnd.rules,
  demo "VERTRAG-EINE-ANTEILSBERECHTIGTE-PERSON-LEHNT-AB" "Eine der für den konkreten Vertrag benötigten Personen hat ihre Zustimmung nachweislich verweigert."
    refusesOwn.rules,
  demo "WIRKSAME-WIEDERHEIRAT" "Die neu geschlossene Ehe des Überlebenden ist rechtlich wirksam. Die zuvor fortgesetzte Gütergemeinschaft endet zu diesem Zeitpunkt."
    [lawfulWedding.rule],
  demo "RECHTLICH-WIRKSAM-BEGRUENDETE-LEBENSPARTNERSCHAFT" "Die begründete Lebenspartnerschaft ist für die hier betroffene Frage rechtlich anerkannt."
    [lawfulPartnership.rule],
  demo "HOCHZEIT-NUR-ANGEMELDET" "Die Anmeldung liegt bereits beim zuständigen Standesamt vor. Eine Eheschließung hat nachweislich noch nicht stattgefunden."
    [plannedOnly.rule,registered.rule],
  demo "MINDERJAEHRIGER-ANTEILSBERECHTIGTER-UND-GERICHTLICHE-GESTATTUNG" "Die Wiederheirat ist konkret beabsichtigt. Der anteilsberechtigte Abkömmling ist minderjährig. Das Familiengericht hat beide getrennten zeitlichen Gestattungen wirksam erteilt."
    (byMinor.rules (some postponed)),
  demo "NUR-SPAETERE-AUSEINANDERSETZUNG-GESTATTET" "Das zuständige Familiengericht erlaubt nur die spätere Auseinandersetzung. Die Aufhebung der Gütergemeinschaft wurde nicht aufgeschoben."
    (byMinor.rules (some partitionOnly)),
  demo "BETREUUNG-VERMOEGENSSORGE-UND-GERICHT" "Die Vermögenssorge für den konkret anteilsberechtigten erwachsenen Abkömmling gehört zum Aufgabenbereich eines Betreuers."
    (byAdult.rules (some careOrder)),
  demo "TATSAECHLICHER-TOD-DES-UEBERLEBENDEN" "Der überlebende Ehegatte ist an Tag 600 tatsächlich verstorben."
    [deathInFact.rule],
  demo "TODESERKLAERUNG-WIRKSAM-NACH-FESTGESTELLTEM-TODESZEITPUNKT" "Die rechtswirksame Todeserklärung setzt den Todeszeitpunkt auf Tag 565. Das Gericht erlässt die Entscheidung an Tag 616, wirksam ist sie an Tag 630."
    [missingPerson.rule],
  demo "FESTSTELLUNG-DER-TODESZEIT-OHNE-TODESERKLAERUNG" "Im konkreten Verfahren wurde die Todeszeit des Überlebenden rechtswirksam gesondert nach dem Verschollenheitsgesetz festgestellt."
    [onlyFixedTime.rule],
  demo "GELTENDER-TODESZEITPUNKT-NICHT-BESCHLUSSDATUM" "Die vorgelegte Bewertung behauptet das Ende erst mit dem Wirksamwerden des Beschlusses. Die festgestellte Todeszeit liegt nach den beurkundeten Daten früher."
    [onJudgmentDay.rule],
  demo "WIRKSAMKEIT-DER-TODESFESTSTELLUNG-OFFEN" "Der Beschluss zur konkret bezeichneten Todeszeit ist ergangen. Seine rechtliche Wirksamkeit steht noch nicht fest."
    [finalityUncertain.rule]]

def package : Package :=
  ⟨"continued-community-ending","Aufhebung und gesetzliches Ende der fortgesetzten Gütergemeinschaft (§§ 1492–1494 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityEndingCases
