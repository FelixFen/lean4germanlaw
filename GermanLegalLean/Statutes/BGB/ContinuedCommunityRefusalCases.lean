import GermanLegalLean.Statutes.BGB.ContinuedCommunityRefusal
import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntryCases

namespace GermanLegalLean.BGB.ContinuedCommunityRefusalCases

open FamilySupport ContinuedCommunityEntry ContinuedCommunityRefusal
open ContinuedCommunityEntryCases (fixture)
open Std.Internal (mkRat)

private def spouse := fixture.death.survivor
private def estate := fixture.death.estateId
private def homeCalendar : CalendarLimit := ⟨420,462,.sixWeeks,.yes,.no,none,.unknown⟩
private def homeClock : RefusalClock := ⟨fixture.death.former.agreement.contract.id,spouse,.known 416,.known 420,
  .no,.no,some 420,none,.yes,homeCalendar⟩
private def declaration : CourtDeclaration := ⟨spouse,estate,"Zuständiges Nachlassgericht",.publiclyAuthenticated .yes,
  .known 450,.yes,.personally .yes,.yes,.unknown,.unknown⟩
private def correctRefusal : RefusalReview := ⟨fixture,homeClock,.none .yes,.refusal declaration .yes⟩
private def noneFiled : RefusalReview := {correctRefusal with original := .none .yes}
private def whileAvailable : RefusalReview := {noneFiled with
  continuation := {fixture with
    death.assessedAt := 455
    roster := ⟨[⟨"Gemeinsames Kind C7",.yes,.yes,.yes⟩],.individuallyChecked,.yes⟩}}
private def refusedLate : RefusalReview := {correctRefusal with original := .refusal {declaration with delivered := .known 462} .yes}
private def wrongPerson : RefusalReview := {correctRefusal with original := .refusal {declaration with person := "Fremde Person"} .yes}
private def personalElsewhere : RefusalReview := {correctRefusal with original := .refusal {declaration with estate := "Anderer Nachlass"} .yes}
private def merelyConditional : RefusalReview := {correctRefusal with
  original := .refusal {declaration with declaredWithoutConditionOrTime := .no} .yes}
private def priorAcceptance : RefusalReview := {correctRefusal with acceptance := .confirmed (.known 435) .yes}
private def commonTickOrderUnknown : RefusalReview := {correctRefusal with acceptance := .confirmed (.known 450) .yes}
private def commonTickRefusedFirst : RefusalReview := {commonTickOrderUnknown with
  original := .refusal {declaration with beforeBindingAcceptanceWithinSameTick := .yes} .yes}
private def partOnly : RefusalReview := {correctRefusal with original := .refusal declaration .no}
private def onlyEmail : RefusalReview := {correctRefusal with original := .refusal {declaration with textForm := .electronicSimple} .yes}
private def noJurisdiction : RefusalReview := {correctRefusal with
  original := .refusal {declaration with competentProbateCourtInThisMatter := .no} .yes}
private def preKnow : RefusalReview := {correctRefusal with
  clock.calendar.regularBoundaryEstablished := .unknown
  original := .refusal {declaration with delivered := .known 413} .yes}
private def abroad : RefusalReview := {correctRefusal with
  clock.survivorAbroadAtProperStart := .yes
  clock.calendar := ⟨420,604,.sixMonths,.yes,.no,none,.unknown⟩
  original := .refusal {declaration with delivered := .known 540} .yes }
private def protectivePeriod : RefusalReview := {correctRefusal with
  clock.calendar.extensionRequired := .yes
  clock.calendar.firstAfterProtectedEnd := some 473
  clock.calendar.protectedEndEstablished := .yes
  original := .refusal {declaration with delivered := .known 467} .yes}
private def records : RefusalReview := {correctRefusal with
  original := .refusal {declaration with textForm := .courtRecord .yes} .yes}
private def powerCertificate : RefusalReview := {correctRefusal with
  original := .refusal {declaration with representation := .authorized "Bevollmächtigte K7" (.known 459) .yes} .yes}
private def lateCertificate : RefusalReview := {correctRefusal with
  original := .refusal {declaration with representation := .authorized "Bevollmächtigte K7" (.known 465) .yes} .yes}
private def priorApproval : CareApprovalOrder := ⟨"Betreuungsgericht R9","Beschluss J2",.known 435,.known 445,
  .prior,.yes,.yes,.yes⟩
private def approvalAfterFiling : CareApprovalOrder := ⟨"Betreuungsgericht R9","Beschluss J3",.known 470,.known 500,
  .subsequent (.known 445),.yes,.yes,.yes⟩
private def caringCourtApproved : RefusalReview := {correctRefusal with
  original := .refusal {declaration with
    representation := .carer "Betreuer B3" .yes (some priorApproval)} .yes}
private def missingCareApproval : RefusalReview := {correctRefusal with
  original := .refusal {declaration with representation := .carer "Betreuer B3" .yes none} .yes}
private def wrongCareApproval : RefusalReview := {correctRefusal with
  original := .refusal {declaration with
    representation := .carer "Betreuer B3" .yes (some {priorApproval with independentlyEstablishedLegalConnection := .no})} .yes}

private def delayedWithProtection : RefusalReview := {correctRefusal with
  original := .refusal {declaration with representation := .carer "Betreuer B3" .yes (some approvalAfterFiling)} .yes
  clock.calendar.extensionRequired := .yes
  clock.calendar.firstAfterProtectedEnd := some 515
  clock.calendar.protectedEndEstablished := .yes}
private def delayedThenAccepted : RefusalReview := {delayedWithProtection with acceptance := .confirmed (.known 455) .yes}
private def delayedUnresolved : RefusalReview := {delayedWithProtection with
  original := .refusal {declaration with
    representation := .carer "Betreuer B3" .yes (some {approvalAfterFiling with becameFinal := {}})} .yes}

private def rejectedChallenge : RefusalChallenge := ⟨{declaration with delivered := .known 498},.refusal,450,
  .learnedGround (.known 474),.yes,⟨474,516,.sixWeeks,.yes,.no,none,.unknown⟩,.no,11410,.yes⟩
private def acceptedChallenge : RefusalChallenge := {rejectedChallenge with target := .acceptance,targetAt := 435}
private def expiredChallenge : RefusalChallenge := {rejectedChallenge with target := .missedDeadline,targetAt := 462}
private def onlyAcceptance : RefusalReview := {noneFiled with acceptance := .confirmed (.known 435) .yes}
private def noChallenge : ChallengeFile := .none .yes
private def challengeClockOpen : ChallengeFile := .challenged {rejectedChallenge with
  absoluteBoundaryMatchesThisTarget := .unknown
  firstAfterThirtyYears := 497}

private def successor := "Erbe des überlebenden Ehegatten G8"
private def inherited : InheritedRefusalRight := ⟨noneFiled,successor,"Nachlass des überlebenden Ehegatten",
  .known 444,.yes,.yes,520,.yes,mkRat 1 2,.yes,{declaration with person := successor,delivered := .known 493},
  mkRat 1 2⟩
private def wrongFraction : InheritedRefusalRight := {inherited with declaredFraction := mkRat 1 3}
private def expiredBeforeDeath : InheritedRefusalRight := {inherited with survivorDied := .known 471}

private def priorAct : PriorAct := ⟨estate,spouse,"Vorheriger Vorgang Q5",.known 440,.yes,.yes⟩
private def notice : ChallengeNotice := ⟨estate,"Person mit Anteil infolge der Ablehnung K8",.yes⟩
private def inspection : ChallengeInspection := ⟨estate,"Person mit Auskunftsinteresse J2",.known 503,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 51000
set_option maxHeartbeats 180000000

theorem refusal_is_timed_to_this_continuation_and_changes_the_estate_only_with_a_proven_filing :
    correctRefusal.originalRefusal.established ∧ (correctRefusal.finalRefusal noChallenge).established ∧
    (fixture.ordinary (correctRefusal.finalRefusal noChallenge)).established ∧
    (fixture.continued (correctRefusal.finalRefusal noChallenge)).established false ∧
    refusedLate.originalRefusal.established false ∧ refusedLate.deemedAcceptance.established ∧
    noneFiled.deemedAcceptance.established ∧ whileAvailable.canStillRefuse.established ∧
    priorAcceptance.originalRefusal.established false ∧ openGuard commonTickOrderUnknown.originalRefusal ∧
    commonTickRefusedFirst.originalRefusal.established ∧
    openGuard (fixture.ordinary (wrongPerson.finalRefusal noChallenge)) ∧
    openGuard (fixture.continued (personalElsewhere.finalRefusal noChallenge)) := by
  decide

theorem term_conditions_do_not_bar_a_known_earlier_refusal_and_both_legal_durations_are_available :
    homeClock.starts fixture = some 420 ∧ homeClock.nominal fixture = some .sixWeeks ∧
    abroad.clock.nominal fixture = some .sixMonths ∧ abroad.originalRefusal.established ∧
    preKnow.originalRefusal.established ∧ protectivePeriod.originalRefusal.established ∧
    merelyConditional.originalRefusal.established false ∧ partOnly.originalRefusal.established false := by
  decide

theorem publicly_authenticated_or_recorded_filing_and_court_approval_require_exact_authority :
    records.originalRefusal.established ∧ powerCertificate.originalRefusal.established ∧
    lateCertificate.originalRefusal.established false ∧ onlyEmail.originalRefusal.established false ∧
    noJurisdiction.originalRefusal.established false ∧ caringCourtApproved.originalRefusal.established ∧
    openGuard missingCareApproval.originalRefusal ∧ wrongCareApproval.originalRefusal.established false ∧
    delayedWithProtection.originalRefusal.established ∧ delayedWithProtection.recordedRefusalTime noChallenge = some 500 ∧
    openGuard delayedUnresolved.originalRefusal ∧ delayedThenAccepted.originalRefusal.established false := by
  decide

theorem avoidance_inverts_earlier_election_without_turning_a_missing_boundary_into_a_counterproof :
    (rejectedChallenge.applies correctRefusal).established ∧
    (correctRefusal.finalRefusal (.challenged rejectedChallenge)).established false ∧
    (fixture.continued (correctRefusal.finalRefusal (.challenged rejectedChallenge))).established ∧
    (onlyAcceptance.finalRefusal (.challenged acceptedChallenge)).established ∧
    (noneFiled.finalRefusal (.challenged expiredChallenge)).established ∧
    openGuard (correctRefusal.finalRefusal challengeClockOpen) ∧
    (notice.rule correctRefusal (.challenged rejectedChallenge)).guard.established ∧
    (inspection.rule correctRefusal (.challenged rejectedChallenge)).guard.established ∧
    (inspection.rule correctRefusal challengeClockOpen).guard.established ∧
    (({inspection with credibleLegalInterestInTheRecognizedProceeding := .no}).rule correctRefusal
      (.challenged rejectedChallenge)).guard.established false := by
  decide

theorem the_inherited_right_preserves_the_later_limit_and_the_successors_own_fraction :
    inherited.entitled.established ∧ inherited.minimumBoundary.established ∧
    inherited.fractionEffective.established ∧ wrongFraction.fractionEffective.established false ∧
    expiredBeforeDeath.entitled.established false := by
  decide

theorem earlier_management_disposition_and_recipient_are_checked_independently_under_1959 :
    (priorAct.rule (.management .yes) correctRefusal noChallenge).guard.established ∧
    (priorAct.rule (.disposition .yes) correctRefusal noChallenge).guard.established ∧
    (priorAct.rule (.disposition .no) correctRefusal noChallenge).guard.established false ∧
    (priorAct.rule (.towardFormer .yes) correctRefusal noChallenge).guard.established ∧
    (({priorAct with otherwiseOperativeInPrivateLaw := .no}).rule (.disposition .yes) correctRefusal noChallenge).guard.established false ∧
    (({priorAct with occurred := .known 451}).rule (.towardFormer .yes) correctRefusal noChallenge).guard.established false :=
  by decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGA-" ++ id,story,branches,some fixture.death.assessedAt,[],[]⟩

def cases : List PackageCase := [
  ⟨"FGA-ABLEHNUNGSRECHT-NOCH-OFFEN", "Kai hat innerhalb der laufenden Frist weder wirksam angenommen noch eine Ablehnung abgegeben. Die Fortsetzungsabrede und die gemeinsame gesetzliche Berufung sind geprüft.",
    whileAvailable.rules noChallenge,some 455,[],[]⟩,
  demo "VOLLSTAENDIGE-FRISTGERECHTE-ABLEHNUNG" "Kai lehnt die gesamte Fortsetzung nach dem Todesfall beim für den Nachlass zuständigen Gericht öffentlich beglaubigt innerhalb seiner Frist ab."
    (correctRefusal.rules noChallenge),
  demo "KEINE-ERKLAERUNG-ANNAHME-DURCH-FRISTABLAUF" "Die Akte ergibt, dass bis zum geprüften Fristablauf keine wirksame Ablehnung abgegeben wurde."
    (noneFiled.rules noChallenge),
  demo "ABLEHNUNG-AN-ERSTER-MARKE-NACH-FRISTABLAUF" "Der Eingang liegt auf der ersten Zeitmarke nach dem rechtlich bestätigten Fristablauf."
    (refusedLate.rules noChallenge),
  demo "ANNAHME-LAG-BEREITS-VOR" "Vor der ansonsten passenden Ablehnung wurde die konkret betroffene Fortsetzungsstellung bereits wirksam angenommen."
    (priorAcceptance.rules noChallenge),
  demo "GLEICHE-ZEITMARKE-FUER-ABLEHNUNG-UND-ANNAHME" "Eine Annahme und eine Ablehnung fallen auf dieselbe Zeitmarke. Ihre rechtliche Reihenfolge innerhalb der Marke ist noch offen."
    (commonTickOrderUnknown.rules noChallenge),
  demo "BELEG-BETRIFFT-ANDEREN-NACHLASS" "Die vorgelegte Erklärung und ihr Empfang betreffen den Nachlass einer anderen Person. Für die hiesige Fortsetzung bleibt die Ablehnung offen."
    (personalElsewhere.rules noChallenge),
  demo "BEDINGTE-ABLEHNUNG" "Die Erklärung soll erst für den Fall eines konkreten künftigen Ereignisses gelten."
    (merelyConditional.rules noChallenge),
  demo "NUR-TEIL-ABLEHNUNG" "Der überlebende Ehegatte erklärt nur die Ablehnung eines Teils der eigenen Fortsetzungsstellung."
    (partOnly.rules noChallenge),
  demo "EINFACHE-ELEKTRONISCHE-FORM" "Die Erklärung liegt nur als einfache elektronische Nachricht vor."
    (onlyEmail.rules noChallenge),
  demo "FRUEH-NACH-TOD-VOR-FRISTBEGINN" "Kai gibt nach dem Tod bereits die förmlich passende Erklärung ab, bevor die maßgebliche Kenntnis der Tatsachen vollständig eintritt."
    (preKnow.rules noChallenge),
  demo "AUSLAND-AUSLOESUNG-DER-LAENGEREN-DAUER" "Der nachgewiesene Aufenthalt beim Fristbeginn lag im Ausland. Die mit dem Rechtsbeginn abgeglichene Kalenderdauer beträgt sechs Monate."
    (abroad.rules noChallenge),
  demo "ABLAUFSCHUTZ-LAENGERE-RECHTLICHE-GRENZE" "Die rechtliche Schutzwirkung verschiebt den bestätigten regulären Ablauf. Die Erklärung liegt zwischen beiden Terminen."
    (protectivePeriod.rules noChallenge),
  demo "GERICHTLICHE-NIEDERSCHRIFT" "Das zuständige Nachlassgericht nahm die konkrete Erklärung nach den einschlägigen Beurkundungsvorschriften auf."
    (records.rules noChallenge),
  demo "NACHGEBRACHTE-VOLLMACHT-RECHTZEITIG" "Nach der Erklärung der Bevollmächtigten geht der konkret zugeordnete öffentliche Nachweis noch innerhalb der Ablehnungsfrist ein."
    (powerCertificate.rules noChallenge),
  demo "NACHGEBRACHTE-VOLLMACHT-VERSPAETET" "Der konkrete öffentliche Vollmachtsnachweis geht erst nach dem rechtlich ermittelten Fristablauf ein."
    (lateCertificate.rules noChallenge),
  demo "BETREUER-AUSDRUECKLICH-GENEHMIGT" "Das zuständige Betreuungsgericht genehmigt die konkrete rechtlich zugeordnete Erklärung des wirksam bestellten Betreuers."
    (caringCourtApproved.rules noChallenge),
  demo "BETREUER-GENEHMIGUNG-OFFEN" "Der Betreuer ist wirksam bestellt. Eine konkrete Genehmigung der hiesigen Erklärung ist noch nicht festgestellt."
    (missingCareApproval.rules noChallenge),
  demo "BETREUER-BESCHLUSS-FREMDE-ANGELEGENHEIT" "Der vorhandene Beschluss genehmigt eine andere Erklärung. Für den konkreten vorgelegten Beschluss ist seine Eignung ausdrücklich ausgeschlossen."
    (wrongCareApproval.rules noChallenge),
  demo "BETREUER-NACHTRAEGLICHE-GENEHMIGUNG-UND-RECHTSKRAFT" "Die gerichtliche Ablehnung ging an Tag 450 ein. Die nachträgliche Genehmigung erging an Tag 470. Der für Fristhemmung und Wirksamkeit maßgebliche Beschluss wurde an Tag 500 rechtskräftig."
    (delayedWithProtection.rules noChallenge),
  demo "BETREUER-ZWISCHEN-EINGANG-UND-RECHTSKRAFT-ANGENOMMEN" "Die Ablehnung ging an Tag 450 ein. Eine rechtlich bestätigte bindende Annahme folgte an Tag 455. Der Genehmigungsbeschluss wurde erst an Tag 500 rechtskräftig."
    (delayedThenAccepted.rules noChallenge),
  demo "BETREUER-BESCHLUSS-RECHTSKRAFT-OFFEN" "Die nachträgliche Genehmigung wurde erlassen. Ihre Rechtskraft ist noch nicht festgestellt."
    (delayedUnresolved.rules noChallenge),
  demo "ANFECHTUNG-DER-ABLEHNUNG-ANNAHME" "Die konkrete Ablehnung ist entsprechend den Anfechtungsregeln rechtzeitig und wirksam angefochten. Die zuvor begünstigte Person ist dem Gericht bekannt."
    (correctRefusal.rules (.challenged rejectedChallenge) ++
      [notice.rule correctRefusal (.challenged rejectedChallenge),inspection.rule correctRefusal (.challenged rejectedChallenge)]),
  demo "ANFECHTUNG-DER-ANNAHME-ABLEHNUNG" "Der konkret bestätigte Annahmeakt wurde erfolgreich und rechtzeitig angefochten."
    (onlyAcceptance.rules (.challenged acceptedChallenge)),
  demo "ANFECHTUNG-DER-FRISTVERSAEUMNIS" "Die ursprüngliche Ablehnungsfrist wurde versäumt. Die wirksame Anfechtung richtet sich gegen genau diese Versäumnis."
    (noneFiled.rules (.challenged expiredChallenge)),
  demo "ANFECHTUNG-ABSOLUTE-GRENZE-OFFEN" "Der einschlägige Anfechtungsgrund und das relative Zeitfenster sind belegt. Der für das konkret angefochtene Ereignis maßgebliche absolute Fristbeleg fehlt."
    (correctRefusal.rules challengeClockOpen ++ [inspection.rule correctRefusal challengeClockOpen]),
  demo "VERERBLICHE-ABLEHNUNG-ANTEILIGE-AUSUEBUNG" "Kai stirbt vor Ende seiner ursprünglichen Ablehnungsfrist. Sein Rechtsnachfolger hat die halbe Erbquote und handelt nach der ursprünglichen Grenze, aber vor der Grenze seines eigenen Ausschlagungsrechts."
    inherited.rules,
  demo "VERERBLICHE-ABLEHNUNG-FALSCHE-QUOTE" "Die Erbquote der nachfolgenden Person beträgt eine Hälfte. Ihre Erklärung erfasst nur ein Drittel."
    wrongFraction.rules,
  demo "VORHERIGE-GESCHAEFTE-TROTZ-ABLEHNUNG" "Vor der wirksamen Ablehnung nahm Kai rechtlich zugeordnete Geschäfte vor. Eine konkrete Verfügung war unaufschiebbar. Das andere Rechtsgeschäft musste zuvor gerade ihm gegenüber vorgenommen werden."
    [priorAct.rule (.management .yes) correctRefusal noChallenge,
      priorAct.rule (.disposition .yes) correctRefusal noChallenge,
      priorAct.rule (.towardFormer .yes) correctRefusal noChallenge]]

def package : Package :=
  ⟨"continued-community-refusal","Ablehnung der fortgesetzten Gütergemeinschaft (§ 1484 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityRefusalCases
