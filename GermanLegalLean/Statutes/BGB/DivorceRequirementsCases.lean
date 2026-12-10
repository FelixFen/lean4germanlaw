import GermanLegalLean.Statutes.BGB.DivorceRequirements

namespace GermanLegalLean.BGB.DivorceRequirementsCases

open FamilySupport DivorceRequirements
open MarriageImpediments (Key)

private def participants : Key := ⟨"Ehesache G3","Minh Lenz","Tara Aydin"⟩
private def hearing : Case := ⟨participants,"Verfahren S91", "Zuständiges Familiengericht H4",100,860,.yes,.yes⟩
private def requested : Petition := ⟨participants,hearing.proceeding,"Antrag A4",participants.first,.known 600,.yes,.yes⟩
private def second : Petition := ⟨participants,hearing.proceeding,"Zweiter Scheidungsantrag B5",participants.second,.known 660,.yes,.yes⟩
private def properConsent : RespondentConsent := ⟨participants,hearing.proceeding,requested.petition,participants.second,
  "Wirksame Zustimmung t740",.known 740,.yes,.courtRegistry "Protokoll der Geschäftsstelle V17" .yes,.unknown,.unknown⟩
private def invalidConsent : RespondentConsent := {properConsent with respondent := participants.first}
private def beforeWedding : RespondentConsent := {properConsent with
  becameEffective := .known 95
  legallyAppliesDespiteDeclarationBeforePetition := .yes}
private def earlyConsentUnknown : RespondentConsent := {properConsent with becameEffective := .known 580}
private def earlyConsentApproved : RespondentConsent := {earlyConsentUnknown with legallyAppliesDespiteDeclarationBeforePetition := .yes}
private def formUnknown : RespondentConsent := {properConsent with recordedForm := .unknown}
private def separate : Separation := ⟨participants,.known 300,.no,.yes,participants.second,.yes⟩
private def sameHome : Separation := {separate with livesSeparatelyInSameHome := .yes,domesticCommunityNoLongerExists := .unknown}
private def inconsistentHome : Separation := {sameHome with domesticCommunityNoLongerExists := .no}
private def futureBegins : Separation := {sameHome with began := .known 884}
private def beginningUnknown : Separation := {sameHome with began := {}}
private def indexed (n : Nat) : PeriodFinding := ⟨participants,300,860,n,.yes⟩
private def years (n : Nat) : SeparationPeriod := ⟨separate,.uninterrupted .yes,some (indexed n),.unknown⟩
private def noneBlocks : Obstacles := ⟨[],.yes,none,.yes⟩
private def openObstacles : Obstacles := {noneBlocks with childrenCheckedForThisCase := .unknown}
private def unexplored : Breakdown := ⟨participants,860,.unknown,.unknown⟩
private def practicalFailure : Breakdown := ⟨participants,860,.yes,.no⟩
private def bothPetition : Merits := ⟨hearing,requested,years 1,.separatePetition second,unexplored,none,.yes,noneBlocks⟩
private def oneAndConsent : Merits := {bothPetition with opposition := .consents properConsent}
private def wrongConsent : Merits := {bothPetition with opposition := .consents invalidConsent}
private def onlyOne : Merits := {bothPetition with opposition := .affirmativelyNoSeparatePetitionOrEffectiveConsent .yes}
private def afterThree : Merits := {onlyOne with period := years 3}
private def early : Merits := {onlyOne with period := years 0,breakdown := practicalFailure}
private def exceptionalCause : EarlyHardship := ⟨participants,participants.first,participants.second,requested.petition,
  "Rechtlich dem anderen Ehegatten zugeordneter Härtegrund H18",860,.yes,.yes⟩
private def earlyWithHardship : Merits := {early with earlyHardship := some exceptionalCause}
private def earlyWithForeignCause : Merits := {early with earlyHardship := some {exceptionalCause with
  reasonsAreLegallyAttributedToTheOtherSpouse := .no}}
private def reconciliation : ReconciliationAttempt := ⟨participants,300,"Vorübergehende Versöhnung Q17",
  .known 455,.known 463,.yes,.yes,.unknown⟩
private def reconciled : SeparationPeriod := ⟨sameHome,.withReconciliation [reconciliation] .yes,some (indexed 1),.yes⟩
private def lessEvidence := {reconciled with sameCountingForSection1565DespiteReconciliationIndividuallyAssessed := .unknown}
private def disputedTiming := {reconciled with history.began := .known 95,completed := some {indexed 1 with separatedFrom := 95}}
private def assessedWithReconciliation := {oneAndConsent with period := reconciled}
private def reconciliationDoesNotSetEarlyRule := {oneAndConsent with period := lessEvidence}
private def pendingLegalFile := {bothPetition with exceptions := openObstacles}
private def child : ChildException := ⟨participants,860,"Minderjähriges Kind R43",.yes,.yes,.yes⟩
private def difficultRespondent : RespondentException := ⟨participants,hearing.proceeding,requested.petition,860,
  participants.second,.yes,.yes,.yes⟩
private def childBars : Merits := {afterThree with exceptions.children := [child]}
private def hardshipBars : Merits := {afterThree with exceptions.respondent := some difficultRespondent}
private def notMinor : Merits := {afterThree with exceptions.children := [{child with underAgeAtTheExaminedTime := .no}]}
private def inconsistentPosition : Merits := {oneAndConsent with exceptions.respondent := some difficultRespondent}
private def unrelatedRespondent : Merits := {oneAndConsent with
  exceptions.respondent := some {difficultRespondent with respondent := "Ausstehende Person F12"}}
private def sameChildConflict : Merits := {afterThree with exceptions.children := [child,{child with underAgeAtTheExaminedTime := .no}]}
private def anotherActualChild : Merits := {sameChildConflict with
  exceptions.children := sameChildConflict.exceptions.children ++ [{child with child := "Anderes minderjähriges Kind H8"}]}
private def decision : DivorceRequirements.Decision := ⟨participants,hearing.proceeding,hearing.familyCourt,requested.petition,
  "Scheidungsbeschluss D98",.known 830,.known 850,.yes,.unknown,.unknown⟩
private def awaiting : DivorceRequirements.Decision := {decision with legallyEffectiveFinality := {}}
private def wrongProceeding : DivorceRequirements.Decision := {decision with proceeding := "Anderes gerichtliches Verfahren"}
private def thirdPerson : Petition := {requested with filedBy := "Nicht beteiligte Person J7"}
private def finalAgain : DivorceRequirements.Decision := {decision with legallyEffectiveFinality := .known 830}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 36500
set_option maxHeartbeats 180000000

theorem actually_ordered_divorce_operates_only_when_the_specific_decision_becomes_final :
    (decision.scope hearing requested).established ∧ (decision.dissolves hearing requested).established ∧
    openGuard (awaiting.dissolves hearing requested) ∧ openGuard (wrongProceeding.dissolves hearing requested) ∧
    (decision.dissolves hearing thirdPerson).established false ∧ openGuard (finalAgain.dissolves hearing requested) ∧
    ({finalAgain with finalityAfterPronouncementWithinSameTick := .yes}.dissolves hearing requested).established ∧
    (decision.dissolves {hearing with sameMarriageExistsAtMaterialTime := .no} requested).established :=
  by decide

theorem irrebuttable_presumptions_use_correct_applications_consent_and_proved_separation_periods :
    bothPetition.yearlyPresumption.established ∧ bothPetition.permitsDivorce.established ∧
    oneAndConsent.yearlyPresumption.established ∧ wrongConsent.yearlyPresumption.established false ∧
    onlyOne.yearlyPresumption.established false ∧ openGuard onlyOne.permitsDivorce ∧
    afterThree.triennialPresumption.established ∧ afterThree.permitsDivorce.established ∧
    openGuard pendingLegalFile.permitsDivorce :=
  by decide

theorem consent_form_and_timing_are_proved_before_consent_counts :
    (properConsent.effective hearing requested).established ∧
    (beforeWedding.effective hearing requested).established false ∧ openGuard (earlyConsentUnknown.effective hearing requested) ∧
    (earlyConsentApproved.effective hearing requested).established ∧ openGuard (formUnknown.effective hearing requested) :=
  by decide

theorem short_track_requires_the_actual_legally_assigned_hardship_and_substantive_breakdown :
    early.failure.established ∧ early.permitsDivorce.established false ∧ earlyWithHardship.permitsDivorce.established ∧
    earlyWithForeignCause.permitsDivorce.established false ∧
    ({earlyWithHardship with breakdown := {practicalFailure with spousesMayRestoreCommunity := .yes}}.permitsDivorce).established false ∧
    (practicalFailure.direct {hearing with pinnedRulesApply := .no}).established false :=
  by decide

theorem shared_home_and_short_reconciliation_leave_proved_separation_where_the_statute_provides :
    (sameHome.separated hearing).established ∧ disputed (inconsistentHome.separated hearing) ∧
    disputed (futureBegins.separated hearing) ∧ (beginningUnknown.separated hearing).established ∧
    (reconciliation.uninterrupted sameHome hearing).established ∧ assessedWithReconciliation.yearlyPresumption.established ∧
    assessedWithReconciliation.permitsDivorce.established ∧ reconciliationDoesNotSetEarlyRule.yearlyPresumption.established ∧
    openGuard reconciliationDoesNotSetEarlyRule.permitsDivorce ∧ disputed (disputedTiming.atLeast hearing 1 agreedSource) :=
  by decide

theorem rebuttal_of_substantive_failure_and_exceptional_prohibitions_are_separate_issues :
    childBars.triennialPresumption.established ∧ childBars.permitsDivorce.established false ∧
    hardshipBars.failure.established ∧ hardshipBars.permitsDivorce.established false ∧ notMinor.permitsDivorce.established ∧
    disputed inconsistentPosition.positionsConsistent ∧ openGuard inconsistentPosition.yearlyPresumption ∧
    unrelatedRespondent.yearlyPresumption.established ∧ disputed (sameChildConflict.exceptions.bars hearing requested) ∧
    openGuard sameChildConflict.permitsDivorce ∧ anotherActualChild.permitsDivorce.established false :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"EHSCH-" ++ id,story,findings,some hearing.examinedAt,[],[]⟩

def cases : List PackageCase := [
  demo "BESCHLUSS-UND-RECHTSKRAFT-GETRENNT" "Ein Ehegatte hat den Antrag gestellt. Der spätere gerichtliche Beschluss löst die Ehe mit Rechtskraft auf. Bis dahin und bei einer fremden Gerichtsakte fehlt der maßgebliche Nachweis."
    (bothPetition.rules (some decision) ++ bothPetition.rules (some awaiting) ++ bothPetition.rules (some wrongProceeding)),
  demo "EIN-JAHR-MIT-BEIDEN-ANTRAEGEN-ODER-WIRKSAMER-ZUSTIMMUNG" "Ein rechtlich vollendetes Trennungsjahr trägt die unwiderlegbare Vermutung bei beiden Anträgen oder der wirksamen Zustimmung des Antragsgegners. Ein Antragsteller kann sich nicht selbst in dieser Rolle zustimmen."
    (bothPetition.rules ++ oneAndConsent.rules ++ wrongConsent.rules ++ onlyOne.rules),
  demo "ZUSTIMMUNGSFORM-UND-ZEITLICHE-ZUORDNUNG" "Die Zustimmung vor der Eheschließung scheidet aus. Eine Erklärung noch vor dem Gerichtsantrag kann erst mit einer genau geklärten rechtlichen Verbindung tragen. Eine fehlende Prüfung der Form bleibt offen."
    ([beforeWedding,earlyConsentUnknown,earlyConsentApproved,formUnknown].flatMap fun entry =>
      ({oneAndConsent with opposition := .consents entry} : Merits).rules),
  demo "DREI-JAHRE-AUCH-OHNE-GEMEINSAMEN-ANTRAG" "Nach den konkret festgestellten drei Trennungsjahren greift die Vermutung unabhängig von einer Zustimmung des anderen Ehegatten. Andere Scheidungsvoraussetzungen sind gesondert geprüft."
    afterThree.rules,
  demo "FRUEHE-SCHEIDUNG-UND-PERSONENBEZOGENE-HAERTE" "Vor einem Jahr stellt der Antragsteller die Unzumutbarkeit aufgrund einer rechtlich dem anderen Ehegatten zugeordneten Ursache dar. Ein in dieser Hinsicht fremder Grund reicht nicht."
    (early.rules ++ earlyWithHardship.rules ++ earlyWithForeignCause.rules),
  demo "TRENNUNG-IN-GEMEINSAMER-WOHNUNG-UND-VERSONEHNUNGSVERSUCH" "Auch in derselben Wohnung kann die häusliche Gemeinschaft aufgehoben sein. Kürzeres Zusammenleben zur Versöhnung lässt die Trennungsfristen für die Vermutungen weiterlaufen."
    (assessedWithReconciliation.rules ++ reconciliationDoesNotSetEarlyRule.rules),
  demo "SCHEITERN-TROTZ-VORUEBERGEHENDEM-SCHEIDUNGSHINDERNIS" "Trotz gescheiterter Ehe können besonders begründete Belange eines minderjährigen Kindes oder des ablehnenden Antragsgegners die Scheidung hindern. Ein rechtlich nicht einschlägiger Kindesfall und ungeklärte Akten sind getrennt."
    (childBars.rules ++ hardshipBars.rules ++ notMinor.rules ++ pendingLegalFile.rules ++ inconsistentPosition.rules),
  demo "EINANDER-WIDERSPRECHENDE-AKTEN-ZUM-SELBEN-VORGANG" "Ein ausdrücklich später beginnender Trennungsabschnitt widerspricht der angeblich bereits aktuellen Trennung. Derselbe Kindesstatus kann streitig sein, während ein weiteres Kind eigenständig ein Hindernis trägt. Eine fremde Person widerspricht als solche nicht dem festgestellten Antragsgegner."
    (({afterThree with period.history := futureBegins} : Merits).rules ++ sameChildConflict.rules ++ anotherActualChild.rules ++
      unrelatedRespondent.rules)]

def package : Package := ⟨"divorce-requirements","Scheidungsentscheidung, Trennung und Härtefälle nach §§ 1564–1568 BGB",cases⟩

end GermanLegalLean.BGB.DivorceRequirementsCases
