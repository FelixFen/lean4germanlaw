import GermanLegalLean.Statutes.BGB.DivorceDwelling

namespace GermanLegalLean.BGB.DivorceDwellingCases

open DivorceDwelling
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe S4","Efe Binder","Sira Lechner"⟩
private def familyCase : DivorceRequirements.Case := ⟨spouses,"Scheidung R8","Familiengericht",100,510,.yes,.yes⟩
private def question : RequestKey := ⟨spouses,familyCase.proceeding,"Ehewohnung D4",spouses.first,spouses.second⟩
private def address : Request := ⟨familyCase,question,.yes⟩

private def withReviewAt (u : UsageReview) (date : Tick) : UsageReview :=
  {u with request.divorce.examinedAt := date, interests.examinedAt := date}

private def comparison : Balance := ⟨question,510,.yes,.yes,.no⟩
private def usage : UsageReview := ⟨address,.yes,comparison,[],.yes,.no⟩
private def usufruct : OpposingTitle :=
  ⟨question,510,spouses.second,"Grundstück A15",.usufruct,.withThirdParty "Anteilinhaber I8",.yes⟩
private def titleHere : UsageReview := {usage with possibleOpposingTitles := [usufruct]}
private def communityHeld : UsageReview := {usage with
  possibleOpposingTitles := [{usufruct with holding := .togetherWithTheAskingSpouse}]}
private def titleDisputed : UsageReview := {titleHere with
  possibleOpposingTitles := [usufruct,{usufruct with firmlyEstablishedForTheSameDwelling := .no}]}
private def alsoDistinct : UsageReview := {titleDisputed with
  possibleOpposingTitles := titleDisputed.possibleOpposingTitles ++ [{usufruct with classification := .condominium}]}
private def titleUnknown : UsageReview := {usage with opposingRealRightsAreCompletelyExamined := .unknown}
private def permanent : UsageReview := {titleHere with
  possibleOpposingTitles := [{usufruct with classification := .permanentRightOfResidence}]}
private def petition : DivorceRequirements.Petition := ⟨spouses,familyCase.proceeding,"Antrag I2",spouses.second,.known 210,.yes,.yes⟩
private def decree : DivorceRequirements.Decision :=
  ⟨spouses,familyCase.proceeding,familyCase.familyCourt,petition.petition,"Scheidungsbeschluss C7",
    .known 390,.known 450,.yes,.unknown,.unknown⟩
private def divorceHistory : DivorceFinality := ⟨petition,decree⟩
private def lease : ExistingLease := ⟨"Mietvertrag T5",question.object,"Vermietung G1",.solelyByOtherSpouse,.yes,[(450,.yes),(490,.yes),(850,.yes),(880,.yes)]⟩
private def oldClaim : ClaimKey := ⟨question,.enter lease.contract⟩
private def yearFor (claim : ClaimKey) : YearLimit := ⟨claim,decree.judgment,450,850,.yes⟩
private def timeBar (claim : ClaimKey) : TimeBar := ⟨divorceHistory,yearFor claim,.explicitlyNoTimelyProceeding .yes⟩
private def notice : JointNotice :=
  ⟨question,lease.contract,lease.landlord,"Gemeinsame Mitteilung H11",.known 482,.known 490,.yes,.yes,.unknown⟩
private def allocation : HousingJudgment := ⟨question,lease.contract,"Wohnungszuweisung R9","Zuweisungsbeschluss W9",
  .known 403,.known 430,.yes,.unknown,.linkedUnderFamFG divorceHistory .unknown⟩
private def byNotice : ChangeReview := ⟨usage,lease,.yes,some notice,none,.yes,(.computed (timeBar oldClaim))⟩
private def joint : ChangeReview := {byNotice with lease.recordedBeforeChange := .byBothSpouses}
private def withCourt : ChangeReview := {byNotice with judgment := some allocation}
private def beforeDivorce : ChangeReview := {withCourt with usage := withReviewAt usage 442, notice := none}
private def lateNotExisting : ChangeReview := {withCourt with
  lease.existenceImmediatelyBefore := [(450,.no),(490,.yes)]}
private def disputedExistence : ChangeReview := {byNotice with
  lease.existenceImmediatelyBefore := [(490,.yes),(490,.no)]}
private def foreignNotice : ChangeReview := {byNotice with notice := some {notice with landlord := "Andere zuständige Person"}}
private def foreignHousingOrder : ChangeReview := {withCourt with
  notice := none
  judgment := some {allocation with allocatesThisDwellingAsEndDecision := .no}}
private def afterTimeBar : ChangeReview := {byNotice with
  usage := withReviewAt usage 910
  notice := some {notice with given := .known 870, received := .known 880}}
private def timelyPending (k : ClaimKey) : PendingClaim := .entered k "Zustellungsakte 7" (.known 840) .yes .unknown
private def afterTimeBarWithAction : ChangeReview := {afterTimeBar with
  timeBar := .computed {timeBar oldClaim with pendency := timelyPending oldClaim}}
private def withForeignAction : ChangeReview := {afterTimeBar with
  timeBar := .computed {timeBar oldClaim with pendency := timelyPending ⟨question,.enter "Fremdvertrag R"⟩}}
private def atBoundaryWithAction : ChangeReview := {afterTimeBar with
  timeBar := .computed {timeBar oldClaim with pendency := .entered oldClaim "Zustellungsakte 7" (.known 850) .yes .unknown}}
private def earlyDoneAtLateReview : ChangeReview := {byNotice with usage := withReviewAt usage 910}
private def badCalendar : ChangeReview := {byNotice with
  timeBar := .computed {timeBar oldClaim with year.lastDayCalculatedUnderApplicableLaw := .no}}
private def landlordWindow : TerminationWindow :=
  ⟨lease.contract,question.object,question.asks,lease.landlord,.known 495,550,.yes,.unknown,.yes,.yes,.yes⟩
private def cancel : TerminationAct := ⟨lease.contract,lease.landlord,question.asks,"Kündigung J37",.known 505,.yes,.yes⟩
private def prospective : LeaseObligationsAndRentReduction.LeaseRef :=
  ⟨"Neuer Vertrag B81",question.object,lease.landlord,question.asks⟩
private def newClaim : ClaimKey := ⟨question,.establish prospective.landlord⟩
private def noWork : NewLease := ⟨usage,prospective,.yes,.yes,.noLink .yes,(.computed (timeBar newClaim))⟩
private def beforeFinal : NewLease := {noWork with
  usage := withReviewAt usage 440
  timeBar := .beforeFinality ⟨spouses,familyCase.proceeding,440,.yes⟩}
private def service (consent necessity : Evidence) : NewLease :=
  {noWork with employment := .linked question.other "Beschäftigungsträger J7" "Dienste A56" .yes consent necessity}
private def fixedReason : ResidentialFixedTerm.Purpose := ⟨"Umzug U7",question.object,
  "Vermieter will nach dem Ende selbst einziehen",.personal lease.landlord .landlord .yes,.yes⟩
private def fixed : RequestedFixedPeriod := ⟨prospective,900,.yes,some fixedReason,.yes,.no⟩
private def fixedWithoutWrite : RequestedFixedPeriod := {fixed with specificReasonWillBeDisclosedInWritingOnFormation := .no}
private def hardshipForLessor : RequestedFixedPeriod := {fixedWithoutWrite with
  indefiniteLeaseIsInequitableAfterLandlordsJustifiedInterestsConsidered := .yes}
private def ordinaryRent : UnsettledRent := ⟨prospective,510,.yes,.reasonable 82000 .yes⟩
private def marketRent : UnsettledRent := {ordinaryRent with amount := .inDoubt 79500 .yes .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 38000
set_option maxHeartbeats 220000000

theorem dwelling_equity_is_constrained_only_by_the_exact_protected_title :
    usage.qualified.established ∧ titleHere.general.established ∧ titleHere.protection.established ∧
    titleHere.qualified.established false ∧ ({titleHere with necessaryToAvoidInequitableHardship := .yes} : UsageReview).qualified.established ∧
    permanent.protection.established ∧ communityHeld.qualified.established ∧ openGuard titleUnknown.qualified ∧
    openGuard titleDisputed.protection ∧ alsoDistinct.protection.established ∧
    ({usage with sameDwellingActuallyServedAsTheirMaritalHome := .no} : UsageReview).qualified.established false ∧
    ({usage with interests := {comparison with
      asksHasGreaterNeedForUse := .no
      childWelfareAndCircumstancesConsidered := .unknown
      otherReasonsOfEquity := .yes}} : UsageReview).qualified.established :=
  by decide

theorem lease_changes_once_on_the_earliest_valid_trigger_and_preserves_the_headcount :
    (byNotice.change false).established ∧ (byNotice.change true).established false ∧ byNotice.earliestProved = some 490 ∧
    (joint.change true).established ∧ joint.earliestProved = some 490 ∧ (joint.change false).established false ∧
    withCourt.fromJudgment.established ∧ withCourt.fromNotice.established ∧ withCourt.earliestProved = some 450 ∧
    beforeDivorce.fromJudgment.established false ∧ foreignHousingOrder.fromJudgment.established false ∧
    openGuard (foreignNotice.change false) ∧ openGuard (disputedExistence.change false) ∧
    lateNotExisting.fromJudgment.established false ∧ lateNotExisting.earliestProved = some 490 ∧
    ({byNotice with lease.recordedBeforeChange := .otherwise} : ChangeReview).triggers.established false :=
  by decide

theorem expiry_tracks_the_exact_lease_claim_and_the_divorce_finality :
    afterTimeBar.lapses.established ∧ (afterTimeBar.change false).established false ∧
    afterTimeBarWithAction.lapses.established false ∧ (afterTimeBarWithAction.change false).established ∧
    openGuard (withForeignAction.change false) ∧ openGuard (atBoundaryWithAction.change false) ∧
    (earlyDoneAtLateReview.change false).established ∧ earlyDoneAtLateReview.lapses.established false ∧
    openGuard (badCalendar.change false) ∧ (beforeFinal.formation true).established ∧
    beforeFinal.lapses.established false ∧
    openGuard (({beforeFinal with usage := withReviewAt usage 442} : NewLease).formation true) ∧
    ({noWork with usage := withReviewAt usage 910} : NewLease).lapses.established :=
  by decide

theorem landlord_power_and_actual_termination_use_the_month_and_personal_cause :
    (landlordWindow.availableAt byNotice 510).established ∧ (cancel.effective landlordWindow byNotice).established ∧
    (landlordWindow.availableAt earlyDoneAtLateReview 550).established false ∧
    (({cancel with delivered := .known 550} : TerminationAct).effective landlordWindow earlyDoneAtLateReview).established false ∧
    (({landlordWindow with importantPersonalReasonEstablished := .no} : TerminationWindow).availableAt byNotice 510).established false ∧
    openGuard (({landlordWindow with monthCalculatedUnderApplicableLaw := .unknown} : TerminationWindow).availableAt byNotice 510) :=
  by decide

theorem employment_housing_distinguishes_lessor_and_spousal_claim_and_the_unassigned_home :
    (noWork.formation true).established ∧ (noWork.formation false).established ∧
    ((service .yes .no).formation true).established ∧ ((service .no .yes).formation true).established ∧
    ((service .no .no).formation true).established false ∧ ((service .no .no).formation false).established ∧
    openGuard ((service .unknown .no).formation true) ∧
    (({noWork with noCurrentLeaseForThisDwelling := .no} : NewLease).formation false).established false :=
  by decide

theorem statutory_fixed_term_and_equity_are_alternatives_and_rent_amount_is_separate :
    (fixed.allowed noWork).established ∧ (fixedWithoutWrite.allowed noWork).established false ∧
    (hardshipForLessor.allowed noWork).established ∧ (ordinaryRent.quantified noWork).established ∧
    (marketRent.quantified noWork).established ∧
    (({ordinaryRent with noAgreementOnAmount := .no} : UnsettledRent).demand noWork).established false ∧
    (({ordinaryRent with amount := .amountUnknown} : UnsettledRent).demand noWork).established ∧
    openGuard (({ordinaryRent with amount := .amountUnknown} : UnsettledRent).quantified noWork) :=
  by decide

private def demo (name description : String) (findings : List (Branch String)) (reviewAt : Tick := 510) : PackageCase :=
  ⟨"EHW-" ++ name,description,findings,some reviewAt,[],[]⟩

def cases : List PackageCase := [
  demo "BEDARF-UND-DINGLICHE-RECHTE" "Der höhere Wohnbedarf ist festgestellt. Ein Nießbrauch des anderen Ehegatten und eines Dritten setzt die Hürde der unbilligen Härte. Ein gemeinsam mit der anfragenden Person gehaltenes Recht fällt nicht darunter. Bei ungeklärter Akte bleibt die Hürde offen."
    (usage.rules ++ titleHere.rules ++ {titleHere with necessaryToAvoidInequitableHardship := .yes}.rules ++
      permanent.rules ++ communityHeld.rules ++ titleDisputed.rules ++ alsoDistinct.rules ++ titleUnknown.rules),
  demo "MIETERWECHSEL-NUR-EINMAL" "Die gemeinsame Mitteilung kommt zur Marke 490 an. Die Wohnungszuweisung wird früh rechtskräftig, entfaltet im Verbund aber erst mit der Scheidung zur Marke 450 Wirkung. Ein bisheriger Alleinmieter wird ersetzt, ein gemeinsamer Mietvertrag wird allein fortgesetzt."
    (byNotice.rules ++ joint.rules ++ withCourt.rules ++ lateNotExisting.rules ++ disputedExistence.rules ++ foreignNotice.rules ++ foreignHousingOrder.rules),
  demo "VERBUND-WIRKT-NACH-SCHEIDUNGSRECHTSKRAFT" "Rechtskraft der Wohnungszuweisung bei Marke 430, Prüfung bei 442, Scheidung erst bei 450. Die konkrete Folgesache kann den Vertragswechsel vor der Rechtskraft der Scheidung noch nicht auslösen."
    (beforeDivorce.rules ++ beforeFinal.rules) 442,
  demo "FRIST-RECHTSHAENGIGKEIT-UND-ALTWECHSEL" "Ablauf zum rechtlich berechneten Fristende 850 nach Scheidungsrechtskraft 450. Rechtshängigkeit genau des Eintrittsanspruchs bei 840 erhält ihn. Ein fremdes Verfahren oder eine ungeklärte Gleichmarke reicht als Beleg nicht. Ein bereits bei 490 bewirkter Wechsel wird nicht rückgängig."
    (afterTimeBar.rules ++ afterTimeBarWithAction.rules ++ withForeignAction.rules ++ atBoundaryWithAction.rules ++
      earlyDoneAtLateReview.rules ++ ({noWork with usage := withReviewAt usage 910} : NewLease).rules) 910,
  demo "VERMIETERBEFUGNIS-UND-KUENDIGUNG" "Der Vermieter erfährt nach dem endgültigen Wechsel bei Marke 495 davon. Bei berechneter Monatsfrist und wichtigem Grund kann er unter Beachtung der gesetzlichen Kündigungsfrist kündigen. Die konkrete wirksame Ausübung ist eine eigene Folge."
    (landlordWindow.rules byNotice (some cancel) ++
      ({landlordWindow with importantPersonalReasonEstablished := .no} : TerminationWindow).rules byNotice ++
      ({landlordWindow with monthCalculatedUnderApplicableLaw := .unknown} : TerminationWindow).rules byNotice),
  demo "DIENSTWOHNUNG-UND-FEHLENDES-MIETVERHAELTNIS" "Ohne Mietvertrag können beide gesetzlich bezeichneten Seiten die Begründung verlangen. In der Dienstwohnung trägt das konkrete Einverständnis des Dritten oder die Abwendung einer schweren Härte das Begehren der Eheperson. Fehlende Zustimmung ist von unbekannter Zustimmung zu unterscheiden."
    (noWork.rules ++ ([service .yes .no,service .no .yes,service .no .no,service .unknown .no]).flatMap NewLease.rules),
  demo "BEFRISTUNG-UND-MIETE" "Rechtlich geprüfter Eigenbedarf und Schriftmitteilung tragen die verlangte angemessene Befristung. Eine selbständig beurteilte Unbilligkeit kann eine eigene Grundlage sein. Angemessene Miete ist auch ohne feststehende Betragshöhe beanspruchbar. Im konkreten Zweifel ist die ortsübliche Vergleichsmiete ausgewiesen."
    ([fixed.rule noWork,fixedWithoutWrite.rule noWork,hardshipForLessor.rule noWork] ++
      ordinaryRent.rules noWork ++ marketRent.rules noWork ++ {ordinaryRent with amount := .amountUnknown}.rules noWork)]

def package : Package := ⟨"divorce-dwelling","Ehewohnung, Vertragswechsel und neue Vermietung nach § 1568a BGB",cases⟩

end GermanLegalLean.BGB.DivorceDwellingCases
