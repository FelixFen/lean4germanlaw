import GermanLegalLean.Statutes.BGB.PostDivorcePast

namespace GermanLegalLean.BGB.PostDivorcePastCases

open PostDivorcePast
open PostDivorceCare (ClaimKey Review)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe TP3","Sophie Meier","Le Deniz"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Scheidung GS5","Amtsgericht",40,950,.no,.yes⟩
private def key : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Abschnitt PK12"⟩
private def petition : DivorceRequirements.Petition :=
  ⟨spouses,court.proceeding,"Antrag L6",spouses.first,.known 102,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Beschluss G69",.known 112,.known 160,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨key,court,petition,ruling,450,.yes⟩
private def triggerMonth : TriggerMonth := ⟨440,490,.yes,.yes⟩
private def requested : Trigger := ⟨key,"A43",.disclosure,.known 475,.yes,some triggerMonth⟩
private def defaulted : Trigger := ⟨key,"V14",.default,.known 448,.yes,none⟩
private def pending : Trigger := ⟨key,"R98",.pendency,.known 790,.yes,some ⟨780,810,.yes,.yes⟩⟩
private def monetaryHorizon : PendencyHorizon := ⟨pending,450,.yes,.no⟩
private def normal : Assessment := ⟨⟨key,[requested],.yes⟩,⟨key,820,.yes⟩,none,.yes,some monetaryHorizon,.fulfillment,.yes⟩
private def noOrigin : Trigger := {requested with month := some {triggerMonth with entitlementExistedInPrincipleAtMonthStart := .no}}
private def unknownOrigin : Trigger := {requested with month := some {triggerMonth with entitlementExistedInPrincipleAtMonthStart := .unknown}}
private def wrongMonth : Trigger := {requested with month := some {triggerMonth with nextBegins := 470}}
private def rawFilingOnly : Trigger := {pending with reference := "Einreichung ohne Rechtshängigkeit Q11",legallyQualifiesForThisClaim := .no}
private def changeTrigger (t : Trigger) : Assessment := {normal with history := ⟨key,[t],.yes⟩}
private def special : SpecialNeed := ⟨key,"Einzelbedarf NZ5",.known 450,.yes,.yes,some 810,.yes⟩
private def specialCase : Assessment := {normal with
  history := ⟨key,[],.yes⟩
  assertion := ⟨key,810,.yes⟩
  special := some special
  pendency := some {monetaryHorizon with trigger := {pending with reference := "R99",effective := .known 850,month := some ⟨840,870,.yes,.yes⟩}}}
private def lateSpecial : Assessment := {specialCase with assertion := ⟨key,820,.yes⟩}
private def preserved : Assessment := {lateSpecial with history := ⟨key,[pending],.yes⟩}
private def onlyLateEvent : Assessment := {lateSpecial with history := ⟨key,[{pending with effective := .known 815}],.yes⟩}
private def unverifiedHistory : Assessment := {lateSpecial with history := ⟨key,[],.unknown⟩}
private def notExceptional : Assessment := {specialCase with special := some {special with exceptionallyHighForThisClaim := .no}}
private def exceeded : Assessment := {normal with pendency := some {monetaryHorizon with firstDateNotMoreThanYearBeforePendency := 452}}
private def intentional : Assessment := {exceeded with pendency := some ⟨pending,452,.yes,.yes⟩}
private def unknownIntent : Assessment := {exceeded with pendency := some ⟨pending,452,.yes,.unknown⟩}
private def sameActWithDifferentDate : Trigger := {requested with effective := .known 460}
private def sameActDenied : Trigger := {requested with legallyQualifiesForThisClaim := .no}
private def requestConflict : Assessment := {normal with
  history := ⟨key,[requested,sameActWithDifferentDate,sameActDenied],.yes⟩}
private def clearDefaultDespiteRequestConflict : Assessment := {requestConflict with
  history := ⟨key,requestConflict.history.enumerated ++ [defaulted],.yes⟩}
private def horizonConflict : Assessment := {normal with
  history := ⟨key,[requested,{pending with effective := .known 810}],.yes⟩}
private def openTest (t : Guard) : Bool := !t.established && !t.established false
private def disputed (t : Guard) : Bool := t.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 40000
set_option maxHeartbeats 235000000

theorem disclosure_default_and_actual_pendency_carry_the_bound_ordinary_gate :
    (requested.fromMonth assessed).established ∧ (requested.fromEvent assessed).established false ∧
    (normal.recover assessed).established ∧ ((changeTrigger defaulted).recover assessed).established ∧
    ((changeTrigger pending).regularRoute {assessed with claimedAt := 810}).established ∧
    ({changeTrigger rawFilingOnly with pendency := none}.regularRoute {assessed with claimedAt := 810}).established false ∧
    ((changeTrigger noOrigin).regularRoute assessed).established false ∧
    openTest ((changeTrigger unknownOrigin).regularRoute assessed) ∧ disputed ((changeTrigger wrongMonth).regularRoute assessed) ∧
    ((changeTrigger noOrigin).regularRoute {assessed with claimedAt := 475}).established :=
  by decide

theorem special_need_has_its_own_year_boundary_prior_default_or_pendency_and_exceptional_need :
    (specialCase.recover assessed).established ∧ (lateSpecial.specialRoute assessed).established false ∧
    (preserved.specialRoute assessed).established ∧ (onlyLateEvent.specialRoute assessed).established false ∧
    openTest (unverifiedHistory.specialRoute assessed) ∧ (notExceptional.specialRoute assessed).established false ∧
    ({lateSpecial with history := ⟨key,[requested],.yes⟩}.specialRoute assessed).established false ∧
    ({lateSpecial with history := ⟨key,[{defaulted with effective := .known 500}],.yes⟩}.specialRoute assessed).established :=
  by decide

theorem a_separate_year_horizon_keeps_unknown_intent_open_and_accepts_only_proven_evasion :
    (normal.recover assessed).established ∧ (exceeded.recover assessed).established false ∧
    (intentional.recover assessed).established ∧ openTest (unknownIntent.recover assessed) ∧
    openTest ({normal with pendency := none}.recover assessed) ∧
    ({exceeded with relief := .damagesForNonperformance}.recover assessed).established false ∧
    ({intentional with relief := .damagesForNonperformance}.recover assessed).established := by decide

theorem conflicting_records_for_same_trigger_do_not_hide_other_ground_or_horizon_uncertainty :
    disputed (requestConflict.regularRoute assessed) ∧
    (clearDefaultDespiteRequestConflict.regularRoute assessed).established ∧
    (horizonConflict.regularRoute assessed).established ∧ disputed (horizonConflict.horizon assessed) ∧
    disputed (horizonConflict.recover assessed) ∧
    ((requestConflict.rules assessed).filter (·.id == "post-divorce-past-trigger-disclosure-A43")).length = 1 &&
      (requestConflict.rules assessed).any (fun branch =>
        branch.id == "post-divorce-retroactive-trigger-month-disclosure-A43" && disputed branch.guard) := by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"RUECKSTAND-" ++ name,story,results,some 950,[],[]⟩

def cases : List PackageCase := [
  demo "AUSKUNFT-VERZUG-PROZESS-MONATSBEGINN"
    "Das Auskunftsverlangen am Tag 475 kann bereits den geprüften Tag 450 erreichen, wenn der Anspruch dem Grunde nach am Monatsersten Tag 440 bestand. Konkreter Verzug und Rechtshängigkeit sind eigenständige Auslöser. Die bloße Einreichung genügt ohne die geprüfte Rechtswirkung nicht."
    (normal.rules assessed ++ (changeTrigger noOrigin).rules assessed ++ (changeTrigger unknownOrigin).rules assessed ++
     (changeTrigger wrongMonth).rules assessed ++ (changeTrigger defaulted).rules assessed ++
     (changeTrigger pending).rules {assessed with claimedAt := 810} ++
     requestConflict.rules assessed ++ clearDefaultDespiteRequestConflict.rules assessed ++
     {changeTrigger rawFilingOnly with pendency := none}.rules {assessed with claimedAt := 810}),
  demo "SONDERBEDARF-EIGENE-JAHRESFRIST"
    "Unregelmäßiger außergewöhnlich hoher Bedarf am Tag 450 kann bis zum rechtlich bestimmten Fristende Tag 810 erhoben werden. Später sind rechtzeitiger Verzug oder Rechtshängigkeit gesondert zu prüfen. Eine unvollständige Ereignisakte bleibt offen."
    ([specialCase,lateSpecial,preserved,onlyLateEvent,unverifiedHistory,notExceptional].flatMap (·.rules assessed)),
  demo "RECHTSHAENGIGKEIT-JAHRESHORIZONT-ABSICHT"
    "Die rechtlich bestimmte Lastgrenze vor Rechtshängigkeit fällt auf Tag 450 oder 452. Im ersten Fall liegt der historisch geforderte Tag 450 noch innerhalb, im zweiten Fall trägt die konkret bejahte absichtliche Leistungsentziehung. Unbekannte Absicht und unbekannte Rechtshängigkeit werden ausgewiesen."
    ([normal,exceeded,intentional,unknownIntent,horizonConflict,{normal with pendency := none}].flatMap (·.rules assessed))]

def package : Package := ⟨"post-divorce-past","Rückständiger Unterhalt nach § 1585b BGB",cases⟩

end GermanLegalLean.BGB.PostDivorcePastCases
