import GermanLegalLean.Statutes.BGB.ResidentialFixedTerm
import GermanLegalLean.Statutes.BGB.ServiceHousing

open GermanLegalLean GermanLegalLean.BGB
open Lean (Name)
open Std.Time
open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open LeaseNoticeEvidence (Access)
open LeaseTermEndAndRenewal (CivilOccurrence)
open PerformanceBreach (Occurrence Record)
open ResidentialNoticePeriods (Timing Calendar DeliveryHistory)
open ResidentialTerminationForm (ObjectionWarning)
open ResidentialTerminationGrounds (Ground LandlordReview EasedReview)

namespace GermanLegalLean.Independent.RentalIndependentRetest

private def date (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal)
    (seconds : Fin 86400 := 43200) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,seconds⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def occur (name : String) (m : Moment) : Occurrence := ⟨name,tick m,.yes⟩
private def civil (name : String) (m : Moment) : CivilOccurrence := ⟨occur name m,m⟩

private def accepted (act : Occurrence) (receiver : String) (view : Moment) : Access :=
  .assessed ⟨act.name,receiver,⟨act.atTime,tick view,.yes,.yes⟩,.yes⟩

private def leaseKey : LeaseRef := ⟨"Mietvertrag P834","Lindenufer 79, Wohnung 2","Harun Braun","Lydia Lehmann"⟩
private def signature : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def textBody : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes}
private def formation := date 2019 7 12
private def assessed := tick (date 2034 2 2)
private def lease : LeaseContext :=
  ⟨leaseKey,occur "Mietvertrag am Lindenufer geschlossen" formation,⟨tick formation,none,assessed,.yes⟩,
    assessed,.residential,.yes,.yes,.yes⟩
private def scope (l : LeaseContext) (m : Moment) : ResidentialLeaseScope.Review :=
  ⟨l,tick m,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def calendar : Calendar := ⟨"Bremen",.yes,[],.originalDay .yes⟩

private def termination (l : LeaseContext) (name : String) (made received endDate : Moment) (cal := calendar) : Timing :=
  let act := occur name made
  ⟨scope l received,⟨l.key,l.formation.atTime,act,l.key.landlord,l.key.tenant,.yes,.yes,signature⟩,
    assessed,.occurred received,some (accepted act l.key.tenant received),endDate.day,cal⟩

private def dateOfNotice := date 2031 1 4
private def ends := date 2031 3 31
private def timing := termination lease "Kündigung P834-K2" (date 2031 1 3) dateOfNotice ends
private def foundation : ResidentialHardship.Context := ⟨timing,.yes,.no⟩
private def firstReason : Ground :=
  ⟨⟨leaseKey,lease.formation.atTime,timing.notice.made.name,"Berechtigter Nutzungsgrund N19"⟩,
    occur "Nutzungsgrund vor Abgabe festgestellt" (date 2030 12 21),
    .otherLegitimate "Erheblicher konkreter Verwendungsgrund" .yes,.inOriginalNotice .yes⟩
private def hardship : ResidentialHardship.Review :=
  ⟨foundation,⟨foundation.ref,"Louisa Lehmann",.family .yes,.replacementHousing .yes⟩,
    ⟨foundation.ref,[firstReason],.yes,.yes⟩⟩
private def makeObjection (m : Moment) : ResidentialHardship.Objection :=
  let act := occur "Einwendung E409 zur Erklärung P834-K2" m
  ⟨foundation.ref,act,leaseKey.tenant,leaseKey.landlord,some (accepted act leaseKey.landlord m),.occurred m,
   .text textBody,.yes⟩
private def objection (m : Moment) : ResidentialHardship.Procedure :=
  ⟨makeObjection m,⟨none,.yes⟩,none⟩
private def hearing : ResidentialHardship.FirstHearing :=
  ⟨foundation.ref,"Räumungsverfahren R71",occur "Erster Räumungstermin" (date 2031 5 9 32400),
    tick (date 2031 5 9 39600),.yes,.yes⟩
private def warning : ObjectionWarning :=
  let sent := occur "Frist- und Formhinweis W17" (date 2031 1 3)
  ⟨leaseKey,lease.formation.atTime,timing.notice.made.name,sent,some (accepted sent leaseKey.tenant dateOfNotice),
    .yes,.yes,.yes,.yes,some (tick (date 2031 1 21)),.yes⟩
private def continuation : ResidentialHardship.Continuation :=
  ⟨foundation.ref,.limited (date 2031 8 31).day,.unchanged,.yes,.no⟩

private def good (g : Guard) : Bool := g.established
private def bad (g : Guard) : Bool := g.established false
private def openFinding (g : Guard) : Bool := !good g && !bad g

set_option maxRecDepth 10000
set_option maxHeartbeats 18000000

theorem hardships_turn_on_protected_people_absence_of_immediate_ground_and_admissible_landlord_reasons :
    let barred := {hardship with context.importantGroundAuthorizesImmediateTermination := .yes}
    let stranger := {hardship with hardship.relation := .other}
    let after := {firstReason with
      arose := occur "Nach Zugang neu entstanden" (date 2031 1 23)
      disclosure := .sinceArising (occur "Neuer Grund im Verfahren" (date 2031 2 3)) .yes}
    let stale := {after with arose := occur "Bereits vor Zugang begründet" (date 2031 1 2)}
    good (hardship.hardship.replacement foundation) ∧ good hardship.mayDemand ∧
      bad barred.mayDemand ∧ bad stranger.mayDemand ∧
      good ({hardship with weighing.landlordGroundsConsidered := [firstReason,after]}.mayDemand) ∧
      bad ({hardship with weighing.landlordGroundsConsidered := [firstReason,stale]}.mayDemand) := by decide

theorem form_normal_deadline_first_hearing_and_continuation_conditions :
    let onCutoff := objection (date 2031 1 31 86399)
    let beyond := {objection (date 2031 2 1 0) with warnings := ⟨some warning,.yes⟩}
    let inHearing := {objection (date 2031 5 9 35000) with firstHearing := some hearing}
    let oldTerms := {continuation with unchangedTermsIntolerableForLandlord := .yes}
    let adapted := {oldTerms with requestedTerms := .modified "Abweichende Angemessenheitsregel" .yes}
    good (onCutoff.timely foundation) ∧ bad (beyond.timely foundation) ∧ good (beyond.rejectionAvailable foundation) ∧
      good (inHearing.timely foundation) ∧ bad ({inHearing with warnings := ⟨some warning,.yes⟩}.atFirstHearing foundation) ∧
      good (continuation.demand hardship onCutoff) ∧ bad (oldTerms.demand hardship onCutoff) ∧
      good (adapted.demand hardship onCutoff) := by decide

theorem text_access_before_the_first_hearing_even_without_a_second_statement_is_timely :
    let text := objection (date 2031 4 3)
    let beforeHearing := {text with firstHearing := some {hearing with submittingDuringHearingIsEstablished := .no}}
    let afterHearing := {objection (date 2031 5 9 39700) with firstHearing := beforeHearing.firstHearing}
    good (beforeHearing.timely foundation) ∧ bad (beforeHearing.rejectionAvailable foundation) ∧
    bad (afterHearing.timely foundation) ∧ good (afterHearing.rejectionAvailable foundation) := by decide

theorem explicit_nonaccess_and_incomplete_evidence_do_not_have_the_same_effect :
    let base := {objection (date 2031 2 1 0) with warnings := ⟨some warning,.yes⟩}
    let missing := {base with objection.reached := .absent, objection.access := none}
    let unresolved := {base with objection.reached := .unknown, objection.access := none}
    let contradicted := {base with objection.reached := .absent}
    good (missing.warningGivenTimely foundation) ∧ good (missing.rejectionAvailable foundation) ∧
    openFinding (unresolved.rejectionAvailable foundation) ∧
    openFinding (contradicted.rejectionAvailable foundation) := by decide

theorem a_judgment_after_dispatch_but_before_objection_receipt_does_not_follow_it :
    let base := {objection (date 2031 1 23) with warnings := ⟨some warning,.yes⟩}
    let reach := date 2031 1 25 41400
    let dated := {base with objection.reached := .occurred reach}
    let p := {dated with objection.access := some (accepted base.objection.made leaseKey.landlord reach)}
    let proof (when : Moment) : ResidentialHardship.Judgment :=
      ⟨continuation,occur "Gerichtsurteil über Widerspruch P834-K2" when,.yes,.yes,.no⟩
    bad ((proof (date 2030 12 1)).applies hardship p) ∧ bad ((proof (date 2031 1 24)).applies hardship p) ∧
    openFinding ((proof reach).applies hardship p) ∧ good ((proof (date 2031 2 2)).applies hardship p) := by decide

private def firstTitle : ResidentialHardship.PriorContinuation :=
  ⟨{foundation.ref with notice := "Frühere Kündigung P834-K1"},
    occur "Früherer Härtevergleich" (date 2029 5 2),.agreement,.limited ends.day,.yes⟩
private def changes : ResidentialHardship.ChangedCircumstances :=
  ⟨firstTitle.original,firstTitle.instrument.name,"Aufnahme in eine geeignete andere Wohnung",
    occur "Unerwartet ausgebliebene Aufnahme geprüft" (date 2031 3 15),.no,.yes,.no⟩

theorem further_continuation_uses_relevant_circumstances_and_a_prior_judgment_for_indefinite_route :
    let indefiniteAgreement := {firstTitle with duration := .indefinite}
    let legalJudgment := {indefiniteAgreement with origin := .judgment}
    good (changes.furtherFixed firstTitle foundation) ∧
      bad ({changes with expectedDeterminingCircumstanceFailedToOccur := .no}.furtherFixed firstTitle foundation) ∧
      bad ({changes with instrument := "Ein anderes Urteil"}.furtherFixed firstTitle foundation) ∧
      bad (changes.indefinitePersists indefiniteAgreement foundation) ∧
      good (changes.indefinitePersists legalJudgment foundation) ∧
      good ({changes with materiallyChangedCircumstances := .yes}.mustReassessUnder574 legalJudgment foundation) := by decide

private def termEnd := date 2031 11 30
private def initialBasis : ResidentialFixedTerm.Purpose :=
  ⟨"Einzug N182",leaseKey.thing,"Nach Rückkehr aus einer befristeten beruflichen Abordnung zieht die Schwester ein",
    .personal "Lara Braun" (.family .yes) .yes,.yes⟩
private def independentBasis : ResidentialFixedTerm.Purpose :=
  ⟨"Sanierung N110",leaseKey.thing,"Tragwerk wird nach Mietablauf unabhängig vom späteren Wiedereinzug ausgetauscht",
    .works (.repair .yes) .yes .yes,.yes⟩
private def sendMessage (id sender receiver : String) (when : Moment) (given : Option Moment := none) :
    ResidentialFixedTerm.Message :=
  let letter := occur id (given.getD when)
  ⟨leaseKey,lease.formation.atTime,letter,sender,receiver,.occurred when,some (accepted letter receiver when)⟩
private def notify (purpose : ResidentialFixedTerm.Purpose) (when : Moment := formation) :
    ResidentialFixedTerm.Purpose × Record ResidentialFixedTerm.GroundNotification :=
  let letter := sendMessage ("Schriftliche Mitteilung " ++ purpose.id) leaseKey.landlord leaseKey.tenant when
  ⟨purpose,⟨some ⟨purpose.id,letter,signature,.yes⟩,.yes⟩⟩
private def scheduledLease : LeaseContext := {lease with period.endsBefore := some (tick (date 2031 12 1 0))}
private def fixed : ResidentialFixedTerm.Setup :=
  ⟨scope scheduledLease formation,assessed,.yes,termEnd.day,[notify initialBasis],.yes⟩
private def inquire (when : Moment) : ResidentialFixedTerm.Inquiry :=
  ⟨sendMessage "Anfrage zur Frist N182" leaseKey.tenant leaseKey.landlord when,initialBasis.id,.yes,calendar⟩
private def reply (when : Moment) : ResidentialFixedTerm.Reply :=
  ⟨"Anfrage zur Frist N182",initialBasis.id,sendMessage "Antwort zur Frist A37" leaseKey.landlord leaseKey.tenant when,.yes⟩
private def progress (s : ResidentialFixedTerm.SubsequentGround) : ResidentialFixedTerm.GroundProgress :=
  ⟨leaseKey,lease.formation.atTime,initialBasis.id,occur "Spätere Entwicklung zu Einzug N182" (date 2031 10 17),s,.yes⟩

private def specialFixed : ResidentialFixedTerm.NoticeReview :=
  let notice := termination scheduledLease "Kündigung gegen den Mietererben M15" (date 2031 7 31)
    (date 2031 8 1) (date 2031 10 31)
  ⟨notice,.qualified fixed,.heirOfTenant564 .yes,.yes⟩

theorem fixed_term_needs_a_narrow_written_ground_at_conclusion_and_same_ground_for_extensions :
    let timely := inquire (date 2031 8 1)
    let early := inquire (date 2031 7 31)
    let late := reply (date 2031 9 4)
    let disclosedLater := {fixed with purposes := [notify initialBasis (date 2019 7 13)]}
    let otherLegalGround := {progress (.permanentlyCeased .yes) with purpose := independentBasis.id}
    good fixed.qualified ∧ bad disclosedLater.qualified ∧ good disclosedLater.indefinite ∧
      good (timely.due fixed) ∧ bad (early.due fixed) ∧
      good ((reply (date 2031 9 1)).timely timely fixed) ∧ late.extensionDays timely fixed = some 3 ∧
      good ((progress (.permanentlyCeased .yes)).ceased fixed) ∧ bad (otherLegalGround.ceased fixed) ∧
      openFinding ((progress (.delayed (date 2032 1 6) .unknown)).delayed fixed) := by decide

theorem inquiry_with_a_prior_earlier_end_never_starts_the_reply_period :
    let ended := {scheduledLease with period.endsBefore := some (tick (date 2031 7 13 0))}
    let historicalOnly := {fixed with scope := scope ended formation}
    let afterEnd := inquire (date 2031 8 2)
    bad (afterEnd.due historicalOnly) ∧
      (reply (date 2031 9 7)).extensionDays afterEnd historicalOnly = none ∧
      (reply (date 2031 9 7)).extensionDays afterEnd fixed = some 5 := by decide

theorem all_first_valid_grounds_need_current_uncontradicted_assessments :
    let both := {fixed with purposes := [notify initialBasis,notify independentBasis]}
    let ceased := progress (.permanentlyCeased .yes)
    let ongoing := {progress .stillOnTime with purpose := independentBasis.id}
    let ended := {ongoing with status := .permanentlyCeased .yes}
    let foreign := {ended with lease := {leaseKey with contract := "Andere Miete"}}
    let later := progress (.delayed (date 2031 12 14) .yes)
    let laterSecond := {ongoing with status := .delayed (date 2032 1 7) .yes}
    let earlySecond := {ongoing with status := .delayed (date 2031 12 4) .yes}
    openFinding (ceased.ceased both) ∧ bad (ceased.ceased both [ongoing]) ∧
    good (ceased.ceased both [ended]) ∧ openFinding (ceased.ceased both [foreign]) ∧
    openFinding (ceased.ceased both [ended, ongoing]) ∧
    openFinding (ceased.ceased {fixed with recordsComplete := .unknown}) ∧
    later.extensionDays both [laterSecond] = some 13 ∧
    later.extensionDays both [earlySecond] = none := by decide

theorem special_fixed_term_notice_has_heir_exception_and_hardship_cap :
    let c : ResidentialHardship.Context := ⟨specialFixed.timing,.yes,.no⟩
    let h : ResidentialHardship.Review := ⟨c,⟨c.ref,leaseKey.tenant,.tenant,.replacementHousing .yes⟩,⟨c.ref,[],.yes,.yes⟩⟩
    let p := {objection (date 2031 8 5) with objection.ref := c.ref}
    let allowed := {continuation with ref := c.ref,requestedDuration := .limited termEnd.day}
    let ordinary := {specialFixed with route := .other "Außerordentliches Sonderkündigungsrecht"}
    good specialFixed.regular ∧ bad specialFixed.analogy ∧ good specialFixed.effective ∧ good ordinary.analogy ∧
      openFinding ordinary.effective ∧ good (specialFixed.withinCap h p allowed) ∧
      bad (specialFixed.withinCap h p {allowed with requestedDuration := .limited (date 2031 12 1).day}) ∧
      bad (specialFixed.withinCap h p {allowed with requestedDuration := .indefinite}) := by decide

private def job : ServiceHousing.ServiceRef := ⟨"Werkdienst J494","Lydia Lehmann","Betriebswerk HÖ2"⟩
private def link : ServiceHousing.LeaseConnection := ⟨leaseKey,lease.formation.atTime,job,.yes,.yes⟩
private def septemberCalendar : Calendar :=
  ⟨"Bremen",.yes,[⟨(date 2031 9 1).day,"Bremen",.no⟩,⟨(date 2031 9 2).day,"Bremen",.no⟩,
     ⟨(date 2031 9 3).day,"Bremen",.no⟩],.originalDay .yes⟩
private def serviceNotice (receives : Moment) (ends : Moment) : ServiceHousing.NoticeReview :=
  ⟨link,termination lease "Werkmietkündigung WM810" (date 2031 8 31) receives ends septemberCalendar,
    ⟨job,civil "Beendigter Werkdienst" (date 2031 8 28),.yes⟩,
    ⟨job,leaseKey.thing,"Werkdienst J589",some "Mona Körner",.yes⟩,.yes⟩
private def functional : ServiceHousing.WorkplaceUse :=
  ⟨job,leaseKey.thing,"Werkstätten am Lindenufer",.immediateLocal,.yes,.yes⟩

private def handover (when : Moment) : DeliveryHistory :=
  let item := civil "Rechtliche und tatsächliche Überlassung dieser Wohnung" when
  ⟨leaseKey,⟨leaseKey,leaseKey.thing,item.event,.yes⟩,item,.yes⟩

theorem employment_must_already_have_ended_or_be_linked_and_subsequent_need_must_be_for_another :
    let shorter := serviceNotice (date 2031 9 2) (date 2031 11 30)
    let functionalNotice := serviceNotice (date 2031 9 2) (date 2031 9 30)
    let recent := handover (date 2022 9 2)
    let workContinues := {shorter with serviceEnd.firstAfter := civil "Fortdauer bis zum vierten September" (date 2031 9 4)}
    good (shorter.shortOrdinary recent) ∧ bad (workContinues.shortOrdinary recent) ∧
      bad ({shorter with needed.nominatedWorker := some leaseKey.tenant}.shortOrdinary recent) ∧
      good (functionalNotice.sameMonth functional) ∧
      bad (functionalNotice.sameMonth {functional with successorNeedsThisHousingForSameReason := .no}) := by decide

theorem tenth_anniversary_discloses_both_time_bases_and_adjacent_days :
    let midnight := handover (date 2021 9 2 0)
    let onDay := serviceNotice (date 2031 9 2 46000) (date 2031 11 30)
    let before := serviceNotice (date 2031 9 1) (date 2031 11 30)
    let after := serviceNotice (date 2031 9 3) (date 2031 11 30)
    openFinding (onDay.shortOrdinary midnight) ∧ good (onDay.shortOrdinary midnight .event) ∧
    bad (onDay.shortOrdinary midnight .dayStart) ∧ good (before.underTen midnight) ∧
    bad (after.underTen midnight) ∧
    bad (onDay.underTen (handover (date 2021 9 2 19)) .dayStart) := by decide

private def departing (worker leftBecauseOfRecipient workerConduct : Evidence) : ServiceHousing.ExitCause :=
  ⟨job,occur "Beendigungsgrund des Dienstes" (date 2031 8 21),worker,leftBecauseOfRecipient,workerConduct⟩
private def connectedHousing : ServiceHousing.ServiceHousingFacts :=
  ⟨⟨job,"Unterkunft Am Hafen, Zimmer B53","Anlage zum Betriebseinsatz"⟩,
    civil "Überlassung Dienstwohnung D51" (date 2025 7 11),assessed,.yes,.yes⟩
private def housingEnds : ServiceHousing.HousingEnd :=
  ⟨connectedHousing.ref,occur "Beendigung der Wohnraumüberlassung D51" (date 2031 10 4),.yes,.no,.no,.yes⟩

theorem separate_service_recipient_and_conduct_conditions_bound_social_protection :
    let base : ServiceHousing.HardshipReview :=
      ⟨serviceNotice (date 2031 9 2) (date 2031 11 30),.another .yes,⟨none,.yes⟩,job.recipient,.yes⟩
    let workerLeftWithoutCause := {base with exitCause := ⟨some (departing .yes .no .no),.yes⟩}
    let workerLeftWithCause := {base with exitCause := ⟨some (departing .yes .yes .no),.yes⟩}
    let workerGaveCause := {base with exitCause := ⟨some (departing .no .no .yes),.yes⟩}
    good base.considerRecipient ∧ bad ({base with interestsAssessedFor := leaseKey.landlord}.considerRecipient) ∧
      good workerLeftWithoutCause.causedBar ∧ bad workerLeftWithCause.causedBar ∧ good workerGaveCause.causedBar := by decide

theorem actual_functional_notice_requires_the_substantive_ground_for_its_separate_hardship_bar :
    let notice := serviceNotice (date 2031 9 2) (date 2031 9 30)
    let ground := {firstReason with ref.notice := notice.timing.notice.made.name}
    let factual : LandlordReview := ⟨notice.timing,[ground],.yes,.no,.yes,.yes⟩
    let unfounded := {factual with bases := [{ground with details := .otherLegitimate "Geprüfter Betriebsbedarf" .no}]}
    let h : ServiceHousing.HardshipReview := ⟨notice,.shortened factual (.currentMonth functional),⟨none,.yes⟩,job.recipient,.yes⟩
    good h.functionalBar ∧ bad h.considerRecipient ∧
      bad ({h with basis := .shortened unfounded (.currentMonth functional)}.functionalBar) := by decide

theorem service_housing_is_not_a_separate_lease_and_family_furnishings_and_household_are_alternatives :
    let alone := {housingEnds with workerResidesWithLastingHousehold := .no}
    good (housingEnds.appliesLeaseRules connectedHousing) ∧ bad (alone.appliesLeaseRules connectedHousing) ∧
      good ({alone with workerFurnishedPredominantly := .yes}.appliesLeaseRules connectedHousing) ∧
      good ({alone with workerResidesWithFamily := .yes}.appliesLeaseRules connectedHousing) ∧
      bad ({housingEnds with endingConcernsHousingRelationship := .no}.appliesLeaseRules connectedHousing) ∧
      bad (housingEnds.appliesLeaseRules {connectedHousing with housingGrantedAsPartOfServiceRatherThanSeparateLease := .no}) := by decide

#print axioms hardships_turn_on_protected_people_absence_of_immediate_ground_and_admissible_landlord_reasons
#print axioms form_normal_deadline_first_hearing_and_continuation_conditions
#print axioms text_access_before_the_first_hearing_even_without_a_second_statement_is_timely
#print axioms explicit_nonaccess_and_incomplete_evidence_do_not_have_the_same_effect
#print axioms a_judgment_after_dispatch_but_before_objection_receipt_does_not_follow_it
#print axioms further_continuation_uses_relevant_circumstances_and_a_prior_judgment_for_indefinite_route
#print axioms fixed_term_needs_a_narrow_written_ground_at_conclusion_and_same_ground_for_extensions
#print axioms inquiry_with_a_prior_earlier_end_never_starts_the_reply_period
#print axioms all_first_valid_grounds_need_current_uncontradicted_assessments
#print axioms special_fixed_term_notice_has_heir_exception_and_hardship_cap
#print axioms employment_must_already_have_ended_or_be_linked_and_subsequent_need_must_be_for_another
#print axioms tenth_anniversary_discloses_both_time_bases_and_adjacent_days
#print axioms separate_service_recipient_and_conduct_conditions_bound_social_protection
#print axioms actual_functional_notice_requires_the_substantive_ground_for_its_separate_hardship_bar
#print axioms service_housing_is_not_a_separate_lease_and_family_furnishings_and_household_are_alternatives

end GermanLegalLean.Independent.RentalIndependentRetest
