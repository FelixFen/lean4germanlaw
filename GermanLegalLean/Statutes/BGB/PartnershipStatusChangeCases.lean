import GermanLegalLean.Statutes.BGB.PartnershipStatusChangeLiability

namespace GermanLegalLean.BGB.PartnershipStatusChangeCases

open PartnershipStatusChange PartnershipStatusChangeLiability
open PartnershipFormationAndSeat (Company Formation Location Ref Register Registration SeatReview)
open PartnershipRegistration (Disclosure Filing NaturalPartnerFields)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open MortgageEstablishmentAndScope (Money)
open Std.Time (PlainDate)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def day (n : Std.Time.Day.Ordinal) : PlainDate := PlainDate.ofYearMonthDayClip 2026 12 n
private def dayOf (e : Occurrence) (n : Std.Time.Day.Ordinal) : DatedAct := ⟨e.name,e.atTime,day n,.yes⟩

private def company (id : String) : Company :=
  let r : Ref := ⟨id, "Gesellschaftsvertrag G22"⟩
  let founding := event "Wirksamer Gesellschaftsvertrag G22" 10
  let c : Formation := ⟨r,founding,["Ada","Bela"],"Gemeinsames Unternehmen",9000,.yes,.yes,.yes⟩
  ⟨c,.found (some ⟨r,founding,.yes,.unknown,.yes,.no,.unknown⟩),.found none⟩

private def kind : Form → Register
  | .civil => .society
  | .professional => .partnership
  | _ => .commercial

private def plan (id : String) (previous : Form := .openCommercial) (future : Form := .civil)
    (sameCourt : Bool := false) : Matter :=
  let c := company id
  let oldCourt := "Amtsgericht Markt"
  let targetCourt := if sameCourt then oldCourt else "Amtsgericht Hafen"
  let old : Registration := ⟨c.formation.ref,kind previous,oldCourt,"Alt 45",event "Bisherige Eintragung Alt 45" 30,
    .yes,.found 119,.yes,.yes,.unknown⟩
  let filing : Filing := ⟨c.formation.ref,"Anmeldung A7",oldCourt,50,.found (some (event "Eingang beim Altregister" 50))⟩
  ⟨c,filing,old,previous,⟨kind future,targetCourt⟩,future,.yes,.yes,.unknown,.yes,.yes,.yes⟩

private def stage (m : Matter) (office : Office) (name : String) (time : Tick) : Stage :=
  ⟨m.key,office,event name time,.yes⟩

private def marker (m : Matter) : Marker :=
  let s := stage m m.key.origin "Statuswechselvermerk M4" 65
  ⟨s,m.continuingForm,.found (dayOf s.act 11),.yes,.unknown⟩

private def delivery (m : Matter) : Handover :=
  ⟨stage m m.key.origin "Gerichtliche Aktenabgabe A7" 76,(marker m).stage.act.name,m.destination,.yes,.yes,.unknown⟩

private def entry (m : Matter) (date : Std.Time.Day.Ordinal := 12) : NewEntry :=
  let record : Registration := ⟨m.company.formation.ref,m.destination.register,m.destination.court,"Neu 52",event "Tatsächliche Zieleintragung E6" 120,
    .yes,.found 9000,.yes,.yes,.unknown⟩
  ⟨m.key,record,m.continuingForm,.found (dayOf record.entered date),.found (some ⟨m.key.origin,"Markt-Handel Altname",m.old.number,.yes⟩),
    .yes,.unknown,.unknown⟩

private def successful (id : String) (previous : Form := .openCommercial) (future : Form := .civil)
    (date : Std.Time.Day.Ordinal := 12) (sameCourt : Bool := false) : Procedure :=
  let m := plan id previous future sameCourt
  ⟨m,.found (some (marker m)),.found (some (delivery m)),.found (some (entry m date)),.found none,.found none,.found none⟩

private def wrongCourt (p : Procedure) : Procedure :=
  {p with matter.filing.court := p.matter.destination.court}

private def onlyPending (p : Procedure) : Procedure := {p with entered := .found none}

private def afterFirstDay (p : Procedure) : Procedure :=
  let m := p.matter
  let close : SameDayClosure := ⟨m.key,(marker m).stage.act.name,day 11,event "Belegte Prüfung nach Ablauf des Eintragungstags" 115,.yes⟩
  {p with entered := .found none,closedSourceDay := .found (some close)}

private def earlyTarget (p : Procedure) : Procedure :=
  let original := entry p.matter
  let changedEvent := event original.registration.entered.name 73
  let changed := {original with registration.entered := changedEvent,day := .found (dayOf changedEvent 11)}
  {p with entered := .found (some changed)}

private def sameMarkerAsEntry (p : Procedure) : Procedure :=
  let original := entry p.matter
  let changedEvent := event (marker p.matter).stage.act.name 120
  let changed := {original with registration.entered := changedEvent,day := .found (dayOf changedEvent 12)}
  {p with entered := .found (some changed)}

private def sameReceiptAsEntry (p : Procedure) : Procedure :=
  let original := entry p.matter
  let changedEvent := event "Eingang beim Altregister" 120
  let changed := {original with registration.entered := changedEvent,day := .found (dayOf changedEvent 12)}
  {p with entered := .found (some changed)}

private def reassignNumber (p : Procedure) : Procedure :=
  let different := {entry p.matter with key.previousNumber := "Fremde Altakte 600"}
  {p with entered := .found (some different)}

private def rejection (m : Matter) (isFinal : Bool) : Rejection :=
  let finality : Datum (Option Occurrence) := if isFinal then .found (some (event "Rechtskraft der Ablehnung R8" 148)) else .found none
  ⟨stage m m.destination "Ablehnung des aktuellen Registerantrags R8" 107,finality,.yes,.unknown,.unknown,.unknown⟩

private def rejected (p : Procedure) (isFinal : Bool) : Procedure :=
  {p with entered := .found none, rejection := .found (some (rejection p.matter isFinal))}

private def withdrawing (p : Procedure) : Procedure :=
  let w : Withdrawal := ⟨stage p.matter p.matter.destination "Wirksame Rücknahme des Antrags A7" 109,.yes,.unknown⟩
  {p with entered := .found none,withdrawal := .found (some w)}

private def city : Location := ⟨"Hafenstadt",.germany⟩

private def details (p : Procedure) (assurance : Evidence := .no) : DetailsReview :=
  let m := p.matter
  let partner (full family : String) : PartnershipRegistration.PartnerRow :=
    ⟨full,.naturalPerson ⟨family,full,.found (PlainDate.ofYearMonthDayClip 1980 3 2),city,.yes⟩⟩
  let fields : Disclosure := ⟨m.key.company,m.filing.identity,.found "Fortgesetzte Markt eGbR",.found city,
    .found ⟨"Hafenstraße 1",city,.yes,.yes⟩,⟨m.key.company,m.filing.atTime,["Ada","Bela"],.yes⟩,
    [partner "Ada" "Alt",partner "Bela" "Breu"],[⟨"Ada","einzeln",.yes⟩,⟨"Bela","einzeln",.yes⟩],assurance⟩
  let seats : SeatReview := ⟨.found ⟨m.key.company,city,m.filing.atTime,.yes⟩,.found none,
    .notEntered m.key.company .society m.filing.atTime .yes⟩
  ⟨fields,seats,.yes,.reviewedAsReplacedByDisclosureOfPreviousRegistration .yes⟩

private def outgoingNotice (m : Matter) (label : String) (time : Tick) (trigger : Occurrence) : PartnershipStatusChange.Communication :=
  ⟨stage m m.destination label time,m.key.origin,trigger.name,.yes,.unknown⟩

private def later (p : Procedure) (destDay : Std.Time.Day.Ordinal := 12) : FollowUps :=
  let m := p.matter
  let n := entry m destDay
  let note := outgoingNotice m "Mitteilung des Eintragungstags an das Altgericht" 130 n.registration.entered
  let post : CompletionPosting := ⟨stage m m.key.origin "Ergänzung des Vollzugstags" 138,(marker m).stage.act.name,day destDay,.unknown⟩
  ⟨.found (some ⟨note,day destDay,n.registration.number⟩),.found none,.found (some post),.found none,.currentWording⟩

private def refusalFollowUps (p : Procedure) : FollowUps :=
  let m := p.matter
  let cause := event "Rechtskraft der Ablehnung R8" 148
  let note := outgoingNotice m "Mitteilung der rechtskräftigen Ablehnung" 150 cause
  let deletion : MarkerDeletion := ⟨⟨stage m m.key.origin "Löschung des Ausgangsvermerks" 160,m.key.origin,cause.name,.yes,.unknown⟩,
    (marker m).stage.act.name⟩
  {refusalNotice := .found (some note),deletion := .found (some deletion)}

private def withdrawalFollowUps (p : Procedure) : FollowUps :=
  let m := p.matter
  let deletion : MarkerDeletion := ⟨⟨stage m m.key.origin "Löschung nach Rücknahme" 130,m.key.origin,"Wirksame Rücknahme des Antrags A7",.yes,.unknown⟩,(marker m).stage.act.name⟩
  {deletion := .found (some deletion)}

private def earlyRepresentative := event "Rechtlich wirksamer Wechsel der Mitgliedschaft zur KG-Stellung" 115
private def limitedEntryEvent := event "Persönliche Eintragung als Kommanditist L5" 125

private def partnerReview (id : String) : PartnerReview :=
  let p := successful id .civil .limitedCommercial
  let key : PersonKey := ⟨p.matter.key,"Ada"⟩
  ⟨p,⟨key,earlyRepresentative,.yes,.yes,.yes⟩,
    ⟨key,⟨p.matter.key,p.matter.destination,limitedEntryEvent,.yes⟩,"Neu 52",.yes,.unknown,.unknown⟩⟩

private def assessed (id : String) (birth : Tick := 95) : Assessment :=
  let p := partnerReview id
  let ref : ClaimKey := ⟨p.entry.key,"Gläubigerin Clara","Gesellschaftsschuld S8"⟩
  let d : Debt := ⟨ref,event "Begründung von S8" birth,.ordinary,.yes,.unknown,.personallyLiableWithoutSeparatePublication .yes⟩
  let clock : Clock := ⟨ref,limitedEntryEvent.name,125,400,400,[],.yes,.yes⟩
  let written : Preservation := ⟨ref,.writtenAcknowledgment,event "Schriftliches Anerkenntnis der Forderung S8" 270,.yes⟩
  let r : DeadlineReview := ⟨.found none,.found ⟨ref,250,.yes⟩,.found clock,[written],.found ⟨ref,700,.yes⟩⟩
  let cap : LimitedExposure := ⟨ref,limitedEntryEvent.name,9000,⟨400,"EUR"⟩,⟨150,"EUR"⟩,⟨600,"EUR"⟩,.yes,.yes,.yes⟩
  ⟨p,d,r,.found (some ⟨p.entry.key,event "Geschäftsführung in der neuen KG" 201,.withinThisCompany,.yes⟩),.found (some cap)⟩

private def delayedDue (a : Assessment) : Assessment :=
  {a with period.dueDate := .found ⟨a.debt.key,400,.yes⟩}

private def afterInterruption (a : Assessment) : Assessment :=
  let updated : Clock := ⟨a.debt.key,limitedEntryEvent.name,125,400,475,[.proceedings204],.yes,.yes⟩
  {a with period.clock := .found updated}

private def priorKnowledge (a : Assessment) : Assessment :=
  let o := event "Clara weiß nachweislich vor dem Registertag vom rechtlich wirksamen Rollenwechsel" 116
  let correct : Clock := ⟨a.debt.key,o.name,116,380,380,[],.yes,.yes⟩
  {a with period.awareness := .found (some ⟨a.debt.key,o,.yes,.unknown,.yes⟩),period.clock := .found correct}

private def injury (a : Assessment) (time : Tick) : Assessment :=
  {a with debt.kind := .damages ⟨event "Kausale Pflichtverletzung" time,.yes,.yes,.unknown⟩}

private def contradictoryBreach (a : Assessment) : Assessment :=
  {a with debt.kind := .damages ⟨event a.debt.created.name 92,.yes,.yes,.unknown⟩}

private def contradictoryManagement (a : Assessment) : Assessment :=
  {a with management := .found (some ⟨a.partner.entry.key,event limitedEntryEvent.name 201,.withinThisCompany,.yes⟩)}

private def simultaneousWithUnknownAwareness (a : Assessment) : Assessment :=
  {a with partner.change.operativeTransition := limitedEntryEvent,period.awareness := .unknown}

private def sharedMarkerWithoutOrderedChange (a : Assessment) : Assessment :=
  let distinctChange := event "Getrennter Rollenwechsel mit derselben Zeitmarke" 125
  let p := {a.partner with change.operativeTransition := distinctChange,entry.afterMembershipChangeAtSharedTime := .yes}
  {a with partner := p,period.awareness := .unknown}

private def publicAct (a : Assessment) : Assessment :=
  let directive : Preservation := ⟨a.debt.key,.publicAssessment,event "Rechtlich geprüfter Verwaltungsakt" 230,.yes⟩
  {a with debt.kind := .publicLaw,period.protection := [directive]}

private def mark (guard : Guard) : Bool := guard.gaps.any (·.evidence == .disputed)

theorem filing_and_handover_are_separate_acts_at_the_identified_registers :
    let p := successful "proof-route"
    p.matter.filedAtOrigin.established = true ∧ p.markerOwed.established = true ∧ p.handedOver.established = true ∧
    (wrongCourt p).matter.filedAtOrigin.established false = true ∧ (wrongCourt p).markerOwed.established = false ∧
    ({p with handover := .found none}.handedOver.established false = true) ∧
    (successful "proof-one-court-two-registers" .openCommercial .civil 12 true).completed.established = true := by decide +kernel

theorem actual_target_and_not_the_marker_or_the_planned_entry_carries_completion :
    let p := successful "proof-completion"
    p.completionTime = some 120 ∧ (onlyPending p).completionTime = none ∧ (reassignNumber p).completionTime = none ∧
    (earlyTarget p).completionTime = none ∧ (earlyTarget p).mustNotifyEntry.established false = true ∧
    mark (sameMarkerAsEntry p).completed = true ∧
    (sameReceiptAsEntry p).completionTime = none ∧ mark (sameReceiptAsEntry p).completed = true := by decide +kernel

theorem separate_calendar_days_attach_the_warning_but_the_full_calendar_day_can_close_first :
    let p := successful "proof-calendar"
    let same := successful "proof-same-calendar" .openCommercial .civil 11
    p.warningOwed.established = true ∧ p.warningIncluded.established = true ∧ same.sameDay.established = true ∧
    same.warningOwed.established false = true ∧ (afterFirstDay p).warningOwed.established = true ∧
    (afterFirstDay p).completionTime = none ∧
    ((later same 11).mustPostCompletion same).established = true ∧
    ({later same 11 with postingReading := .dayAlreadyDocumented .yes}.mustPostCompletion same).established false = true := by decide +kernel

theorem final_rejection_or_effective_withdrawal_removes_exactly_the_same_marker :
    let p := successful "proof-rejection"
    let final := rejected p true
    let pending := rejected p false
    let w := withdrawing p
    final.removalAfterRejectionOwed.established = true ∧ ((refusalFollowUps final).deletedMarker final).established = true ∧
    pending.removalAfterRejectionOwed.established false = true ∧ w.removalAfterWithdrawalOwed.established = true ∧
    ((withdrawalFollowUps w).deletedMarker w).established = true := by decide +kernel

theorem incoming_data_do_not_require_accepting_a_contradictory_assurance :
    let p := successful "proof-details"
    let d := details p
    (d.disclosed p.matter).established = true ∧ (p.incomingStandard d).established = true ∧
    (p.incomingStandard {d with negativeAssuranceInThisProceeding := .unresolved}).established = false ∧
    mark (p.incomingStandard (details p .yes)) = true ∧
    ({p with handover := .found none}.incomingStandard d).established false = true := by decide +kernel

theorem old_register_identity_and_actual_success_or_rejection_control_the_communications :
    let p := successful "proof-notice"
    let no := rejected p true
    let notYet := rejected p false
    p.oldEntryDetailsIncluded.established = true ∧ ((later p).notifiedEntry p).established = true ∧
    ((later p 11).notifiedEntry p).established false = true ∧ ((later p).postedCompletion p).established = true ∧
    ((refusalFollowUps no).notifiedRefusal no).established = true ∧ ((refusalFollowUps notYet).notifiedRefusal notYet).established = false := by decide +kernel

theorem admitted_partnership_path_and_continuing_trade_use_distinct_hgb_assessments :
    let p := successful "proof-trade"
    let partnership := successful "proof-partnership" .civil .professional
    partnership.completed.established = true ∧
    ({partnership with matter.partnershipProfessionalEligibility := .unknown}.completed.established = false) ∧
    ({p with matter.noContinuingTradeWhenOriginExamined := .no}.markerOwed.established false = true) ∧
    ({p with matter.noContinuingTradeWithinSection1Abs2 := .no}.markerOwed.established = true) ∧
    ((({p with matter.noContinuingTradeWithinSection1Abs2 := .no} : Procedure).newEntry effectSource).established false = true) ∧
    ({rejected p true with matter.noContinuingTradeWithinSection1Abs2 := .no}.mustNotifyRefusal.established = true) := by decide +kernel

theorem personal_entry_deadline_and_independent_limited_partner_cap_stay_distinct :
    let a := assessed "proof-liability"
    a.applicable.established = true ∧ a.continuingPriorLiability.established = true ∧ a.includesManagement.established = true ∧
    (assessed "proof-new-debt" 129).applicable.established false = true ∧
    (delayedDue a).continuingPriorLiability.established false = true ∧
    (afterInterruption (delayedDue a)).continuingPriorLiability.established = true ∧
    ((delayedDue a).liabilityCap.map (·.units)) = some 250 := by decide +kernel

theorem prior_knowledge_damage_and_public_assessment_keep_their_own_scope :
    let a := assessed "proof-damage"
    (priorKnowledge a).continuingPriorLiability.established = true ∧
    ({priorKnowledge a with period.clock := a.period.clock}.continuingPriorLiability.established false = true) ∧
    (injury a 92).continuingPriorLiability.established = true ∧ (injury a 116).continuingPriorLiability.established false = true ∧
    (publicAct a).continuingPriorLiability.established = true ∧
    ({publicAct a with debt.kind := .ordinary}.continuingPriorLiability.established false = true) := by decide +kernel

theorem liability_requires_an_existing_company_and_coherent_causative_and_management_events :
    let a := assessed "proof-mismatched-events"
    let before := assessed "proof-before-formation" 8
    mark before.applicable = true ∧ before.continuingPriorLiability.established = false ∧
    mark (contradictoryBreach a).continuingPriorLiability = true ∧ (contradictoryBreach a).continuingPriorLiability.established = false ∧
    mark (contradictoryManagement a).includesManagement = true ∧ (contradictoryManagement a).includesManagement.established = false ∧
    (contradictoryManagement a).continuingPriorLiability.established = true := by decide +kernel

theorem bound_start_follows_the_single_actual_event_even_without_separate_knowledge_data :
    let a := assessed "proof-inseparable-knowledge"
    (simultaneousWithUnknownAwareness a).continuingPriorLiability.established = true ∧
    (sharedMarkerWithoutOrderedChange a).continuingPriorLiability.established = false ∧
    (sharedMarkerWithoutOrderedChange a).continuingPriorLiability.established false = false := by decide +kernel

private def emit (id subject outcome : String) (sources : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then time else none⟩

private def procedureFindings (p : Procedure) (d : DetailsReview) (f : FollowUps)
    (deviation : Option SpecificDeviation := none) : List (Branch String) :=
  let m := p.matter
  let subject := m.key.company.company ++ " · " ++ m.filing.identity ++ " · " ++ m.old.court ++ " · " ++ m.old.number ++ " · " ++ m.destination.court
  let start := some m.filing.atTime
  let markerTime := p.marker.value?.join.map (·.stage.act.atTime)
  let handoverTime := p.handover.value?.join.map (·.stage.act.atTime)
  let entryTime := p.entered.value?.join.map (·.registration.entered.atTime)
  let refusalTime := (p.rejection.value?.join.bind (·.final.value?.join)).map (·.atTime)
  let withdrawalTime := p.withdrawal.value?.join.map (·.stage.act.atTime)
  let filingCheck := Guard.all [m.incomingToSociety incomingFilingSource,m.filedAtOrigin]
  let markerCheck := Guard.all [m.incomingToSociety incomingMarkerSource,p.markerRecorded incomingMarkerSource]
  let handoverCheck := Guard.all [m.incomingToSociety incomingHandoverSource,p.handedOver incomingHandoverSource]
  let shown := p.completionTime
  [emit "707c-filing-with-originating-register" subject
    "Die konkret zugeordnete Anmeldung des identitätswahrenden Statuswechsels ist beim Ausgangsgericht eingegangen."
    [filingSource] m.filedAtOrigin start,
   emit "707c-origin-owes-marker-with-continuing-form" subject
    "Das Ausgangsgericht hat die Rechtsform der Fortsetzung als Statuswechselvermerk einzutragen."
    [markerSource] p.markerOwed start,
   emit "707c-origin-entered-marker-for-this-new-form" subject
    "Der zugeordnete Statuswechselvermerk nennt die konkrete Rechtsform der Fortsetzung."
    [markerSource] p.markerRecorded markerTime,
   emit "707c-warning-owed-when-dates-differ" subject
    "Der Ausgangsvermerk muss auf die verschobene Wirksamkeit mit dem Zielregistereintrag hinweisen."
    [warningSource] p.warningOwed markerTime,
   emit "707c-warning-of-conditional-effect-is-entered" subject
    "Der vorgeschriebene Hinweis auf die Wirksamkeit beim Zieleintrag ist tatsächlich vermerkt."
    [warningSource] p.warningIncluded markerTime,
   emit "707c-same-calendar-day-for-both-records" subject
    "Beide rechtlich zugeordneten Eintragungen erfolgen am selben Kalendertag."
    [warningSource] p.sameDay entryTime,
   emit "707c-status-change-effective-at-target-registration" subject
    (match shown with
    | some t => s!"Der Statuswechselvermerk entfaltet seine Wirkung beim tatsächlichen Zielregistereintrag bei t={t}."
    | none => "Die Wirkung des Vermerks setzt den zugeordneten tatsächlichen Zielregistereintrag voraus.")
    [effectSource] p.completed shown,
   emit "707c-authority-owes-transfer-after-marker" subject
    "Nach dem Statuswechselvermerk obliegt dem Ausgangsgericht die Aktenabgabe von Amts wegen."
    [handoverSource] p.handoverOwed markerTime,
   emit "707c-actual-transfer-of-the-same-file" subject
    "Das Ausgangsgericht hat diese Akte von Amts wegen an das für das Zielregister zuständige Gericht abgegeben."
    [handoverSource] p.handedOver handoverTime,
   emit "707c-origin-must-document-the-actual-execution-day" subject
    "Das Ausgangsgericht hat den Tag des vollzogenen Eintrags im anderen Register einzutragen."
    [postingSource] (f.mustPostCompletion p) shown,
   emit "707c-actual-execution-day-is-posted" subject
    "Im zugeordneten Ausgangsvermerk ist der tatsächliche Tag des Zielregistereintrags nachgetragen."
    [postingSource] (f.postedCompletion p) (f.posting.value?.join.map (·.stage.act.atTime)),
   emit "707c-delete-marker-after-final-refusal" subject
    "Die rechtskräftige Ablehnung löst die Löschung dieses Statuswechselvermerks von Amts wegen aus."
    [rejectionDeleteSource] p.removalAfterRejectionOwed refusalTime,
   emit "707c-delete-marker-after-withdrawal" subject
    "Die wirksame Rücknahme löst die Löschung dieses Statuswechselvermerks von Amts wegen aus."
    [withdrawalDeleteSource] p.removalAfterWithdrawalOwed withdrawalTime,
   emit "707c-the-identified-marker-was-deleted" subject
    "Die Löschung erfasst den zuvor eingetragenen konkreten Statuswechselvermerk."
    [rejectionDeleteSource,withdrawalDeleteSource] (f.deletedMarker p) (f.deletion.value?.join.map (·.record.stage.act.atTime)),
   emit "707c-incoming-application-via-the-old-register" subject
    "Bei der Aufnahme ins Gesellschaftsregister ist die Anmeldung des Statuswechsels zum anderen Register belegt."
    [incomingFilingSource] filingCheck start,
   emit "707c-incoming-marker-in-the-old-register" subject
    "Bei der Aufnahme ins Gesellschaftsregister ist der Statuswechselvermerk im bisherigen Register belegt."
    [incomingMarkerSource] markerCheck markerTime,
   emit "707c-incoming-actual-transfer-from-the-old-register" subject
    "Bei der Aufnahme ins Gesellschaftsregister ist die Abgabe durch das Amtsgericht des bisherigen Registers belegt."
    [incomingHandoverSource] handoverCheck handoverTime,
   emit "707c-incoming-public-filing-details" subject
    "Die zugeordnete Anmeldung enthält die nach § 707 Abs. 2 Nr. 1 bis 3 geprüften Angaben einschließlich der Vertretungsbefugnisse."
    [incomingDetailsSource] (d.disclosed m) start,
   emit "707c-incoming-negative-assurance-applicability" subject
    "Für diesen Statuswechsel ist der Umgang mit § 707 Abs. 2 Nr. 4 BGB bei feststehender Voreintragung geklärt."
    [incomingDetailsSource] (Guard.all [m.incomingToSociety incomingDetailsSource,d.assuranceAssessment m]) start,
   emit "707c-examined-incoming-procedural-standard" subject
    "Die geprüften Anforderungen des Eintragungswegs nach § 707c Abs. 3 BGB sind im gesetzlichen Regelfall erfüllt."
    [incomingFilingSource,incomingMarkerSource,incomingHandoverSource,incomingDetailsSource] (p.incomingStandard d) handoverTime,
   emit "707c-justified-exception-to-soll-procedure" subject
    "Eine genau zugeordnete Ausnahmekonstellation zu den geprüften Sollvoraussetzungen ist rechtlich festgestellt."
    [incomingHandoverSource] (deviation.elim (Guard.fact "Begründeter Ausnahmefall zu § 707c Abs. 3 Satz 1 BGB" .unknown [incomingHandoverSource])
      p.deviationNormallyOpen) (deviation.map (·.legalAct.atTime)),
   emit "707c-new-entry-identifies-origin-record" subject
    "Die Neueintragung enthält das tatsächliche Altgericht, die bisherige Firma oder den bisherigen Namen und die alte Registernummer."
    [originDetailsSource] p.oldEntryDetailsIncluded entryTime,
   emit "707c-destination-must-notify-actual-entry" subject
    "Das Zielgericht muss dem abgebenden Gericht Tag und Registernummer der tatsächlichen Eintragung mitteilen."
    [completionNoticeSource] p.mustNotifyEntry entryTime,
   emit "707c-destination-notified-the-entry-to-the-origin" subject
    "Die Mitteilung von Amts wegen nennt Tag und Registernummer der konkreten Eintragung."
    [completionNoticeSource] (f.notifiedEntry p) (f.successNotice.value?.join.map (·.message.stage.act.atTime)),
   emit "707c-destination-must-notify-final-refusal" subject
    "Die konkrete rechtskräftige Ablehnung hat das Zielgericht dem abgebenden Gericht von Amts wegen mitzuteilen."
    [rejectionNoticeSource] p.mustNotifyRefusal refusalTime,
   emit "707c-destination-notified-final-refusal" subject
    "Das Zielgericht hat dem abgebenden Gericht die bereits rechtskräftige Ablehnung mitgeteilt."
    [rejectionNoticeSource] (f.notifiedRefusal p) (f.refusalNotice.value?.join.map (·.stage.act.atTime))]

private def liabilityFindings (a : Assessment) : List (Branch String) :=
  let m := a.partner.procedure.matter
  let subject := m.key.company.company ++ " · " ++ a.debt.key.person.partner ++ " · " ++ a.debt.key.creditor ++ " · " ++ a.debt.key.obligation
  let entryTime := some a.partner.entry.stage.act.atTime
  let cap := a.liabilityCap
  [emit "707c-prior-liability-limitation-path-applies" subject
    "Für diese bei der persönlichen Eintragung als Kommanditist bereits begründete Verbindlichkeit gilt § 728b BGB entsprechend."
    [priorSource] a.applicable entryTime,
  emit "707c-prior-liability-continues-in-specified-extent" subject
    "Die Voraussetzungen für die fortbestehende persönliche Haftung für diese Altverbindlichkeit sind nach dem entsprechend angewandten § 728b BGB konkret erfüllt."
    [priorSource] a.continuingPriorLiability entryTime,
  emit "707c-valid-prior-liability-path-despite-management" subject
    "Die konkrete geschäftsführende Tätigkeit der Person lässt die Prüfung nach § 728b BGB zu."
    [managementSource,priorSource] a.includesManagement (a.management.value?.join.map (·.takesPlace.atTime)),
  emit "707c-standalone-limited-partner-capacity-persists" subject
    "Für Ansprüche gegen diese Person bleibt ihre Haftung als Kommanditist eigenständig zu beurteilen."
    [limitedSource] a.independentLimitedRole entryTime,
  emit "707c-standalone-limited-partner-cap" subject
    (cap.elim "Haftsumme, rechtlich anrechenbare Einlage und offener Forderungsbetrag sind für den konkreten Kommanditisten festzustellen."
      fun amount => s!"Die geprüfte Höchstgrenze aus der Kommanditistenrolle beträgt {amount.units} {amount.currencyUnit}.")
    [limitedSource]
    (Guard.all [a.independentLimitedRole,a.exposure.checked "Zugeordnete Prüfung der §§ 171, 172 HGB" [limitedSource]
      fun value => value.elim Guard.bottom (·.qualified a.debt a.partner)]) (some m.asOf)]

private def procedureCase (p : Procedure) (label : String) (d : DetailsReview := details p) (f : FollowUps := later p)
    (exception : Option SpecificDeviation := none) : PackageCase :=
  ⟨p.matter.key.company.company, label, procedureFindings p d f exception, some p.matter.asOf, [],
    ["Die Registerzeitpunkte sind im Fall geordnet. Konkrete Kalendertage und spezialgesetzliche Registerwirksamkeit sind jeweils belegt."]⟩

private def liabilityCase (a : Assessment) (label : String) : PackageCase :=
  let m := a.partner.procedure.matter
  ⟨m.key.company.company,label,liabilityFindings a,some m.asOf,[],
    ["Die Fristrechnung ist rechtlich datierte Fallprämisse. Haftungsgrund, Fristwahrung und der gesonderte Betrag der Kommanditistenhaftung sind getrennt geprüft."]⟩

def package : Package := ⟨"partnership-status-change","Registerrechtlicher Statuswechsel und Haftung des neuen Kommanditisten",[
  procedureCase (successful "V707c-handelsregister-gesellschaftsregister") "Dieselbe Gesellschaft wird vom Handelsregister zur GbR. Der erfolgte Tag und die Nummer stehen im neuen und alten Verfahren.",
  procedureCase (successful "V707c-gleiches-gericht-zwei-register" .openCommercial .civil 12 true) "Ein Gericht führt zwei Register. Die tatsächliche Aktenabgabe zwischen beiden Abteilungen ist belegt.",
  procedureCase (wrongCourt (successful "V707c-falsches-erstanmeldungsgericht")) "Der einzige Eingang der Anmeldung wurde beim Zielgericht festgestellt.",
  procedureCase (onlyPending (successful "V707c-vermerk-ohne-zielvollzug")) "Der alte Vermerk ist eingetragen. Die Akte belegt ausdrücklich keinen bestehenden Zielregistereintrag.",
  procedureCase (afterFirstDay (successful "V707c-vorlaufigkeit-bei-abgelaufenem-tag")) "Der Eintragungstag des Statuswechselvermerks ging nach vollständig geprüfter Registerakte ohne Zieleintrag vorüber.",
  procedureCase (earlyTarget (successful "V707c-vor-der-aktenabgabe")) "Die behauptete Zieleintragung ist trotz späterer tatsächlich bewirkter Aktenabgabe früher datiert.",
  procedureCase (sameMarkerAsEntry (successful "V707c-gleiche-kennung-verschiedene-registerereignisse")) "Die Akten nennen für zwei tatsächliche Registereintragungen dieselbe Ereigniskennung in verschiedener Zeit.",
  procedureCase (sameReceiptAsEntry (successful "V707c-gleiche-kennung-zwischen-anmeldung-und-ziel")) "Positiver Eingang der Anmeldung und spätere Zieleintragung benutzen in derselben Akte dieselbe Ereigniskennung.",
  procedureCase (reassignNumber (successful "V707c-nachweis-einer-fremden-altakte")) "Zur Zieleintragung gehört laut vorgelegter Urkunde eine andere Altregisternummer.",
  (let p := successful "V707c-taggleicher-vollzug-wortlaut" .openCommercial .civil 11
   procedureCase p "Beide Eintragungen am selben Kalendertag. Für die Pflicht zum Nachtrag wird der Wortlaut geprüft." (details p) (later p 11)),
  (let p := successful "V707c-taggleicher-vollzug-rechtsauffassung" .openCommercial .civil 11
   procedureCase p "Die abgeglichene Akte trägt für taggleiche Eintragungen die in der Gesetzesbegründung erläuterte Lesart." (details p)
     {later p 11 with postingReading := .dayAlreadyDocumented .yes,posting := .found none}),
  (let p := rejected (successful "V707c-ablehnung-ohne-rechtskraft") false
   procedureCase p "Eine Ablehnung liegt vor. Ihre Rechtskraft ist ausdrücklich noch nicht eingetreten." (details p) (refusalFollowUps p)),
  (let p := rejected (successful "V707c-rechtskraft-mitteilung-loeschung") true
   procedureCase p "Nach tatsächlicher Rechtskraft der Ablehnung folgen Mitteilung und Löschung des genau bezeichneten Vermerks." (details p) (refusalFollowUps p)),
  (let p := withdrawing (successful "V707c-ruecknahme-loeschung")
   procedureCase p "Die konkrete Anmeldung wurde wirksam zurückgenommen. Der alte Vermerk wurde deshalb gelöscht." (details p) (withdrawalFollowUps p)),
  (let p := successful "V707c-offene-versicherung-bei-voreintragung"
   procedureCase p "Die Angaben zu Personen, Gesellschaft und Vertretung sind vorhanden. Bei der widerspruchsfreien Handhabung von § 707 Abs. 2 Nr. 4 BGB bleibt eine Beurteilung offen."
     {details p with negativeAssuranceInThisProceeding := .unresolved}),
  (let p := successful "V707c-falsche-versicherung-streitig"
   procedureCase p "Die Anmeldung behauptet fehlende Voreintragung. Die bereits vorhandene Handelsregistereintragung steht positiv fest." (details p .yes)),
  (let p := successful "V707c-zielmitteilung-anderer-tag"
   procedureCase p "Das Zielgericht schickte eine Nachricht zur richtigen Nummer. Der mitgeteilte Tag stimmt mit dem tatsächlichen Eintragungstag nicht überein." (details p) (later p 11)),
  (let p := successful "V707c-weiterbetrieb-handelsgewerbe"
   procedureCase {p with matter.noContinuingTradeWhenOriginExamined := .no} "Das Handelsgewerbe besteht bei der Prüfung der Fortsetzung als GbR durch das Ausgangsgericht fort."),
  (let recorded := rejected (successful "V707c-rechtskraft-nach-erfasster-aktenabgabe") true
   let p := {recorded with matter.noContinuingTradeWithinSection1Abs2 := .no}
   procedureCase p "Das Ausgangsgericht hat Vermerk und Abgabe ausgeführt. Das Zielgericht lehnt später wegen eines Handelsgewerbes rechtskräftig ab."
     (details p) (refusalFollowUps p)),
  procedureCase (successful "V707c-ziel-partnerschaft" .civil .professional) "Berufsrechtliche Eignung und Voraussetzungen für die Fortsetzung als Partnerschaft sind festgestellt.",
  procedureCase (successful "V707c-partnerschaft-ins-gesellschaftsregister" .professional .civil) "Die bisher im Partnerschaftsregister geführte Gesellschaft wird mit zutreffend abgeglichener Vorakte als GbR fortgesetzt.",
  (let p := successful "V707c-belegte-ausnahme-vom-sollweg"
   let decision : SpecificDeviation := ⟨p.matter.key,event "Gerichtlich konkret bezeichnete Abweichung" 111,"Geprüfte Ausnahme zu genau dieser Aktenabgabe",.yes⟩
   procedureCase {p with handover := .found none} "Die gewöhnliche Aktenabgabe fehlt ausdrücklich. Die Daten geben eine getrennt rechtlich beurteilt zugelassene Ausnahme vor."
     (details p) (later p) (some decision)),
  liabilityCase (assessed "V707c-altschuld-5-jahre-und-geschaeftsfuehrung") "Die alte Gesellschaftsschuld ist vor der persönlichen KG-Eintragung begründet. Schriftliches Anerkenntnis, Frist und direkte Geschäftsführung der betroffenen Person sind bestätigt.",
  liabilityCase (assessed "V707c-spaetere-verbindlichkeit" 129) "Die Forderung entsteht erst nach der persönlichen Handelsregistereintragung. Die Höhe der gesonderten Kommanditistenhaftung ist prüfbar.",
  liabilityCase (delayedDue (assessed "V707c-faelligkeit-am-ausschlusstag")) "Die Forderung ist erst am ersten schon ausgeschlossenen Zeitpunkt fällig. Die gesonderte Kommanditistenhaftung bleibt prüfbar.",
  liabilityCase (afterInterruption (delayedDue (assessed "V707c-rechtlich-bestaetigte-fristanpassung"))) "Eine für die konkret geprüfte Frist rechtlich bestätigte Anpassung nach § 204 BGB erfasst genau die eingetragene Schuld.",
  liabilityCase (priorKnowledge (assessed "V707c-kenntnis-vor-der-persoenlichen-eintragung")) "Tatsächliche frühere Kenntnis von der wirksamen Änderung ist für genau diese Gläubigerin festgestellt.",
  liabilityCase (injury (assessed "V707c-fruehere-kausale-pflichtverletzung") 92) "Die für den Schadensersatz kausale Pflichtverletzung lag schon vor dem rechtlich bestimmten analogen Stichtag.",
  liabilityCase (injury (assessed "V707c-spaetere-kausale-pflichtverletzung") 116) "Der konkret kausale Pflichtverstoß liegt nach dem rechtlich bestimmten analogen Stichtag.",
  liabilityCase (assessed "V707c-schuld-vor-gruendung" 8) "Die angeblich von der Gesellschaft begründete Schuld ist früher als der nachgewiesene wirksame Gesellschaftsvertrag datiert.",
  liabilityCase (contradictoryBreach (assessed "V707c-dieselbe-kennung-pflichtverstoss-schuld")) "Kausaler Pflichtverstoß und Begründung der Schuld benutzen positiv belegt dieselbe Ereigniskennung bei zwei verschiedenen Zeiten.",
  liabilityCase (contradictoryManagement (assessed "V707c-gleiche-register-und-geschaeftsfuehrungskennung")) "Persönliche Eintragung und spätere Geschäftsführung benutzen dieselbe Ereigniskennung. Die Grundlage zur Prüfung der Altverbindlichkeit bleibt unabhängig belegt.",
  liabilityCase (simultaneousWithUnknownAwareness (assessed "V707c-ein-rollen-und-registerereignis")) "Rollenwechsel und persönliche Eintragung waren derselbe tatsächliche Vorgang. Konkrete Kenntnisdaten zum Gläubiger bleiben offen.",
  liabilityCase (publicAct (assessed "V707c-verwaltungsakt-fuer-oeffentliche-verbindlichkeit")) "Für eine konkrete öffentlich-rechtliche Verbindlichkeit ist ein Verwaltungsakt fristgerecht erlassen worden."
]⟩

end GermanLegalLean.BGB.PartnershipStatusChangeCases
