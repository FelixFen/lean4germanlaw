import GermanLegalLean.Statutes.BGB.BearerPresentationPeriods

namespace GermanLegalLean.BGB.BearerPeriodCases

open BearerDebtInstruments BearerPaperCancellation BearerPresentationPeriods BearerPaymentStay
open Deadlines (Date dateText)

private def date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month day
private def key : Key := ⟨"Original S164","Jasmin","Inhaberleistung S164"⟩
private def event (id : String) (time : Tick) : PerformanceBreach.Occurrence := ⟨id,time,.yes⟩
private def paper : Instrument := ⟨key,event "Ausstellung S164" 2,.handwrittenName .yes,.ordinary .yes,
  .money "EUR",.found 5,.yes,.yes,.yes,.yes⟩
private def circulated : Circulation := ⟨key,event "Begebung S164" 4,.withWill .yes,.yes,.unknown⟩
private def terms : DeadlineTerms := ⟨⟨key,⟨date 2026 1 10,.event⟩,.yes⟩,.bearerDebt .no .no,.yes,.standard .yes⟩
private def coupon : DeadlineTerms := {terms with kind := .interestCoupon}
private def days : PeriodHistory := ⟨key,"Lale",[],.yes,.yes,60⟩
private def frame : Review := {
  terms := terms
  circulation := circulated
  claimant := "Lale"
  ticksAtAssessment := 100
  assessmentCalendarDateMatchesTheEventHorizon := .yes
  presentations := ⟨none,.yes⟩
  presentationHistory := days
  limitationHistory := days
  asOf := date 2056 1 11
}
private def delivered := Submission.mk key "Lale" "Original zur Einlösung eingereicht" (date 2050 1 5)
  (.toIssuer key.issuer) .yes .yes
private def courtClaim := {delivered with act := "Gerichtliche Geltendmachung",kind := .judicial "Landgericht A" "R 100"}
private def changed : Alteration := ⟨key,"Fristbestimmung in S164",some ⟨date 2026 1 1,.dayStart⟩,some (.days 10),.yes⟩
private def short := {terms with variation := .altered changed}
private def withNoDeterminedDue := {short with due.theActualPromisedPerformanceBecameDueOnThisDate := .unknown,kind := .unknown}
private def onlyDifferentStart : DeadlineTerms := {short with
  variation := .altered {changed with duration := none}
  due.theActualPromisedPerformanceBecameDueOnThisDate := .unknown}
private def onlyDifferentDuration : DeadlineTerms := {short with
  variation := .altered {changed with start := none}
  due.theActualPromisedPerformanceBecameDueOnThisDate := .unknown}
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

private def appl : Application := ⟨key,"Verfahren S164","Lale","Amtsgericht A",event "Aufgebotsantrag S164" 5,
  .yes,.yes,.yes,.yes,.yes,.unknown⟩
private def order : PaymentBan := ⟨key,appl.proceeding,appl.court,appl.applicant,
  event "Antrag auf Sperre S164" 6,event "Wirksame Zahlungssperre S164" 8,key.issuer,.yes,.yes,.yes,.duringProceeding .unknown,.unknown⟩
private def ended : ProceduralConclusion := ⟨key,appl.proceeding,event "Verfahren S164 erledigt" 10,
  ⟨"Verfahren S164 erledigt",10,date 2026 1 8,.yes⟩,.yes⟩
private def ordinaryStay : StayReview := ⟨key,appl.applicant,appl,order,
  ⟨order.requested.name,order.requested.atTime,date 2026 1 3,.yes⟩,8,100,date 2026 1 13,
  some ended,none,none,none⟩
private def wrongCalendar : StayReview := {ordinaryStay with
  courtConclusion := some {ended with calendar.day := date 2026 1 2}}
private def preApplication : Application := {appl with submitted := ⟨"Kein späterer Einleitungsantrag",17,.no⟩}
private def preliminaryOrder : PaymentBan := {order with timing := .priorToProceeding .yes .unknown}
private def removed : PreliminaryWindow := {
  key := key, proceeding := appl.proceeding
  hindranceRemoved := event "Hindernis beseitigt" 20
  normalizedRemoval := ⟨"Hindernis beseitigt",20,date 2026 2 5,.yes⟩
  actuallyRemovedTheLegalHindrance := .yes
  correspondingRulesResolved := .yes
  fullFilingRecordThrough := some (date 2026 9 20)
}
private def earlyStay : StayReview :=
  {ordinaryStay with
    application := preApplication
    ban := preliminaryOrder
    courtConclusion := none
    preliminaryWindow := some removed
    asOf := date 2026 9 20
    noEarlierEndingBeforeDay := some (date 2026 9 20)}
private def filedInTime : Application := {preApplication with submitted := event "Rechtzeitiger Einleitungsantrag" 40}
private def filedDate : CalendarEvent := ⟨filedInTime.submitted.name,40,date 2026 7 22,.yes⟩
private def earlyStayWithFiling := {earlyStay with
  application := filedInTime
  preliminaryWindow := some {removed with firstFiling := some filedDate}}
private def endsBeforeOpening := {earlyStayWithFiling with
  courtConclusion := some {ended with
    disposition := event ended.disposition.name 70
    calendar := ⟨ended.disposition.name,70,date 2026 7 20,.yes⟩}}
private def earlyStayWithUnknownCalendar := {earlyStay with
  preliminaryWindow := some {removed with correspondingRulesResolved := .unknown}}
private def earlyStayWithAdjustedCalendar := {earlyStay with
  preliminaryWindow := some {removed with adjustedBoundary := .known (date 2026 9 7)}}

set_option maxRecDepth 55000
set_option maxHeartbeats 85000000

theorem ordinary_and_coupon_periods_have_different_lengths_and_different_origins :
    (frame.presentationEnd paper).2 = some (date 2056 1 11) ∧
    ({frame with terms := coupon}.presentationEnd paper).2 = some (date 2031 1 1) ∧
    ({frame with terms.kind := .profitShareCoupon}.presentationEnd paper).2 = some (date 2031 1 1) ∧
    ({frame with terms.kind := .annuityCoupon}.presentationEnd paper).2 = some (date 2031 1 1) ∧
    (frame.extinguished paper).established ∧
    ({frame with asOf := date 2056 1 10}.extinguished paper).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem a_complete_custom_clause_can_determine_both_components_and_a_partial_clause_needs_only_its_default :
    ({frame with terms := withNoDeterminedDue}.presentationEnd paper).2 = some (date 2026 1 11) ∧
    ({frame with terms := onlyDifferentStart}.presentationEnd paper).2 = some (date 2056 1 1) ∧
    ({frame with terms := onlyDifferentDuration}.presentationEnd paper).2 = none ∧
    (onlyDifferentStart.usesDefault paper .duration).established ∧
    (onlyDifferentStart.usesDefault paper .beginning).established false ∧
    openIssue ({frame with terms.variation := .unknown}.extinguished paper) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem timely_presentation_or_litigation_spares_the_claim_and_two_years_run_from_the_later_boundary :
    ({frame with presentations.candidate := some delivered}.extinguished paper).established false ∧
    ({frame with presentations.candidate := some courtClaim}.extinguished paper).established false ∧
    ({frame with presentations.candidate := some delivered}.expiredLimitation paper).2 = some (date 2058 1 11) ∧
    ({frame with presentations.candidate := some delivered,asOf := date 2058 1 11}.expiredLimitation paper).1.established ∧
    ({frame with presentations.candidate := some {delivered with date := date 2056 1 11}}.extinguished paper).established ∧
    openIssue ({frame with presentations := {}}.extinguished paper) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem the_stay_begins_at_the_application_and_only_its_relevant_scope_changes_the_presentation_period :
    (ordinaryStay.start paper).established ∧
    (ordinaryStay.asEpisode paper).start.outcome = .known (date 2026 1 3) ∧
    (ordinaryStay.procedureEnded paper).2 = some (date 2026 1 8) ∧
    ({frame with
      terms := short
      presentationHistory.episodes := [.paymentBan ordinaryStay]}.presentationEnd paper).2 = some (date 2026 1 16) ∧
    ({frame with
      terms := short
      presentationHistory.episodes := [.limitationOnly key "Lale" (ordinaryStay.asEpisode paper)]}.presentationEnd paper).2 =
      some (date 2026 1 11) ∧
    ({frame with
      terms := short
      claimant := "Anderer Antragsteller"
      presentationHistory := {days with
        claimant := "Anderer Antragsteller"
        episodes := [.paymentBan ordinaryStay]}}.presentationEnd paper).2 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem contradictory_calendar_dates_are_reported_without_confirming_an_end_or_running_the_clock :
    openIssue (wrongCalendar.procedureEnded paper).1 ∧
    ((wrongCalendar.procedureEnded paper).1.gaps true).any (·.evidence == .disputed) ∧
    (wrongCalendar.asEpisode paper).closing.boundary = .disputed ∧
    (endsBeforeOpening.asEpisode paper).closing.boundary = .disputed ∧
    ({frame with
      terms := short
      presentationHistory.episodes := [.paymentBan wrongCalendar]}.presentationEnd paper).2 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem intra_period_suspend_time_is_applied_to_the_limitation_clock_only_when_it_reaches_that_clock :
    let base := CalendarBase.create ⟨date 2026 1 1,.dayStart⟩ (.days 10)
    (base.bind (fun value => ({days with episodes := [.paymentBan ordinaryStay]}.afterLast paper "Lale"
      value .limitation limitationSource frame.ticksAtAssessment frame.asOf).2)) = some (date 2026 1 16) := by
  decide +kernel

theorem a_later_review_of_the_payment_ban_needs_a_separate_earlier_record :
    let examined := {frame with
      terms := short
      asOf := date 2026 1 12
      presentationHistory.episodes := [RelatedEpisode.paymentBan ordinaryStay]}
    (examined.presentationEnd paper).2 = none ∧ openIssue (examined.presentationEnd paper).1 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem the_preliminary_stay_ends_after_six_months_only_with_no_timely_filing_and_the_corresponding_rules :
    (earlyStay.preliminaryEnded paper).2 = some (date 2026 8 6) ∧
    (earlyStay.asEpisode paper).closing.boundary = .known (date 2026 8 6) ∧
    (earlyStayWithFiling.preliminaryEnded paper).1.established false ∧
    openIssue (earlyStayWithUnknownCalendar.preliminaryEnded paper).1 ∧
    (earlyStayWithAdjustedCalendar.preliminaryEnded paper).2 = some (date 2026 9 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private def prefixId := "bearer-period-"
private def finding (name source text : String) (g : Guard) : Branch String :=
  ⟨prefixId ++ name,[source],key.promise,text,g,none⟩
private def calendarText (caption : String) (day : Option Date) : String :=
  day.elim (caption ++ " bleibt offen.") (fun value => caption ++ " ist der " ++ dateText value ++ ".")

private def periodCase (id story : String) (r : Review := frame) : PackageCase :=
  let (computed,stop) := r.presentationEnd paper
  let (limitation,ends) := r.expiredLimitation paper
  let court := match r.presentations.candidate,stop with
    | some p,some date => match p.kind with
      | .judicial .. => p.timely paper r.asOf date
      | _ => .bottom
    | _,_ => SuretyAgreement.gap courtSource "Beleg für eine gesonderte rechtzeitige gerichtliche Geltendmachung"
  ⟨prefixId ++ id,story,[
    finding "presentation-end" expirySource (calendarText "Der erste Kalendertag nach der Vorlegungsfrist" stop) computed,
    finding "expired" expirySource "Der Anspruch ist mangels rechtzeitiger Geltendmachung erloschen." (r.extinguished paper),
    finding "limited" limitationSource
      (calendarText "Der erste Kalendertag nach Ablauf der Verjährungsfrist bei rechtzeitiger Geltendmachung" ends) limitation,
    finding "judicial" courtSource "Die rechtzeitige gerichtliche Geltendmachung steht der Vorlage gleich." court,
    finding "coupon-length" couponSource "Für den bezeichneten Schein gilt die vierjährige gesetzliche Vorlegungsfrist."
      (.all [r.terms.isCoupon paper,r.terms.usesDefault paper .duration]),
    finding "coupon-start" yearEndSource "Die gesetzliche Frist des Scheins knüpft an den Schluss seines Fälligkeitsjahrs an."
      (.all [r.terms.isCoupon paper,r.terms.due.establishedFor key,r.terms.usesDefault paper .beginning]),
    finding "different-period" modifiedSource "Eine wirksame Bestimmung der konkreten Urkunde ändert Beginn oder Dauer."
      (r.terms.variation.departure paper)
  ],some r.ticksAtAssessment,[],[]⟩

private def stayCase (id story : String) (r : StayReview := ordinaryStay) : PackageCase :=
  let (ended,due) := r.procedureEnded paper
  let (preliminary,shortDate) := r.preliminaryEnded paper
  let (correspondingRules,time) := match r.ban.timing,r.preliminaryWindow with
    | .duringProceeding _,_ => (Guard.bottom,none)
    | .priorToProceeding ..,some p =>
      let (calendar,limit) := p.calendarBoundary paper r.application r.asOfTick
      let confirmed := Guard.all [r.start paper,calendar]
      (confirmed,if confirmed.established then limit else none)
    | .priorToProceeding ..,none =>
      (.all [r.start paper,SuretyAgreement.gap timingSource
        "Konkret anwendbares Sechsmonatsfenster und mögliche weitere Fristeinflüsse"],none)
  ⟨prefixId ++ id,story,[
    finding "stay" pauseSource "Für den bezeichneten Antragsteller hat die gerichtliche Zahlungssperre ihren Hemmungsabschnitt ausgelöst."
      (r.start paper),
    finding "stay-start" requestSource (calendarText "Aktenkundiger Anfang der Hemmung" (some r.requestedDate.day)) (r.start paper),
    finding "stay-end-proceeding" dispositionSource (calendarText "Das belegte Ende wegen Erledigung des Verfahrens" due) ended,
    finding "stay-end-window" preliminarySource (calendarText "Das belegte Ende wegen abgelaufener Einleitungsfrist" shortDate) preliminary,
    finding "related-timing" timingSource (calendarText "Nach dem Hinderniswegfall rechtlich berechnete Fristgrenze" time) correspondingRules
  ],some r.asOfTick,[],[]⟩

def package : Package := ⟨"bearer-presentation-and-stay","Vorlegungsfrist und Zahlungssperre nach §§ 801–802 BGB",[
  periodCase "ordinary-expiry" "Die 30-jährige Vorlegungsfrist ist abgelaufen. Die vollständige Akte schließt vorherige Geltendmachung aus.",
  periodCase "still-in-time" "Der Stichtag liegt am letzten Vorlegungstag." {frame with asOf := date 2056 1 10},
  periodCase "unknown-docket" "Die Frist endet. Ob rechtzeitig vorgelegt oder geklagt wurde, ist nicht vollständig ermittelt."
    {frame with presentations := {}},
  periodCase "physical-presentation" "Die Urkunde wurde dem Aussteller zur Einlösung vorgelegt. Die Frist für die Verjährung knüpft erst an das Ende der Vorlegungsfrist an."
    {frame with presentations.candidate := some delivered,asOf := date 2058 1 11},
  periodCase "judicial-assertion" "Rechtzeitig wird der durch die Urkunde bezeichnete Anspruch gerichtlich geltend gemacht."
    {frame with presentations.candidate := some courtClaim},
  periodCase "coupon-year-end" "Der Zinsschein wird im Januar fällig. Die vierjährige gesetzliche Frist knüpft an den Jahresschluss an."
    {frame with terms := coupon},
  periodCase "amended-duration-and-beginning" "Die Urkunde bestimmt Beginn und Dauer der Frist wirksam. Die sonst maßgebliche Fälligkeitsangabe bleibt offen."
    {frame with terms := withNoDeterminedDue},
  periodCase "paused-presentation-clock" "Eine tatsächliche Sperre hemmt die wirksam auf zehn Tage festgelegte Frist. Der gezählte Zeitraum verlängert sich um fünf Tage."
    {frame with terms := short,presentationHistory.episodes := [.paymentBan ordinaryStay],asOf := date 2026 1 15},
  periodCase "unrelated-suspension" "Eine auf die Verjährung beschränkte Aussetzung verändert das Ende der Vorlegungsfrist nicht."
    {frame with terms := short,presentationHistory.episodes := [.limitationOnly key "Lale" (ordinaryStay.asEpisode paper)]},
  periodCase "later-evidence-file" "Die Gerichtsakte zur Zahlungssperre wurde für einen späteren Zeithorizont geprüft. Der frühere Aktenstand fehlt."
    {frame with terms := short,asOf := date 2026 1 12,presentationHistory.episodes := [.paymentBan ordinaryStay]},
  stayCase "closed-proceeding" "Die Sperre ist gerichtlich erlassen. Der Hemmungsbeginn liegt beim eigenen Sperrantrag. Das Aufgebotsverfahren ist nachweislich erledigt.",
  stayCase "no-court-order" "Der Antrag ist gestellt, ein gerichtlicher Erlass ist ausdrücklich verneint."
    {ordinaryStay with ban.actualOrderForThisBearerPaper := .no},
  stayCase "contradictory-closure" "Die Angaben zum Ende des Verfahrens widersprechen sich. Nach dem Verfahrensablauf liegt das Ende nach dem Sperrantrag, nach dem angegebenen Kalendertag davor."
    wrongCalendar,
  stayCase "closure-before-proceeding" "Die bestätigten Kalendertage setzen die gerichtliche Erledigung vor die Einleitung dieses Aufgebotsverfahrens."
    endsBeforeOpening,
  stayCase "preliminary-not-filed" "Die vorläufige Sperre wurde vor dem Aufgebot verfügt. Nach Wegfall des Hindernisses laufen sechs Monate ohne rechtzeitige Einleitung ab." earlyStay,
  stayCase "preliminary-filed-timely" "Nach der Voranordnung wurde das Aufgebot innerhalb des maßgeblichen Fensters beantragt."
    earlyStayWithFiling,
  stayCase "preliminary-window-open" "Eine mögliche Veränderung der Sechsmonatsfrist nach entsprechender Anwendung der gesetzlichen Vorschriften ist noch offen."
    earlyStayWithUnknownCalendar
]⟩

end GermanLegalLean.BGB.BearerPeriodCases
