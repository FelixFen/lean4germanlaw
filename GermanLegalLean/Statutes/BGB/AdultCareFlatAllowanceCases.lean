import GermanLegalLean.Statutes.BGB.AdultCareFlatAllowance

namespace GermanLegalLean.BGB.AdultCareFlatAllowanceCases

open AdultCareFlatAllowance
open AdultCareAppointment
open AdultCareRemuneration (PaymentReview)
open AdultCareTermination (CareReview)
open AdultCareJudicialOversight (OfficeKey)
open AdultCareExpenseDeadlines (CalendarEvent FilingCalendar JudicialFiling)
open AdultCareApprovalProcedure (CaseFile)
open KinshipAndParentage (Event)
open Std.Time

namespace Examples

private def context : CaseRef := ⟨"XVII 429","Hedi Falk",600⟩
private def court := "Betreuungsgericht Lindenfeld"
private def firstHolder := "Ole Kröger"
private def otherHolder := "Mina Falk"
private def care : CareReview := ⟨context,court,"Betreuung F46",.yes⟩

private def event (id actor recipient subject : String) (atTime : Tick) : CaseEvent :=
  ⟨context.docket,context.person,id,actor,recipient,subject,Event.known atTime,.yes⟩

private def date (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip year month day

private def office (person orderName task : String) : Scope.Facts :=
  let atOffice := {context with asOf := 80}
  let ordered : CourtOrder := {
    context := atOffice
    court
    reference := orderName
    holder := person
    issued := event ("Erlass " ++ orderName) court "Gerichtsakte" orderName 12
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (event ("Bekanntgabe " ++ orderName) court person orderName 24) }
  ⟨ordered,[⟨.ordinary task,.yes,.no⟩],.yes,
    .ordinary ⟨{atOffice with asOf := 12},court,orderName,ordered.issued.eventId,some 48,.yes⟩,.yes⟩

private def payment (person orderName task : String) : PaymentReview :=
  let scope := office person orderName task
  ⟨care,scope,task,.documented ⟨care.key,OfficeKey.of scope,80,.volunteer,.yes⟩ .yes⟩

private def year (p : PaymentReview) : CareYear :=
  let o := p.office.order
  { payment := p
    appointment := ⟨event ("Bekanntgabe " ++ o.reference) court o.holder o.reference 24,date 2026 4 13,.yes⟩
    afterCompletedYears := 0
    ending := .completed .yes
    assessedDay := date 2028 7 12
    assessingDateProved := .yes
    currentVersionAppliesToClaim := .yes }

private def first : AllowanceReview :=
  ⟨year (payment firstHolder "Bestellung F12" "Vermögenssorge"),"Pauschalposition 2027 P12",.regular,.yes⟩

private def other : AllowanceReview :=
  ⟨year (payment otherHolder "Bestellung F13" "Gesundheitssorge"),"Pauschalposition 2027 P13",.regular,.yes⟩

private def otherVersion : AllowanceReview := {first with year.currentVersionAppliesToClaim := .unknown}
private def compensated : AllowanceReview := {first with noRemunerationForThisCare := .no}
private def beforeAnniversary : AllowanceReview := {first with year.assessedDay := date 2027 4 12}

private def closesEarly : AllowanceReview :=
  let ending := event "Wirksames Amtsende F12" court firstHolder first.year.payment.office.order.reference 100
  {first with year.ending := .earlyOfficeEnd ⟨ending,date 2026 6 16,.yes⟩}

private def closesOnFirstDay : AllowanceReview :=
  let ending := event "Wirksames Amtsende am Bestelltag" court firstHolder first.year.payment.office.order.reference 30
  {first with year.ending := .earlyOfficeEnd ⟨ending,date 2026 4 13,.yes⟩}

private def repeatedEndIdentity : AllowanceReview :=
  let reused := {first.year.appointment.event with event := Event.known 100}
  {first with year.ending := .earlyOfficeEnd ⟨reused,date 2026 6 16,.yes⟩}

private def secondYear : AllowanceReview :=
  {first with
    claim := "Pauschalposition 2028 P12"
    year := {first.year with afterCompletedYears := 1, assessedDay := date 2029 7 12}}

private def anniversaryEndOpen : AllowanceReview :=
  let ending := event "Wirksames Amtsende am Jahrestag F12" court firstHolder first.year.payment.office.order.reference 131
  {secondYear with year.ending := .earlyOfficeEnd ⟨ending,date 2027 4 13,.yes⟩}

private def cutoff (r : AllowanceReview) (completedYears : Nat) (atTime : Tick)
    (followingDay : Bool := false) : CaseFile AnniversaryBoundary :=
  .documented ⟨OfficeKey.of r.year.payment.office,r.year.appointment.event.eventId,completedYears,atTime,followingDay⟩ .yes

private def firstClosing := cutoff first 1 180

private def onFirstAnniversary (atTime : Tick) (boundary : CaseFile AnniversaryBoundary := firstClosing) : AllowanceReview :=
  {first with year := {first.year with
    assessedDay := date 2027 4 13
    payment.care.context.asOf := atTime
    closingBoundary := boundary}}

private def endingBeforeCutoff : AllowanceReview :=
  let ending := event "Wirksames Amtsende am Morgen des Jahrestags" court firstHolder
    first.year.payment.office.order.reference 131
  {first with year := {first.year with
    ending := .earlyOfficeEnd ⟨ending,date 2027 4 13,.yes⟩
    closingBoundary := firstClosing}}

private def endingAfterCutoff (when : Tick := 191) : AllowanceReview :=
  let ending := event "Wirksames Amtsende am Abend des Jahrestags" court firstHolder
    first.year.payment.office.order.reference when
  {secondYear with year := {secondYear.year with
    ending := .earlyOfficeEnd ⟨ending,date 2027 4 13,.yes⟩
    openingBoundary := firstClosing}}

private def lastDayOfYear : AllowanceReview := {first with year.appointment.day := date 2026 12 31}

private def substitutePosition : AllowanceReview :=
  ⟨year (payment "Lina Costa" "Verhinderungsbestellung F14" "Betreuung im Verhinderungsfall"),
    "Pauschalposition F14",.unknown,.yes⟩

private def duty (part divisor : Nat) : PartOfYear :=
  ⟨substitutePosition.key,0,⟨event "Tatsächliche Verhinderungstätigkeit F14" "Lina Costa" context.person
    substitutePosition.claim 73,date 2026 8 11,.yes⟩,part,divisor,.yes⟩

private def substitute (activity : CaseFile PartOfYear) : AllowanceReview :=
  {substitutePosition with role := .preventionCaretaker .yes activity}

private def emptyCredits : CreditReview := ⟨[],.yes⟩

private def received (id : String) (kind : ReceiptType) (cents : Nat) (when : Tick) : PriorReceipt :=
  ⟨first.key,cents,⟨event id context.person firstHolder first.claim when,date 2027 5 21,.yes⟩,kind,.yes,0⟩

private def previousAdvance := received "Eingegangener Vorschuss V31" .advance 2500 156
private def previousRecovery := received "Eingegangener Ersatz E33" .reimbursement 9000 157

private def previousCredits : CreditReview := ⟨[previousAdvance,previousRecovery],.yes⟩

private def localCalendar : FilingCalendar := ⟨"Lindenfeld",
  [⟨date 2028 6 30,"Lindenfeld",.no⟩,⟨date 2029 7 2,"Lindenfeld",.no⟩],.yes⟩

private def q (r : AllowanceReview := first) (credits : CreditReview := emptyCredits) : ClaimReview :=
  ⟨r,localCalendar,[],[],.yes,credits⟩

private def filing (r : AllowanceReview) (identity : String) (day : Deadlines.Date) (when : Tick)
    (route : AdultCareExpenseDeadlines.FilingRoute := .careCourt) (recipient : String := court) : JudicialFiling :=
  ⟨r.key,⟨event identity r.year.payment.office.order.holder recipient r.claim when,day,.yes⟩,
    route,.yes,.unknown,.yes⟩

private def onLastDay := filing first "Eingang am letzten Tag" (date 2028 6 30) 425
private def withAppointmentId := {onLastDay with received.event.eventId := first.year.appointment.event.eventId}
private def earlierClock := {onLastDay with received.event.event := Event.known 21}
private def late := filing first "Eingang nach letztem Tag" (date 2028 7 4) 435
private def suit := filing first "Klageschrift S16" (date 2028 6 20) 415
  (.civilAgainstResident "Amtsgericht Lindenfeld, Zivilabteilung" .yes) "Amtsgericht Lindenfeld, Zivilabteilung"

private def yearlyReport : ReportApplication :=
  ⟨filing first "Früherer ausdrücklicher Antrag A71" (date 2027 5 3) 151,0,.yes,
    ⟨event "Jahresbericht R81" firstHolder court secondYear.claim 352,date 2028 9 5,.yes⟩,
    .yes,.absentAfterReview⟩

private def waiver : CalendarEvent :=
  ⟨event "Ausdrücklicher Verzicht V91" firstHolder court secondYear.claim 334,date 2028 8 14,.yes⟩

private def waived := {yearlyReport with expressWaiver := .documented waiver .yes}

private def onlyReport (result : ReportApplication) : ClaimReview := {(q secondYear) with reports := [result]}

private def reportWithPrematureFirstClaim : ReportApplication :=
  let firstClaim := filing first "Angeblicher Erstantrag vor der Bestellung" (date 2026 4 10) 8
  {yearlyReport with earlierClaim := firstClaim}

private def filingBeforeCutoff : ClaimReview :=
  let review := {first with year.closingBoundary := firstClosing}
  {(q review) with explicit := [filing review "Eingang am Morgen des Jahrestags" (date 2027 4 13) 140]}

private def opened (g : Guard) : Bool := !g.established && !g.established false
private def no (g : Guard) : Bool := g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 12000

theorem annual_rate_and_maturity_are_distinct_from_eligibility_and_other_appointments :
    annualCents = 45000 ∧
    first.eligible.established ∧ beforeAnniversary.eligible.established ∧
    no beforeAnniversary.due ∧ beforeAnniversary.grossCents = none ∧
    first.grossCents = some 45000 ∧
    (first.key != other.key) ∧ (first.year.payment.care.key == other.year.payment.care.key) ∧
    other.grossCents = some 45000 ∧
    no compensated.eligible ∧ opened otherVersion.eligible := by decide +kernel

theorem partial_year_counts_started_months_from_the_appointment_and_exposes_the_anniversary_boundary :
    closesEarly.year.endingDue.established ∧
    closesEarly.year.dueSpan = some (date 2026 6 16,3) ∧
    closesEarly.grossCents = some 11250 ∧
    closesOnFirstDay.year.dueSpan = some (date 2026 4 13,1) ∧ closesOnFirstDay.grossCents = some 3750 ∧
    opened repeatedEndIdentity.due ∧ disputed repeatedEndIdentity.due ∧
    opened anniversaryEndOpen.due ∧ anniversaryEndOpen.grossCents = none := by decide +kernel

theorem the_same_anniversary_day_is_resolved_by_the_legally_matched_boundary :
    let morning := onFirstAnniversary 131
    let cutoffReached := onFirstAnniversary 180
    let unknownCutoff := onFirstAnniversary 131 .unknown
    let wrongOffice := onFirstAnniversary 131 (cutoff other 1 180)
    let inconsistent := {morning with year.assessedDay := date 2027 4 14}
    morning.eligible.established ∧ no morning.due ∧
    cutoffReached.year.ordinaryDue.established ∧ cutoffReached.grossCents = some 45000 ∧
    opened unknownCutoff.due ∧ opened wrongOffice.due ∧
    opened inconsistent.due ∧ disputed inconsistent.due := by decide +kernel

theorem early_end_on_the_anniversary_preserves_the_months_of_the_proven_period :
    endingBeforeCutoff.year.endingDue.established ∧
    endingBeforeCutoff.year.dueSpan = some (date 2027 4 13,12) ∧ endingBeforeCutoff.grossCents = some 45000 ∧
    (endingAfterCutoff 191).year.endingDue.established ∧
    (endingAfterCutoff 191).year.dueSpan = some (date 2027 4 13,1) ∧ (endingAfterCutoff 191).grossCents = some 3750 ∧
    opened (endingAfterCutoff 180).due := by decide +kernel

theorem actual_substitution_changes_the_base_and_no_cent_rounding_is_inferred :
    let qualified := substitute (.documented (duty 1 4) .yes)
    let nonIntegral := substitute (.documented (duty 1 7) .yes)
    let wrongCycle := substitute (.documented {duty 1 4 with checkedForCycle := 1} .yes)
    let beforeOffice := substitute (.documented {duty 1 4 with actualWork.event.event := Event.known 22} .yes)
    qualified.due.established ∧ qualified.grossCents = some 11250 ∧
    no (substitute .absentAfterReview).eligible ∧ opened (substitute .unknown).eligible ∧
    opened wrongCycle.eligible ∧ opened beforeOffice.eligible ∧ disputed beforeOffice.eligible ∧
    nonIntegral.due.established ∧ nonIntegral.grossCents = none := by decide +kernel

theorem credited_expenses_require_established_payment_and_the_same_period :
    let duplicate := {previousCredits with receipts := [previousAdvance,previousAdvance]}
    let wrongPeriod := {previousCredits with receipts := [{previousRecovery with checkedForCycle := 1}]}
    let outstandingBalanceOpen := {previousCredits with inventoryComplete := .unknown}
    first.netCents previousCredits = some 33500 ∧
    first.netCents emptyCredits = some 45000 ∧
    first.netCents {previousCredits with receipts := [{previousRecovery with amountCents := 50000}]} = some 0 ∧
    first.netCents outstandingBalanceOpen = none ∧
    first.netCents duplicate = none ∧ disputed (duplicate.checked first) ∧
    first.netCents wrongPeriod = none ∧ opened (wrongPeriod.checked first) := by decide +kernel

theorem the_six_month_period_uses_accrual_year_and_respects_judicial_routes :
    let base := q first
    let right := {base with explicit := [onLastDay]}
    let wrong := {base with explicit := [late]}
    let wrongVenue := {onLastDay with received.event.recipient := "Bürgerbüro Lindenfeld"}
    let civil := {base with explicit := [suit]}
    base.rawDeadline.map Deadlines.dateText = some "2028-06-30" ∧
    right.preserved.established ∧ no right.lapsed ∧ wrong.lapsed.established ∧
    ({base with explicit := [wrongVenue]}).lapsed.established ∧
    (suit.countsAgainstResident first.year.payment first.claim).established ∧ civil.preserved.established ∧
    base.lapsed.established ∧ opened ({base with completeCourtReview := .unknown}.lapsed) := by decide +kernel

theorem receipt_on_the_anniversary_uses_the_same_boundary_and_year_end_can_change_expiry :
    let onBoundary := {filingBeforeCutoff with explicit := [filing filingBeforeCutoff.allowance
      "Eingang beim Ablauf des Betreuungsjahrs" (date 2027 4 13) 180]}
    let fixedInDecember := {lastDayOfYear with year.closingBoundary := cutoff lastDayOfYear 1 180}
    let fixedInJanuary := {lastDayOfYear with year.closingBoundary := cutoff lastDayOfYear 1 180 true}
    no filingBeforeCutoff.preserved ∧ filingBeforeCutoff.lapsed.established ∧
    onBoundary.preserved.established ∧ lastDayOfYear.due.established ∧ (q lastDayOfYear).rawDeadline = none ∧
    (q fixedInDecember).rawDeadline = some (date 2028 6 30) ∧
    (q fixedInJanuary).rawDeadline = some (date 2029 6 30) := by decide +kernel

theorem office_events_and_judicial_filings_require_coherent_identity_and_chronology :
    let sameId := {(q first) with explicit := [withAppointmentId]}
    let inverted := {(q first) with explicit := [earlierClock]}
    opened sameId.preserved ∧ disputed sameId.preserved ∧ opened sameId.lapsed ∧
    opened inverted.preserved ∧ disputed inverted.preserved ∧ opened inverted.lapsed := by decide +kernel

theorem the_annual_report_is_a_later_application_only_after_the_matching_prior_claim_without_waiver :
    let noPrevious := {yearlyReport with earlierExplicitClaimForThisContinuingOffice := .no}
    let unclearWaiver := {yearlyReport with expressWaiver := .unknown}
    let wrongCycle := {yearlyReport with earlierCycle := 1}
    let wrongEarlierOffice := {yearlyReport with earlierClaim := filing other "Antrag der Mitbetreuerin" (date 2027 5 3) 151}
    let lateNotice := {waiver with
      event := event "Später ausdrücklicher Verzicht" firstHolder court secondYear.claim 410
      day := date 2028 10 13}
    let lateWaiver := {yearlyReport with expressWaiver := .documented lateNotice .yes}
    let filedOtherwise := {(onlyReport waived) with explicit :=
      [filing secondYear "Gesonderter ausdrücklicher Antrag trotz Berichtverzicht" (date 2028 9 19) 418]}
    (onlyReport yearlyReport).preserved.established ∧
    (onlyReport yearlyReport).rawDeadline.map Deadlines.dateText = some "2029-06-30" ∧
    (waived.waiver secondYear).established ∧ no (waived.deemed secondYear) ∧ (onlyReport waived).lapsed.established ∧
    (onlyReport noPrevious).lapsed.established ∧ (onlyReport wrongCycle).lapsed.established ∧
    opened (onlyReport unclearWaiver).lapsed ∧ opened (wrongEarlierOffice.deemed secondYear) ∧
    (onlyReport lateWaiver).preserved.established ∧ filedOtherwise.preserved.established := by decide +kernel

theorem a_yearly_report_requires_the_first_application_to_follow_effective_appointment :
    let beforeOffice := onlyReport reportWithPrematureFirstClaim
    let atAppointment := filing first "Antrag am Bestelltag" (date 2026 4 13) 24
    let sameTick := {yearlyReport with earlierClaim := atAppointment}
    no (reportWithPrematureFirstClaim.deemed secondYear) ∧ no beforeOffice.preserved ∧ beforeOffice.lapsed.established ∧
    opened (sameTick.deemed secondYear) ∧ opened (onlyReport sameTick).preserved ∧
    (onlyReport yearlyReport).preserved.established := by decide +kernel

theorem an_allotted_part_is_distinct_from_the_complete_claim_and_all_of_it_lapsing :
    let claim := {onLastDay with quantification := .amount 1}
    let h := {(q first) with explicit := [claim]}
    let limited := {claim with coversExactlyExaminedClaimExtent := .no}
    let p := {(q first) with explicit := [limited]}
    opened h.preserved ∧ disputed h.preserved ∧ opened h.lapsed ∧
    no p.preserved ∧ (p.partClaimFiled limited).established ∧ no p.lapsed := by decide +kernel

private def row (id description : String) (review : ClaimReview) : PackageCase :=
  ⟨"BETREUUNGSPAUSCHALE-" ++ id,description,review.findings,some review.allowance.year.payment.care.context.asOf,[],
    ["Bewertungsdatum " ++ Deadlines.dateText review.allowance.year.assessedDay]⟩

def cases : List PackageCase := [
  row "FIRST-FULL-YEAR" "Der erste Jahrestag der wirksamen Bestellung ist erreicht. Die Betreuung ist ehrenamtlich und unvergütet." (q first),
  row "BEFORE-ANNIVERSARY" "Die Betreuung ist unvergütet. Das erste Betreuungsjahr läuft noch." (q beforeAnniversary),
  row "ANNIVERSARY-BEFORE-CUTOFF" "Die Bewertung erfolgt am Morgen des Jahrestags. Die rechtlich festgestellte Jahresgrenze fällt auf den Abend dieses Tages." (q (onFirstAnniversary 131)),
  row "ANNIVERSARY-AT-CUTOFF" "Die Fallbewertung erfolgt zur rechtlich festgestellten Jahresgrenze am Jahrestag." (q (onFirstAnniversary 180)),
  row "ANNIVERSARY-CUTOFF-OPEN" "Der Jahrestag ist erreicht. Die rechtlich maßgebliche Zeitgrenze innerhalb des Tages wird noch geprüft." (q (onFirstAnniversary 131 .unknown)),
  row "NEW-YEAR-ACCRUAL-OPEN" "Der Jahrestag fällt auf den 31. Dezember. Die Aufwandspauschale ist inzwischen fällig. Das Kalenderjahr der Anspruchsentstehung hängt von der noch ungeklärten Zeitgrenze ab." (q lastDayOfYear),
  row "SECOND-APPOINTEE" "Eine andere Person wurde für einen eigenen Aufgabenbereich derselben Betreuung bestellt und führt diesen ebenfalls unvergütet." (q other),
  row "REMUNERATED" "Für die konkret geprüfte Führung dieser Betreuung erhält der Betreuer eine Vergütung." (q compensated),
  row "VERSION-OPEN" "Die zeitliche Anwendbarkeit des geprüften gesetzlichen Satzes ist für diesen Anspruch offen." (q otherVersion),
  row "PARTIAL-YEAR" "Die Bestellung war im April wirksam. Das Amt endete im Juni im bereits begonnenen dritten Monat des Betreuungsjahrs." (q closesEarly),
  row "PARTIAL-YEAR-FIRST-DAY" "Der Betreuer war noch am Tag der wirksamen Bestellung im Amt und das Amt endete später an diesem Tag." (q closesOnFirstDay),
  row "OFFICE-END-ID-DISPUTED" "Das spätere Ende des Amts wurde unter derselben Ereigniskennung wie seine Bestellung eingetragen." (q repeatedEndIdentity),
  row "ANNIVERSARY-END-OPEN" "Das Amt endete genau am Jahrestag. Der Beginn eines weiteren anspruchsbegründenden Betreuungsjahrs bedarf einer gesonderten zeitlichen Feststellung." (q anniversaryEndOpen),
  row "ANNIVERSARY-END-BEFORE-CUTOFF" "Das Amt endet am Morgen des Jahrestags vor der belegten abendlichen Jahresgrenze. Zwölf Monate des alten Betreuungsjahrs waren bereits begonnen." (q endingBeforeCutoff),
  row "ANNIVERSARY-END-AFTER-CUTOFF" "Das Amt endet nach der am selben Tag belegten Jahresgrenze. Der erste Monat des neuen Betreuungsjahrs hat bereits begonnen." (q (endingAfterCutoff 191)),
  row "SUBSTITUTE-QUARTER" "Der Verhinderungsbetreuer war in einem rechtlich festgestellten Viertel des vollen Zeitraums tatsächlich tätig."
    (q (substitute (.documented (duty 1 4) .yes))),
  row "SUBSTITUTE-NO-ACTIVITY" "Tatsächliche Verhinderungstätigkeit wurde nach vollständiger Prüfung ausgeschlossen."
    (q (substitute .absentAfterReview)),
  row "SUBSTITUTE-ROUNDING-OPEN" "Die Tätigkeit ist für ein Siebtel des Zeitraums belegt. Die angerechnete Quote ergibt keinen ganzen Centbetrag."
    (q (substitute (.documented (duty 1 7) .yes))),
  row "CREDIT-BOTH-RECEIPTS" "Ein Vorschuss und ein Ersatzbetrag sind für die gleiche Abrechnungsperiode tatsächlich eingegangen." (q first previousCredits),
  row "CREDIT-INVENTORY-OPEN" "Einzelne Eingänge sind zugeordnet. Die Vollständigkeit aller anzurechnenden Beträge ist offen."
    (q first {previousCredits with inventoryComplete := .unknown}),
  row "CREDIT-OTHER-CYCLE" "Der Zahlungseingang wurde dem nächsten Betreuungsjahr zugeordnet. Die Anrechnung für dieses Betreuungsjahr ist ungeklärt."
    (q first {previousCredits with receipts := [{previousRecovery with checkedForCycle := 1}]}),
  row "CREDIT-DUPLICATE" "Eine Zahlung wurde unter derselben Ereigniskennung zweimal eingetragen."
    (q first {previousCredits with receipts := [previousAdvance,previousAdvance]}),
  row "FILED-ON-LAST-DAY" "Der gerichtliche Antrag ist am letzten Tag der Frist eingegangen." {(q first) with explicit := [onLastDay]},
  row "FILED-BEFORE-YEAR-CUTOFF" "Der einzige gerichtliche Antrag ging am Jahrestag vor der belegten Jahresgrenze ein." filingBeforeCutoff,
  row "OFFICE-FILING-ID-DISPUTED" "Die Belege benutzen dieselbe Ereigniskennung für die Bestellung und den späteren Zahlungsantrag." {(q first) with explicit := [withAppointmentId]},
  row "FILING-DATE-CLOCK-DISAGREE" "Das belegte Eingangsdatum liegt nach der Bestellung und die Zeitmarke des Eingangs vor der Bestellung." {(q first) with explicit := [earlierClock]},
  row "FILED-LATE" "Die nachweislich einzige gerichtliche Erklärung ging nach dem letzten Fristtag ein." {(q first) with explicit := [late]},
  row "CIVIL-FILING-COUNTS" "Die Aufwandspauschale wurde rechtzeitig auf einem rechtlich bestätigten Zivilweg gegen die betreute Person geltend gemacht."
    {(q first) with explicit := [suit]},
  row "UNREVIEWED-FILINGS" "Nach dem letzten Fristtag steht die Vollständigkeit der gerichtlichen Akte noch nicht fest."
    {(q first) with completeCourtReview := .unknown},
  row "EFFECTIVE-ANNUAL-REPORT" "Nach einem ausdrücklichen Antrag im Vorjahr wurde für dasselbe Amt ein zugeordneter Jahresbericht fristgerecht eingereicht." (onlyReport yearlyReport),
  row "REPORT-FIRST-CLAIM-BEFORE-OFFICE" "Der angebliche erste Antrag ging vor der wirksamen Bestellung ein. Später wurde ein Jahresbericht für dieselbe Person eingereicht." (onlyReport reportWithPrematureFirstClaim),
  row "REPORT-WITHOUT-PRIOR-CLAIM" "Ein Jahresbericht ging ein. Für diese Bestellung ist kein früherer ausdrücklicher Antrag festgestellt."
    (onlyReport {yearlyReport with earlierExplicitClaimForThisContinuingOffice := .no}),
  row "EXPRESS-WAIVER" "Der Betreuer erklärte vor der Einreichung des Jahresberichts eindeutig den Verzicht auf die weitere Geltendmachung." (onlyReport waived),
  row "WAIVER-OPEN" "Ein passender Jahresbericht ist eingegangen. Ob der Betreuer auf einen weiteren Antrag ausdrücklich verzichtet hatte, bleibt offen."
    (onlyReport {yearlyReport with expressWaiver := .unknown}),
  row "PART-FILING" "Der Betreuer macht für diese Pauschalposition einen bezifferten Teilbetrag von 1 Cent geltend."
    {(q first) with explicit := [{onLastDay with quantification := .amount 1,coversExactlyExaminedClaimExtent := .no}]}
]

end Examples

def package : Package :=
  ⟨"adult-care-flat-allowance","Aufwandspauschale ehrenamtlicher Betreuung nach § 1878 BGB",Examples.cases⟩

end GermanLegalLean.BGB.AdultCareFlatAllowanceCases
