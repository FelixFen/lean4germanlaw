import GermanLegalLean.Statutes.BGB.MissingCouponClaims

namespace GermanLegalLean.BGB.BearerCouponCases

open BearerDebtInstruments InterestCouponRights MissingCouponClaims
open BearerPaperCancellation (Loss)
open BearerPresentationPeriods (Review PeriodHistory Submission)
open Deadlines (Date dateText)

private def date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month day

private def event (name : String) (time : Tick) : PerformanceBreach.Occurrence := ⟨name,time,.yes⟩

private def paper (name promise : String) : Instrument :=
  ⟨⟨name,"Aylin",promise⟩,event ("Ausfertigung " ++ name) 2,.handwrittenName .yes,
    .ordinary .yes,.money "EUR",.found 10,.yes,.yes,.yes,.yes⟩

private def circulate (p : Instrument) (time : Tick := 6) : Circulation :=
  ⟨p.key,event ("Ausgabe " ++ p.key.document) time,.withWill .yes,.yes,.unknown⟩

private def bond := paper "Haupturkunde M4" "Hauptzahlung M4"
private def issued := circulate bond 4
private def coupon (n : Nat) : Coupon :=
  let p := paper s!"Zinsschein M4-{n}" s!"Zinsanspruch M4-{n}"
  ⟨p,circulate p,.interestCoupon,.yes⟩

private def interest (n : Nat) : InterestLink := ⟨bond.key,coupon n,.yes⟩
private def one := interest 1
private def change : PrincipalChange := ⟨bond.key,event "Änderung des Zinssatzes" 25,.interestChanged,.yes,.unknown⟩
private def opposite : TermsReview := .clause one.coupon.paper.key "Bedingung im Schein M4-1" change.occurrence.name .yes
private def asOf : Tick := 80
private def redemption : RedemptionFrame := ⟨bond.key,event "Einlösung der Haupturkunde M4" 75,"EUR",.found 900,.yes⟩
private def missing : CouponReturn := .missing redemption.exchange.name .yes
private def returned : CouponReturn := .returned (coupon 2).paper.key (event "Rückgabe des zweiten Zinsscheins" 75) .yes
private def account (n amount : Nat) (status : CouponReturn) : CouponAccount :=
  ⟨interest n,.changed change (.statutory .yes),status,.found amount,.yes⟩
private def first := account 1 75 missing
private def second := account 2 90 returned
private def third := account 3 85 missing
private def full : RetentionReview := ⟨[first,second,third],.yes⟩
private def unknownReturn : RetentionReview := ⟨[first,{second with returnStatus := .unknown},third],.yes⟩
private def incorrectReturn : CouponReturn :=
  .returned (coupon 2).paper.key ⟨"Widerlegter Einzelakt",75,.no⟩ .yes
private def duplicate : RetentionReview := ⟨[first,first],.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def lostCoupon := coupon 1
private def key := lostCoupon.paper.key
private def holder := "Selma"
private def lost : Loss := ⟨key,⟨key,holder,14,.yes,.yes⟩,event "Verlust des Scheins M4-1" 15,
  .missing,.yes,.yes,.unknown,.unknown⟩
private def notice : LossNotice := ⟨key,holder,key.issuer,event "Verlustanzeige M4-1 eingegangen" 19,
  ⟨"Verlustanzeige M4-1 eingegangen",19,date 2026 7 14,.yes⟩,.yes,.yes,.unknown⟩
private def destroyed : Loss := {lost with kind := .destroyed}
private def clock : SpecialClaimClock := {
  key := ⟨key,holder,"Besonderer Leistungsanspruch M4-1 nach § 804"⟩
  relevantHistoryIsComplete := .yes
  remainingCalendarQuestionsResolved := .yes
  noEffectiveRestartAtAssessment := .yes
}
private def clockHistory : PeriodHistory := ⟨key,holder,[],.yes,.yes,60⟩
private def view : Review := {
  terms := ⟨⟨key,⟨date 2026 1 10,.event⟩,.yes⟩,.interestCoupon,.yes,.standard .yes⟩
  circulation := lostCoupon.circulation
  claimant := holder
  ticksAtAssessment := 180
  assessmentCalendarDateMatchesTheEventHorizon := .yes
  presentations := ⟨none,.yes⟩
  presentationHistory := clockHistory
  limitationHistory := clockHistory
  asOf := date 2031 1 3
}
private def review : RecoveryReview :=
  ⟨lostCoupon,lost,notice,view,.statutory .yes,clock,none,.unknown⟩
private def presentation : Submission :=
  ⟨key,"Tessa","Original an den Aussteller übergeben",date 2029 2 15,.toIssuer key.issuer,.yes,.yes⟩
private def court := {presentation with
  act := "Anspruch aus diesem Schein gerichtlich erhoben"
  kind := .judicial "Landgericht B" "Verfahren M4-G"}
private def latePresentation := {presentation with date := date 2031 1 1}
private def withSubmission (item : Submission) := {review with presentation.presentations.candidate := some item}
private def destroyedThenPresented := {withSubmission presentation with
  loss := destroyed
  lossCalendar := some ⟨destroyed.act.name,destroyed.act.atTime,date 2026 6 30,.yes⟩}
private def noticeBeforeLoss := {review with
  lossCalendar := some ⟨lost.act.name,lost.act.atTime,date 2026 8 30,.yes⟩}
private def claimExcluded := {review with terms := .excludedByCoupon key "Ausschlusswortlaut im Schein M4-1" .yes}

set_option maxRecDepth 60000
set_option maxHeartbeats 90000000

theorem operative_earlier_issue_preserves_interest_coupon_on_all_three_changes_except_for_its_own_clause :
    (one.survives bond issued asOf change (.statutory .yes)).established ∧
    (one.survives bond issued asOf {change with kind := .debtExtinguished} (.statutory .yes)).established ∧
    (one.survives bond issued asOf {change with kind := .interestRemoved} (.statutory .yes)).established ∧
    (one.survives bond issued asOf change opposite).established false ∧
    openGuard (one.survives bond issued asOf change .unknown) ∧
    ({one with coupon.kind := .annuityCoupon}.survives bond issued asOf change (.statutory .yes)).established false ∧
    (one.survives bond issued asOf {change with occurrence.atTime := 5} (.statutory .yes)).established false ∧
    openGuard (one.survives bond issued asOf {change with occurrence.atTime := 6} (.statutory .yes)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem only_owed_and_unreturned_specific_coupons_enter_the_exact_cap :
    (full.maximum bond issued redemption asOf).2 = some 160 ∧
    (full.maximum bond issued {redemption with outstandingAmount := .found 125} asOf).2 = some 125 ∧
    (({full with accounts := [{first with couponIsOtherwiseStillOwed := .no},second,third]}).maximum
      bond issued redemption asOf).2 = some 85 ∧
    (unknownReturn.maximum bond issued redemption asOf).2 = none ∧
    (first.retention bond issued redemption asOf).2 = some 75 ∧
    (third.retention bond issued redemption asOf).2 = some 85 ∧
    (duplicate.maximum bond issued redemption asOf).2 = none ∧
    disputed (duplicate.maximum bond issued redemption asOf).1 ∧
    openGuard (incorrectReturn.missingFor (coupon 2).paper.key redemption asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem timely_loss_notice_confers_the_separate_claim_at_the_boundary_if_the_file_supports_it :
    review.entitledSince.2 = some (date 2031 1 1) ∧
    ({review with presentation.asOf := date 2030 12 31}.entitledSince).1.established false ∧
    ({review with notice.legallyRelevantDate.day := date 2031 1 1}.entitledSince).1.established false ∧
    openGuard ({review with notice.fromFormerHolder := "Selma oder eine andere Person"}.entitledSince).1 ∧
    openGuard ({review with presentation.presentations := {}}.entitledSince).1 ∧
    disputed noticeBeforeLoss.entitledSince.1 ∧
    claimExcluded.entitledSince.1.established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem timely_physical_or_court_assertion_bars_recovery_but_a_late_assertion_does_not_create_that_bar :
    (withSubmission presentation).barred.established ∧
    (withSubmission court).barred.established ∧
    (withSubmission presentation).entitledSince.1.established false ∧
    (withSubmission latePresentation).barred.established false ∧
    (withSubmission latePresentation).lateAssertionDoesNotBar.established ∧
    (withSubmission latePresentation).entitledSince.2 = some (date 2031 1 1) ∧
    disputed destroyedThenPresented.barred ∧
    ({withSubmission court with loss := destroyed}.barred).established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem the_distinct_claim_has_four_years_and_conflicting_coupon_kinds_cannot_shift_its_dates :
    review.limit.2 = some (date 2035 1 1) ∧
    review.limit.1.established false ∧
    ({review with presentation.asOf := date 2035 1 1}.limit).1.established ∧
    ({review with limitation.key.claim := key.promise}.limit).2 = none ∧
    ({review with limitation.noEffectiveRestartAtAssessment := .no}.limit).2 = none ∧
    disputed ({review with presentation.terms.kind := .bearerDebt .no .no}.entitledSince).1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private def pref := "bearer-coupon-"
private def finding (id subject source statement : String) (guard : Guard) : Branch String :=
  ⟨pref ++ id,[source],subject,statement,guard,none⟩

private def continuity (id story : String) (link : InterestLink := one) (effect : PrincipalChange := change)
    (terms : TermsReview := .statutory .yes) : PackageCase :=
  let subject := link.coupon.paper.key.promise
  ⟨pref ++ id,story,[
    finding "continuity" subject continuitySource "Der ausgegebene Zinsschein bleibt trotz der festgestellten Änderung der Hauptschuldverschreibung in Kraft."
      (link.survives bond issued asOf effect terms),
    finding "contrary-clause" subject clauseSource "Eine wirksame Bestimmung im konkret ausgegebenen Zinsschein schließt das Fortbestehen bei dieser Änderung aus."
      (.all [link.attached bond issued asOf clauseSource,effect.effective bond asOf,terms.excludes link effect])
  ],some asOf,[],[]⟩

private def retentionFinding (id subject : String) (guard : Guard) (sum : Option Nat) (description : String) : Branch String :=
  let conclusion := sum.elim (description ++ " ist offen.") (fun cents => s!"{description} beträgt {cents} Cent.")
  finding id subject retentionSource conclusion (.all [guard,match sum with
    | some cents => .check "Die Teilregel führt zu einem positiven Betrag" (cents > 0)
    | none => SuretyAgreement.gap retentionSource "Betrag der noch geschuldeten Scheinleistung"])

private def withholding (id story : String) (ledger : RetentionReview := full) : PackageCase :=
  let (status,max) := ledger.maximum bond issued redemption asOf
  let perCoupon := (ledger.accounts.zipIdx).map fun (line,index) =>
    let (supported,amount) := line.retention bond issued redemption asOf
    retentionFinding s!"individual-{index}" line.link.coupon.paper.key.promise supported amount
      "Der noch geschuldete Betrag für diesen nicht zurückgegebenen Schein"
  ⟨pref ++ id,story,
    retentionFinding "withholding" bond.key.promise status max "Der zulässige Gesamtbetrag des Rückbehalts" :: perCoupon,
    some asOf,[],[]⟩

private def calendarText (what : String) (day : Option Date) : String :=
  day.elim (what ++ " ist offen.") (fun date => what ++ " ist der " ++ dateText date ++ ".")

private def recovery (id story : String) (r : RecoveryReview := review) : PackageCase :=
  let (claim,startDate) := r.entitledSince
  let (expired,limitation) := r.limit
  let subject := r.limitation.key.claim
  ⟨pref ++ id,story,[
    finding "claim" subject claimSource (calendarText "Der Entstehungstag des besonderen Anspruchs" startDate) claim,
    finding "timely-bar" subject timelyPathSource "Eine rechtzeitige Vorlage oder gerichtliche Geltendmachung schließt den besonderen Anspruch aus." r.barred,
    finding "late-non-bar" subject latePathSource "Die nachgewiesene späte Geltendmachung begründet keinen Ausschluss aufgrund rechtzeitiger Geltendmachung."
      r.lateAssertionDoesNotBar,
    finding "claim-limitation" subject limitSource (calendarText "Der erste Kalendertag nach Ablauf der Verjährungsfrist" limitation) expired,
    finding "claim-terms" subject excludedSource "Eine wirksame Bestimmung dieses Scheins schließt den eigenständigen Leistungsanspruch aus."
      (.all [r.examines,r.terms.excludes r.coupon])
  ],some r.presentation.ticksAtAssessment,[],[]⟩

def package : Package := ⟨"bearer-coupon-rights","Zinsscheine und besondere Ansprüche nach §§ 803–804 BGB",[
  continuity "already-issued" "Ein ausgegebener Zinsschein ist weiterhin in Kraft, nachdem die Zinsverpflichtung geändert wurde.",
  continuity "contrary-term" "Der Zinsschein enthält eine wirksame Bestimmung zur konkret eingetretenen Änderung." one change opposite,
  continuity "issued-later" "Der Zinsschein wird erst nach der Änderung ausgegeben. Geprüft wird seine Stellung zum Zeitpunkt der Änderung."
    one {change with occurrence.atTime := 5},
  continuity "unknown-clause" "Der Inhalt des ausgegebenen Zinsscheins ist nur teilweise überliefert." one change .unknown,
  withholding "amounts" "Die Rückgabe eines Scheins ist belegt. Zwei andere weiterhin geschuldete Scheinleistungen ergeben 75 und 85 Cent.",
  withholding "unknown-return" "Die Rückgabe des zweiten Scheins bleibt offen. Die Beträge der zwei anderen fehlenden Scheine sind bekannt." unknownReturn,
  withholding "duplicate-coupon" "Derselbe Zinsschein erscheint zweimal im Verzeichnis." duplicate,
  recovery "claim-at-boundary" "Die wirksame Verlustanzeige erfolgte rechtzeitig. Der bisherige Inhaber kann nach Ablauf der Vorlegungsfrist Leistung verlangen.",
  recovery "notice-too-late" "Die Verlustanzeige geht am ersten Tag nach Ablauf der Vorlegungsfrist zu."
    {review with notice.legallyRelevantDate.day := date 2031 1 1},
  recovery "conflicting-notice-time" "Nach den belegten Kalendertagen wäre der Verlust bereits vor seinem Eintritt angezeigt worden." noticeBeforeLoss,
  recovery "before-boundary" "Die Verlustanzeige war rechtzeitig, der Stichtag liegt noch innerhalb der Vorlegungsfrist."
    {review with presentation.asOf := date 2030 12 31},
  recovery "physical-in-time" "Der andernorts gefundene Originalschein wird rechtzeitig dem Aussteller zur Einlösung vorgelegt." (withSubmission presentation),
  recovery "court-in-time" "Eine gerichtliche Geltendmachung aus dem konkret bezeichneten Schein ist rechtzeitig belegt." (withSubmission court),
  recovery "physical-late" "Die belegte Vorlage des Originalscheins erfolgt erst nach Ablauf der Vorlegungsfrist." (withSubmission latePresentation),
  recovery "destruction-contradiction" "Dieselbe Originalurkunde soll nach der belegten Vernichtung tatsächlich vorgelegt worden sein." destroyedThenPresented,
  recovery "unexamined-action-file" "Dateien über mögliche rechtzeitige Geltendmachungen fehlen." {review with presentation.presentations := {}},
  recovery "clause-excludes-claim" "Der konkret bezeichnete Schein schließt den gesetzlichen Ersatzweg wirksam aus." claimExcluded,
  recovery "four-year-limitation" "Der Stichtag liegt vier Jahre nach der Entstehung des besonderen Anspruchs."
    {review with presentation.asOf := date 2035 1 1}
]⟩

end GermanLegalLean.BGB.BearerCouponCases
