import GermanLegalLean.Statutes.BGB.ModernisationDutyPresumptions

namespace GermanLegalLean.BGB.ModernisationDutyPresumptionCases

open ModernisationDutyPresumptions
open ModernisationRentIncrease.Examples (point tick scope scopeAt measure project lease durable)
open ModernisationNotice (Notice)

private def review : Review := ⟨scope,⟨measure,scope.atTime,.unknown,.no,.no,.ordinary559,.no⟩,.yes⟩
private def notice : Notice := ⟨⟨project,"Ankündigung Fenster P17",lease.key.landlord,lease.key.tenant⟩,
  .occurred (point 2027 1 3),.yes,durable,
  ⟨.yes,.yes,.day (point 2027 5 1).day,.yes,.yes,.found 60000,.yes,.yes,.no⟩,⟨.yes,.yes⟩⟩
private def announcement : AnnouncedWorks := ⟨notice,.yes,.unknown,.yes,.unknown⟩
private def missingStart : AnnouncedWorks :=
  {announcement with notice.content.disclosedStart := .missing,notice.content.prospectiveStartLegallyStated := .no}
private def unknownStart : AnnouncedWorks := {announcement with notice.content.disclosedStart := .unknown}
private def startingInTime : StartingHistory := .begun project (.occurred (point 2028 5 1)) .yes
private def noStart : StartingHistory := .notBegun project (point 2028 6 1) .yes
private def betweenAnchorDates : StartingHistory := .begun project (.occurred (point 2028 2 1)) .yes
private def doubled : MonthlyRent := ⟨project,notice.ref.document,.found 60000,.yes⟩
private def method : WorkMethod := ⟨project,"Abdecken nachts bei Frost",.occurred (point 2028 6 9),.yes,.yes,.yes⟩
private def longPause : WorkPause := ⟨project,"Unterbrechung BA2027-Fenster",.occurred (point 2027 5 2),
  .occurred (point 2027 5 20),point 2028 5 21,.yes,.yes,.unknown⟩
private def establishedReason : ReasonSubmission := ⟨project,.unnecessaryBurden,method.episode,lease.key.landlord,
  .occurred (point 2028 6 29),.yes,.yes⟩
private def newDateScope : ResidentialRentAgreements.Scope :=
  let checked := scopeAt (point 2018 12 31)
  {checked with residential.lease := {
    lease with
    formation.atTime := tick (point 2017 3 1)
    period.beginsAt := tick (point 2017 4 1)}}
private def pre2019 : Review :=
  {review with
    tenancy := newDateScope
    project.assessment := newDateScope.atTime
    project.measure.ref.assessedAt := tick (point 2018 4 1)}
private def oldMethod : WorkMethod := {method with conduct := .occurred (point 2018 12 31)}
private def transitionTime := point 2019 1 3
private def across : Review :=
  {pre2019 with
    tenancy.atTime := transitionTime
    tenancy.residential.atTime := tick transitionTime
    project.assessment := transitionTime
    project.measure.ref.assessedAt := tick (point 2017 9 1)}
private def transitionalNotice : AnnouncedWorks :=
  {announcement with
    notice.receipt := .occurred (point 2017 9 16)
    notice.content.disclosedStart := .day (point 2017 10 10).day}
private def acrossNoStart : StartingHistory := .notBegun project (point 2019 1 2) .yes
private def acrossPause : WorkPause :=
  {longPause with
    firstStart := .occurred (point 2017 10 1)
    startOfPause := .occurred (point 2017 10 12)
    continuousThrough := point 2019 1 2}
private def recordWithUnqualifiedDate : AnnouncedWorks :=
  {announcement with
    notice.content.disclosedStart := .day (point 2025 12 3).day
    notice.content.prospectiveStartLegallyStated := .no}
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 16000
set_option maxHeartbeats 33000000

theorem announced_start_is_the_anchor_while_an_explicit_omission_uses_receipt :
    (review.startDelay announcement noStart).established ∧
    (review.startDelay announcement startingInTime).established false ∧
    (review.startDelay announcement betweenAnchorDates).established false ∧
    (review.startDelay missingStart betweenAnchorDates).established ∧
    openIssue (review.startDelay recordWithUnqualifiedDate noStart) ∧
    openIssue (review.startDelay {recordWithUnqualifiedDate with notice.content.prospectiveStartLegallyStated := .yes} noStart) ∧
    openIssue (review.startDelay unknownStart betweenAnchorDates) ∧
    openIssue (review.startDelay announcement .unknown) := by decide

theorem the_announcement_must_at_least_double_the_same_proved_monthly_rent :
    (review.announcedDoubling announcement doubled).established ∧
    (review.announcedDoubling {announcement with notice.content.disclosedIncreaseInCents := .found 59999} doubled).established false ∧
    (review.announcedDoubling announcement {doubled with noticeId := "Andere Ankündigung"}).established false ∧
    openIssue (review.announcedDoubling announcement {doubled with baselineCents := .unknown}) := by decide

theorem demonstrated_avoidable_burden_is_an_independent_and_time_bounded_ground :
    (review.unnecessaryBurden method).established ∧
    (review.unnecessaryBurden {method with burdensObjectivelyUnnecessary := .no}).established false ∧
    openIssue (review.unnecessaryBurden {method with suitedToSubstantialBurdens := .unknown}) ∧
    (pre2019.scope hardshipSource).established ∧
    (pre2019.unnecessaryBurden oldMethod).established false := by decide

theorem exactly_twelve_months_do_not_trigger_the_pause_presumption :
    (review.longInterruption longPause).established ∧
    (review.longInterruption {longPause with continuousThrough := point 2028 5 20}).established false ∧
    (review.longInterruption {longPause with firstStart := .occurred (point 2027 5 22)}).established false ∧
    openIssue (review.longInterruption {longPause with actualPauseForThisProject := .unknown}) := by decide

theorem a_period_straddling_the_reform_requires_the_separately_established_conduct_time :
    openIssue (across.startDelay transitionalNotice acrossNoStart) ∧
    openIssue (across.longInterruption acrossPause) ∧
    (across.startDelay {transitionalNotice with relevantConductWhenCrossing := .occurred (point 2019 1 2)} acrossNoStart).established ∧
    (across.longInterruption {acrossPause with relevantConductWhenCrossing := .occurred (point 2019 1 2)}).established ∧
    (across.longInterruption {acrossPause with relevantConductWhenCrossing := .occurred (point 2018 12 31)}).established false := by decide

theorem the_landlords_objective_reason_displaces_only_the_matching_ground_and_conduct :
    ((review.finding (.method method) (.submission establishedReason)).trigger).established ∧
    (review.finding (.method method) (.submission establishedReason)).displaced.established ∧
    (review.finding (.method method) (.submission establishedReason)).presumption.established false ∧
    openIssue (review.finding (.method method) (.submission {establishedReason with episode := "Andere Phase"})).presumption ∧
    (review.finding (.pause longPause) (.absent .yes)).presumption.established ∧
    openIssue (review.finding (.pause longPause) .unknown).presumption := by decide

private def casePrefix := "modernisation-duty-presumptions-"
private def hearing (id description : String) (subject : Conduct) (reason : ReasonFile := .absent .yes)
    (context : Review := review) : PackageCase :=
  let result := context.finding subject reason
  let target := context.project.measure.ref.subject
  ⟨casePrefix ++ id,description,[
    ⟨casePrefix ++ "trigger",[result.ground.source],target,
      "Der konkrete gesetzliche Ausgangstatbestand für die Pflichtverletzungsvermutung ist belegt.",result.trigger,none⟩,
    ⟨casePrefix ++ "presumption",[presumptionSource,result.ground.source,rebuttalSource],target,
      "Für das bezeichnete Verhalten des Vermieters greift die Pflichtverletzungsvermutung.",result.presumption,none⟩,
    ⟨casePrefix ++ "displaced",[rebuttalSource],target,
      "Der Vermieter hat für dieses Verhalten einen nachvollziehbaren objektiven Grund dargelegt. Die Vermutung ist verdrängt.",
      result.displaced,none⟩
  ],context.tenancy.atTime.tick?,[],[]⟩

def package : Package := ⟨"modernisation-duty-presumptions","Gesetzliche Vermutung bei baulichen Veränderungen nach § 559d BGB",[
  hearing "not-started" "Der Vermieter kündigte den Beginn für den 1. Mai 2027 an. Bis zum 1. Juni 2028 ist nach vollständiger Chronik kein Beginn erfolgt."
    (.start announcement noStart),
  hearing "exactly-twelve-months" "Die gleichen Arbeiten begannen genau am letzten Tag vor Ablauf von zwölf Monaten."
    (.start announcement startingInTime),
  hearing "no-announced-date" "Die Ankündigung enthält ausdrücklich keine Angabe zum Beginn. Der tatsächliche Beginn liegt mehr als zwölf Monate nach Zugang."
    (.start missingStart betweenAnchorDates),
  hearing "announced-date-unknown" "Ob die Ankündigung einen Beginnstermin enthielt, ist offen. Die Akte belegt den späteren Beginn."
    (.start unknownStart betweenAnchorDates),
  hearing "not-a-promised-date" "In der Ankündigung steht ein Datum, das in der Fallakte gerade nicht als voraussichtlicher Arbeitsbeginn zugeordnet wurde."
    (.start recordWithUnqualifiedDate noStart),
  hearing "transitional-start" "Das Ausbleiben des Beginns erstreckt sich über den Jahreswechsel 2018 auf 2019. Für die Übergangsregel fehlt die Zuordnung des konkreten Verhaltens."
    (.start transitionalNotice acrossNoStart) (context := across),
  hearing "transitional-pause" "Die Unterbrechung überschritt die Zwölfmonatsgrenze 2018 und dauerte 2019 noch an. Welches Verhalten rechtlich maßgeblich ist, bleibt offen."
    (.pause acrossPause) (context := across),
  hearing "monthly-rent-doubles" "Die Ankündigung nennt eine Erhöhung um 600 Euro bei derzeit 600 Euro für dieselbe monatliche Miete."
    (.rent announcement doubled),
  hearing "monthly-rent-less-than-double" "Die Ankündigung nennt 599,99 Euro Erhöhung bei derzeit 600 Euro monatlicher Miete."
    (.rent {announcement with notice.content.disclosedIncreaseInCents := .found 59999} doubled),
  hearing "suitability" "Die tatsächlich eingesetzte Bauweise ist nach den Feststellungen geeignet, den Mieter erheblich und objektiv unnötig zu belasten."
    (.method method),
  hearing "necessary-burden" "Die Beeinträchtigung ist erheblich. Ihre objektive Notwendigkeit ist belegt."
    (.method {method with burdensObjectivelyUnnecessary := .no}),
  hearing "older-conduct" "Die bauliche Durchführung ist für den 31. Dezember 2018 belegt. Der zeitliche Anknüpfungspunkt des Art. 229 § 49 EGBGB ist nicht erreicht."
    (.method oldMethod) (context := pre2019),
  hearing "long-interruption" "Nach dem belegten Beginn ruhten dieselben Arbeiten länger als zwölf Monate."
    (.pause longPause),
  hearing "exact-interruption" "Die Arbeiten ruhten bis zur genauen Zwölfmonatsgrenze."
    (.pause {longPause with continuousThrough := point 2028 5 20}),
  hearing "objective-reason" "Der Vermieter hat für die geprüfte Bauweise einen nach der Fallbeurteilung nachvollziehbaren objektiven Grund vorgebracht."
    (.method method) (.submission establishedReason),
  hearing "other-phase-reason" "Eine Begründung des Vermieters liegt vor. Sie bezieht sich auf eine andere Phase desselben Vorhabens."
    (.method method) (.submission {establishedReason with episode := "Andere Phase"}),
  hearing "information-incomplete" "Das lange Ruhen ist belegt, doch die Angaben zur Darlegung des Vermieters liegen noch nicht vollständig vor."
    (.pause longPause) .unknown
]⟩

end GermanLegalLean.BGB.ModernisationDutyPresumptionCases
