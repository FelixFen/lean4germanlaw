import GermanLegalLean.Statutes.BGB.NamedBearerInstruments

namespace GermanLegalLean.BGB.NamedBearerInstrumentCases

open BearerDebtInstruments BearerDebtPerformance BearerPaperCancellation BearerPaymentStay NamedBearerInstruments
open Deadlines (Date dateText)

private def date (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip 2026 month day
private def event (name : String) (time : Tick) : PerformanceBreach.Occurrence := ⟨name,time,.yes⟩
private def key : Key := ⟨"Namensurkunde N225","Kreditgenossenschaft N","Auszahlung N225"⟩
private def creditor := "Ruth"
private def third := "Jascha"
private def instrument : InstrumentWithNamedCreditor :=
  ⟨key,creditor,event "Ausgabe N225" 10,.money "EUR",.found 30,.yes,.yes,.yes,.yes,.yes⟩
private def asOf : Tick := 100
private def holder (person : String) (atTime : Tick) : Holding := ⟨key,person,atTime,.yes,.unknown⟩
private def paid : Redemption := ⟨key,key.issuer,holder third 60,event "Bewirkte Leistung an Jascha" 60,.money "EUR",
  .found 220,.found 600,.yes,.yes,.unknown⟩
private def offered : Redelivery := ⟨key,holder creditor 60,key.issuer,event "Ruth bietet die Originalurkunde an" 60,.tender,
  .yes,.yes,.yes,.unknown⟩
private def originalRight (time : Tick) : ClaimRight := ⟨key,creditor,.namedCreditor,time,.yes⟩
private def acquiredRight (time : Tick) : ClaimRight :=
  ⟨key,third,.transferred creditor "Nachgewiesene Abtretung des Rechts aus N225",time,.yes⟩
private def identifiedDemand : DemandByCreditor := ⟨originalRight asOf,offered,.yes⟩
private def acquiredDemand : DemandByCreditor := {identifiedDemand with right := acquiredRight asOf}
private def unprovedDemand := {identifiedDemand with applicableSurrender.actualHandoverOrProperConcurrentOffer := .unknown}
private def lost : DocumentLoss := ⟨key,event "Verlust N225" 14,.missing,.yes,.unknown,.missingThrough 100 .yes⟩
private def restored : DocumentLoss := {lost with laterLocation := .recovered key (event "Wiederauffinden N225" 17) .yes .yes}
private def noDeparture : AnnulmentTerms := .statute .yes
private def departure : AnnulmentTerms := .departure key "Ausschluss in Urkunde N225" .yes
private def application : Application := ⟨key,"Aufgebot N225",creditor,"Amtsgericht N",event "Aufgebotsantrag N225" 18,
  .yes,.yes,.yes,.yes,.yes,.unknown⟩
private def proceeding : NoticeFile := ⟨key,application.proceeding,"BW",originalRight 18,.yes,.federal "BW" .yes,.yes⟩
private def otherApplicant := {application with applicant := third}
private def assigneesFile := {proceeding with applicantsRight := acquiredRight 18}
private def purePossessorFile := {assigneesFile with applicantsRight.canEnforceTheRightFromThisDocument := .no}
private def namedStateRule := {proceeding with legalScope := .local "BW" "Fiktive Landesregel im Fall N225" .yes}
private def resolution : Annulment := ⟨key,application.proceeding,application.court,creditor,
  event "Ausschließungsbeschluss N225" 30,.yes,.yes,.unknown⟩
private def earlyApplication : Application := {application with submitted.atTime := 6}
private def earlyResolution : Annulment := {resolution with decision.atTime := 8}
private def ban : PaymentBan := ⟨key,application.proceeding,application.court,creditor,
  event "Gesonderter Sperrantrag N225" 20,event "Tatsächliche Zahlungssperre N225" 22,key.issuer,
  .yes,.yes,.yes,.duringProceeding .unknown,.unknown⟩
private def completion : ProceduralConclusion := ⟨key,application.proceeding,event "Erledigung durch Beschluss N225" 33,
  ⟨"Erledigung durch Beschluss N225",33,date 2 5,.yes⟩,.yes⟩
private def stay : StayReview := ⟨key,creditor,application,ban,⟨ban.requested.name,20,date 2 2,.yes⟩,
  22,asOf,date 2 12,some completion,none,none,none⟩
private def clock : LimitationReview :=
  ⟨key,creditor,asOf,date 2 12,⟨key.promise,date 2 1,date 2 7,.yes,30⟩,.yes,[],.unknown⟩
private def unrequestedStay : StayReview := {stay with ban.actualOrderForThisBearerPaper := .no}
private def preIssueOrder : StayReview := {stay with
  ban := {ban with
    requested.atTime := 5
    issued.atTime := 8
    timing := .priorToProceeding .yes .unknown}
  requestedDate.eventTime := 5
  relevantOrderReviewAt := 8
  noEarlierEndingBeforeDay := some (date 2 5)}
private def onlyEarlierRequest := {stay with
  ban.requested.atTime := 5
  requestedDate.eventTime := 5}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem holder_legitimation_for_discharge_does_not_create_a_right_to_demand :
    (instrument.paidToHolder paid asOf).established ∧
    (instrument.dischargeExtent paid asOf).2 = some 220 ∧
    (instrument.noDemandFromPossessionAlone (holder third asOf) asOf).established ∧
    ({identifiedDemand with right.person := third}.dueAgainstSurrender instrument asOf).established false ∧
    (instrument.noDemandFromPossessionAlone (holder creditor asOf) asOf).established ∧
    (identifiedDemand.dueAgainstSurrender instrument asOf).established ∧
    (acquiredDemand.dueAgainstSurrender instrument asOf).established ∧
    (instrument.paidToHolder {paid with payee.possessesOriginal := .no} asOf).established false ∧
    (instrument.paidToHolder {paid with performed.established := .no} asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_identified_creditors_same_claim_needs_a_current_surrender_or_proper_tender :
    (identifiedDemand.dueAgainstSurrender instrument asOf).established ∧
    openGuard (unprovedDemand.dueAgainstSurrender instrument asOf) ∧
    (({identifiedDemand with applicableSurrender.remainsAssignedToThisDemandAtAssessment := .no}).dueAgainstSurrender
      instrument asOf).established false ∧
    openGuard (identifiedDemand.dueAgainstSurrender {instrument with dueAt := .unknown} asOf) ∧
    (instrument.dischargeExtent paid asOf).2 = some 220 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem the_clauses_loss_public_notice_requirements_and_actual_order_are_separate :
    (instrument.maySeekAnnulment lost noDeparture 16).established ∧
    (instrument.maySeekAnnulment restored noDeparture asOf).established false ∧
    (instrument.maySeekAnnulment lost departure asOf).established false ∧
    (namedStateRule.annulmentBasis application instrument lost noDeparture asOf).established ∧
    (assigneesFile.annulmentBasis otherApplicant instrument lost noDeparture asOf).established ∧
    (purePossessorFile.annulmentBasis otherApplicant instrument lost noDeparture asOf).established false ∧
    openGuard (({namedStateRule with state := "Eindeutig anderes Land"}).annulmentBasis
      application instrument lost noDeparture asOf) ∧
    (instrument.effectiveAnnulment application resolution asOf).established ∧
    (instrument.effectiveAnnulment application resolution 25).established false ∧
    ((instrument.effectiveAnnulment earlyApplication earlyResolution asOf).gaps.any (·.evidence == .disputed)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

theorem the_actual_stay_moves_the_limitation_clock_from_the_applications_date_for_its_protected_holder :
    (clock.suspends instrument stay).established ∧
    (clock.endBoundary instrument stay).2 = some (date 2 10) ∧
    (clock.endBoundary instrument unrequestedStay).2 = some (date 2 7) ∧
    (clock.suspends instrument unrequestedStay).established false ∧
    ({clock with applicant := third}.endBoundary instrument stay).2 = none ∧
    ((clock.suspends instrument preIssueOrder).gaps.any (·.evidence == .disputed)) ∧
    (clock.endBoundary instrument preIssueOrder).2 = none ∧
    (clock.suspends instrument onlyEarlierRequest).established ∧
    ({clock with calendarBasisEstablished := .unknown}.suspends instrument stay).established ∧
    ({clock with calendarBasisEstablished := .unknown}.endBoundary instrument stay).2 = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private def casePrefix := "named-bearer-"
private def finding (id source content : String) (guard : Guard) : Branch String :=
  ⟨casePrefix ++ id,[source],key.promise,content,guard,none⟩

private def performance (id story : String) (q : Redemption := paid) (demand : DemandByCreditor := identifiedDemand)
    (current : Holding := holder third asOf) : PackageCase :=
  let (extent,amount) := instrument.dischargeExtent q asOf
  ⟨casePrefix ++ id,story,[
    finding "actual-payment" NamedBearerInstruments.dischargeSource "Die tatsächliche Leistung an den gegenwärtigen Inhaber ist als Befreiungsgrund belegt."
      (instrument.paidToHolder q asOf),
    finding "discharge-extent" NamedBearerInstruments.dischargeSource
      (amount.elim "Der Betrag der Befreiung ist offen." (fun cents => s!"Die Befreiung umfasst {cents} Cent.")) extent,
    finding "no-possession-claim" noEntitlementSource
      "Die bloße Inhaberstellung verschafft für diese Urkunde kein Recht, die Leistung zu verlangen."
      (instrument.noDemandFromPossessionAlone current asOf),
    finding "demand-against-surrender" surrenderSource "Die aus der Urkunde berechtigte Person kann die fällige Leistung gegen Aushändigung verlangen."
      (demand.dueAgainstSurrender instrument asOf)
  ],some asOf,[],[]⟩

private def procedure (id story : String) (loss : DocumentLoss := lost) (terms : AnnulmentTerms := noDeparture)
    (file : NoticeFile := proceeding) (assessment : Tick := asOf) (app : Application := application)
    (order : Annulment := resolution) : PackageCase :=
  ⟨casePrefix ++ id,story,[
    finding "loss-and-terms" annulmentSource "Verlust oder Vernichtung und Urkundeninhalt eröffnen das Aufgebot im geprüften Umfang."
      (instrument.maySeekAnnulment loss terms assessment),
    finding "notice-requirements" annulmentSource "Im konkreten Aufgebotsverfahren sind die einschlägigen Bekanntmachungen und die Frist belegt."
      (file.annulmentBasis app instrument loss terms assessment),
    finding "actual-court-act" annulmentSource "Das Gericht hat die konkrete Urkunde durch operativen Ausschließungsbeschluss für kraftlos erklärt."
      (instrument.effectiveAnnulment app order assessment)
  ],some assessment,[],[]⟩

private def limitation (id story : String) (frame : LimitationReview := clock) (file : StayReview := stay) : PackageCase :=
  let (checked,boundary) := frame.endBoundary instrument file
  ⟨casePrefix ++ id,story,[
    finding "stay" staysSource "Die tatsächlich erwirkte Sperre hemmt die Verjährung zugunsten des konkreten Antragstellers."
      (frame.suspends instrument file),
    finding "limitation-end" staysSource (boundary.elim "Die Grenze nach Ablauf der Verjährungsfrist ist offen."
      (fun limit => "Der erste Kalendertag nach Ablauf der Verjährungsfrist ist der " ++ dateText limit ++ "."))
      checked
  ],some frame.assessedAt,[],[]⟩

def package : Package := ⟨"named-creditor-bearer-instruments","Inhaberleistung bei benanntem Gläubiger nach § 808 BGB",[
  performance "payment-to-holder" "Die Leistung geht an den tatsächlichen Inhaber, während Ruth in der Urkunde als Gläubigerin bezeichnet ist.",
  performance "creditor-is-holder" "Ruth hält auch selbst die Urkunde. Ihr Anspruch folgt aus ihrem bezeichneten Recht, dessen Ausübung gegen Aushändigung geprüft wird."
    (current := holder creditor asOf),
  performance "holder-demands" "Jascha beruft sich allein auf seine Inhaberstellung."
    (demand := {identifiedDemand with right.person := third}),
  performance "acquired-right" "Jascha macht das nachweislich abgetretene Recht aus der Urkunde geltend. Die Aushändigung ist seiner Forderung zugeordnet."
    (demand := acquiredDemand),
  performance "tender-open" "Die Gläubigerstellung ist belegt. Ein Nachweis für die konkret erforderliche Aushändigung fehlt."
    (demand := unprovedDemand),
  performance "payment-not-proved" "Die Zahlung wurde behauptet und ausdrücklich widerlegt."
    (q := {paid with performed.established := .no}),
  procedure "actual-annulment" "Das von Ruth beantragte Aufgebot endet mit einem nachgewiesenen Ausschließungsbeschluss.",
  procedure "before-annulment" "Der Antrag liegt vor. Der gerichtliche Beschluss liegt nach dem geprüften Zeitpunkt." (assessment := 25),
  procedure "annulment-before-issue" "Der bestätigte gerichtliche Beschluss liegt laut Akte vor der eindeutigen Ausgabe dieser Urkunde."
    (app := earlyApplication) (order := earlyResolution),
  procedure "scoped-state-rule" "Eine im synthetischen Fall vorgegebene Landesregel zu Bekanntmachung und Frist ist für das Verfahren nachgewiesen."
    (file := namedStateRule),
  procedure "unresolved-procedure" "Die einschlägigen Bekanntmachungsregeln sind noch zu klären."
    (file := {proceeding with legalScope := .unknown}),
  procedure "assignee-applies" "Der Antragsteller hat das Recht aus der Urkunde erworben. Das Aufgebotsverfahren ist ordnungsgemäß eingeleitet."
    (file := assigneesFile) (assessment := 25) (app := otherApplicant),
  procedure "former-possessor-alone" "Der frühere Inhaber beantragt das Aufgebot, obwohl er das Recht aus der Urkunde nachweislich nicht geltend machen kann."
    (file := purePossessorFile) (assessment := 25) (app := otherApplicant),
  procedure "clause-excludes-annulment" "Das genau bezeichnete Original enthält einen wirksamen Ausschluss." (terms := departure) (assessment := 25),
  procedure "recovered-before-application" "Das frühere Original wurde vor der Einleitung wiedergefunden." (loss := restored) (assessment := 25),
  limitation "actual-stay" "Der belegte Antrag auf Zahlungssperre und die Verfahrenserledigung begrenzen drei ausgeschlossene Kalendertage.",
  limitation "mere-stay-application" "Der Sperrantrag ist gestellt. Ein gerichtliches Zahlungsverbot wurde nachweislich nicht erlassen."
    (file := unrequestedStay),
  limitation "stay-before-issue" "Nach der Akte wurde die Zahlungssperre bereits vor Ausgabe der konkreten Urkunde erlassen."
    (file := preIssueOrder),
  limitation "only-request-before-issue" "Der Antrag lag schon vor Ausgabe der Urkunde vor. Der gerichtliche Erlass erfolgte danach."
    (file := onlyEarlierRequest),
  limitation "clock-start-open" "Die Zahlungssperre ist belegt. Die rechtliche Einordnung der Ausgangsgrenzen der Verjährung bleibt offen."
    (frame := {clock with calendarBasisEstablished := .unknown})
]⟩

end GermanLegalLean.BGB.NamedBearerInstrumentCases
