import GermanLegalLean.Statutes.BGB.NamedBearerInstruments

namespace GermanLegalLean.Verification.IndependentNamedBearer

open GermanLegalLean.BGB

open BearerDebtInstruments BearerDebtPerformance

set_option maxRecDepth 70000
set_option maxHeartbeats 100000000

private def key : BearerDebtInstruments.Key := ⟨"Inhaberpapier LH29","Wiebke Hoffrichter","Auszahlung aus LH29"⟩
private def bearer := "Bastian Leonhardt"
private def paper : Instrument :=
  ⟨key,⟨"Ausfertigung A9",92,.yes⟩,.mechanicalName .yes,.ordinary .yes,.money "EUR",.found 111,.yes,.yes,.yes,.yes⟩
private def issued : Circulation := ⟨key,⟨"In den Umlauf gelangt H2",105,.yes⟩,.withWill .yes,.yes,.unknown⟩
private def voluntaryClassificationPending : Circulation := {issued with route := .unknown}
private def stolen : Circulation := {
  issued with
  route := .withoutWill .theft ⟨"Entziehung F19",99,.yes⟩ .yes .unknown
}
private def death : IssuerEvent :=
  ⟨key,key.issuer,.death,⟨"Tod nach Unterzeichnung",101,.yes⟩,.yes,.unknown,.unknown⟩
private def holdings (asOf : Tick) : Holding := ⟨key,bearer,asOf,.yes,.yes⟩
private def unauthorized (asOf : Tick) : Holding := {holdings asOf with authorizedToDispose := .no}
private def preparedPayment : Redemption :=
  ⟨key,key.issuer,unauthorized 118,⟨"Kontozahlung 771",118,.yes⟩,.money "EUR",.found 42000,.found 75000,.yes,.yes,.unknown⟩
private def handoff : Redelivery :=
  ⟨key,holdings 116,key.issuer,⟨"Angebot U63",116,.yes⟩,.tender,.yes,.yes,.yes,.unknown⟩
private def exactPhysical : Redelivery := {
  handoff with
  kind := .actual
  act := ⟨"Original tatsächlich überreicht",118,.yes⟩
  deliveredFrom := unauthorized 118
}
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

open BearerPaperCancellation BearerPaymentStay NamedBearerInstruments
open Deadlines (Date)
open LimitationSuspension (ClockInput)

private def day (year : Int) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month date
private def creditor := "Nele Stiegler"
private def named : InstrumentWithNamedCreditor := ⟨key,creditor,issued.act,.money "EUR",.found 111,.yes,.yes,.yes,.yes,.yes⟩
private def request : DemandByCreditor :=
  ⟨⟨key,creditor,.namedCreditor,132,.yes⟩,{handoff with deliveredFrom.holder := creditor},.yes⟩
private def successor := "Rechtsnachfolgerin Sylvia Möller"
private def assignedDemand : DemandByCreditor :=
  ⟨⟨key,successor,.transferred creditor "rechtswirksame Abtretung 128",132,.yes⟩,
    {handoff with deliveredFrom.holder := successor},.yes⟩
private def loss : DocumentLoss := ⟨key,⟨"Abhandenkommen P5",121,.yes⟩,.missing,.yes,.unknown,.missingThrough 800 .yes⟩
private def app : Application := ⟨key,"Aufgebotsverfahren W23",bearer,"Amtsgericht N44",⟨"Erstantrag W23",131,.yes⟩,
  .yes,.yes,.yes,.yes,.yes,.unknown⟩
private def notice : NoticeFile := ⟨key,app.proceeding,"Hessen",
  ⟨key,bearer,.transferred creditor "rechtswirksame Abtretung 129",131,.yes⟩,.yes,.federal "Hessen" .yes,.yes⟩
private def judicial : Annulment := ⟨key,app.proceeding,app.court,bearer,⟨"Ausschließungsbeschluss S6",146,.yes⟩,.yes,.yes,.unknown⟩
private def ban : PaymentBan := ⟨key,app.proceeding,app.court,bearer,⟨"Sperrantrag K24",128,.yes⟩,
  ⟨"Gerichtliche Sperre M83",136,.yes⟩,key.issuer,.yes,.yes,.yes,.duringProceeding .unknown,.unknown⟩
private def close : ProceduralConclusion :=
  ⟨key,app.proceeding,⟨"Rechtliche Erledigung D4",145,.yes⟩,⟨"Rechtliche Erledigung D4",145,day 2026 2 4,.yes⟩,.yes⟩
private def stay : StayReview := {
  key,applicant := bearer,application := app,ban,
  requestedDate := ⟨ban.requested.name,128,day 2026 1 30,.yes⟩,
  relevantOrderReviewAt := 139,asOfTick := 800,asOf := day 2026 2 10,courtConclusion := some close
}
private def claimClock : ClockInput := ⟨key.promise,day 2026 2 1,day 2026 2 6,.yes,30⟩
private def deadline : LimitationReview := ⟨key,bearer,800,day 2026 2 10,claimClock,.yes,[],.unknown⟩
private def earlyBan : StayReview := {
  stay with
  ban.requested.atTime := 99
  ban.issued.atTime := 104
  ban.timing := .priorToProceeding .yes .unknown
  requestedDate.eventTime := 99
  relevantOrderReviewAt := 104
  noEarlierEndingBeforeDay := some (day 2026 2 4)
}
private def earlyRequest : StayReview := {
  earlyBan with ban.issued.atTime := 106, relevantOrderReviewAt := 106
}
private def sameMark : StayReview := {earlyBan with ban.issued.atTime := 105,relevantOrderReviewAt := 105}
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def sameDate (actual : Option Date) (expected : Date) : Bool := actual.any (fun date => compare date expected == .eq)

theorem a_named_creditors_paper_is_legitimating_for_actual_payment_without_giving_an_independent_claim_to_the_holder :
    (named.paidToHolder preparedPayment 132).established ∧
    (named.dischargeExtent preparedPayment 132).2 = some 42000 ∧
    (named.noDemandFromPossessionAlone (unauthorized 132) 132).established ∧
    (named.noDemandFromPossessionAlone {holdings 132 with holder := creditor} 132).established ∧
    (request.dueAgainstSurrender named 132).established ∧
    ({request with right.canEnforceTheRightFromThisDocument := .no}.dueAgainstSurrender named 132).established false ∧
    ({request with applicableSurrender.remainsAssignedToThisDemandAtAssessment := .no}.dueAgainstSurrender named 132).established false ∧
    (named.paidToHolder {preparedPayment with performed.established := .no} 132).established false ∧
    ({named with dischargeByPerformanceToAnyHolderInThisDocument := .no}.paidToHolder preparedPayment 132).established false := by decide

theorem a_clause_in_this_exact_paper_and_the_correct_scope_of_public_notice_are_checked :
    (named.maySeekAnnulment loss (.statute .yes) 800).established ∧
    (named.maySeekAnnulment loss (.departure key "Klausel K9 in der Urkunde" .yes) 800).established false ∧
    openIssue (named.maySeekAnnulment loss (.departure {key with document := "Fremde Urkunde"} "Klausel L31" .yes) 800) ∧
    (notice.annulmentBasis app named loss (.statute .yes) 800).established ∧
    openIssue ({notice with legalScope := .federal "Sachsen" .yes}.annulmentBasis app named loss (.statute .yes) 800) ∧
    (named.effectiveAnnulment app judicial 800).established ∧
    openIssue (named.effectiveAnnulment app {judicial with proceeding := "Fremde Akte"} 800) := by decide

theorem a_real_payment_stay_uses_the_request_and_ends_only_by_the_assigned_legal_affair :
    (deadline.suspends named stay).established ∧
    sameDate (deadline.endBoundary named stay).2 (day 2026 2 9) ∧
    openIssue (deadline.suspends named {stay with applicant := "Fremde Anspruchstellerin"}) ∧
    (deadline.endBoundary named {stay with courtConclusion := some {close with proceeding := "Fremde Akte"}}).2.isNone ∧
    sameDate (deadline.endBoundary named {stay with ban.actualOrderForThisBearerPaper := .no}).2 (day 2026 2 6) := by decide

theorem lawful_successor_and_bare_former_holder_are_treated_separately :
    (assignedDemand.dueAgainstSurrender named 132).established ∧
    openIssue ({assignedDemand with right.assessedAt := 133}.dueAgainstSurrender named 132) ∧
    (named.noDemandFromPossessionAlone (unauthorized 132) 132).established ∧
    (named.maySeekAnnulment loss (.statute .yes) 800).established ∧
    ({notice with applicantsRight.canEnforceTheRightFromThisDocument := .no}.annulmentBasis app named loss (.statute .yes) 800).established false ∧
    openIssue ({notice with applicantsRight.origin := .unknown}.annulmentBasis app named loss (.statute .yes) 800) ∧
    (notice.annulmentBasis app named loss (.statute .yes) 800).established := by decide

theorem any_operative_stay_must_be_bound_to_an_already_issued_document :
    earlyBan.ban.issued.atTime < named.issued.atTime ∧
    hasDispute (deadline.suspends named earlyBan) ∧
    (deadline.endBoundary named earlyBan).2.isNone ∧
    (deadline.suspends named earlyRequest).established ∧
    sameDate (deadline.endBoundary named earlyRequest).2 (day 2026 2 9) ∧
    openIssue (deadline.suspends named sameMark) ∧
    (deadline.endBoundary named sameMark).2.isNone ∧
    ({deadline with banFollowsDocumentIssueIfAtSameTime := .yes}.suspends named sameMark).established := by decide

theorem operative_annulment_follows_the_issue_but_does_not_reprove_material_standing :
    (named.effectiveAnnulment app judicial 800).established ∧
    hasDispute (named.effectiveAnnulment {app with submitted.atTime := 99} {judicial with decision.atTime := 104} 800) ∧
    openIssue (named.effectiveAnnulment {app with submitted.atTime := 99} {judicial with decision.atTime := 105} 800) ∧
    (named.effectiveAnnulment {app with submitted.atTime := 99} {judicial with decision.atTime := 105} 800 .yes).established := by decide

#print axioms a_named_creditors_paper_is_legitimating_for_actual_payment_without_giving_an_independent_claim_to_the_holder
#print axioms a_clause_in_this_exact_paper_and_the_correct_scope_of_public_notice_are_checked
#print axioms a_real_payment_stay_uses_the_request_and_ends_only_by_the_assigned_legal_affair
#print axioms lawful_successor_and_bare_former_holder_are_treated_separately
#print axioms any_operative_stay_must_be_bound_to_an_already_issued_document

#print axioms operative_annulment_follows_the_issue_but_does_not_reprove_material_standing

end GermanLegalLean.Verification.IndependentNamedBearer
