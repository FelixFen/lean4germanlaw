import GermanLegalLean.Statutes.BGB.InterestCouponRights

namespace GermanLegalLean.Verification.IndependentInterestCoupons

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

open InterestCouponRights
open BearerPaperCancellation (PaperKind)

private def couponKey : Key := ⟨"Zinskupon L29-A1",key.issuer,"Zins Q1 aus LH29"⟩
private def couponPaper : Instrument := {paper with key := couponKey,signedAt := ⟨"Kupon gezeichnet",109,.yes⟩}
private def couponIssue : Circulation := {issued with key := couponKey,act := ⟨"Kupon tatsächlich begeben",114,.yes⟩}
private def coupon : Coupon := ⟨couponPaper,couponIssue,.interestCoupon,.yes⟩
private def connection : InterestLink := ⟨key,coupon,.yes⟩
private def difference : PrincipalChange := ⟨key,⟨"Hauptschuld erloschen",128,.yes⟩,.debtExtinguished,.yes,.unknown⟩
private def earlyChange : PrincipalChange := {difference with occurrence.atTime := 111}
private def frame : RedemptionFrame := ⟨key,⟨"Tatsächliche Einlösung R14",146,.yes⟩,"EUR",.found 9000,.yes⟩
private def line : CouponAccount := ⟨connection,.changed difference (.statutory .yes),.missing frame.exchange.name .yes,.found 1500,.yes⟩
private def actualReturn : CouponReturn := .returned couponKey ⟨"Rückgabe des Originals",146,.yes⟩ .yes
private def failedAttempt : CouponReturn := .returned couponKey ⟨"Nicht erfolgter einzelner Versuch",142,.no⟩ .unknown
private def laterAttempt : CouponReturn := .returned couponKey ⟨"Rückgabe erst bei späterer Gelegenheit",166,.yes⟩ .yes
private def aggregate (summary : RetentionReview) : Guard × Option Nat := summary.maximum paper issued frame 157

theorem every_economic_change_is_checked_on_the_exact_issued_interest_paper_and_under_its_own_terms :
    ([ChangeKind.debtExtinguished,.interestRemoved,.interestChanged].all (fun kind =>
      (connection.survives paper issued 157 {difference with kind} (.statutory .yes)).established)) ∧
    (connection.survives paper issued 157 difference (.clause couponKey "Aufhebungsklausel" difference.occurrence.name .yes)).established false ∧
    openIssue (connection.survives paper issued 157 difference (.clause key "Klausel nur im Hauptpapier" difference.occurrence.name .yes)) ∧
    ({connection with coupon.kind := .annuityCoupon}.survives paper issued 157 difference (.statutory .yes)).established false ∧
    openIssue ({connection with principal.promise := "Fremdes Serienpapier"}.survives paper issued 157 difference (.statutory .yes)) := by decide

theorem a_proved_missing_coupon_limits_retention_to_its_payable_value_and_the_available_redemption :
    (aggregate ⟨[line],.yes⟩).2 = some 1500 ∧
    (RetentionReview.maximum ⟨[line],.yes⟩ paper issued {frame with outstandingAmount := .found 900} 157).2 = some 900 ∧
    (aggregate ⟨[{line with returnStatus := actualReturn}],.yes⟩).2 = some 0 ∧
    (aggregate ⟨[{line with returnStatus := .unknown}],.yes⟩).2.isNone ∧
    (aggregate ⟨[line],.unknown⟩).2.isNone ∧ (line.retention paper issued frame 157).2 = some 1500 := by decide

theorem the_continuity_rule_requires_known_issuance_before_the_precise_change :
    (connection.survives paper issued 157 difference (.statutory .yes)).established ∧
    (connection.survives paper issued 157 earlyChange (.statutory .yes)).established false ∧
    openIssue (connection.survives paper issued 157 {difference with occurrence.atTime := 114} (.statutory .yes)) ∧
    (connection.survives paper issued 157 {difference with occurrence.atTime := 114,afterCouponWasIssuedIfAtSameTime := .yes} (.statutory .yes)).established := by decide

theorem an_unproved_single_return_leaves_the_independent_return_file_open :
    openIssue (failedAttempt.missingFor couponKey frame 157) ∧
    openIssue (laterAttempt.missingFor couponKey frame 157) ∧
    (aggregate ⟨[{line with returnStatus := failedAttempt}],.yes⟩).2.isNone ∧
    (aggregate ⟨[{line with returnStatus := laterAttempt}],.yes⟩).2.isNone := by decide

#print axioms every_economic_change_is_checked_on_the_exact_issued_interest_paper_and_under_its_own_terms
#print axioms a_proved_missing_coupon_limits_retention_to_its_payable_value_and_the_available_redemption
#print axioms the_continuity_rule_requires_known_issuance_before_the_precise_change
#print axioms an_unproved_single_return_leaves_the_independent_return_file_open

end GermanLegalLean.Verification.IndependentInterestCoupons
