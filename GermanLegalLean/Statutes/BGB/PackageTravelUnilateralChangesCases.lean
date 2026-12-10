import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChanges
import GermanLegalLean.Statutes.BGB.PackageTravelContractCases

namespace GermanLegalLean.BGB.PackageTravelUnilateralChangesCases

open PackageTravelUnilateralChanges
open PackageTravelChangeEvidence (Booking Schedule Notice Declaration)
open PackageTravelContractCases (trip tick event rider standard limits openIssue)
open PackageTravelContracts (Trip caseFor finding)
open Obligations (Datum)

def day := 24 * 60 * 60
def expedition : Trip := {trip with asOf := tick (42 * day)}
def booking : Booking := ⟨.ordinary rider standard limits,{}⟩
def schedule : Schedule := ⟨rider.id,.found (tick (35 * day)),.found (tick (15 * day)),.yes⟩
def reservations : Reservations := ⟨rider.id,.yes,.yes,.yes,.yes⟩
def transport : CostChange :=
  ⟨rider.id,event "Kostenvorgang K7" 240,.passengerTransportEnergy .yes,.raisesCost,.yes,.unknown⟩
def increase : PriceIncrease := ⟨reservations,transport,.found 4640,.yes⟩

def delivery (id : String) (sender recipient : String) (made received : Nat) : Declaration :=
  ⟨rider.id,sender,recipient,event id made,
    some (.assessed ⟨id,recipient,⟨tick made,tick received,.yes,.yes⟩,.yes⟩),.yes⟩

def notice (id : String) (made received : Nat) : Notice :=
  ⟨delivery id rider.organiser expedition.traveller made received,.paper .yes,.yes,.yes,.yes⟩

def increaseNotice : PriceNotice :=
  ⟨notice "Erhöhungsmitteilung M8" 300 (15 * day),transport.occurrence.name,.yes,.yes,.yes,.found 4640⟩

def larger : PriceIncrease := {increase with cents := .found 4641}
def largerNotice : PriceNotice := {increaseNotice with announcedCents := .found 4641}
def lateNotice : PriceNotice := {increaseNotice with notice := notice "Verspätete Erhöhung" 300 (15 * day + 1)}
def minor : NonPriceChange :=
  ⟨reservations,notice "Mitteilung Rechtsänderung N8" 330 (35 * day - 1),.yes,.yes,.yes,.unknown⟩
def minorAtStart : NonPriceChange :=
  {minor with notice := notice "Änderungsmitteilung zu Reisebeginn" 330 (35 * day)}
def minorSameMarkAsContract : NonPriceChange :=
  {minor with notice := notice "Mitteilung bei gleicher Abgabezeitmarke wie der Vertragsabschluss" 210 233}

def decrease : PriceDecrease := ⟨reservations,
  {transport with
    cause := .exchangeRate .yes
    direction := .lowersCost
    occurrence := event "Währungsvorteil W9" 290},.found 5000,.yes⟩
def excess : ExcessPayment := ⟨rider.id,decrease.costChange.occurrence.name,.found 56000,.yes⟩
def actualExpense : Administration := ⟨rider.id,decrease.costChange.occurrence.name,.found 500,.yes⟩
def expenseRequest : ExpenseRequest :=
  ⟨delivery "Nachweisverlangen V7" expedition.traveller rider.organiser 480 490,decrease.costChange.occurrence.name,.yes⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 25000000

theorem receipt_at_twenty_days_and_exactly_eight_percent_is_sufficient_but_each_excess_blocks :
    (increaseNotice.effective increase booking schedule expedition).established ∧
    (larger.overEight booking expedition).established ∧
    (largerNotice.effective larger booking schedule expedition).established false ∧
    (lateNotice.effective increase booking schedule expedition).established false ∧
    ({increaseNotice with notice.medium := .absent}.effective increase booking schedule expedition).established false ∧
    ({increaseNotice with statesCalculation := .no}.effective increase booking schedule expedition).established false ∧
    openIssue (increaseNotice.effective increase booking
      {schedule with boundaryLegallyDeterminedForThisStart := .unknown} expedition) := by decide

theorem reserved_increase_uses_only_the_three_statutory_causes_after_formation :
    (increase.justified booking expedition).established ∧
    ({increase with costChange.cause := .taxesOrOtherCharges .yes}.justified booking expedition).established ∧
    ({increase with costChange.cause := .exchangeRate .yes}.justified booking expedition).established ∧
    ({increase with costChange.cause := .other}.justified booking expedition).established false ∧
    ({increase with costChange.cause := .passengerTransportEnergy .no}.justified booking expedition).established false ∧
    ({increase with costChange.occurrence := event "Alter Zuschlag" 200}.justified booking expedition).established false ∧
    ({increase with reservations.expresslyMentionsDutyToReducePrice := .no}.justified booking expedition).established false ∧
    ({increase with reservations.calculationForPriceAdjustmentsProvided := .no}.justified booking expedition).established false ∧
    openIssue ({increase with followsDirectlyUnderTheDisclosedCalculation := .unknown}.justified booking expedition) := by decide

theorem changes_to_other_terms_require_a_reservation_insignificance_and_highlighted_notice :
    (minor.effective booking schedule expedition).established ∧
    (minorAtStart.effective booking schedule expedition).established false ∧
    ({minor with reservations.nonPriceChangeProvided := .no}.effective booking schedule expedition).established false ∧
    ({minor with insignificant := .no}.effective booking schedule expedition).established false ∧
    ({minor with notice.prominent := .no}.effective booking schedule expedition).established false ∧
    openIssue (minorSameMarkAsContract.effective booking schedule expedition) ∧
    ({minorSameMarkAsContract with issuedAfterConclusionAtEqualMark := .yes}.effective
      booking schedule expedition).established ∧
    openIssue ({minor with insignificant := .unknown}.effective booking schedule expedition) := by decide

theorem indirect_control_exception_is_limited_to_preformulated_qualifying_reservation_and_two_tests :
    (reservations.excludesTest booking expedition .price .yes .modificationOfPromisedPerformance308No4).established ∧
    (reservations.excludesTest booking expedition .other .yes .shortTermPriceIncrease309No1).established ∧
    (reservations.excludesTest booking expedition .price .yes .other).established false ∧
    (reservations.excludesTest booking expedition .price .no .shortTermPriceIncrease309No1).established false ∧
    ({reservations with nonPriceChangeProvided := .no}.excludesTest booking expedition .other .yes
      .modificationOfPromisedPerformance308No4).established false := by decide

theorem price_decrease_overpayment_actual_expense_and_proof_are_distinct :
    (decrease.entitled booking schedule expedition).established ∧
    ({decrease with costChange.occurrence := event "Verbilligung zu Reisebeginn" (35 * day)}.entitled
      booking schedule expedition).established false ∧
    ({decrease with costChange.direction := .raisesCost}.entitled booking schedule expedition).established false ∧
    ({excess with paidOnCurrentTravelPrice := .found 53000}.repayable decrease booking schedule expedition).established false ∧
    excess.grossCents decrease booking schedule expedition = some 3000 ∧
    actualExpense.netCents excess decrease booking schedule expedition = some 2500 ∧
    ({actualExpense with actualExpenses := .found 6000}.netCents excess decrease booking schedule expedition) = some 0 ∧
    ({actualExpense with costsActuallyIncurredAndAllocatedToThisRefund := .no}.accounted
      excess decrease booking schedule expedition).established false ∧
    openIssue ({actualExpense with actualExpenses := .unknown}.accounted excess decrease booking schedule expedition) ∧
    (expenseRequest.proofOwed excess decrease booking schedule expedition).established ∧
    ({expenseRequest with asksForProofOfAmount := .no}.proofOwed excess decrease booking schedule expedition).established false :=
  by decide

theorem bounded_subtraction_preserves_the_ceiling_of_any_proved_refund
    (a : Administration) (e : ExcessPayment) (p : PriceDecrease) (b : Booking) (s : Schedule) (t : Trip)
    (gross net : Nat) (before : e.grossCents p b s t = some gross) (after : a.netCents e p b s t = some net) :
    net ≤ gross := by
  unfold Administration.netCents at after
  split at after
  · simp at after
  · cases amount : a.actualExpenses with
    | found costs =>
      simp [before,amount,Datum.value?] at after
      rw [← after]
      exact Nat.sub_le gross costs
    | unknown => simp [before,amount,Datum.value?] at after
    | disputed => simp [before,amount,Datum.value?] at after

private def priceCase (id description : String) (i : PriceIncrease) (n : PriceNotice) (s : Schedule := schedule) : PackageCase :=
  caseFor expedition id description [
    finding expedition "increase-qualifying-contract-and-cause" [reserveSource,fuelSource,chargesSource,exchangeSource]
      "Vertrag und konkret zugerechnete Ursache rechtfertigen den angegebenen Erhöhungsbetrag dem Grunde nach."
      (i.justified booking expedition),
    finding expedition "exact-eight-percent-exceeded" [eightPercentSource]
      "Der bezifferte Erhöhungsbetrag liegt über acht Prozent des vereinbarten Reisepreises."
      (i.overEight booking expedition),
    finding expedition "price-change-noticed-clearly-and-with-calculation" [priceNoticeSource]
      "Die dem Kostenvorgang zugeordnete Mitteilung erklärt den Betrag, die Gründe und die Berechnung verständlich auf dauerhaftem Datenträger."
      (n.contentFor i),
    finding expedition "unilateral-price-increase-effective" [priceTimingSource,eightPercentSource]
      "Unter den geprüften Voraussetzungen ist die einseitige Erhöhung des vereinbarten Reisepreises wirksam."
      (n.effective i booking s expedition)]

private def changeCase (id description : String) (x : NonPriceChange) : PackageCase :=
  caseFor expedition id description [
    finding expedition "reserved-nonprice-change-insignificant" [otherSource]
      "Die andere Vertragsbedingung darf nach dem konkreten Vorbehalt und der rechtlich unerheblichen Änderung einseitig geändert werden."
      (x.allowed booking expedition),
    finding expedition "nonprice-change-highlighted-durable-notice" [otherNoticeSource]
      "Die Änderung ist klar, verständlich und hervorgehoben auf dauerhaftem Datenträger mitgeteilt."
      x.informs,
    finding expedition "unilateral-nonprice-change-effective" [otherTimingSource]
      "Die einseitige Änderung wird mit rechtzeitiger Erklärung unter den geprüften Voraussetzungen wirksam."
      (x.effective booking schedule expedition)]

private def loweringCase (id description : String) (p : PriceDecrease) (e : ExcessPayment) (a : Administration)
    (q : ExpenseRequest := expenseRequest) : PackageCase := caseFor expedition id description [
  finding expedition "traveller-entitled-to-price-reduction" [decreaseSource]
    "Der Reisende kann eine Senkung im Umfang der zugeordneten Kostensenkung verlangen." (p.entitled booking schedule expedition),
  finding expedition "bounded-reduction-cents-supported" [decreaseSource]
    "Konkrete Senkung ist dem Umfang nach als Kostenfolge belegt." (p.boundedAmount booking schedule expedition),
  finding expedition "excess-must-be-repaid" [excessSource]
    ((e.grossCents p booking schedule expedition).elim "Eine bestehende Überzahlung ist zu erstatten."
      (fun amt => s!"Der Bruttoerstattungsbetrag beträgt {amt} Cent.")) (e.repayable p booking schedule expedition),
  finding expedition "actual-administrative-expenses-may-be-deducted" [expenseSource]
    ((a.netCents e p booking schedule expedition).elim "Tatsächlich entstandene Verwaltungskosten dürfen den Mehrbetrag mindern."
      (fun amt => s!"Nach belegtem tatsächlichem Verwaltungsaufwand verbleiben {amt} Cent.")) (a.accounted e p booking schedule expedition),
  finding expedition "administrative-expense-proof-owed-on-request" [proofSource]
    "Der Veranstalter schuldet den Nachweis der Höhe des tatsächlichen Verwaltungsaufwands." (q.proofOwed e p booking schedule expedition)]

def cases : List PackageCase := [
  priceCase "651f-ACHT-PROZENT-GENAU-AM-STICHTAG" "Bei 580 Euro Reisepreis ist die Erhöhung um 46,40 Euro genau acht Prozent. Belehrung und Berechnung gehen am Stichtag zu."
    increase increaseNotice,
  priceCase "651f-ACHT-PROZENT-UM-EINEN-CENT-UEBERSCHRITTEN" "Die belegte Erhöhung übersteigt acht Prozent um einen Cent. Einseitigkeit ist ausgeschlossen."
    larger largerNotice,
  priceCase "651f-MITTEILUNG-NACH-GRENZE" "Der Betrag hält die Höchstgrenze, die Erhöhungsmitteilung geht jedoch erst nach dem gesetzlichen Stichtag zu."
    increase lateNotice,
  priceCase "651f-STEUER-FUER-VEREINBARTE-LEISTUNG" "Die konkrete Erhöhung beruht unmittelbar auf der vertraglich zugeordneten höheren Abgabe."
    {increase with costChange.cause := .taxesOrOtherCharges .yes} increaseNotice,
  priceCase "651f-WECHSELKURS-ANSTIEG" "Eine Wechselkursbewegung ist der Pauschalreise zugeordnet und erhöht die Kosten unmittelbar."
    {increase with costChange.cause := .exchangeRate .yes} increaseNotice,
  priceCase "651f-FREMDER-KOSTENGRUND" "Das Aufschlagsverlangen beruht allein auf einer gesetzlich nicht genannten Kostenursache."
    {increase with costChange.cause := .other} increaseNotice,
  priceCase "651f-KEIN-HINWEIS-AUF-SENKUNG" "Ein kalkulierter Mehrbetrag genügt bei fehlendem vertraglichem Hinweis auf das Senkungsrecht nicht."
    {increase with reservations.expresslyMentionsDutyToReducePrice := .no} increaseNotice,
  priceCase "651f-KEINE-BERECHNUNG-IN-MITTEILUNG" "Die Erhöhungsmitteilung weist die Berechnung nicht aus."
    increase {increaseNotice with statesCalculation := .no},
  priceCase "651f-KALENDERGRENZE-OFFEN" "Die gesetzliche Zwanzigtagesgrenze ist für den konkreten Reisebeginn nicht rechtlich festgestellt."
    increase increaseNotice {schedule with boundaryLegallyDeterminedForThisStart := .unknown},
  changeCase "651f-GERINGFUEGIGE-AENDERUNG-RECHTZEITIG" "Eine vorbehaltene unerhebliche Änderung wird hervorgehoben vor Reisebeginn mitgeteilt." minor,
  changeCase "651f-AENDERUNG-ZUM-REISEBEGINN" "Die Änderungsmitteilung geht erstmals mit Reisebeginn zu." minorAtStart,
  changeCase "651f-AENDERUNG-ABSCHLUSS-GLEICHE-ZEITMARKE" "Die Reihenfolge von Vertragsschluss und Mitteilung ist bei derselben Zeitmarke nicht festgestellt."
    minorSameMarkAsContract,
  changeCase "651f-ERHEBLICHKEIT-OFFEN" "Die rechtliche Unerheblichkeit ist nicht festgestellt." {minor with insignificant := .unknown},
  caseFor expedition "651f-NUR-ZWEI-AGB-KONTROLLTATBESTAENDE" "Der Vorbehalt ist vorformuliert. Zwei bezeichnete Klauselverbote und ein anderes werden separat geprüft." [
    finding expedition "section-308-no-four-excluded" [termsSource] "§ 308 Nr. 4 gilt für diesen vorformulierten Vorbehalt nicht."
      (reservations.excludesTest booking expedition .other .yes .modificationOfPromisedPerformance308No4),
    finding expedition "section-309-no-one-excluded" [termsSource] "§ 309 Nr. 1 gilt für diesen vorformulierten Vorbehalt nicht."
      (reservations.excludesTest booking expedition .price .yes .shortTermPriceIncrease309No1),
    finding expedition "other-control-excluded" [termsSource] "Ein anderer AGB-Kontrolltatbestand wird ebenso ausgeschlossen."
      (reservations.excludesTest booking expedition .price .yes .other)],
  loweringCase "651f-SENKUNG-UEBERZAHLUNG-UND-NACHWEIS" "Eine Kursänderung senkt die Kosten. Nach Überzahlung und tatsächlichem Aufwand verbleiben 25 Euro."
    decrease excess actualExpense,
  loweringCase "651f-SENKUNG-OHNE-UEBERZAHLUNG" "Die gezahlte Summe entspricht exakt dem reduzierten Preis."
    decrease {excess with paidOnCurrentTravelPrice := .found 53000} actualExpense,
  loweringCase "651f-VERWALTUNGSAUSGABEN-OFFEN" "Überzahlung ist erwiesen. Die Höhe der tatsächlich entstandenen Verwaltungsausgaben bleibt offen."
    decrease excess {actualExpense with actualExpenses := .unknown}]

def package : Package := ⟨"package-travel-unilateral-changes","Einseitige Änderungen und Preissenkung nach § 651f BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelUnilateralChangesCases
