import GermanLegalLean.Statutes.BGB.HolidayWithdrawalConsequences

namespace GermanLegalLean.BGB.HolidayWithdrawalConsequenceCases

open Std.Time
open AvoidanceGrounds (Moment)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open HolidayRightsContracts (Accommodation TimeshareTerms)
open HolidayWithdrawalAndPayments
open HolidayWithdrawalConsequences

private def day (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2033 4 d,0⟩
private def tick (d : Day.Ordinal) : Tick := (day d).tick?.getD 0
private def event (d : Day.Ordinal) (label : String) : DatedOccurrence := ⟨⟨label,tick d,.yes⟩,day d,.yes⟩
private def consumer := "Jona Werner"
private def trader := "Kajüturlaub BN"
private def contract := "Wochenrecht BN3"
private def ref : ContractRef := ⟨contract,consumer,trader⟩
private def cabin : Accommodation := .partOfMovable "Übernachtungsboot U" "Doppelkabine K" .yes

private def arrangement : HolidayWithdrawalAndPayments.Subject :=
  let scope : HolidayRightsContracts.ContractContext :=
    ⟨⟨contract,consumer,trader,tick 9,.yes,.yes,.given .yes,.given .yes,.yes⟩,tick 30,
       some (event 9 "Wochenrecht abgeschlossen BN3")⟩
  let terms : TimeshareTerms := {
    price := ⟨contract,consumer,.yes⟩, grant := .promised .yes, duration := ⟨.legalMonths 36 .yes,[],.yes⟩,
    dwelling := .direct cabin, title := .otherRight, conveyedThisLegalUseRight := .yes,
    repeatedlyUsable := .yes, useForOvernightStays := .yes, period := .specified }
  ⟨⟨scope,"Nutzung der Doppelkabine für Übernachtungen",.timeshare terms⟩,.timeshare⟩

private def notice (kind : ReadingPacket) (stamp : DatedOccurrence) : DeliveryHistory :=
  .firstProven (.external ⟨ref,consumer,stamp.occurrence.name,kind,stamp,.yes,.yes,.yes,.unknown,none⟩)

private def clock : WithdrawalClock :=
  ⟨⟨arrangement,.mainAgreementOnly .yes,
    ⟨some ⟨ref,"Abschrift BN3",consumer,event 9 "Abschrift BN3 empfangen",.yes,none⟩,.yes⟩,
    notice .priorInformation (event 7 "Vollständige Vorinformation empfangen"),
    notice .withdrawalAdvisory (event 8 "Vollständige Belehrung empfangen"),.unknown⟩,
    .independent .yes,⟨.other,.other,[]⟩⟩

private def withdrawal : WithdrawalAct := {
  contract := ref, id := "Widerruf BN3-W", consumer, trader,
  dispatched := event 16 "Widerruf BN3-W abgesandt", clearlyWithdrawsThisContract := .yes, channel := .ordinary,
  receipt := ⟨some ⟨ref,"Widerruf BN3-W",trader,event 17 "Widerruf BN3-W zugegangen",.yes⟩,.yes⟩,
  form := {
    readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
    sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes}}

private def review : Review := ⟨arrangement,.reviewed clock withdrawal⟩

private def expense : Expense :=
  ⟨ref,"Vertragsgebühr BN3",(event 9 "Gebühr BN3 bezahlt").occurrence,.conclusion,.yes,.yes,.found 4800⟩

private def lodging : Remuneration :=
  ⟨ref,"Vergütung für Doppelkabine",.lodging,(event 14 "Doppelkabine benutzt").occurrence,.yes⟩

private def loss : LodgingLoss :=
  ⟨ref,cabin,(event 14 "Doppelkabine benutzt").occurrence,.yes,.yes,.yes,.yes,.yes,.found 50000,.found 16000⟩

private def inconsistentPool : Review :=
  let options := [cabin,Accommodation.building "Doppelkabine K" .yes]
  let changed := {arrangement with classification.terms := match arrangement.classification.terms with
    | .timeshare terms => .timeshare {terms with dwelling := .choice ⟨contract,"Quartierliste BN3",options,.yes⟩}
    | other => other}
  ⟨changed,.reviewed {clock with main.subject := changed} withdrawal⟩

private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 8000
set_option maxHeartbeats 18000000

theorem exercise_and_cost_allocation_are_separate_from_proof_of_payment :
    (withdrawal.effective clock).established ∧
    (expense.consumerExempt review).established ∧
    ({expense with paidByThisConsumer := .no}.consumerExempt review).established ∧
    ({expense with paidByThisConsumer := .no}.refundable review).established false ∧
    openIssue (expense.refundable {review with exercise := .unknown}) ∧
    ({expense with basis := .independent}.consumerExempt review).established false := by decide

theorem paid_costs_for_each_stage_are_reimbursed_and_the_amount_is_separately_provable :
    (expense.refundAmount review).2 = some 4800 ∧
    ({expense with basis := .performance}.refundable review).established ∧
    ({expense with basis := .unwinding, incurred.atTime := tick 21}.refundable review).established ∧
    ({expense with paidCents := .unknown}.refundable review).established ∧
    openIssue ({expense with paidCents := .unknown}.refundAmount review).1 ∧
    ({expense with contract.id := "Unbeteiligtes Geschäft"}.refundable review).established false := by decide

theorem no_remuneration_for_lodging_and_services_but_attributable_damage_remains_distinct :
    (lodging.excluded review).established ∧
    ({lodging with kind := .service}.excluded review).established ∧
    ({lodging with kind := .outside}.excluded review).established false ∧
    openIssue ({lodging with connectedWithThisPart := .unknown}.excluded review) ∧
    (loss.compensation review).2 = some 16000 ∧
    ({loss with improperUse := .no}.compensable review).established false ∧
    ({loss with causalLinkForThisPart := .no}.compensable review).established false := by decide

theorem the_amount_and_the_exact_lodging_cannot_be_substituted :
    ({loss with qualifyingPortionCents := .found 65000}.compensable review).established ∧
    ({loss with qualifyingPortionCents := .found 65000}.compensation review).1.established false ∧
    openIssue ({loss with qualifyingPortionCents := .unknown}.compensation review).1 ∧
    ({loss with accommodation := .building "Nachbarhaus" .yes}.compensable review).established false ∧
    openIssue ({loss with accommodation := .building "Doppelkabine K" .yes}.compensable review) ∧
    openIssue ({loss with useEvent.name := withdrawal.dispatched.occurrence.name}.compensable review) := by decide

theorem conflicting_pool_or_receipt_entries_and_foreign_use_do_not_support_compensation :
    openIssue (loss.compensable inconsistentPool) ∧
    openIssue ({loss with useEvent.name := "Widerruf BN3-W zugegangen"}.compensable review) ∧
    openIssue ({loss with useAttributedToThisConsumer := .unknown}.compensable review) ∧
    ({loss with useAttributedToThisConsumer := .no}.compensable review).established false := by decide

private def casePrefix := "holiday-withdrawal-consequences-"

private def finding (id source subject outcome : String) (g : Guard) : Branch String :=
  ⟨casePrefix ++ id,[source],subject,outcome,g,none⟩

private def amountText (statement : String) (amount : Option Nat) : String :=
  amount.elim statement (fun confirmed => s!"{statement} Der geprüfte Betrag beträgt {confirmed} Cent.")

private def demo (id description : String) (file : Review := review) (entry : Expense := expense)
    (payment : Remuneration := lodging) (damage : LodgingLoss := loss) : PackageCase :=
  let (refundCondition,refund) := entry.refundAmount file
  let (lossCondition,compensation) := damage.compensation file
  ⟨casePrefix ++ id,description,[
    finding "cost-exempt" costsSource entry.id "Der Verbraucher hat die bezeichnete Ausgabe infolge des Widerrufs nicht zu tragen."
      (entry.consumerExempt file),
    finding "refund" refundSource entry.id "Der Unternehmer hat dem Verbraucher die getragene Ausgabe zu erstatten."
      (entry.refundable file),
    finding "refund-amount" refundSource entry.id (amountText "Für die zugeordnete Erstattung ist der Zahlbetrag nachgewiesen." refund)
      refundCondition,
    finding "no-remuneration" remunerationSource payment.id "Vergütung für die bezeichnete Leistung ist ausgeschlossen."
      (payment.excluded file),
    finding "compensation" lossSource file.subject.ref.id "Der kausal zugeordnete Wertverlust aus nicht bestimmungsgemäßer Nutzung der Unterkunft ist zu ersetzen."
      (damage.compensable file),
    finding "compensation-amount" lossSource file.subject.ref.id
      (amountText "Der Anteil des nachgewiesenen Wertverlusts ist der konkreten Nutzung zugeordnet." compensation) lossCondition
  ],some file.subject.asOf,[],[]⟩

def package : Package := ⟨"holiday-withdrawal-consequences","Kosten, Vergütung und Wertverlust nach dem Widerruf eines Ferienvertrags nach § 357c BGB",[
  demo "proved-withdrawal" "Der Widerruf wurde für das bezeichnete Wohnrecht fristgerecht abgesandt und ging wirksam zu. Die Abschlussgebühr von 48 Euro wurde bezahlt. Von 500 Euro Wertverlust beruhen 160 Euro auf der festgestellten zweckwidrigen Nutzung der Doppelkabine.",
  demo "unpaid-cost" "Die Gebühr betrifft das widerrufene Geschäft und wurde vom Verbraucher noch nicht bezahlt."
    review {expense with paidByThisConsumer := .no},
  demo "unknown-amount" "Ausgabenposition der Vertragsdurchführung und tatsächliche Zahlung sind belegt. Der Zahlbetrag fehlt."
    review {expense with basis := .performance,paidCents := .unknown},
  demo "unwinding-cost" "Die Ausgaben sind der Rückabwicklung und dem Verbraucher eindeutig zugeordnet. Sie entstanden erst nach wirksamem Widerruf."
    review {expense with basis := .unwinding,incurred.atTime := tick 21}
    {lodging with kind := .service,id := "Vergütung für erbrachte Buchungsbetreuung"},
  demo "unrelated" "Die geltend gemachte Ausgabe und die Vergütung betreffen nach den Unterlagen unabhängige Geschäfte."
    review {expense with basis := .independent} {lodging with kind := .outside},
  demo "effective-withdrawal-open" "Der behauptete Widerruf ist in seiner Wirksamkeit noch offen."
    {review with exercise := .unknown},
  demo "usage-permitted" "Der nachgewiesene Wertverlust betrifft die bestimmungsgemäße Nutzung der zugeordneten Schlafkabine."
    review expense lodging {loss with improperUse := .no},
  demo "causation-open" "Die Nutzung war zweckwidrig, doch der Zusammenhang mit der Wertminderung der Doppelkabine ist ungeklärt."
    review expense lodging {loss with causalLinkForThisPart := .unknown},
  demo "other-object" "Der Wertverlust wurde für ein anderes, diesem Wohnrecht nicht zugeordnetes Gebäude beziffert."
    review expense lodging {loss with accommodation := .building "Nachbarhaus" .yes},
  demo "scope-disputed" "Die Nutzungsakte behandelt dieselbe Kennung als Gebäude. Der Vertrag weist sie als bewegliche Schlafkabine aus."
    review expense lodging {loss with accommodation := .building "Doppelkabine K" .yes},
  demo "amount-too-large" "Der geltend gemachte Anteil von 650 Euro übersteigt den festgestellten Gesamtwertverlust von 500 Euro."
    review expense lodging {loss with qualifyingPortionCents := .found 65000},
  demo "ambiguous-event" "Für die Nutzung der Unterkunft und die spätere Absendung des Widerrufs wurde dieselbe Ereigniskennung vergeben."
    review expense lodging {loss with useEvent.name := withdrawal.dispatched.occurrence.name},
  demo "ambiguous-receipt" "Für die Nutzung der Unterkunft und den erst danach bewirkten rechtlichen Widerrufszugang wurde dieselbe Ereigniskennung vergeben."
    review expense lodging {loss with useEvent.name := "Widerruf BN3-W zugegangen"},
  demo "double-listed-object" "Die Liste der wählbaren Unterkünfte bezeichnet dieselbe Kennung als Gebäudebestandteil und als bewegliche Schlafkabine."
    inconsistentPool,
  demo "foreign-use" "Die zweckwidrige Nutzung der Schlafkabine ist ausschließlich einem anderen Unternehmen zuzurechnen."
    review expense lodging {loss with useAttributedToThisConsumer := .no},
  demo "use-attribution-open" "Es ist offen, welche Person für die festgestellte zweckwidrige Nutzung der Schlafkabine rechtlich einzustehen hat."
    review expense lodging {loss with useAttributedToThisConsumer := .unknown}
]⟩

end GermanLegalLean.BGB.HolidayWithdrawalConsequenceCases
