import GermanLegalLean.Statutes.HGB.AgentCommissionAccrual

namespace GermanLegalLean.HGB.AgentCommissionAccrual
namespace Examples

open BGB.AvoidanceGrounds (Moment)
def january : Moment := ⟨date("2028-01-19"),0⟩
def februaryEnd : Moment := ⟨date("2028-02-29"),0⟩
def sale : Review := {
  assessment := ⟨"Geschäft A, erste Lieferung",februaryEnd,.yes⟩
  entitledUnder87 := .yes, tranche := "Lieferung 1", agreedCommissionCents := 12000
  principalExecuted := .occurred january, customerExecuted := .absent, alternateAccrual := .no
  agreedAccrualSatisfied := .no, advanceEarlierDue := none, commissionPaidCents := some 0
  finalCustomerNonperformance := .absent, customerLossIndependentOfPrincipalBreach := .yes
  principalDeviation := .none, deviationEstablishedAt := .absent, attributableToPrincipal := .no
  settlementDueIn := some date("2028-02-12"), clauseSubject := .other, adverseDeviation := .no }
def awaiting := { sale with tranche := "Lieferung 2", agreedCommissionCents := 8000, principalExecuted := .absent }
def executionOpen := { sale with principalExecuted := .unknown }
def deferred := { sale with alternateAccrual := .yes }
def alternativeOpen := { sale with alternateAccrual := .unknown }
def beforeDeadline := { deferred with assessment := { sale.assessment with asOf := ⟨date("2028-02-28"),0⟩ } }
def earlierDate := { beforeDeadline with advanceEarlierDue := some date("2028-02-17") }
def subsequentDate := { deferred with advanceEarlierDue := some date("2028-03-15") }
def customerPaid := { deferred with customerExecuted := .occurred january }
def customerOpen := { deferred with customerExecuted := .disputed }
def agreedTrigger := { deferred with agreedAccrualSatisfied := .yes }
def outstanding := { sale with commissionPaidCents := some 6700 }
def lost := { outstanding with finalCustomerNonperformance := .occurred january }
def customerFailureOpen := { outstanding with finalCustomerNonperformance := .unknown }
def paidOpen := { lost with commissionPaidCents := none }
def nothingReceived := { lost with commissionPaidCents := some 0 }
def failed := { awaiting with principalDeviation := .nonexecution, deviationEstablishedAt := .occurred january, attributableToPrincipal := .yes }
def excused := { failed with attributableToPrincipal := .no }
def attributionOpen := { failed with attributableToPrincipal := .disputed }
def deviationOpen := { failed with principalDeviation := .unresolved }
def different := { failed with principalDeviation := .differentExecution }
def breachLedToNonpayment := { failed with finalCustomerNonperformance := .occurred january, customerLossIndependentOfPrincipalBreach := .no }
def unfixedMonth := { sale with settlementDueIn := none }
def justBeforeDue := { sale with assessment := beforeDeadline.assessment }
def harmfulLoss := { sale with clauseSubject := .thirdPartyLoss, adverseDeviation := .yes }
def harmfulFailure := { harmfulLoss with clauseSubject := .principalNonexecution }
def harmfulDelay := { harmfulLoss with clauseSubject := .maturity }
def repaymentClause := { harmfulLoss with clauseSubject := .returnOfPayments }
def harmless := { harmfulDelay with adverseDeviation := .no }
def harmOpen := { harmfulDelay with adverseDeviation := .unknown }

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem principal_cases :
    sale.principalTrigger.established ∧
    awaiting.principalTrigger.established false ∧
    deferred.principalTrigger.established false ∧
    !(executionOpen.principalTrigger.established || executionOpen.principalTrigger.established false) := by decide

theorem advance_cases :
    deferred.advanceEntitlement.established ∧
    beforeDeadline.advanceEntitlement.established ∧
    sale.advanceEntitlement.established false ∧
    !(alternativeOpen.advanceEntitlement.established || alternativeOpen.advanceEntitlement.established false) := by decide

theorem advanceDue_cases :
    deferred.advanceMatured.established ∧
    subsequentDate.advanceMatured.established ∧
    earlierDate.advanceMatured.established ∧
    beforeDeadline.advanceMatured.established false ∧
    sale.advanceMatured.established false ∧
    !(alternativeOpen.advanceMatured.established || alternativeOpen.advanceMatured.established false) := by decide

theorem customer_cases :
    customerPaid.customerTrigger.established ∧
    deferred.customerTrigger.established false ∧
    agreedTrigger.customerTrigger.established false ∧
    !(customerOpen.customerTrigger.established || customerOpen.customerTrigger.established false) := by decide

theorem loss_cases :
    lost.customerLoss.established ∧
    nothingReceived.customerLoss.established ∧
    outstanding.customerLoss.established false ∧
    breachLedToNonpayment.customerLoss.established false ∧
    !(customerFailureOpen.customerLoss.established || customerFailureOpen.customerLoss.established false) := by decide

theorem repayment_cases :
    lost.repayment.established ∧
    nothingReceived.repayment.established false ∧
    outstanding.repayment.established false ∧
    !(paidOpen.repayment.established || paidOpen.repayment.established false) := by decide

theorem failed_cases :
    failed.principalFailure.established ∧
    different.principalFailure.established ∧
    excused.principalFailure.established ∧
    sale.principalFailure.established false ∧
    awaiting.principalFailure.established false ∧
    !(deviationOpen.principalFailure.established || deviationOpen.principalFailure.established false) := by decide

theorem excused_cases :
    excused.excusedLoss.established ∧
    failed.excusedLoss.established false ∧
    different.excusedLoss.established false ∧
    !(attributionOpen.excusedLoss.established || attributionOpen.excusedLoss.established false) := by decide

theorem due_cases :
    sale.commissionMatured.established ∧
    customerPaid.commissionMatured.established ∧
    justBeforeDue.commissionMatured.established false ∧
    lost.commissionMatured.established false ∧
    !(unfixedMonth.commissionMatured.established || unfixedMonth.commissionMatured.established false) := by decide

theorem mandatory_cases :
    harmfulLoss.adverseClauseVoid.established ∧
    harmfulFailure.adverseClauseVoid.established ∧
    harmfulDelay.adverseClauseVoid.established ∧
    repaymentClause.adverseClauseVoid.established false ∧
    harmless.adverseClauseVoid.established false ∧
    !(harmOpen.adverseClauseVoid.established || harmOpen.adverseClauseVoid.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-agent-commission-accrual-" ++ id,description,[
    a.finding principalSource [principalSource] "Die Ausführung dieser Geschäftstranche durch den Unternehmer löst nach der gesetzlichen Grundregel Provision aus" r.principalTrigger,
    a.finding advanceSource [advanceSource] "Bei abweichender Entstehungsabrede entsteht durch Unternehmerleistung ein angemessener Vorschussanspruch" r.advanceEntitlement,
    a.finding advanceDueSource [advanceDueSource] "Der Vorschuss wird spätestens am letzten Tag des Folgemonats fällig" r.advanceMatured,
    a.finding customerSource [customerSource] "Die Leistung des Dritten begründet den Provisionsanspruch unabhängig von der Entstehungsabrede" r.customerTrigger,
    a.finding lossSource [lossSource] "Feststehender eigenständiger Kundenausfall lässt den Anspruch im betroffenen Umfang entfallen" r.customerLoss,
    a.finding repaymentSource [repaymentSource] "Für die ausgefallene Tranche empfangene Provision ist zurückzugewähren" r.repayment,
    a.finding failedSource [failedSource] "Feststehende ganze, teilweise oder abweichende Ausführung löst den Ausgangstatbestand des Absatzes 3 aus" r.principalFailure,
    a.finding excusedSource [excusedSource] "Der nicht zu vertretende Teil der Nichtausführung führt zum Wegfall" r.excusedLoss,
    a.finding dueSource [dueSource] "Die verdiente Provision ist mit Erreichen des letzten Tages des Abrechnungsmonats fällig" r.commissionMatured,
    a.finding mandatorySource [mandatorySource] "Die nachteilige Abweichung betrifft einen der in Absatz 5 bezeichneten Regelungsgegenstände" r.adverseClauseVoid],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "performed" "Der Unternehmer hat die erste Teillieferung ausgeführt." sale,
  row "outstanding" "Die zweite, getrennt bewertete Teillieferung steht noch aus." awaiting,
  row "execution-open" "Die Ausführung durch den Unternehmer ist ungeklärt." executionOpen,
  row "deferred" "Nach der Abrede ist der vereinbarte Auslöser noch nicht eingetreten." deferred,
  row "alternative-open" "Eine wirksame abweichende Entstehungsregel ist ungeklärt." alternativeOpen,
  row "before-deadline" "Der 28. Februar 2028 liegt vor dem letzten Tag des auf die Ausführung folgenden Monats." beforeDeadline,
  row "earlier" "Eine frühere wirksame Vorschussfälligkeit ist am Prüfdatum erreicht." earlierDate,
  row "later-date" "Die vereinbarte spätere Fälligkeit überschreitet das gesetzliche Monatsende." subsequentDate,
  row "customer" "Der Dritte hat die Tranche trotz abweichender Vereinbarung bereits erfüllt." customerPaid,
  row "customer-open" "Die Ausführung des Dritten ist streitig." customerOpen,
  row "agreed" "Der wirksame vertragliche Entstehungstatbestand ist eingetreten." agreedTrigger,
  row "received" "Ein Provisionsbetrag wurde im Voraus empfangen. Ein endgültiger Kundenausfall fehlt." outstanding,
  row "lost" "Kundenausfall ist endgültig, 67 Euro der betroffenen Provision sind bereits bezahlt." lost,
  row "failure-open" "Ob die Nichtleistung endgültig feststeht, ist ungeklärt." customerFailureOpen,
  row "repayment-open" "Der endgültige Ausfall ist belegt. Der Empfang der Provision ist offen." paidOpen,
  row "unpaid" "Die ausfallende Provision war noch nicht ausbezahlt." nothingReceived,
  row "failed" "Die weitere Nichtausführung durch den Unternehmer ist endgültig und von ihm zu vertreten." failed,
  row "excused" "Nur die zweite Tranche ist aus nicht zu vertretenden Gründen endgültig ausgefallen." excused,
  row "attribution-open" "Die Zurechnung des feststehenden Ausfalls ist streitig." attributionOpen,
  row "deviation-open" "Ob die festgestellten Umstände tatsächlich eine abweichende Ausführung darstellen, ist ungeklärt." deviationOpen,
  row "different" "Das Geschäft wird endgültig anders als abgeschlossen ausgeführt." different,
  row "caused-nonpayment" "Allein die vom Unternehmer zu vertretende Nichtausführung führte zum Zahlungsausfall." breachLedToNonpayment,
  row "month-open" "Der gesetzlich maßgebliche Abrechnungsmonat ist ungeklärt." unfixedMonth,
  row "not-yet-due" "Es fehlt noch ein Tag bis zum Ende des maßgeblichen Abrechnungsmonats." justBeforeDue,
  row "harmful-loss" "Eine nachteilige Abrede erleichtert den Wegfall der Provision bei Kundenverzug." harmfulLoss,
  row "harmful-failure" "Eine Abrede benachteiligt den Vertreter bei Nichtausführung durch den Unternehmer." harmfulFailure,
  row "harmful-delay" "Eine nachteilige Abrede verschiebt die gesetzliche Fälligkeit." harmfulDelay,
  row "repayment-clause" "Die Abrede regelt ausschließlich die Rückzahlung schon empfangener Provision." repaymentClause,
  row "harmless" "Die abweichende Vereinbarung über die Fälligkeit benachteiligt den Vertreter nicht." harmless,
  row "harm-open" "Ob die Abrede nachteilig ist, bleibt offen." harmOpen
]

end Examples

def package : BGB.Package :=
  ⟨"agent-commission-accrual","Entstehung, Ausfall und Fälligkeit der Provision nach § 87a HGB",Examples.cases⟩

end GermanLegalLean.HGB.AgentCommissionAccrual
