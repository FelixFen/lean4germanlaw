import GermanLegalLean.Statutes.BGB.WorkRiskAndEnding

namespace GermanLegalLean.BGB.WorkRiskAndEndingCases

open AvoidanceGrounds (Moment)
open CreditorDefault (Facts PerformanceEvent)
open PerformanceBreach (Record)
open WorkContracts (WorkRef Review)
open WorkAcceptance (Scope ActualAcceptance)
open WorkCooperation (ReviewOfOmission)
open WorkRiskAndEnding
open Std.Time

private def day (n : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 8 n,0⟩
private def tick (n : Day.Ordinal) : Tick := (day n).tick?.getD 0
private def work : WorkRef := ⟨"Werkvertrag S-44","Werkstatt Haase","Museum Hafen","Fassadenverkleidung Nordseite"⟩
private def review : Review := ⟨work,day 25,.occurred (day 2),.yes,.yes,.yes⟩
private def scope : Scope := ⟨review,.whole,.unknown⟩
private def action := "Für die bezeichnete Montage Gerüst freigeben"
private def workItem := "Montage der Nordverkleidung"
private def item : CreditorDefault.Performance := ⟨work.id,workItem,work.work,work.contractor,work.customer⟩
private def absentThroughReview : Record PerformanceEvent := ⟨none,.yes⟩

private def defaultFacts : Facts := {
  key := item, time := tick 12, asOf := tick 24, obligationExamined := .yes,
  ability := some ⟨item,tick 12,.yes⟩, acceptance := .notAccepted,
  actualOffer := absentThroughReview,verbalOffer := absentThroughReview,priorRefusal := absentThroughReview,
  cooperation := {action := action,actionNeededForThisPerformance := .yes,timing := .fixedByCalendar (tick 12),
                  performed := absentThroughReview,invoked := absentThroughReview},
  ended := absentThroughReview }
private def defaulted : ReviewOfOmission := ⟨work,workItem,action,defaultFacts,.unknown⟩
private def reminder : Reminder := ⟨work,"Aufforderung S44-R",action,work.contractor,work.customer,.occurred (day 14),
  .found (day 21),.yes,.yes,.found none,.yes⟩
private def completion : Fulfillment := ⟨work,reminder.demandId,action,.occurred (day 19),.yes⟩
private def loss : LossReview := ⟨scope.key,.occurred (day 16),.yes,.found none,.found none,.found none⟩
private def accepted : ActualAcceptance := ⟨scope.key,"Abnahme S44-A",work.customer,.occurred (day 14),.yes⟩
private def transferred : DefaultRisk := ⟨scope.key,workItem,defaultFacts,.yes⟩
private def courier : DispatchRisk := ⟨scope.key,"Versendung S44-V",.occurred (day 13),"Werkstatt Haase",
  "Museumshof Ost","Spedition Witt",.forwardingAgent,.yes,.yes,.yes⟩
private def directive : DispatchInstruction := ⟨scope.key,courier.id,"Anweisung S44-K",.yes,.occurred (day 11),
  .occurred (day 16),.yes,.yes,.no,.yes⟩
private def material : MaterialRisk := ⟨scope.key,"geliefertes Metallblech M6",work.customer,.occurred (day 8),
  .occurred (day 15),.yes,.yes⟩
private def caused : AllocableWorkFailure := ⟨loss,.deteriorated,"Materialbefund M6.",.yes,.yes,.no⟩
private def costs : PriorWorkCosts := ⟨scope.key,.found 150000,.found 21000,.yes⟩
private def liability : FurtherLiability := ⟨scope.key,"Gesonderter kausaler Schadensanspruch E25",.yes⟩
private def opened (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

theorem remedy_deadline_requires_live_default_and_an_express_consequence :
    (reminder.authorized defaulted review).established ∧
    ({reminder with declaresEndIfActionNotPerformed := .no}.authorized defaulted review).established false ∧
    ({reminder with receivedBy := "Benachbarte Mieterin"}.authorized defaulted review).established false ∧
    (reminder.authorized {defaulted with default.ended :=
      ⟨some ⟨item,⟨"Abhilfe schon am 13. August",tick 13,.yes⟩,.yes⟩,.yes⟩} review).established false :=
  by decide

theorem missed_deadline_ends_the_contract_but_unknown_or_actual_performance_changes_that_finding :
    let performedBeforeDemand := {reminder with fulfillment := .found (some {completion with performedAt := .occurred (day 13)})}
    (reminder.dissolved defaulted review).established ∧
    ({reminder with fulfillment := .found (some completion)}.dissolved defaulted review).established false ∧
    ({reminder with fulfillment := .found (some {completion with performedAt := .occurred (day 21)})}.dissolved defaulted review).established ∧
    ({reminder with stillPendingAtDeadline := .no}.dissolved defaulted review).established false ∧
    opened (performedBeforeDemand.authorized defaulted review) ∧
    opened (performedBeforeDemand.dissolved defaulted review) ∧
    opened ({reminder with fulfillment := .unknown}.dissolved defaulted review) :=
  by decide

theorem prior_acceptance_and_matched_default_change_distinct_risk_findings :
    (loss.contractorBears scope).established ∧
    ({loss with acceptance := .found (some (.actual accepted))}.contractorBears scope).established false ∧
    opened ({loss with acceptance := .found (some (.actual {accepted with received := loss.loss}))}.contractorBears scope) ∧
    ({loss with acceptanceDefault := .found (some transferred)}.afterDefault scope).established ∧
    ({loss with acceptanceDefault := .found (some transferred)}.contractorBears scope).established false ∧
    opened ({loss with acceptanceDefault := .found (some {transferred with key.contract.id := "Werkvertrag eines Dritten"})}.contractorBears scope) :=
  by decide

theorem shipment_and_breach_of_a_particular_shipping_instruction_are_separate :
    let selfTransport := {courier with carrierKind := .other,handedToDesignatedCarrierByContractor := .no}
    (courier.shifted scope (day 16)).established ∧
    ({courier with destination := courier.placeOfPerformance}.shifted scope (day 16)).established false ∧
    ({courier with carrierKind := .other}.shifted scope (day 16)).established false ∧
    ({courier with shipmentRequestedByCustomer := .no}.shifted scope (day 16)).established false ∧
    (directive.responsibility courier scope).established ∧
    (selfTransport.shifted scope (day 16)).established false ∧
    (directive.responsibility selfTransport scope).established ∧
    ({directive with urgentReason := .yes}.responsibility courier scope).established false ∧
    ({directive with delivered := .occurred (day 15)}.responsibility courier scope).established false :=
  by decide

theorem material_relief_and_pre_acceptance_fee_each_take_their_own_trigger :
    (material.relief scope).established ∧
    ({material with suppliedBy := work.contractor}.relief scope).established false ∧
    ({material with accidentalDestructionOrDeterioration := .no}.relief scope).established false ∧
    ({material with supplied := .occurred (day 1), loss := .occurred (day 1)}.relief scope).established false ∧
    (caused.costsOwed scope).established ∧
    ({caused with contractorResponsibleCauseContributed := .yes}.costsOwed scope).established false ∧
    ({caused with incident.acceptance := .found (some (.actual accepted))}.costsOwed scope).established false ∧
    costs.amount scope lossClaimSource (caused.costsOwed scope) = some 171000 ∧
    costs.fromDissolution reminder defaulted scope = some 171000 ∧
    costs.fromDissolution {reminder with fulfillment := .found (some completion)} defaulted scope = none ∧
    (liability.remains scope).established :=
  by decide

private def outcome (name source message : String) (guard : Guard) (atTime : Option Moment := none) : Branch String :=
  ⟨"work-risk-and-ending-" ++ name,[source],scope.subject,message,guard,atTime.bind Moment.tick?⟩

private def demo (id description : String) (outcomes : List (Branch String)) : PackageCase :=
  ⟨"work-risk-and-ending-" ++ id,description,outcomes,review.asOf.tick?,[],[]⟩

private def reminderCase (id description : String) (q : Reminder) : PackageCase :=
  let amount := costs.fromDissolution q defaulted scope
  demo id description [
    outcome "reminder" reminderSource "Die Nachholfrist mit der bezeichneten Kündigungsankündigung ist für den bestehenden Annahmeverzug zulässig."
      (q.authorized defaulted review) q.received.when?,
    outcome "dissolution" dissolutionSource "Der Werkvertrag gilt mit Ablauf der Nachholfrist als aufgehoben."
      (q.dissolved defaulted review) q.firstAfterDeadline.value?,
    outcome "compensation-after-dissolution" dissolvedClaimSource
      (amount.elim "Die Teilvergütung und noch nicht enthaltenen Auslagen bleiben der konkreten Aufhebung zugeordnet."
        (fun n => s!"Für bisherige Arbeit und gesonderte Auslagen sind {n} Cent bestimmt."))
      (q.dissolved defaulted review) q.firstAfterDeadline.value?]

private def riskCase (id description : String) (r : LossReview) : PackageCase :=
  demo id description [
    outcome "contractor-risk" contractorRiskSource "Der zufällige Verlust fällt im bezeichneten Zeitraum in die Vergütungsgefahr des Unternehmers."
      (r.contractorBears scope) r.loss.when?,
    outcome "default-risk" defaultRiskSource "Der nachgewiesene Eintritt des Annahmeverzugs hat die Gefahr für diesen Verlust auf den Besteller verlagert."
      (.all [r.accidental scope defaultRiskSource,r.afterDefault scope]) r.loss.when?,
    outcome "shipment-risk" carriageSource "Der zugeordnete Versand an den Beförderer trägt die geprüfte Gefahrverlagerung."
      (.all [r.accidental scope carriageSource,r.afterDispatch scope]) r.loss.when?]

private def costCase (id description : String) (f : AllocableWorkFailure) : PackageCase :=
  demo id description [
    outcome "partial-fee" lossClaimSource "Der Unternehmer kann den erbrachten Arbeiten zugeordnete Vergütung und gesonderte Auslagen verlangen."
      (f.costsOwed scope) f.incident.loss.when?,
    outcome "further-liability" additionalLiabilitySource "Der zusätzlich zugeordnete Anspruch wegen Verschuldens des Bestellers bleibt selbständig."
      (liability.remains scope)]

def package : Package := ⟨"work-risk-and-ending","Nachholfrist, Gefahr und nicht fertiggestelltes Werk (§§ 643–645 BGB)",[
  reminderCase "unfulfilled-reminder" "Der Besteller wirkt trotz angemessener Nachholfrist und zugeordneter Erklärung nicht mit." reminder,
  reminderCase "no-conditional-notice" "Das Verlangen enthält die gesetzlich erforderliche Erklärung zur Vertragsbeendigung nicht."
    {reminder with declaresEndIfActionNotPerformed := .no},
  reminderCase "action-resumed-in-time" "Die passende Mitwirkung wird noch vor Fristablauf nachgeholt."
    {reminder with fulfillment := .found (some completion)},
  reminderCase "action-history-open" "Ein fristgerechtes Nachholen der erforderlichen Handlung ist ungeklärt."
    {reminder with fulfillment := .unknown},
  reminderCase "action-already-performed-before-request" "Die Akte belegt sowohl den fortbestehenden Annahmeverzug als auch die Vornahme der erforderlichen Handlung vor Zugang des Verlangens."
    {reminder with fulfillment := .found (some {completion with performedAt := .occurred (day 13)})},
  riskCase "before-acceptance-and-no-exception" "Das Werk geht vor Abnahme zufällig unter. Annahmeverzug und Versendung sind ausgeschlossene Wege." loss,
  riskCase "accepted-before-loss" "Die gesetzlich ausreichende Abnahme liegt nachweislich vor dem zufälligen Verlust."
    {loss with acceptance := .found (some (.actual accepted))},
  riskCase "matching-default-before-loss" "Der Besteller gerät für dieselbe Leistung vor einem zufälligen Verlust in einen belegten Annahmeverzug."
    {loss with acceptanceDefault := .found (some transferred)},
  riskCase "dispatch-to-another-place" "Auf Verlangen des Bestellers wird der Werkgegenstand einem Spediteur für den anderen Bestimmungsort ausgeliefert."
    {loss with dispatch := .found (some courier)},
  riskCase "shipment-never-left-performance-place" "Erfüllungsort und Bestimmungsort sind nachweislich identisch."
    {loss with dispatch := .found (some {courier with destination := courier.placeOfPerformance})},
  demo "unauthorized-shipping-deviation" "Eine zugeordnete Versandvorgabe wird ohne dringenden Grund verletzt und verursacht einen konkreten Schaden." [
    outcome "shipment-deviation" carriageSource "Die Abweichung von der besonderen Anweisung begründet Verantwortung für diesen Transportschaden."
      (directive.responsibility courier scope)],
  demo "urgent-shipping-deviation" "Die konkrete Abweichung beruht auf einem dringenden Grund." [
    outcome "shipment-deviation" carriageSource "Geprüft wird die Verantwortung für die konkrete Abweichung von der Versandvorgabe."
      ({directive with urgentReason := .yes}.responsibility courier scope)],
  demo "own-transport-shipping-deviation" "Der Unternehmer versendet selbst. Die Abweichung von der zugeschnittenen Versandvorgabe verursacht einen Schaden."
    [outcome "shipment-deviation" carriageSource "Die Abweichung von der besonderen Anweisung begründet Verantwortung für den konkreten Schaden."
      (directive.responsibility {courier with carrierKind := .other,handedToDesignatedCarrierByContractor := .no} scope)],
  demo "customer-material-accidental-loss" "Der genau bezeichnete Stoff des Bestellers verschlechtert sich zufällig." [
    outcome "material" suppliedMaterialSource "Der Unternehmer ist für die zufällige Verschlechterung des gelieferten Stoffs nicht verantwortlich."
      (material.relief scope)],
  demo "customer-material-not-accidental" "Die Verschlechterung des bezeichneten Stoffs ist nachweislich nicht zufällig." [
    outcome "material" suppliedMaterialSource "Geprüft wird die gesetzliche Entlastung für zufälligen Verlust des gelieferten Stoffs."
      ({material with accidentalDestructionOrDeterioration := .no}.relief scope)],
  demo "customer-material-loss-before-work-contract" "Der Verlust des bereitgestellten Stoffs tritt nachweislich vor dem Vertragsschluss ein." [
    outcome "material" suppliedMaterialSource "Geprüft wird die Entlastung des Unternehmers für zufälligen Stoffverlust im Werkvertrag."
      ({material with supplied := .occurred (day 1),loss := .occurred (day 1)}.relief scope)],
  costCase "defective-material-before-acceptance" "Das Werk verschlechtert sich vor der Abnahme infolge des vom Besteller gelieferten mangelhaften Stoffs." caused,
  costCase "contractors-own-cause-contributes" "Ein vom Unternehmer zu vertretender Umstand trägt zum Verlust bei."
    {caused with contractorResponsibleCauseContributed := .yes}
]⟩

end GermanLegalLean.BGB.WorkRiskAndEndingCases
