import GermanLegalLean.Statutes.BGB.BrokerFees

namespace GermanLegalLean.BGB.IndependentBrokerFees

open BrokerFees
open PerformanceBreach (Occurrence)

set_option maxRecDepth 20000
set_option maxHeartbeats 25000000

private def happened (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def key : BrokerageKey := ⟨"Auftrag XXII","Linus Mack","Archiv eG",some "Custos GmbH","Anstellung freie Bühne"⟩
private def mandate : Mandate := ⟨key,happened "Beauftragung" 14,.demonstrateOpportunity,.serviceContract,.yes,.yes⟩
private def direct : Promise := .explicit .yes
private def authorisedPartner := "Custos GmbH"
private def noneProhibited : DualService := .confirmedAbsentOfProhibitedWork .yes
private def concluded : Deal :=
  { key := key
    action := happened "Kontakt und Gelegenheit konkret nachgewiesen" 18
    servicePerformed := .demonstrateOpportunity
    conclusion := happened "Einigung über Dienstleistung" 24
    concludesTheIntendedContract := .yes
    causedByThisBrokerage := .yes
    condition := .unconditional .yes }
private def trigger : Trigger := ⟨key,"Zulassung Z43",happened "Behörde hat Zulassung Z43 erteilt" 50,.yes⟩
private def conditioned (result : Option Trigger) (absent : Evidence) : Deal :=
  {concluded with condition := .suspensive "Zulassung Z43" .yes result absent}
private def venue : BrokerageKey := {key with intendedTransaction := "Veranstaltungsraum anmieten"}
private def venueMandate (owner : Option String) : Mandate :=
  {mandate with key := {venue with otherParty := owner},subject := .otherContract}
private def venueOutlay (owner : Option String) : Expenses := ⟨(venueMandate owner).key,happened "Anfahrt zum Objekt" 33,.yes,.yes,.found 18800⟩
private def rate : FeeRate := ⟨key,.notDetermined .yes,.applicable "Gebührenordnung ZT" (.found 55000) .yes,.found 63000,.yes⟩
private def around (other : String) (prohibited closed : Evidence) : DualService :=
  .record key other (happened "Parallele entgeltliche Tätigkeit" 21) .yes prohibited .unknown closed
private def reduction : ReductionReview :=
  ⟨direct,⟨key,key.client,happened "Antrag des Schuldners" 62,.yes⟩,.found 120000,.found 65000,.yes,.yes,
    .noFullPaymentBy key 90 .yes⟩
private def judgment (when : Tick) : ReductionJudgment :=
  ⟨key,reduction.application.request.name,happened "Gerichtliches Urteil" when,.found 65000,.yes,.unknown⟩
private def marriageKey (candidate : Option String) : BrokerageKey :=
  ⟨"Ausschließlich Heiratsvermittlung V76",key.broker,"Karla Seitz",candidate,"Vermittlung einer Ehe"⟩
private def marriage (candidate : Option String) : Mandate :=
  {mandate with key := marriageKey candidate,subject := .marriage,requested := .mediateConclusion}
private def marriagePromise (candidate : Option String) : MarriagePromise :=
  ⟨marriageKey candidate,happened "Versprechen eines Heiratsmaklerlohns" 16,.yes⟩
private def acknowledgement (candidate : Option String) : MarriageUndertaking :=
  ⟨marriageKey candidate,(marriagePromise candidate).promise.name,happened "Anerkenntnis genau des Lohns" 30,.yes,.unknown⟩
private def marriagePayment (candidate : Option String) (which : String) : MarriagePayment :=
  ⟨marriageKey candidate,happened "Auf das Lohnversprechen geleistete Zahlung" 42,which,.yes,.yes,.unknown⟩

private def isOpen (guard : Guard) : Bool := !guard.established && !guard.established false
private def hasDispute (guard : Guard) : Bool := guard.gaps.any (·.evidence == .disputed)
private def foreign := {key with mandate := "Auftrag FV79 ohne Zuordnung"}

/-- Die Bezeichnung eines unterschriebenen Zielvertrags ersetzt weder die Ursachenzuordnung noch die rechtliche Reichweite. -/
theorem attributed_work_must_cause_the_exact_contract :
    (feeDue mandate direct concluded noneProhibited 60).established ∧
    (feeDue mandate direct {concluded with causedByThisBrokerage := .no} noneProhibited 60).established false ∧
    (feeDue mandate direct {concluded with key := foreign} noneProhibited 60).established false ∧
    isOpen (feeDue mandate direct {concluded with causedByThisBrokerage := .unknown} noneProhibited 60) ∧
    (feeDue mandate direct {concluded with conclusion.established := .no} noneProhibited 60).established false := by decide

theorem actual_trigger_changes_demand_without_changing_conclusion :
    ((conditioned none .yes).success mandate 80).established ∧
    (feeDue mandate direct (conditioned none .yes) noneProhibited 80).established false ∧
    (feeDue mandate direct (conditioned (some trigger) .yes) noneProhibited 49).established false ∧
    isOpen (feeDue mandate direct (conditioned (some trigger) .unknown) noneProhibited 49) ∧
    (feeDue mandate direct (conditioned (some trigger) .unknown) noneProhibited 50).established ∧
    isOpen (feeDue mandate direct (conditioned none .no) noneProhibited 80) := by decide

/-- Der Beleg einer fremden Zulassung ist allein keine Verneinung der aufschiebenden Bedingung Z43. -/
theorem foreign_trigger_leaves_actual_clause_open_without_absence_finding :
    isOpen (feeDue mandate direct (conditioned (some {trigger with key := foreign}) .unknown) noneProhibited 80) ∧
    isOpen (feeDue mandate direct (conditioned (some {trigger with clause := "Andere Zulassung"}) .unknown) noneProhibited 80) ∧
    (feeDue mandate direct (conditioned (some {trigger with key := foreign}) .yes) noneProhibited 80).established false := by decide

theorem expense_agreement_is_independent_of_price_and_main_deal :
    (expensesDue (venueMandate (some "Eigentümergesellschaft")) (venueOutlay (some "Eigentümergesellschaft")) noneProhibited 60).established ∧
    (expensesDue (venueMandate (some "Eigentümergesellschaft")) {venueOutlay (some "Eigentümergesellschaft") with agreed := .no} noneProhibited 60).established false ∧
    isOpen (expensesDue (venueMandate (some "Eigentümergesellschaft")) {venueOutlay (some "Eigentümergesellschaft") with agreed := .unknown} noneProhibited 60) := by decide

/-- Für einen erfolglosen Suchauftrag kann ein Aufwendungsersatz wirksam vereinbart werden, bevor ein Vermieter gefunden wurde. -/
theorem unknown_counterparty_does_not_block_an_agreed_expense_and_implied_price :
    (expensesDue (venueMandate none) (venueOutlay none) noneProhibited 60).established ∧
    (expensesDue (venueMandate none) (venueOutlay none) noneProhibited 32).established false ∧
    ((Promise.implicit .yes .yes).tacit (venueMandate none) 60).established := by decide

private def venueNoDeal : Deal :=
  { concluded with
    key := (venueMandate none).key
    conclusion := ⟨"Abschluss der Raummiete",45,.no⟩
    negativeConclusionCoversEntireMandate := .yes }

theorem the_no_deal_expense_branch_uses_the_correct_mandate :
    (expensesDespiteNoDeal (venueMandate none) (venueOutlay none) venueNoDeal noneProhibited 60).established ∧
    isOpen (expensesDespiteNoDeal (venueMandate none) (venueOutlay none) {venueNoDeal with key.mandate := "Ersatzauftrag"} noneProhibited 60) := by decide

/-- Ein bekannter erfolgloser Einzelversuch belegt bei einem offenen Suchauftrag kein allgemeines Ausbleiben des Zielgeschäfts. -/
theorem a_failed_prospect_is_not_an_exhaustive_no_deal_finding :
    let individual := {venueNoDeal with key.otherParty := some "Einzelner Vermieter ohne Einigung"}
    isOpen (expensesDespiteNoDeal (venueMandate none) (venueOutlay none)
      {individual with negativeConclusionCoversEntireMandate := .unknown} noneProhibited 60) ∧
    (expensesDue (venueMandate none) (venueOutlay none) noneProhibited 60).established ∧
    (expensesDespiteNoDeal (venueMandate none) (venueOutlay none) individual noneProhibited 60).established := by decide

theorem failed_gratuitous_agreement_does_not_establish_a_price :
    ((Promise.implicit .yes .yes).tacit mandate 60).established ∧
    ((Promise.implicit .yes .no).tacit mandate 60).established false ∧
    ((Promise.gratuitous .yes).agreed mandate 60).established false ∧
    isOpen ((Promise.gratuitous .no).agreed mandate 60) := by decide

theorem an_applicable_tax_precedes_custom_but_unknown_tax_does_not :
    (rate.tariffAmount mandate).2 = some 55000 ∧
    (rate.customaryAmount mandate).1.established false ∧
    ({rate with tariff := .absent .yes}.customaryAmount mandate).2 = some 63000 ∧
    isOpen (({rate with tariff := .applicable "Andere Branche" (.found 55000) .no}.customaryAmount mandate).1) ∧
    isOpen (({rate with tariff := .absent .no}.tariffAmount mandate).1) ∧
    ({rate with term := .determined (.found 130000)}.tariffAmount mandate).2 = none := by decide

theorem dual_service_is_transactional_and_disproves_expenses_too :
    (around authorisedPartner .yes .unknown |>.forfeits mandate 60).established ∧
    (feeDue mandate direct concluded (around authorisedPartner .yes .unknown) 60).established false ∧
    (expensesDue mandate ⟨key,happened "Aufgewendete Reisekosten" 40,.yes,.yes,.found 4200⟩ (around authorisedPartner .yes .unknown) 60).established false ∧
    (feeDue mandate direct concluded (around authorisedPartner .no .yes) 60).established ∧
    isOpen (feeDue mandate direct concluded (around authorisedPartner .no .unknown) 60) ∧
    isOpen (feeDue mandate direct concluded (around "Falscher Vertragspartner" .yes .yes) 60) := by decide

theorem an_amount_requires_the_later_related_judgment_before_full_payment :
    ((judgment 76).reducedTo reduction mandate 90).2 = some 65000 ∧
    ((judgment 60).reducedTo reduction mandate 90).2 = none ∧
    ((judgment 76).reducedTo {reduction with application.debtor := authorisedPartner} mandate 90).2 = none ∧
    ((judgment 76).reducedTo {reduction with payment := .fullyPaid key (happened "Entrichtung" 64) .yes} mandate 90).2 = none ∧
    ((judgment 76).reducedTo {reduction with payment := .fullyPaid key (happened "Entrichtung" 80) .yes} mandate 90).2 = some 65000 ∧
    isOpen ((judgment 76).reducedTo {reduction with payment := .fullyPaid {key with mandate := "Anderer Anspruch"} (happened "Entrichtung" 64) .yes} mandate 90).1 := by decide

/-- Antrag und Urteil sind getrennte Ereignisse. Die Reihenfolge bleibt bei gleicher Zeitmarke ohne Beleg offen. -/
theorem petition_and_judgment_require_separate_identity_and_order :
    hasDispute ((({judgment 62 with issue := reduction.application.request}).reducedTo reduction mandate 90).1) ∧
    isOpen (((judgment 62).reducedTo reduction mandate 90).1) ∧
    (({judgment 62 with requestBeforeDecisionIfSameTime := .yes}).reducedTo reduction mandate 90).2 = some 65000 := by decide

theorem marriage_refund_exclusion_is_limited_to_the_concrete_payment_and_reason :
    let named := some "Mögliche Partnerperson"
    let promise := marriagePromise named
    let record := marriage named
    let acknowledgment := acknowledgement named
    let pay := marriagePayment named promise.promise.name
    (promise.noBindingDebt record 90).established ∧
    (acknowledgment.noBindingDebt promise record 90).established ∧
    (pay.recoveryBarred promise record .promise 90).established ∧
    ({pay with recoveryOnlyForAbsenceOfDebt := .no}.recoveryBarred promise record .promise 90).established false ∧
    (pay.recoveryBarred promise record (.further acknowledgment) 90).established false ∧
    ((marriagePayment named acknowledgment.issue.name).recoveryBarred promise record (.further acknowledgment) 90).established := by decide

/-- Es bedarf für das Versprechen über künftige Heiratsvermittlung keiner bereits benannten Kandidatin. -/
theorem no_candidate_identity_still_allows_marriage_brokerage_protection :
    ((marriagePromise none).noBindingDebt (marriage none) 90).established := by decide

private def unknownSide : Mandate := {mandate with key.otherParty := none}
private def anotherParty : String := "Parallele Interessentin B"
private def anotherSide : DualService :=
  .record {key with otherParty := some anotherParty} anotherParty (happened "Arbeit für Interessentin B" 20) .yes .yes

/-- Gegenprobe § 654. Die Doppelarbeit vor Abschluss mit A betrifft nur die fremde Interessentin B desselben allgemeinen Suchauftrags. -/
theorem forfeiture_is_scoped_to_the_actual_contracting_party :
    (feeDue unknownSide direct concluded noneProhibited 60).established ∧
    (anotherSide.forfeits unknownSide 60).established ∧
    isOpen (feeDue unknownSide direct concluded anotherSide 60) ∧
    (feeDue unknownSide direct concluded (around authorisedPartner .yes .unknown) 60).established false := by decide

#print axioms attributed_work_must_cause_the_exact_contract
#print axioms actual_trigger_changes_demand_without_changing_conclusion
#print axioms foreign_trigger_leaves_actual_clause_open_without_absence_finding
#print axioms expense_agreement_is_independent_of_price_and_main_deal
#print axioms unknown_counterparty_does_not_block_an_agreed_expense_and_implied_price
#print axioms the_no_deal_expense_branch_uses_the_correct_mandate
#print axioms a_failed_prospect_is_not_an_exhaustive_no_deal_finding
#print axioms failed_gratuitous_agreement_does_not_establish_a_price
#print axioms an_applicable_tax_precedes_custom_but_unknown_tax_does_not
#print axioms dual_service_is_transactional_and_disproves_expenses_too
#print axioms an_amount_requires_the_later_related_judgment_before_full_payment
#print axioms petition_and_judgment_require_separate_identity_and_order
#print axioms marriage_refund_exclusion_is_limited_to_the_concrete_payment_and_reason
#print axioms no_candidate_identity_still_allows_marriage_brokerage_protection
#print axioms forfeiture_is_scoped_to_the_actual_contracting_party

end GermanLegalLean.BGB.IndependentBrokerFees
