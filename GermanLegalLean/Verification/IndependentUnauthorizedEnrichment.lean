import GermanLegalLean.Statutes.BGB.UnauthorizedEnrichment

namespace GermanLegalLean.Verification.IndependentUnauthorizedEnrichment

open GermanLegalLean.BGB

open UnauthorizedEnrichment
open EnrichmentClaims (Benefit BenefitKey)
open PerformanceBreach (Occurrence)
open SuretyAgreement (PrincipalKey)

private def holder := "Joost Kehler"
private def owner := "Esther Weiß"
private def done : Occurrence := ⟨"Gemeinsame Übergabe zweier Geräte E11",20,.yes⟩
private def camera : DispositionKey := ⟨done.name,"Kamera K21",holder,owner⟩
private def lens : DispositionKey := {camera with subject := "Objektiv O44"}
private def effectiveCamera : Opposability := ⟨.disposition camera 20,⟨"Akte W22 nur zur Rechtsänderung an K21",23,.yes⟩,20,.yes⟩
private def disposal : Disposition := ⟨camera,done,effectiveCamera,.yes,.yes,.yes,.no,.yes⟩
private def disposalLens : Disposition := {disposal with key := lens}
private def saleBenefit : Benefit := ⟨⟨done.name,"Konkrete Gegenleistung K21",owner,holder⟩,
  .money "EUR" (.found 32000),⟨"Kontogutschrift I66",24,.yes⟩,.yes,.yes⟩
private def lensBenefit : Benefit := {saleBenefit with key.subject := "Konkrete Gegenleistung O44"}
private def price : DispositionGain := ⟨camera,saleBenefit,.yes⟩
private def recipient := "Inga Wallner"
private def newRight : Benefit := ⟨⟨done.name,"Eigentum an der Kamera K21",owner,recipient⟩,
  .legalPosition,⟨"Übergang des unmittelbaren Eigentums",20,.yes⟩,.yes,.yes⟩
private def direct : DirectLegalGain := ⟨⟨camera,newRight,.yes⟩,"Eigentum der unmittelbaren Empfängerin",.yes⟩
private def debtor := "Petra Rödel"
private def debt : PrincipalKey := ⟨"Reparaturanspruch Y64","Dauerakte C58",owner,debtor⟩
private def secondDebt : PrincipalKey := {debt with obligation := "Eigenständiger Nachtrag V21"}
private def transfer : Occurrence := ⟨"Banküberweisung für zwei Gegenstände M77",42,.yes⟩
private def receivedPayment : Benefit := ⟨⟨transfer.name,"Tatsächlich empfangene Teilzahlung auf Y64",owner,holder⟩,
  .money "EUR" (.found 12300),⟨"Gutschrift für Teilzahlung A95",44,.yes⟩,.yes,.yes⟩
private def paymentEffect : Opposability := ⟨.performance debt receivedPayment.key 42,⟨"Befreiungswirkung für Reparaturanspruch Y64",45,.yes⟩,44,.yes⟩
private def payment : PaymentToNoncreditor := ⟨debt,debtor,transfer,receivedPayment,paymentEffect,.yes,.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem actual_disposition_to_the_relevant_right_holder_and_matched_gain_are_independent_requirements :
    (price.disposerMustSurrender disposal 28).established ∧
    (price.disposerMustSurrender disposal 12).established false ∧
    (price.disposerMustSurrender {disposal with accomplishedARealDispositionOfThisSubject := .no} 28).established false ∧
    (price.disposerMustSurrender {disposal with disposerLackedPowerInThisScope := .no} 28).established false ∧
    (price.disposerMustSurrender {disposal with opposability.legallyEffectiveAgainstThisPerson := .no} 28).established false ∧
    openIssue (price.disposerMustSurrender {disposal with opposability.scope := .disposition {camera with entitled := "Anderer Berechtigter"} 20} 28) ∧
    openIssue ({price with obtained.key.exchange := "Wirklich fremde Verfügung"}.disposerMustSurrender disposal 28) ∧
    (price.disposerMustSurrender {disposal with opposability.assessment := ⟨"Spätere tatsächlich zugegangene Genehmigung",32,.yes⟩} 40).established ∧
    !(price.disposerMustSurrender {disposal with opposability.assessment := ⟨"Spätere tatsächlich zugegangene Genehmigung",32,.yes⟩} 26).established := by decide

theorem immediate_gratuitous_legal_gain_and_effective_payment_each_require_their_own_facts :
    (direct.beneficiaryMustSurrender {disposal with gratuitous := .yes} 28).established ∧
    (direct.beneficiaryMustSurrender disposal 28).established false ∧
    ({direct with benefit.obtained.kind := .physicalThing}.beneficiaryMustSurrender {disposal with gratuitous := .yes} 28).established ∧
    ({direct with benefit.obtained.kind := .physicalThing,acquiredThisLegalPositionFromTheDisposal := .no}.beneficiaryMustSurrender {disposal with gratuitous := .yes} 28).established false ∧
    ({direct with benefit.obtainedThroughThisDisposition := .no}.beneficiaryMustSurrender {disposal with gratuitous := .yes} 28).established false ∧
    openIssue (direct.beneficiaryMustSurrender {disposal with gratuitous := .unknown} 28) ∧
    (payment.recipientMustSurrender 60).established ∧
    ({payment with opposability.legallyEffectiveAgainstThisPerson := .no}.recipientMustSurrender 60).established false ∧
    ({payment with transfer.established := .no}.recipientMustSurrender 60).established false ∧
    ({payment with recipientWasNotEntitledToThisPerformance := .no}.recipientMustSurrender 60).established false := by decide

private def foreignPayment := {payment with debt := secondDebt,received.key.subject := "Tatsächlich empfangene Teilzahlung auf V21"}
private def correctlyLinkedPayment : PaymentToNoncreditor := {
  foreignPayment with
  opposability.scope := .performance secondDebt foreignPayment.received.key foreignPayment.transfer.atTime
}
private def lensGain : DispositionGain := ⟨lens,lensBenefit,.yes⟩

theorem the_precise_act_identity_keeps_each_disposal_component_and_payment_claim_separate :
    lens.subject ≠ camera.subject ∧ secondDebt.obligation ≠ debt.obligation ∧
    (price.disposerMustSurrender disposal 28).established ∧
    openIssue (lensGain.disposerMustSurrender disposalLens 28) ∧
    (lensGain.disposerMustSurrender {disposalLens with opposability.scope := .disposition lens 20} 28).established ∧
    openIssue (price.disposerMustSurrender {disposal with act.atTime := 23} 28) ∧
    (payment.recipientMustSurrender 60).established ∧
    openIssue (foreignPayment.recipientMustSurrender 60) ∧
    openIssue ({payment with received.key.recipient := "Fremde Empfängerin"}.recipientMustSurrender 60) ∧
    (correctlyLinkedPayment.recipientMustSurrender 60).established := by decide

#print axioms actual_disposition_to_the_relevant_right_holder_and_matched_gain_are_independent_requirements
#print axioms immediate_gratuitous_legal_gain_and_effective_payment_each_require_their_own_facts
#print axioms the_precise_act_identity_keeps_each_disposal_component_and_payment_claim_separate

end GermanLegalLean.Verification.IndependentUnauthorizedEnrichment
