import GermanLegalLean.Statutes.BGB.EnrichmentScope

namespace GermanLegalLean.Verification.IndependentEnrichmentScope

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

open EnrichmentScope

private def grant : Disposition := {disposal with gratuitous := .yes}
private def gotObject : DirectLegalGain := {direct with benefit.obtained.kind := .physicalThing}
private def basis : RestitutionBasis := .gratuitousDisposal grant gotObject
private def principal : RestitutionItem := .original basis
private def leaseMoney : Benefit := ⟨⟨"Überlassung L17", "Tatsächlich gezogene Miete für die Kamera",owner,recipient⟩,
  .money "EUR" (.found 3000),⟨"Gutschrift der Miete L18",35,.yes⟩,.yes,.yes⟩
private def yield : FurtherBenefit := ⟨basis.original.key,leaseMoney,.yield "Konkrete Miete aus Kameraleihe" .yes⟩
private def rightsYield : FurtherBenefit := ⟨basis.original.key,leaseMoney,.fromObtainedRight basis.original.key "Konkret erlangtes Nutzungsrecht" .yes⟩
private def substitute : FurtherBenefit := ⟨basis.original.key,leaseMoney,.replacement .damage basis.original.key ⟨"Versicherter Schaden A33",30,.yes⟩ .yes⟩
private def ability : AbilityAtReview := ⟨basis.original.key,65,.no,.no,.yes,"Konkretes Original bereits wirksam weitergegeben"⟩
private def value : Valuation := ⟨basis.original.key,"EUR",⟨"Festgestellte Bewertung S20",65,.yes⟩,65,.found 10000,.yes⟩
private def rest : BalanceAtReview := ⟨basis.original.key,65,.yes,.yes,.amount "EUR" 6000⟩
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def amountsTo (d : Obligations.Datum Nat) (expected : Nat) : Bool :=
  match d with | .found n => n == expected | _ => false

theorem actual_uses_substitute_rights_and_replacements_need_their_own_real_connection_to_the_original :
    (yield.included basis 65).established ∧
    (rightsYield.included basis 65).established ∧
    (substitute.included basis 65).established ∧
    ({substitute with kind := .replacement .damage basis.original.key ⟨"Erst später eingetretener Schaden",44,.yes⟩ .yes}.included basis 65).established false ∧
    ({yield with kind := .yield "Nur erhoffte Miete" .no}.included basis 65).established false ∧
    openIssue ({yield with acquired.key.recipient := "Nicht die bereicherte Empfängerin"}.included basis 65) ∧
    openIssue ({rightsYield with original.subject := "Anderes Recht"}.included basis 65) ∧
    (yield.included (.gratuitousDisposal {grant with gratuitous := .no} gotObject) 65).established false := by decide

theorem inability_to_return_does_not_decide_whether_benefit_persists :
    (ability.valueInstead principal .other 65).established ∧
    (ability.valueInstead principal .nature 65).established false ∧
    ({ability with capableOfReturn := .yes,cannotReturnForAnotherReason := .no}.valueInstead principal .other 65).established false ∧
    hasDispute ({ability with capableOfReturn := .yes}.valueInstead principal .other 65) ∧
    (rest.limitsRestitution principal value 65).established ∧
    amountsTo (rest.cappedValue principal value 65) 6000 ∧
    amountsTo ({rest with remains := .exhausted}.cappedValue principal value 65) 0 ∧
    ({rest with remains := .full}.limitsRestitution principal value 65).established false ∧
    amountsTo ({rest with remains := .full}.cappedValue principal value 65) 10000 ∧
    openIssue ({rest with entireRelevantBalanceAccountedFor := .unknown}.limitsRestitution principal value 65) := by decide

theorem a_quantified_balance_limits_the_claim_only_if_below_the_proved_full_value :
    ({rest with remains := .amount "EUR" 10000}.limitsRestitution principal value 65).established false ∧
    amountsTo ({rest with remains := .amount "EUR" 10000}.cappedValue principal value 65) 10000 ∧
    ({rest with remains := .amount "EUR" 12000}.limitsRestitution principal value 65).established false ∧
    amountsTo ({rest with remains := .amount "EUR" 12000}.cappedValue principal value 65) 10000 ∧
    openIssue (rest.limitsRestitution principal {value with fullValue := .unknown} 65) ∧
    ({rest with remains := .exhausted}.limitsRestitution principal {value with fullValue := .unknown} 65).established ∧
    amountsTo ({rest with remains := .exhausted}.cappedValue principal {value with fullValue := .unknown} 65) 0 ∧
    (match rest.replacementAmount {ability with capableOfReturn := .yes,cannotReturnForAnotherReason := .no} principal value 65 with
     | .unknown => true | _ => false) = true := by decide

#print axioms actual_uses_substitute_rights_and_replacements_need_their_own_real_connection_to_the_original
#print axioms inability_to_return_does_not_decide_whether_benefit_persists
#print axioms a_quantified_balance_limits_the_claim_only_if_below_the_proved_full_value

end GermanLegalLean.Verification.IndependentEnrichmentScope
