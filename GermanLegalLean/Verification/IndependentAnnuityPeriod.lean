import GermanLegalLean.Statutes.BGB.AnnuityPeriods

namespace GermanLegalLean.Verification.IndependentAnnuityPeriod

open GermanLegalLean.BGB

open AnnuityPeriods
open Obligations (Datum)

private def legalAnnuity : Guard := .top
private def key : AnnuityKey := ⟨"Eigenständig festgestellte Leibrente zugunsten Alina Todt", "Leibrentenschuldner Amin", "Alina Todt"⟩
private def stipulatedService : Period := ⟨key,"Sachrentenabschnitt E91",100,130,
  .other "Konkret periodisch geschuldete Sachleistung" .yes,.unknown⟩
private def verifiedMoney := {stipulatedService with kind := .money "EUR" .yes,totalMoneyForThePeriod := .found 2700}
private def lawfulPurposeNotYetEvaluated := {stipulatedService with kind := .other "Konkret periodisch geschuldete Sachleistung" .unknown}
private def wronglyAssessedMoney := {verifiedMoney with kind := .money "EUR" .no}
private def aliveAtStart : LifeEvidence := .observedAtStart key.creditor stipulatedService.interval 100 .yes
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def unmeasured (a : Datum Nat) : Bool := match a with | .unknown => true | _ => false
private def amountIs (a : Datum Nat) (n : Nat) : Bool := match a with | .found got => got == n | _ => false

theorem advance_for_property_and_money_annuities_uses_distinct_criteria :
    stipulatedService.advanceBy key legalAnnuity = some 100 ∧
    wronglyAssessedMoney.advanceBy key legalAnnuity = none ∧
    (wronglyAssessedMoney.determined key legalAnnuity).established false ∧
    openIssue (lawfulPurposeNotYetEvaluated.determined key legalAnnuity) ∧
    stipulatedService.advanceBy {key with creditor := "Nicht berechtigte Person"} legalAnnuity = none ∧
    (stipulatedService.fullAmount key legalAnnuity aliveAtStart 112).established ∧
    unmeasured (stipulatedService.moneyForWholePeriod key legalAnnuity aliveAtStart 112) ∧
    amountIs (verifiedMoney.moneyForWholePeriod key legalAnnuity aliveAtStart 112) 2700 := by decide

#print axioms advance_for_property_and_money_annuities_uses_distinct_criteria

end GermanLegalLean.Verification.IndependentAnnuityPeriod
