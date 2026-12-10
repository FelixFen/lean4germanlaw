import GermanLegalLean.Statutes.BGB.FundedHeatingRentIncrease

namespace GermanLegalLean.BGB.FundedHeatingRentIncreaseCases

open FundedHeatingRentIncrease
open ModernisationRentIncrease (Review)
open ModernisationRentIncrease.Examples (regular scope key project point evaluated completedAt baseIncrease)
open ResidentialRentAgreements (ProtectedRentClause)
open Std.Internal (mkRat)

def rent : Review := {
  regular with
  works := { regular.works with
    inThisBuildingForCommissioningHeating := .yes
    measure := { regular.works.measure with heating := .installed .yes } }
  increase := { regular.increase with monthlyCents := .found 2500 }
  hardship := { regular.hardship with dossier := { regular.hardship.dossier with
    review := { regular.hardship.dossier.review with
      measure := { regular.works.measure with heating := .installed .yes } } } }
}

def fundedExample : Assessment := {
  rent
  dateGoverningApplicableLaw := .found completedAt.day
  selectedVersionAppliesToThisIncrease := .yes
  eligibleInPrincipleForPublicGrant := .yes
  funding := .taken "Zuschuss-Z44" .yes
  maintenance := ⟨.found 0, .unknown, .yes⟩
  heatPump := .outsideSection559f .yes
  alsoEntitledUnder559 := .no
}

def noFunding : Assessment := {
  fundedExample with
  rent := { rent with funding := { rent.funding with components := [] } }
  funding := .notFunded .yes
}

def mixedCosts : Assessment :=
  { fundedExample with maintenance := ⟨.found 400000, .found 350000, .yes⟩ }

private def pumpReview : HeatPumpRentCosts.Review :=
  ⟨scope,rent.works,"Beispielgebäude H17","Wärmepumpe H17",.occurred (point 2027 7 15),.yes,.yes,.special559e,.yes⟩

private def pumpBuilding : HeatPumpRentCosts.BuildingFile :=
  ⟨pumpReview.building,.found 1997,.no,.no,.no,.found (mkRat 551 10),.yes,.yes⟩

private def pumpCosts : HeatPumpRentCosts.AllocatedCosts :=
  ⟨project,pumpReview.device,.found 2400000,.yes⟩

def fullPumpCostExample : Assessment :=
  { fundedExample with heatPump := .assessed pumpReview pumpBuilding ⟨[],.yes⟩ pumpCosts }

def halfPumpCostExample : Assessment :=
  { fundedExample with heatPump := .assessed pumpReview { pumpBuilding with year := .found 1996 } ⟨[],.yes⟩ pumpCosts }

private def mismatchedPumpCostExample : Assessment :=
  let differentCosts := { pumpCosts with amountCents := .found 2400001 }
  { fundedExample with heatPump := .assessed pumpReview pumpBuilding ⟨[],.yes⟩ differentCosts }

private def otherPumpRouteExample : Assessment :=
  let ordinaryReview := { pumpReview with route := .ordinary559 }
  { fundedExample with heatPump := .assessed ordinaryReview pumpBuilding ⟨[],.yes⟩ pumpCosts }

def constrainedByBothCaps : Assessment := {
  fundedExample with
  alsoEntitledUnder559 := .yes
  rent := { rent with caps := { rent.caps with
    formerMonthlyCents := .found 40000
    earlier := rent.caps.earlier.map fun entry =>
      if entry.id == "M16" then { entry with monthlyCents := .found 11000 } else entry } }
}

private def adverseAgreement : ProtectedRentClause :=
  ⟨⟨key,"Abrede ohne Kappungsgrenze",key.landlord,key.tenant,
    baseIncrease.rentComponent,.occurred (point 2027 1 1),.yes⟩,.yes⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem funding_eligibility_and_actual_funding_are_separate :
    (fundedExample.funded scope).established = true ∧
    (noFunding.funded scope).established false = true ∧
    (noFunding.fallback scope).established = true ∧
    (({ fundedExample with funding := .unknown } : Assessment).fallback scope).established = false ∧
    (({ fundedExample with eligibleInPrincipleForPublicGrant := .no } : Assessment).funded scope).established false = true ∧
    ({ fundedExample with funding := .taken "Anderes Vorhaben" .yes } : Assessment).annualAmount scope = none := by decide

theorem statutory_deduction_treats_the_two_cost_shares_separately :
    fundedExample.annualAmount scope = some 112000 ∧
    mixedCosts.annualAmount scope = some 113000 ∧
    ({ mixedCosts with maintenance := { mixedCosts.maintenance with
      section43LegallyRecoverableCents := .unknown } } : Assessment).annualAmount scope = none ∧
    ({ fundedExample with heatPump := .unknown } : Assessment).annualAmount scope = none ∧
    ({ fundedExample with dateGoverningApplicableLaw := .found date("2026-07-28") } : Assessment).annualAmount scope = none := by decide

theorem special_and_general_caps_apply_to_the_same_demand :
    fundedExample.monthlyCap = some 2500 ∧
    (fundedExample.amountFits scope).established = true ∧
    (({ fundedExample with rent := { rent with increase := { rent.increase with
      monthlyCents := .found 2501 } } } : Assessment).amountFits scope).established false = true ∧
    constrainedByBothCaps.monthlyCap = some 1000 ∧
    (constrainedByBothCaps.amountFits scope).established false = true ∧
    ({ fundedExample with alsoEntitledUnder559 := .unknown } : Assessment).monthlyCap = none := by decide

theorem a_matched_full_heat_pump_basis_can_feed_the_heating_calculation :
    fullPumpCostExample.annualAmount scope = some 112000 ∧
    halfPumpCostExample.annualAmount scope = none ∧
    mismatchedPumpCostExample.annualAmount scope = none ∧
    otherPumpRouteExample.annualAmount scope = none := by decide

theorem allocation_hardship_and_tenant_protection_are_checked_separately :
    (fundedExample.correspondingRules scope).established = true ∧
    (({ fundedExample with rent := { rent with hardship := { rent.hardship with
      completeForTheseConsequences := .unknown } } } : Assessment).correspondingRules scope).established = false ∧
    (protectedClause adverseAgreement scope).supported = true ∧
    (protectedClause { adverseAgreement with harmsTenantByDepartingFromThisProvision := .no } scope).supported = false := by decide

private def demo (id description : String) (a : Assessment) : PackageCase :=
  ⟨"funded-heating-" ++ id, description, a.findings scope, evaluated.tick?, [],
    ["Die Betragsprüfung begründet keine fällige Mehrmiete. Aus § 559f reduzierte Kosten und die entsprechende Anwendung von §§ 559b bis 559d bleiben eigene Prüfungen."]⟩

def cases : List PackageCase := [
  demo "ordinary-example" "Die förderfähige Modernisierung hat nachgewiesene Drittmittel. Der Monatsbetrag von 25 Euro hält die Heizungsgrenze ein."
    fundedExample,
  demo "no-funding" "Die Anlage ist grundsätzlich förderfähig. Die vollständige Akte belegt ausgebliebene Förderung."
    noFunding,
  demo "unknown-funding" "Die Förderfähigkeit ist belegt. Ob Förderung erfolgt ist, bleibt offen."
    { fundedExample with funding := .unknown },
  demo "ineligible" "Die Maßnahme erfüllt die Voraussetzungen der Zuschussförderung nachweislich nicht."
    { fundedExample with eligibleInPrincipleForPublicGrant := .no },
  demo "mixed-costs" "Ein einzeln zugeordneter Anteil der Aufwendungen betrifft § 43 GModG. Sein rechtlich umlagefähiger Betrag ist festgestellt."
    mixedCosts,
  demo "combined-caps" "Die Heizungsgrenze und wegen der zusätzlichen Erhöhungsberechtigung auch die allgemeine Grenze sind anzuwenden."
    constrainedByBothCaps,
  demo "excess-by-one-cent" "Der verlangte Monatsbetrag überschreitet die besondere Kappungsgrenze um einen Cent."
    { fundedExample with rent := { rent with increase := { rent.increase with monthlyCents := .found 2501 } } },
  demo "pump-costs-open" "Die Anrechenbarkeit der vollen Kosten nach § 559f ist noch offen."
    { fundedExample with heatPump := .unknown },
  demo "pump-full-costs" "Die Wärmepumpe ist diesem Erhöhungsweg und diesen Kosten zugeordnet. Das nach 1996 errichtete Gebäude ist vom Nachweis ausgenommen."
    fullPumpCostExample,
  demo "pump-half-costs" "Die vollständige Akte belegt weder einen ausreichenden Nachweis noch eine Gebäudeausnahme. Die Paketberechnung mit halbiertem Ansatz bleibt offen."
    halfPumpCostExample,
  ⟨"funded-heating-protection", "Die konkret belegte Abrede umgeht die Heizungs-Kappungsgrenze zum Nachteil des Mieters.",
    [protectedClause adverseAgreement scope], evaluated.tick?, [], []⟩
]

def package : Package := ⟨"funded-heating-rent-increase", "Geförderte Heizungsmodernisierung nach § 559e BGB", cases⟩

end GermanLegalLean.BGB.FundedHeatingRentIncreaseCases
