import GermanLegalLean.Statutes.BGB.SubsidisedHeatingRent

namespace GermanLegalLean.BGB.SubsidisedHeatingRentCases

open SubsidisedHeatingRent
open HeatPumpRentCosts (BuildingFile AllocatedCosts)
open ModernisationRentIncrease (Works Increase CostLedger FundingLedger FundingPosition EarlierIncrease cents gap)
open ModernisationRentIncrease.Examples (point tick date lease key scope works project regular baseIncrease
  ordinaryDay extendedDay durable)
open ResidentialRentAgreements (ProtectedRentClause)
open Std.Internal (mkRat)

private def heat : Works :=
  {works with measure.heating := .installed .yes,inThisBuildingForCommissioningHeating := .yes}
private def specialIncrease : Increase := {baseIncrease with monthlyCents := .found 3000}
private def gross : CostLedger :=
  ⟨project,.found 1200000,.yes,[⟨key.thing,1200000,.determined 50000 .yes .yes⟩],.yes,.yes⟩
private def gasCosts : GasCostAllocation := ⟨project,.found 0,.unknown,.yes,.unknown⟩
private def blendedGasCosts : GasCostAllocation := ⟨project,.found 400000,.found 25000,.yes,.yes⟩
private def fundingFacts : FundingFacts := ⟨project,.yes,.yes,.yes⟩
private def subsidy : FundingPosition :=
  ⟨project,"Förderbescheid Wärme K3",.forApartment key.thing .yes,.coversCost .grantFromStateFinancialInstitution 200000 .yes⟩
private def funds : FundingLedger := ⟨project,[subsidy],.yes⟩
private def noFunds : FundingLedger := ⟨project,[],.yes⟩
private def caps := {regular.caps with earlier := []}
private def heating : Review := ⟨heat,specialIncrease,fundingFacts,⟨gross,gasCosts,.absent .yes⟩,
  funds,caps,regular.hardship,.onlySpecial .yes,.yes⟩
private def alternative : ModernisationRentIncrease.Review :=
  ⟨heat,specialIncrease,gross,noFunds,caps,regular.hardship⟩
private def noGrant : Review :=
  {heating with grants.actuallyObtainedQualifyingFunding := .no,grants.publicSupportActuallyOccurred := .no,funding := noFunds}
private def gasPartial : Review := {heating with costs.gasShare := blendedGasCosts}
private def building : BuildingFile := ⟨"Gebäude E1",.found 1990,.no,.no,.no,.found (mkRat 59 1),.yes,.yes⟩
private def pumpWorks : HeatPumpRentCosts.Review :=
  ⟨scope,heat,building.building,"Wärmepumpe H17",.occurred (point 2027 7 6),.yes,.yes,.special559e,.yes⟩
private def pumpCost : AllocatedCosts := ⟨project,pumpWorks.device,.found 1200000,.yes⟩
private def pumpHalf : Review := {heating with costs.pumpShare := .considered pumpWorks building ⟨[],.yes⟩ pumpCost .yes}
private def otherProject := {project with works := "Wohnungsmodernisierung am zweiten Gebäudeteil"}
private def otherWorks : Works := {works with measure.ref.project := otherProject}
private def otherIncrease := {baseIncrease with project := otherProject,id := "Erhöhung P18",monthlyCents := .found 16800}
private def otherCosts : CostLedger := ⟨otherProject,.found 3000000,.yes,
  [⟨key.thing,3000000,.determined 0 .yes .yes⟩],.yes,.yes⟩
private def ordinary : ModernisationRentIncrease.Review := {
  regular with
  works := otherWorks
  increase := otherIncrease
  costs := otherCosts
  funding := {noFunds with project := otherProject}
  caps := {caps with project := otherProject,demand := otherIncrease.id}
  hardship := {
    regular.hardship with
    project := otherProject
    demand := otherIncrease.id
    dossier.review.measure := otherWorks.measure} }
private def parallel : Review := {heating with companion := .accompanied ⟨ordinary,.yes⟩}
private def lowerOrdinary : ModernisationRentIncrease.Review :=
  {ordinary with increase.monthlyCents := .found 10800,caps.formerMonthlyCents := .found 41999}
private def lowRentCompanion : Review := {
  heating with
  caps.formerMonthlyCents := .found 41999
  companion := .accompanied ⟨lowerOrdinary,.yes⟩
}
private def exactlySeven : Review := {
  lowRentCompanion with
  caps.formerMonthlyCents := .found 42000
  companion := .accompanied ⟨{lowerOrdinary with caps.formerMonthlyCents := .found 42000},.yes⟩
}
private def earlier : EarlierIncrease := ⟨key,"Bescheid M8","Frühere Erhöhung M8",
  specialIncrease.rentComponent,.found (date 2027 2 1),.found 1000,.counted (.found 0),.yes⟩
private def ordinaryWithHistory := {ordinary with caps.earlier := [earlier]}
private def inconsistentCaps : Review := {heating with companion := .accompanied ⟨ordinaryWithHistory,.yes⟩}
private def consistentCaps : Review := {inconsistentCaps with caps.earlier := [earlier]}
private def noEarlierRent : Review := {
  heating with
  caps.formerMonthlyCents := .unknown
  caps.areaAndFormerRentLegallyEstablished := .unknown
}
private def conflictingFunding : Review := {heating with grants.publicSupportActuallyOccurred := .no}
private def disadvantageous : ProtectedRentClause := ⟨⟨key,"Aufhebung der gesetzlichen Heizkostenobergrenze",
  key.landlord,key.tenant,baseIncrease.rentComponent,.occurred (point 2027 2 2),.yes⟩,.yes⟩
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)
private def inputConflict (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def issuedAt := point 2027 8 4
private def receivedAt := point 2027 8 14
private def declaration : SpecialDeclaration := ⟨
  ⟨project,specialIncrease.id,key.landlord,key.tenant,.occurred issuedAt,.occurred receivedAt,
    some (.assessed ⟨specialIncrease.id,key.tenant,⟨tick issuedAt,tick receivedAt,.yes,.yes⟩,.yes⟩),
    durable,.yes,.yes,.specificToTheWorks⟩,⟨.yes⟩,.yes⟩
private def extendedFiling : Review := {
  heating with
  increase.effectiveDay := extendedDay
  caps.effectiveDay := extendedDay
  hardship.dossier.announcement := .confirmedAbsent
}

private def conductReview : ModernisationDutyPresumptions.Review :=
  ⟨scope,{regular.hardship.dossier.review with measure := heat.measure},.yes⟩
private def obstructiveMethod : ModernisationDutyPresumptions.WorkMethod :=
  ⟨project,"Abgestellte Gerüste vor dem Hauseingang",.occurred (point 2027 6 16),.yes,.yes,.yes⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 65000000

theorem the_special_rule_requires_eligible_actual_funding_and_calculates_ten_percent_after_deductions :
    (heating.usesSpecialRoute scope).established ∧
    (heating.maximumAnnual scope).2 = some (cents 82000) ∧
    (noGrant.maximumAnnual scope).1.established false ∧
    (noGrant.ordinaryWithoutGrant scope alternative).established ∧
    (heating.ordinaryWithoutGrant scope alternative).established false ∧
    openIssue ({noGrant with grants.publicSupportActuallyOccurred := .unknown}.ordinaryWithoutGrant scope alternative) := by decide

theorem the_fifteen_percent_deduction_and_the_section_43_part_are_calculated_separately :
    (heating.costs.eligibleAmount heat scope).2 = some (cents 1020000) ∧
    (gasPartial.costs.eligibleAmount heat scope).2 = some (cents 1055000) ∧
    (gasPartial.maximumAnnual scope).2 = some (cents 85500) ∧
    openIssue ({gasPartial with costs.gasShare.necessaryMaintenanceInSection43ShareCents := .unknown}.maximumAnnual scope).1 := by decide

theorem the_half_pump_cost_basis_enters_the_same_special_heating_calculation :
    (pumpHalf.costs.eligibleAmount heat scope).2 = some (cents 510000) ∧
    (pumpHalf.maximumAnnual scope).2 = some (cents 31000) ∧
    (pumpHalf.maximumMonthly scope).2 = some (mkRat 7750 3) ∧
    (pumpHalf.amountPermitted scope).established false := by decide

theorem the_special_cap_and_the_common_cap_bind_the_same_rent_and_separate_demands :
    (heating.maximumMonthly scope).2 = some (cents 3000) ∧
    (heating.amountPermitted scope).established ∧
    (ordinary.permits scope).established ∧
    (parallel.maximumMonthly scope).2 = some (cents 1200) ∧
    (parallel.amountPermitted scope).established false ∧
    ({parallel with increase.monthlyCents := .found 1200}.amountPermitted scope).established ∧
    openIssue ({heating with companion := .unknown}.maximumMonthly scope).1 := by decide

theorem the_lower_general_cap_uses_the_exact_seven_euro_threshold :
    (lowRentCompanion.maximumMonthly scope).2 = some (cents 1200) ∧
    (exactlySeven.maximumMonthly scope).2 = some (cents 3000) := by decide

theorem the_heating_cap_uses_a_known_area_while_the_shared_cap_requires_the_same_history :
    (noEarlierRent.maximumMonthly scope).2 = some (cents 3000) ∧
    (consistentCaps.maximumMonthly scope).2 = some (cents 200) ∧
    (inconsistentCaps.maximumMonthly scope).2 = none ∧
    inputConflict (inconsistentCaps.maximumMonthly scope).1 := by decide

theorem contradictory_public_grant_evidence_keeps_both_paths_open :
    inputConflict (conflictingFunding.maximumAnnual scope).1 ∧
    inputConflict (conflictingFunding.ordinaryWithoutGrant scope alternative) ∧
    inputConflict (noGrant.ordinaryWithoutGrant scope {alternative with funding := funds}) ∧
    !(noGrant.ordinaryWithoutGrant scope {alternative with funding := funds}).established ∧
    (conflictingFunding.maximumAnnual scope).2 = none ∧
    !(conflictingFunding.ordinaryWithoutGrant scope alternative).established := by decide

theorem corresponding_provisions_and_an_adverse_clause_attach_to_the_same_heating_measure :
    (heating.corresponds scope .declaration559b).established ∧
    (heating.corresponds scope .presumption559d).established ∧
    (heating.adverseInvalid scope disadvantageous).established ∧
    ({heating with works.completion := .unknown}.adverseInvalid scope disadvantageous).established ∧
    (heating.adverseInvalid scope {disadvantageous with harmsTenantByDepartingFromThisProvision := .no}).established false ∧
    ({heating with works.measure.heating := .neither}.corresponds scope .presumption559d).established false := by decide

theorem the_corresponding_declaration_changes_the_first_charge_without_using_the_ordinary_rate :
    declaration.commencement heating scope = some ordinaryDay ∧
    (declaration.owed heating scope).established ∧
    declaration.commencement extendedFiling scope = some extendedDay ∧
    (declaration.owed extendedFiling scope).established ∧
    ({declaration with explainsSpecialRateCostsAndDeductions := .no}.owed heating scope).established false ∧
    openIssue ({declaration with filing.access := none}.owed heating scope) := by decide

theorem the_corresponding_presumption_follows_the_same_heating_project_before_the_works_end :
    let unfinished := {heating with works.completion := .unknown}
    let identified := unfinished.conductFinding scope conductReview (.method obstructiveMethod) (.absent .yes)
    let foreign := {conductReview with project.measure.ref.project := otherProject}
    identified.presumption.established ∧
    (unfinished.conductFinding scope foreign (.method obstructiveMethod) (.absent .yes)).presumption.established false ∧
    openIssue (unfinished.conductFinding scope conductReview (.method obstructiveMethod) .unknown).presumption := by decide

private def prefixId := "subsidised-heating-rent-"
private def finding (r : Review) (id source outcome : String) (guard : Guard) : Branch String :=
  ⟨prefixId ++ id,[source],r.increase.project.lease.subject ++ " · " ++ r.increase.id,outcome,guard,none⟩
private def related (r : Review) (target : RelatedRule) : Branch String :=
  finding r target.citation referenceSource ("Bei dieser Heizungsmodernisierung ist die entsprechende Anwendung zu prüfen. Fundstelle " ++ target.citation)
    (r.corresponds scope target)

private def hearing (id story : String) (r : Review := heating) (alternativeReview : ModernisationRentIncrease.Review := alternative)
    (clause : ProtectedRentClause := disadvantageous) (filing : SpecialDeclaration := declaration)
    (conduct : ModernisationDutyPresumptions.WorkMethod := obstructiveMethod) : PackageCase :=
  let (assessed,annual) := r.maximumAnnual scope
  let (verified,monthly) := r.maximumMonthly scope
  let (allocation,eligible) := r.costs.eligibleAmount r.works scope
  let refs : List RelatedRule := [.allocation559Three,.hardship559Four,.binding559Five,.declaration559b,.simplified559c,.presumption559d]
  ⟨prefixId ++ id,story,[
    finding r "funded" increaseSource
      (annual.elim "Höchstbetrag der jährlichen Erhöhung im Förderweg ist zu prüfen."
        (fun n => s!"Der jährliche Ausgangshöchstbetrag nach Abzügen beträgt {n} Cent.")) assessed,
    finding r "fallback" fallbackSource "Bei ausgebliebener öffentlicher Förderung ist der zugeordnete Weg nach § 559 materiell belegt."
      (r.ordinaryWithoutGrant scope alternativeReview),
    finding r "maintenance" maintenanceSource
      (eligible.elim "Höhe der auf den Wohnungsanteil entfallenden Kosten nach dem Erhaltungsabzug ist offen."
        (fun n => s!"Nach dem Erhaltungsabzug sind {n} Cent dieses Wohnungsanteils berücksichtigungsfähig.")) allocation,
    finding r "gas-share" gasSource "Für einen zugeordneten Heizungsanteil nach § 43 GModG wird der Erhaltungsabzug eigenständig beurteilt."
      (.all [allocation,r.costs.gasShare.relatedToSection43Cents.checked "Belegter §-43-Anteil" [gasSource]
        (fun amount => .check "Ein positiver §-43-Anteil ist belegt" (0 < amount))]),
    finding r "monthly" heatingCapSource
      (monthly.elim "Kappungsgrenze der konkret geprüften Miete ist noch offen."
        (fun n => s!"Die nach der Kappung maximal zulässige monatliche Erhöhung beträgt {n} Cent.")) verified,
    finding r "combined" combinedCapSource "Der verlangte Betrag hält unter Einbeziehung einer weiteren konkreten Erhöhung und des Mietverlaufs die gesetzliche Begrenzung ein."
      (r.amountPermitted scope),
    finding r "protection" protectedSource "Die konkret zum Nachteil des Mieters von § 559e abweichende Klausel ist unwirksam."
      (r.adverseInvalid scope clause),
    finding r "declaration-and-commencement" referenceSource
      ((filing.commencement r scope).elim "Anwendbarer Beginn der Erhöhung ist offen."
        (fun on => s!"Die §§ 559e und 559b ergeben den überprüften Beginn {Deadlines.dateText on} für die geforderte Erhöhung."))
      (filing.owed r scope),
    finding r "presumed-breach" referenceSource
      "Für die konkret zugeordnete Ausführung der Heizungsmodernisierung wird die Pflichtverletzung nach § 559d vermutet."
      (r.conductFinding scope conductReview (.method conduct) (.absent .yes)).presumption,
    finding r "simplified-consequences" referenceSource "In dieser Heizungsakte fehlen die Voraussetzungen für die konkrete Prüfung nach § 559c."
      (.all [r.corresponds scope .simplified559c,
        gap referenceSource "Für die Höchstgrenze und Sperrwirkungen fehlen Feststellungen zum vereinfachten Verfahren"])
  ] ++ refs.map (related r),scope.atTime.tick?,[],[]⟩

def package : Package := ⟨"subsidised-heating-rent","Förderung und Kappung der Heizungsmodernisierung nach § 559e BGB",[
  hearing "grant" "Die Wohnungskosten betragen 12.000 Euro. Der öffentliche Zuschuss beträgt 2.000 Euro. Die berechtigte Heizungsmaßnahme ist beendet.",
  hearing "no-grant" "Die Maßnahme ist dem Grunde nach förderfähig. Tatsächlich erfolgte keine Förderung. Die Anforderungen des konkret zugeordneten gewöhnlichen Wegs sind belegt." noGrant,
  hearing "grant-status-open" "Die Förderfähigkeit steht fest. Ob die öffentliche Förderung tatsächlich erfolgte, bleibt offen."
    {noGrant with grants.publicSupportActuallyOccurred := .unknown},
  hearing "gas-cost-share" "Von 12.000 Euro entfallen 4.000 Euro auf die zugeordnete Heizung nach § 43 GModG. In diesem Anteil sind 250 Euro konkret notwendige Erhaltungskosten belegt." gasPartial,
  hearing "gas-maintenance-open" "Der auf § 43 GModG entfallende Anteil ist belegt. Seine notwendige Erhaltung ist noch ungeklärt."
    {gasPartial with costs.gasShare.necessaryMaintenanceInSection43ShareCents := .unknown},
  hearing "half-heat-pump" "Ordnungsgemäß zugeordnete Wärmepumpenkosten werden nach § 559f zur Hälfte angesetzt. Der Zuschuss ist belegt." pumpHalf,
  hearing "concurrent-increase" "Parallel zu 30 Euro für die Heizungsmodernisierung sind 168 Euro für eine weitere tatsächlich geprüfte Maßnahme verlangt." parallel,
  hearing "limited-concurrent-increase" "Von der kombinierten Höchstgrenze sind für die Heizungsmodernisierung hier noch 12 Euro frei."
    {parallel with increase.monthlyCents := .found 1200},
  hearing "companion-open" "Ob zusätzlich eine andere Erhöhung nach § 559 zulässig ist, bleibt in der konkreten Mietakte offen."
    {heating with companion := .unknown},
  hearing "below-seven" "Bei 419,99 Euro Bezugsmonatsmiete für 60 Quadratmeter bleiben nach weiteren 108 Euro genau 12 Euro." lowRentCompanion,
  hearing "exactly-seven" "Bei 420 Euro Bezugsmonatsmiete für 60 Quadratmeter sind im Parallelfall die vollen 30 Euro unter der gemeinsamen Grenze." exactlySeven,
  hearing "same-window" "Beide Akten zählen dieselbe Erhöhung aus Februar 2027 von zehn Euro. Für den besonderen Heizungsweg bleiben zwei Euro frei." consistentCaps,
  hearing "different-window" "Nur eine der beiden als vollständig gemeldeten Akten zählt die Erhöhung aus Februar 2027." inconsistentCaps,
  hearing "former-rent-open" "Die Bezugsmonatsmiete ist offen. Die bekannte Fläche und vollständige Heizungschronik tragen den Betrag für den allein geprüften Förderweg." noEarlierRent,
  hearing "funding-disputed" "Bei einem positiv zugeordneten öffentlichen Förderbescheid verneint ein zweiter Beleg die tatsächliche Förderung." conflictingFunding,
  hearing "fallback-file-grant" "Die gesonderte Akte für denselben §-559-Antrag enthält den öffentlichen Förderbeleg, obwohl die Erstakte ihn verneint."
    noGrant {alternative with funding := funds},
  hearing "extension" "Die vorgeschriebene Ankündigung fehlt. Der Beginn der erklärten Erhöhung verschiebt sich bei demselben Zugang um sechs Monate." extendedFiling,
  hearing "access-open" "Textform und Berechnung sind belegt. Der Zugang an den konkret bezeichneten Mieter bleibt offen."
    (filing := {declaration with filing.access := none}),
  hearing "work-not-complete" "In der Auswertung ist das Ende der Heizungsarbeiten ungeklärt. Die bestimmte Durchführungsweise ist belegt."
    {heating with works.completion := .unknown},
  hearing "foreign-method" "Die belastende Ausführung gehört zu einer anderen Baumaßnahme."
    (conduct := {obstructiveMethod with project := otherProject}),
  hearing "neutral-clause" "Die konkrete Vereinbarung weicht im Fall nicht zum Nachteil des Mieters ab."
    (clause := {disadvantageous with harmsTenantByDepartingFromThisProvision := .no})
]⟩

end GermanLegalLean.BGB.SubsidisedHeatingRentCases
