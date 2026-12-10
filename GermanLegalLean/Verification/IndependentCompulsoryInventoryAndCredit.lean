import GermanLegalLean.Statutes.BGB.CompulsoryShareInformation
import GermanLegalLean.Statutes.BGB.CompulsoryShareCredit

namespace GermanLegalLean.Verification.IndependentCompulsoryInventoryAndCredit

open GermanLegalLean GermanLegalLean.BGB
open CompulsoryShareBasics (EligibleClaimant LiableHeir QuotaBasis estateKey)
open CompulsoryShareAssessment (EstateInventory ValuedPosition)
open CompulsoryShareInformation
open CompulsoryShareCredit
open AccountingAndSwornStatements (DocumentEvent)
open PerformanceBreach (Occurrence Record)
open Std.Internal (mkRat)

private def certain (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def probate : IntestateSuccession.Context := ⟨"Erbfall X81","Nachlassprüfung X81","Verstorbene Mutter X82",
  "Nachlass X81",188,606,.yes,.yes,.no⟩
private def person (name : String) : IntestateSuccession.Person := ⟨name,{atFall := .living}⟩
private def claimant : EligibleClaimant :=
  ⟨probate,person "Pflichtteilsberechtigter X83",.descendant 1 .yes,.no,.no,.no⟩
private def heir : LiableHeir := ⟨estateKey probate,"Alleinerbin X84",.yes⟩
private def matter : Matter := ⟨claimant,heir,"Nachlassauskunft A85","bezeichnetes Nachlassverzeichnis S86",.yes,.no,.yes⟩
private def request (kind : RequestKind) : Request :=
  ⟨claimant.key,matter.dutyKey,kind,certain "Erklärung E87" 231,certain "Empfang E88" 240,.yes,.yes⟩
private def supplied : DocumentEvent := ⟨matter.dutyKey,"Nachlassliste A89",heir.person,claimant.beneficiary.id,
  certain "Zugang Nachlassliste E90" 300,.yes,.yes,.yes,.unknown⟩
private def proofOfList (d : DocumentEvent) : Record DocumentEvent := ⟨some d,.yes⟩
private def official : OfficialInventory :=
  ⟨claimant.key,matter.dutyKey,"Zuständige Notarin X91",.notary,"Notarverzeichnis X92",
    certain "Zuständige Aufnahme E93" 310,.yes,.yes⟩
private def cost (kind : RequestKind) : Expense := ⟨claimant.key,matter.dutyKey,(request kind).declared.name,kind,
  certain "Gebührenanfall E94" 320,7650,"EUR",.yes⟩
private def inventoryBranch := "2314-claimant-is-entitled-to-be-present-preparing-the-inventory"
private def costBranch := "2314-proved-cost-of-the-concrete-measure-is-borne-by-the-estate"

private def transfer : Transfer := ⟨estateKey probate,"Vorausempfang Z01","Übertragungsvertrag Z02",probate.decedent,
  claimant.beneficiary.id,"übertragene Wertpapiere Z03",certain "Gutschrift G04" 115,certain "Anrechnungsbestimmung G05" 108,
  .yes,.compulsoryShare .yes,.yes⟩
private def valuation : HistoricalValue := ⟨estateKey probate,transfer.gift,transfer.benefit,transfer.conferred.name,
  115,120000,"EUR",.yes⟩
private def review : Review := ⟨claimant,transfer,valuation,none,.yes⟩
private def quota : QuotaBasis := .reviewed ⟨claimant.key,mkRat 1 2,.yes⟩
private def bank : ValuedPosition :=
  ⟨estateKey probate,"Nachlasskonto A01",188,"EUR",1300000,.yes,.appraised .yes⟩
private def debt : ValuedPosition :=
  ⟨estateKey probate,"Nachlassschuld A02",188,"EUR",1400000,.yes,.appraised .yes⟩
private def inventory : EstateInventory := ⟨claimant,"EUR",[⟨bank,.otherwiseEstablished .no⟩],[],.yes⟩

private def former := "Vorverstorbener Sohn X85"
private def grandchild : EligibleClaimant := {claimant with relation := .descendant 2 .yes}
private def family : IntestateSuccession.Family := {
  people := [⟨former,{atFall := .predeceased}⟩,grandchild.beneficiary,person heir.person]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line former .yes .yes [.line grandchild.beneficiary.id .yes .yes []],
    .line heir.person .yes .yes []],.yes⟩
  parents := {noEligibleSecondOrder := .yes} }
private def hypothetical : IntestateSuccession.Facts := ⟨probate,family,none,.yes,[],[]⟩
private def substitute : Substitution := ⟨grandchild.key,transfer.gift,former,grandchild.beneficiary.id,
  certain "Belegter Tod vor dem Erbfall E96" 158,.predeceased,hypothetical,.yes,.yes,.yes⟩
private def inherited : Review :=
  {review with claimant := grandchild, transfer.firstRecipient := former, replacement := some substitute}

set_option maxRecDepth 35000
set_option maxHeartbeats 87000000

theorem the_entitled_nonheir_and_the_corresponding_list_stay_bound_to_their_procedure :
    ((request .information).demanded matter).established ∧
    ((request .information).demanded {matter with claimantIsAnHeir := .yes}).established false ∧
    unresolved ((request .information).demanded {matter with claimantIsAnHeir := .unknown}) ∧
    (matter.submittedInventory (request .information) supplied.document (proofOfList supplied)).established ∧
    (matter.submittedInventory (request .information) supplied.document
      (proofOfList {supplied with toEntitled := "Nicht zuständiger Dritter X93"})).established false ∧
    (matter.submittedInventory (request .valuation) supplied.document (proofOfList supplied)).established false := by decide +kernel

theorem the_designated_notary_and_the_proved_expense_for_the_same_request_are_relevant :
    (official.supplies matter (request (.officialInventory .notary))).established ∧
    (official.supplies matter (request (.officialInventory .authority))).established false ∧
    (official.supplies matter {request (.officialInventory .notary) with legalDemandReceivedByThisHeir := .no}).established false ∧
    ((cost (.officialInventory .notary)).borneByEstate matter (request (.officialInventory .notary))).established ∧
    ({cost (.officialInventory .notary) with request := "Unverbundenes Auskunftsverlangen E97"
      }.borneByEstate matter (request (.officialInventory .notary))).established false := by decide +kernel

theorem an_official_inventory_and_cost_keep_distinct_event_identity :
    let submittedFor := request (.officialInventory .notary)
    let badInventory := {official with drawnUp.name := submittedFor.received.name}
    let badExpense := {cost (.officialInventory .notary) with incurred.name := submittedFor.declared.name}
    badInventory.drawnUp.atTime ≠ submittedFor.received.atTime ∧
    badExpense.incurred.atTime ≠ submittedFor.declared.atTime ∧
    disputed (badInventory.supplies matter submittedFor) ∧
    disputed (badExpense.borneByEstate matter submittedFor) ∧
    !(badInventory.supplies matter submittedFor).established ∧
    !(badExpense.borneByEstate matter submittedFor).established := by decide +kernel

theorem attendance_cost_cannot_be_affirmed_for_the_exact_refuted_inventory :
    let unrelated := {matter with scopeIsRelevantCollectionFor260 := .no}
    let rows := unrelated.findings (request .attendance) "" {} none (some (cost .attendance))
    rows.any (fun f => f.id == inventoryBranch && f.guard.established false) ∧
    !rows.any (fun f => f.id == costBranch && f.guard.established) ∧
    ((cost .valuation).borneByEstate unrelated (request .valuation)).established := by decide +kernel

theorem an_effective_direction_and_value_from_the_transfer_date_can_change_the_calculated_remainder :
    review.creditable.established ∧
    (review.amounts inventory quota).map Amounts.originalEstateValue = some 1300000 ∧
    (review.amounts inventory quota).map Amounts.increasedEstateValue = some 1420000 ∧
    (review.amounts inventory quota).map Amounts.grossCompulsoryShare = some (mkRat 355000 1) ∧
    (review.amounts inventory quota).map Amounts.remainingCompulsoryShare = some (mkRat 235000 1) ∧
    (review.amounts {inventory with liabilities := [debt]} quota).map Amounts.increasedEstateValue = some 20000 ∧
    (review.amounts {inventory with liabilities := [debt]} quota).map Amounts.remainingCompulsoryShare = some (mkRat 0 1) := by decide +kernel

theorem an_already_counted_transfer_a_late_instruction_or_a_foreign_value_loses_its_separate_numerical_effect :
    ({review with derivesSingleCreditInThisBasis := .no}.amounts inventory quota).isNone ∧
    ({review with transfer.directionEvent.atTime := 120}.creditable).established false ∧
    unresolved ({review with transfer.direction := .unknown}.creditable) ∧
    ({review with appraisal.valuedAt := 188}.amounts inventory quota).isNone ∧
    ({review with appraisal.currency := "CHF"}.amounts inventory quota).isNone := by decide +kernel

theorem a_proved_replacement_of_a_predeceased_successor_uses_the_right_family :
    inherited.creditable.established ∧ inherited.substitutionRule.established ∧
    (inherited.amounts {inventory with claimant := grandchild}
      (.fromIntestate hypothetical .yes .yes)).map Amounts.remainingCompulsoryShare = some (mkRat 235000 1) ∧
    disputed ({inherited with replacement := some {substitute with vacancy.atTime := 110}}.creditable) ∧
    ({inherited with replacement := some {substitute with originalWouldBearThisExactCredit := .no}}.creditable).established false := by decide +kernel

theorem mutually_inconsistent_kinship_as_a_direct_child_and_as_the_exclusively_proved_grandchild_is_a_dispute :
    let impossible := {inherited with claimant := claimant}
    let shares := {hypothetical with context.intestacyApplies := .yes}.shares
    shares.isSome ∧ (shares.getD []).any (fun q => q.person == claimant.beneficiary.id && q.stem.length == 2) ∧
    !(shares.getD []).any (fun q => q.person == claimant.beneficiary.id && q.stem.length == 1) ∧
    disputed impossible.creditable ∧ disputed impossible.substitutionRule ∧
    (impossible.amounts inventory (.fromIntestate hypothetical .yes .yes)).isNone := by decide +kernel

theorem a_direct_child_can_additionally_replace_another_child_where_the_actual_multiple_stems_are_established :
    let both : IntestateSuccession.Facts := {hypothetical with
      family.descendants.roots := [.line former .yes .yes [.line grandchild.beneficiary.id .yes .yes []],
        .line claimant.beneficiary.id .yes .yes [],
        .line heir.person .yes .yes []]}
    let withAnotherRole : Review := {inherited with
      claimant := claimant
      replacement := some {substitute with appliedFamily := both}}
    let shares := {both with context.intestacyApplies := .yes}.shares
    shares.isSome ∧ (shares.getD []).any (fun q => q.person == claimant.beneficiary.id && q.stem.length == 1) ∧
    (shares.getD []).any (fun q => q.person == claimant.beneficiary.id && q.stem.length == 2) ∧
    withAnotherRole.creditable.established ∧ withAnotherRole.substitutionRule.established := by decide +kernel

#print axioms a_direct_child_can_additionally_replace_another_child_where_the_actual_multiple_stems_are_established
#print axioms the_entitled_nonheir_and_the_corresponding_list_stay_bound_to_their_procedure
#print axioms the_designated_notary_and_the_proved_expense_for_the_same_request_are_relevant
#print axioms an_official_inventory_and_cost_keep_distinct_event_identity
#print axioms attendance_cost_cannot_be_affirmed_for_the_exact_refuted_inventory
#print axioms an_effective_direction_and_value_from_the_transfer_date_can_change_the_calculated_remainder
#print axioms an_already_counted_transfer_a_late_instruction_or_a_foreign_value_loses_its_separate_numerical_effect
#print axioms a_proved_replacement_of_a_predeceased_successor_uses_the_right_family
#print axioms mutually_inconsistent_kinship_as_a_direct_child_and_as_the_exclusively_proved_grandchild_is_a_dispute

end GermanLegalLean.Verification.IndependentCompulsoryInventoryAndCredit
