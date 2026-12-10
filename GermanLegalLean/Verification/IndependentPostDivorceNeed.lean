import GermanLegalLean.Statutes.BGB.PostDivorceNeed

namespace GermanLegalLean.Verification.IndependentPostDivorceNeed

open GermanLegalLean.BGB

open PostDivorceCare
open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe HW19", "Geschiedene Eheperson Beate Arndt", "Geschiedene Eheperson Tobias Umland"⟩
private def caseRecord : DivorceRequirements.Case := ⟨family,"Scheidungssache D71","Zuständiges Familiengericht",190,700,.unknown,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨family,caseRecord.proceeding,"Antrag A38",family.first,.known 330,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision := ⟨family,caseRecord.proceeding,caseRecord.familyCourt,petition.petition,
  "Scheidungsbeschluss GD7",.known 425,.known 470,.yes,.unknown,.unknown⟩
private def claim : ClaimKey := ⟨family,caseRecord.proceeding,family.first,family.second,"Exakt bezeichneter ungedeckter Teil U31"⟩
private def at530 : Review := ⟨claim,caseRecord,petition,ruling,530,.yes⟩
open PostDivorceNeed

private def scope : AmountContext := ⟨claim,530⟩
private def classified : Review := {at530 with notAbleToSupportSelfInThisPortion := .unknown}
private def amountBasis : PaymentCover := ⟨scope,120000,100000,.yes,.yes⟩
private def protectedWages : IncomeSlice :=
  ⟨scope,"Unterhaltsgeschützter Lohnteil Oktober","Lohn aus Teilzeitstelle",20000,.yes,
    .uncreditedWhilePayorHasNotProvidedFull amountBasis .yes⟩
private def protectedFee := {protectedWages with position := "Separates geschütztes Honorar", origin := "Werkvertrag"}
private def ordinary : IncomeSlice := ⟨scope,"Rechtlich angerechneter separater Lohnteil","Lohn aus Teilzeitstelle",80000,.yes,.ordinarilyCredited .yes⟩
private def liquid : AssetSlice := ⟨scope,"Belegtes frei verfügbares Sparguthaben","Integrales Sparkonto",.yes,8000,.currentlyAvailable .yes⟩
private def cover : Ledger := ⟨scope,120000,.yes,[.income ordinary,.asset liquid,.income protectedWages],.yes,.yes,.yes⟩
private def disputed (g : Guard) : Bool := g.premises.any (·.evidence == Evidence.disputed)
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

private def overbookedProtection := {cover with positions := cover.positions ++ [Resource.income protectedFee]}
private def estimatedExcess : ExcessEquity := ⟨scope,"Lohn aus derselben freiberuflichen Leistung",140000,120000,20000,.yes,.yes,.yes⟩
private def excess1 : IncomeSlice := ⟨scope,"Anspruchsteil A derselben Einnahmen",estimatedExcess.incomeOrigin,20000,.yes,.excess estimatedExcess .yes⟩
private def excess2 := {excess1 with position := "Anspruchsteil B derselben Einnahmen"}
private def overbookedExcess : Ledger := {cover with positions := [.income excess1,.income excess2]}

theorem ordinary_partial_maintenance_and_independent_asset_exceptions :
    cover.residualCents classified = some 32000 ∧
    ({cover with positions := cover.positions ++ [Resource.income ordinary]}.residualCents classified) = some 32000 ∧
    (protectedWages.credited classified) = some 0 ∧
    ({protectedWages with treatment := .uncreditedWhilePayorHasNotProvidedFull {amountBasis with performedCents := 120000} .yes}.credited classified) = none ∧
    ({liquid with holding := .requiresRealization .yes .yes .unknown .unknown}.credited classified) = some 0 ∧
    ({liquid with holding := .requiresRealization .yes .no .yes .yes}.credited classified) = some 0 ∧
    ({liquid with holding := .requiresRealization .yes .no .yes .no}.credited classified) = some 8000 ∧
    ({liquid with holding := .requiresRealization .yes .no .yes .unknown}.credited classified) = none := by decide

theorem a_shared_payment_limit_and_shared_source_excess_cannot_be_consumed_twice :
    amountBasis.fullCents - amountBasis.performedCents = 20000 ∧
    disputed (overbookedProtection.poolCheck classified .unpaidMaintenance) ∧
    overbookedProtection.residualCents classified = none ∧
    estimatedExcess.relevantTotalEarningsCents - estimatedExcess.fullMaintenanceCents = 20000 ∧
    disputed (overbookedExcess.poolCheck classified (.surplusForOrigin excess1.origin)) ∧
    overbookedExcess.knownCredit classified = 0 ∧
    overbookedExcess.residualCents classified = none ∧
    ({overbookedProtection with positions := overbookedProtection.positions ++ [Resource.asset {liquid with position := "Weitere nachgewiesene frei nutzbare Mittel", availableCents := 44000}]}.residualCents classified) = some 0 := by decide

private def actualPaymentDiseg := {protectedWages with treatment := .uncreditedWhilePayorHasNotProvidedFull {amountBasis with performedCents := 120000} .yes}
private def fullPaymentContradicts := {cover with positions := cover.positions ++ [Resource.income actualPaymentDiseg]}

theorem a_positively_measured_full_payment_conflicts_even_when_its_protection_is_refuted :
    (amountBasis.measured classified).established ∧
    ({amountBasis with performedCents := 120000}.measured classified).established ∧
    (actualPaymentDiseg.protected classified {amountBasis with performedCents := 120000} .yes).established false ∧
    disputed (fullPaymentContradicts.poolCheck classified .unpaidMaintenance) ∧
    fullPaymentContradicts.residualCents classified = none := by decide

private def oneChild : Child := ⟨claim,"Kind M, rechtlich nicht gemeinschaftlich",.known 302,.no⟩
private def commonChild : Child := ⟨claim,"Eigenständig gemeinschaftliches Kind D9",.known 368,.yes⟩
private def careNo : CareAtLoss := ⟨commonChild,516,.no⟩
private def careYes : CareAtLoss := ⟨commonChild,516,.yes⟩
private def actualLoss : LossOfExpectedAssets := ⟨claim,"Bewerteter Vermögensbestand X45",470,.known 516,.yes,.yes,.unknown,[],.unknown⟩
private def incomplete := {actualLoss with care := [⟨oneChild,516,.yes⟩]}
private def complete := {incomplete with allRemainingCareExceptionsLegallyReviewed := .yes}

theorem a_rejected_candidate_requires_a_complete_child_exception_search :
    (actualLoss.history classified).established ∧ openIssue (actualLoss.excludes classified) ∧
    openIssue (incomplete.excludes classified) ∧
    (complete.excludes classified).established ∧
    ({incomplete with care := incomplete.care ++ [careYes]}.excludes classified).established false ∧
    disputed ({complete with care := [careNo,careYes]}.excludes classified) := by decide

private def independentlyForeclosed := {complete with care := [careNo]}
private def laterCareAct := {careYes with situationAt := 518}

theorem later_care_does_not_obstruct_an_exhaustively_reviewed_asset_loss_date :
    (independentlyForeclosed.excludes classified).established ∧
    ({independentlyForeclosed with care := [careNo,laterCareAct]}.excludes classified).established ∧
    openIssue ({actualLoss with care := [laterCareAct]}.excludes classified) := by decide

#print axioms ordinary_partial_maintenance_and_independent_asset_exceptions
#print axioms a_shared_payment_limit_and_shared_source_excess_cannot_be_consumed_twice
#print axioms a_positively_measured_full_payment_conflicts_even_when_its_protection_is_refuted
#print axioms a_rejected_candidate_requires_a_complete_child_exception_search
#print axioms later_care_does_not_obstruct_an_exhaustively_reviewed_asset_loss_date

end GermanLegalLean.Verification.IndependentPostDivorceNeed
