import GermanLegalLean.Statutes.BGB.PostDivorceNeed

namespace GermanLegalLean.BGB.PostDivorceNeedCases

open PostDivorceNeed
open PostDivorceCare (ClaimKey Review Child)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe G20","Elias Link","Heja Moser"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Scheidung B6","Familiengericht",120,900,.no,.yes⟩
private def parties : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Unterhaltsteil M29"⟩
private def petition : DivorceRequirements.Petition := ⟨spouses,court.proceeding,"Antrag A44",spouses.second,.known 220,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Scheidungsbeschluss D95",.known 301,.known 320,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨parties,court,petition,ruling,690,.unknown⟩
private def amountContext : AmountContext := ⟨parties,690⟩
private def ordinary : IncomeSlice := ⟨amountContext,"Regelmäßig geprüfter Einkünfteanteil Z2","Einkommensquelle L92",50000,.yes,.ordinarilyCredited .yes⟩
private def cover : PaymentCover := ⟨amountContext,120000,95000,.yes,.yes⟩
private def speciallyProtected : IncomeSlice :=
  ⟨amountContext,"Geschützter besonderer Teil H8","Einkommensquelle L92",20000,.yes,.uncreditedWhilePayorHasNotProvidedFull cover .yes⟩
private def afterFullyPaid : IncomeSlice := {speciallyProtected with
  treatment := .uncreditedWhilePayorHasNotProvidedFull {cover with performedCents := 120000} .yes}
private def amountStillUnknown : IncomeSlice := {speciallyProtected with
  treatment := .uncreditedWhilePayorHasNotProvidedFull {cover with performanceInThisPeriodLegallyQuantified := .no} .yes}
private def excessData : ExcessEquity := ⟨amountContext,ordinary.origin,160000,120000,8000,.yes,.yes,.yes⟩
private def excess : IncomeSlice :=
  ⟨amountContext,"Geprüfter überschießender Teil R11",ordinary.origin,20000,.yes,.excess excessData .yes⟩
private def wronglyBoundExcess : IncomeSlice := {excess with
  treatment := .excess {excessData with incomeOrigin := "Fremde Quelle L2"} .yes}
private def unknownEquity : IncomeSlice := {excess with
  treatment := .excess {excessData with extentEquitableUnderTheseCircumstances := .unknown} .yes}
private def liquid : AssetSlice := ⟨amountContext,"Verfügbarer Teil des Stammvermögens E8","Stammposition V89",.yes,30000,.currentlyAvailable .yes⟩
private def avoidWaste : AssetSlice := ⟨amountContext,"Unwirtschaftlich zu verwertender Teil F1","Gegenstand N14",.yes,60000,
  .requiresRealization .yes .yes .unknown .unknown⟩
private def unfair := {avoidWaste with holding := .requiresRealization .yes .no .yes .yes}
private def unknownRealization := {avoidWaste with holding := .requiresRealization .yes .no .unknown .unknown}
private def lawfulRealization := {avoidWaste with holding := .requiresRealization .yes .no .yes .no}
private def ledger : Ledger :=
  ⟨amountContext,120000,.yes,[.income ordinary,.income speciallyProtected,.income excess,.asset liquid,.asset avoidWaste],
    .yes,.yes,.yes⟩
private def incomplete : Ledger := {ledger with allResourcesAndApplicableAdjustmentsReviewed := .unknown}
private def doubleEntry : Ledger := {ledger with positions := ledger.positions ++ [.asset liquid]}
private def conflictingAmounts : Ledger := {ledger with positions := ledger.positions ++ [.asset {liquid with availableCents := 32000}]}
private def overbookedProtection : Ledger := {ledger with
  positions := ledger.positions ++ [.income {speciallyProtected with position := "Anders bezeichnete Schutzzuteilung N76"}]}
private def overbookedExcess : Ledger := {ledger with
  positions := ledger.positions ++ [.income {excess with position := "Zweiter anspruchsbezogener Teil E92",cents := 25000}]}
private def contraryPaid : Ledger := {ledger with positions := ledger.positions ++ [.income {speciallyProtected with
  position := "Abweichende Zahlungsakte H66"
  cents := 5000
  treatment := .uncreditedWhilePayorHasNotProvidedFull {cover with performedCents := 94000} .yes}]}
private def contraryFullPayment : Ledger := {ledger with
  positions := ledger.positions ++ [.income afterFullyPaid]}
private def additionalIndependentCoverage : Ledger := {overbookedProtection with
  positions := overbookedProtection.positions ++ [.income {ordinary with position := "Eigener ausreichender Betrag T06", cents := 130000}]}
private def sufficient : Ledger := {conflictingAmounts with
  positions := conflictingAmounts.positions ++ [.income {ordinary with position := "Unabhängiger weiterer Teil K08", cents := 130000}]}
private def child : Child := ⟨parties,"Gemeinschaftliches Kind M18",.known 200,.yes⟩
private def lost : LossOfExpectedAssets := ⟨parties,"Beim früheren Gütervergleich bestimmter Bestand O5",320,.known 650,
  .yes,.yes,.unknown,[],.yes⟩
private def childAtLoss : LossOfExpectedAssets := {lost with care := [⟨child,650,.yes⟩]}
private def childLater : LossOfExpectedAssets := {lost with
  care := [⟨child,680,.yes⟩]
  allRemainingCareExceptionsLegallyReviewed := .unknown}
private def laterButClearlyAbsentAtLoss : LossOfExpectedAssets := {lost with
  care := [⟨child,650,.no⟩,⟨child,680,.yes⟩]}
private def uncheckedOtherChildren : LossOfExpectedAssets := {lost with
  care := [⟨{child with legallyCommonChild := .no},650,.yes⟩]
  allRemainingCareExceptionsLegallyReviewed := .unknown}
private def relevantAdditionalChild : LossOfExpectedAssets := {uncheckedOtherChildren with
  care := uncheckedOtherChildren.care ++ [⟨{child with child := "Anderes gemeinschaftliches Kind N1"},650,.yes⟩]}
private def conflictingChild : LossOfExpectedAssets := {childAtLoss with care :=
  childAtLoss.care ++ [⟨child,650,.no⟩]}
private def priorLoss : LossOfExpectedAssets := {lost with lost := .known 310}
private def unknownLoss := {lost with lost := {}}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 39000
set_option maxHeartbeats 264000000

theorem factual_payment_and_separate_equity_control_the_exact_income_slices :
    ordinary.credited assessed = some 50000 ∧ speciallyProtected.credited assessed = some 0 ∧
    afterFullyPaid.credited assessed = none ∧ (afterFullyPaid.assess assessed).1.established false ∧
    openGuard (amountStillUnknown.assess assessed).1 ∧
    excess.credited assessed = some 8000 ∧ unknownEquity.credited assessed = none ∧
    openGuard (wronglyBoundExcess.assess assessed).1 :=
  by decide

theorem realization_remains_excused_for_either_legal_ground :
    liquid.credited assessed = some 30000 ∧ (avoidWaste.excused assessed).established ∧
    avoidWaste.credited assessed = some 0 ∧ (unfair.excused assessed).established ∧
    unfair.credited assessed = some 0 ∧ openGuard (unknownRealization.excused assessed) ∧
    lawfulRealization.credited assessed = some 60000 :=
  by decide

theorem only_exact_credits_are_counted_once_without_using_missing_as_zero :
    ledger.knownCredit assessed = 88000 ∧ ledger.residualCents assessed = some 32000 ∧
    doubleEntry.residualCents assessed = some 32000 ∧
    openGuard (incomplete.ableToSupportSelf assessed) ∧ incomplete.residualCents assessed = none ∧
    disputed (conflictingAmounts.ableToSupportSelf assessed) ∧
    (sufficient.ableToSupportSelf assessed).established ∧ sufficient.residualCents assessed = some 0 ∧
    disputed (sufficient.ableToSupportSelf {assessed with notAbleToSupportSelfInThisPortion := .yes}) :=
  by decide

theorem allocations_respect_joint_limits_and_admit_independent_proved_coverage :
    disputed (overbookedProtection.poolCheck assessed .unpaidMaintenance) ∧
    disputed (overbookedExcess.poolCheck assessed (.surplusForOrigin ordinary.origin)) ∧
    disputed (contraryPaid.poolCheck assessed .unpaidMaintenance) ∧
    disputed (contraryFullPayment.poolCheck assessed .unpaidMaintenance) ∧ contraryFullPayment.residualCents assessed = none ∧
    overbookedProtection.residualCents assessed = none ∧ overbookedExcess.residualCents assessed = none ∧
    (additionalIndependentCoverage.ableToSupportSelf assessed).established :=
  by decide

theorem historical_asset_loss_requires_then_sustainable_coverage_and_contemporaneous_childcare :
    (lost.excludes assessed).established ∧
    (childAtLoss.childException assessed).established ∧ (childAtLoss.excludes assessed).established false ∧
    openGuard (childLater.excludes assessed) ∧ (laterButClearlyAbsentAtLoss.excludes assessed).established ∧ openGuard (uncheckedOtherChildren.excludes assessed) ∧
    (relevantAdditionalChild.childException assessed).established ∧ disputed (conflictingChild.excludes assessed) ∧ (priorLoss.excludes assessed).established false ∧
    openGuard (unknownLoss.excludes assessed) ∧
    (({lost with previouslyExpectedToEnsureMaintenanceSustainably := .no} : LossOfExpectedAssets).excludes assessed).established false :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"BED-" ++ name,story,results,some 690,[],[]⟩

def cases : List PackageCase := [
  demo "GESCHUETZTER-BETRAG-UND-EINKOMMENSUEBERSCHUSS" "Von 120.000 Cent geschuldetem Unterhalt sind 95.000 geleistet. Der dafür berücksichtigte Einkommensteil von 20.000 bleibt außer Ansatz. Vom gesondert zugeordneten Überschuss sind nach beiderseitiger Abwägung genau 8.000 Cent anrechenbar."
    (ordinary.rules assessed ++ speciallyProtected.rules assessed ++ afterFullyPaid.rules assessed ++
      amountStillUnknown.rules assessed ++ excess.rules assessed ++ unknownEquity.rules assessed ++ wronglyBoundExcess.rules assessed),
  demo "VERMOEGENSSTAMM-WIRTSCHAFTLICHKEIT-UND-BILLIGKEIT" "Der Stamm muss in zwei getrennten Beispielen wegen Unwirtschaftlichkeit oder Unbilligkeit einer Verwertung nicht eingesetzt werden. Eine konkrete frei einsetzbare Position und eine zumutbar verwertbare Position sind dagegen bezifferbar."
    (liquid.rules assessed ++ avoidWaste.rules assessed ++ unfair.rules assessed ++
      unknownRealization.rules assessed ++ lawfulRealization.rules assessed),
  demo "EIGENE-MITTEL-GEPRUEFTER-RESTBEDARF" "Bei 120.000 Cent Bedarf und 88.000 Cent rechtsbezogen anrechenbaren Mitteln verbleiben 32.000 Cent. Eine identische Wiederholung eines Eintrags erhöht den Betrag nicht. Bestehende Lücken werden nicht als Nullbetrag ausgegeben; ein unabhängig nachgewiesener ausreichend hoher Betrag kann dennoch vollständige Deckung tragen."
    (ledger.rules assessed ++ doubleEntry.rules assessed ++ incomplete.rules assessed ++ conflictingAmounts.rules assessed ++
      sufficient.rules assessed ++ sufficient.rules {assessed with notAbleToSupportSelfInThisPortion := .yes}),
  demo "GEMEINSAME-GRENZEN-FUER-EINKOMMENSTEILE" "Mehrere unterschiedliche Einkommensteile dürfen die gleiche Zahlungslücke oder denselben Überschuss nur bis zur jeweils gemeinsam bewiesenen Grenze nutzen. Widersprechende Zahlungsakten und überbuchte Grenzen werden angezeigt. Eine weitere ausreichend hohe und abtrennbare Eigenleistung erlaubt selbst in dieser Akte eine unabhängige Deckungsprüfung."
    (overbookedProtection.rules assessed ++ overbookedExcess.rules assessed ++ contraryPaid.rules assessed ++ contraryFullPayment.rules assessed ++ additionalIndependentCoverage.rules assessed),
  demo "VERMOEGENSWEGFALL-UND-BETREUUNG-BEIM-WEGFALL" "Ein bei rechtskräftiger Scheidung als nachhaltig gesichert beurteilter Vermögensbestand fällt nachweislich weg. Ein zu genau diesem Zeitpunkt rechtlich ausreichend beurteiltes Betreuungshindernis für das gemeinschaftliche Kind verhindert diesen besonderen Ausschluss. Spätere Betreuung allein lässt die Frage offen."
    (lost.rules assessed ++ childAtLoss.rules assessed ++ childLater.rules assessed ++ priorLoss.rules assessed ++ unknownLoss.rules assessed ++
      uncheckedOtherChildren.rules assessed ++ laterButClearlyAbsentAtLoss.rules assessed ++ relevantAdditionalChild.rules assessed ++ conflictingChild.rules assessed)]

def package : Package := ⟨"post-divorce-need","Eigenmittel, Vermögensstamm und Vermögenswegfall nach § 1577 BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceNeedCases
