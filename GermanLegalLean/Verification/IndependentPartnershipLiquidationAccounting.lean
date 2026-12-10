import GermanLegalLean.Statutes.BGB.PartnershipLiquidationAccounting

namespace GermanLegalLean.Verification.IndependentPartnershipLiquidationAccounting

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipDissolutionGrounds
open PartnershipLiquidationBasis PartnershipLiquidatorAuthority PartnershipLiquidatorsCourt
open PartnershipLiquidationOperations PartnershipLiquidationAccounting
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

set_option maxRecDepth 22000
set_option maxHeartbeats 170000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Bruchgarten-Maschinen-GbR","Gemeinsamer Werkstattvertrag M17"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def founded : Formation := ⟨r,e "Gesellschaft wirksam gegründet" 70,["Lena","Viktor","Noa"],
  "Gemeinsame Maschinenwerkstatt",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Belegter gemeinsamer Außenwille" 83,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨founded,.found (some will),.found none⟩
private def cause : GroundEvidence := .resolution ⟨⟨r,e "Rechtlich wirksamer Auflösungsbeschluss des Werkstattverbands" 131,.unknown⟩,
  "Nachgewiesener Auflösungsbeschluss M17-1",.yes⟩
private def p : Phase := ⟨cause,205,.yes,.unknown,.yes⟩
private def w : WindingUp := ⟨p,.noApplicableProceeding p.key 205 .yes,.unknown,.found none,.yes⟩
private def stage := SettlementStage.ofLiquidation w c
private def rules (topic : LiquidationTopic) : ChapterReview := .statutory p.key topic 205 .yes
private def debtNow : CreditorPosition := ⟨stage,"Fällige Werkstatt-Lieferforderung F3","Frieda",
  e "Fällige konkrete Forderung und positive Resthöhe geprüft" 173,.satisfy,.found 180000,.yes,.yes⟩
private def reserve : CreditorPosition := ⟨stage,"Noch nicht fällige und streitige zweite Forderung B6","Bruno",
  e "Nicht fällig und streitig zugleich belegt" 175,.holdNotDueAndDisputed,.found 120000,.yes,.yes⟩
private def inputAsset : ContributionPosition := ⟨stage,"Konkrete eingebrachte Bohrmaschine M17","Lena",
  e "Bereits eingebrachtes Gerät mit rechtlich zugeordnetem Wert" 95,.asset (.found 140000),.found 0,.yes,.yes⟩
private def service : ContributionPosition := ⟨stage,"Unentgeltlich erbrachter Dienst M19","Viktor",
  e "Tatsächlich als Beitrag geleistete Dienste" 101,.services (.found none),.found 0,.yes,.yes⟩
private def creditorsDone : CreditorStageClosed := ⟨stage,e "Sämtliche tragenden Vorwegpositionen bezahlt oder gesichert" 185,.yes,.yes⟩
private def exactUnits (expected : Nat) : Nat → Guard := fun actual => .check "Genau beurteilte Summe in Eurocent" (expected == actual)
private def exactRational (expected : Rat) : Rat → Guard := fun actual => .check "Genau berechneter Anteil" (expected == actual)

theorem independent_creditor_classifications_and_the_original_value_of_the_performed_contribution_are_distinct :
    (debtNow.ordinaryPriority c w (rules .creditorSatisfaction) .satisfy (exactUnits 180000)).established ∧
    (reserve.ordinaryPriority c w (rules .creditorSatisfaction) .holdNotDue (exactUnits 120000)).established ∧
    (reserve.ordinaryPriority c w (rules .creditorSatisfaction) .holdDisputed (exactUnits 120000)).established ∧
    (reserve.ordinaryPriority c w (rules .creditorSatisfaction) .satisfy (exactUnits 120000)).established false ∧
    (inputAsset.ordinaryReimbursement creditorsDone c w (rules .reimbursement) (exactUnits 140000)).established ∧
    (inputAsset.ordinaryReimbursement creditorsDone c w (rules .reimbursement) (exactUnits 300000)).established false ∧
    (service.noRefundByDefault c stage).established ∧
    unresolved (inputAsset.ordinaryReimbursement {creditorsDone with actualTrackAllCreditorsSatisfiedOrReserved := .unknown}
      c w (rules .reimbursement) (exactUnits 140000)) :=
  by decide +kernel

private def books : Ledger := ⟨stage,"Rechnung 005 der Ausgliederungsphase",.found 500000,[debtNow,reserve],[inputAsset,service],.yes,.yes⟩
private def ready : DistributionReady := ⟨stage,books.id,e "Vorrang und Beitragsrückzahlungen tatsächlich erledigt" 190,.yes,.yes⟩
private def ratios (x y z : Rat) : AllocationWeights := ⟨stage,books.id,[⟨"Lena",x⟩,⟨"Viktor",y⟩,⟨"Noa",z⟩],.yes,.yes⟩
private def surplusRatio := ratios 3 1 0

theorem exact_surplus_keeps_reserves_single_and_distributes_only_after_the_separately_observed_prior_steps :
    (books.withSurplus c stage (exactUnits 60000)).established ∧
    (books.ordinarySurplus ready surplusRatio c w (rules .surplus) "Lena" (exactRational 45000)).established ∧
    (books.ordinarySurplus ready surplusRatio c w (rules .surplus) "Viktor" (exactRational 15000)).established ∧
    ({books with liabilities := [debtNow,reserve,reserve]}.withSurplus c stage (exactUnits 60000)).established false ∧
    unresolved ({books with allRelevantPositionsIncluded := .unknown}.withSurplus c stage (exactUnits 60000)) ∧
    unresolved (books.ordinarySurplus {ready with contributionsWereActuallyPaidBackWhenDue := .unknown} surplusRatio c w
      (rules .surplus) "Lena" (exactRational 45000)) ∧
    ({books with remainingPoolBeforeListedAllocations := .found 440001}.ordinarySurplus ready (ratios 1 1 1)
      c w (rules .surplus) "Lena" (exactRational (mkRat 1 3))).established :=
  by decide +kernel

private def deficitBooks := {books with remainingPoolBeforeListedAllocations := .found 340000}
private def actualRatios := ratios 50 30 20
private def loss : UncollectibleShare := ⟨stage,books.id,"Lena",e "Verbindlich belegte Teiluneinbringlichkeit" 198,
  .found 20000,.found 30000,.yes⟩
private def split (original extra : Rat) : Rat → Rat → Guard := fun a b =>
  .check "Erster Anteil und tatsächlich zusätzlicher Anteil bleiben getrennt" (a == original && b == extra)

theorem only_the_uncollected_remainder_is_allocated_using_exact_ratios_of_the_other_members :
    (deficitBooks.ordinaryDeficit actualRatios c w (rules .deficit) "Lena" (exactRational 50000)).established ∧
    (deficitBooks.ordinaryDeficitReallocated loss actualRatios c w (rules .deficit) "Viktor" (split 30000 18000)).established ∧
    (deficitBooks.ordinaryDeficitReallocated loss actualRatios c w (rules .deficit) "Noa" (split 20000 12000)).established ∧
    (deficitBooks.ordinaryDeficitReallocated loss actualRatios c w (rules .deficit) "Lena" (split 50000 0)).established false ∧
    (deficitBooks.ordinaryDeficitReallocated {loss with additionallyUncollectible := .found 40000} actualRatios c w
      (rules .deficit) "Noa" (split 20000 16000)).established false ∧
    unresolved (deficitBooks.ordinaryDeficitReallocated {loss with specificallyDueButNotRecoverable := .unknown} actualRatios c w
      (rules .deficit) "Noa" (split 20000 12000)) :=
  by decide +kernel

private def office : ActingRoster := ⟨p.key,205,[⟨"Einziger wirksamer Sitz","Clara","Clara",.yes⟩],.yes,.unknown⟩
private def oldTask : PendingTask := ⟨stage,"W17 Altauftrag","Bereits begonnener Reparaturauftrag W17",.endPendingBusiness,
  e "Belegte weiter laufende Reparatur" 167,.yes,.yes⟩
private def linked : LinkedNewBusiness := ⟨stage,oldTask.id,"Auftrag an Transportdienst für diesen alten Auftrag",
  e "Erhaltungsmaßnahme speziell zur Abwicklung" 180,.yes,.unknown⟩
private def registration : Registration := ⟨r,.society,"Registergericht der Werkstatt","GsR 52",
  e "Eindeutig wirksame Registereintragung" 104,.yes,.found 350,.yes,.yes,.unknown⟩
private def signature : Signature := ⟨p.key,"Clara",e "Clara unterzeichnet im Namen der Gesellschaft" 205,.entered registration,.yes,
  .found (some "in Liquidation"),.yes⟩

theorem new_business_for_the_old_contract_and_actual_signature_require_the_specific_context :
    (oldTask.owed c w office (rules .operationalDuties)).established ∧
    (linked.allowed oldTask c w office (rules .operationalDuties)).established ∧
    ({linked with preciselyServesEndingThisBusiness := .no}.allowed oldTask c w office (rules .operationalDuties)).established false ∧
    (linked.allowed {oldTask with kind := .collectReceivable} c w office (rules .operationalDuties)).established false ∧
    (signature.mustMark c w office).established ∧ (signature.marksLiquidation c w office).established ∧
    ({signature with actualSuffix := .found none}.marksLiquidation c w office).established false ∧
    ({signature with registration := .notEntered r .society 205 .yes}.mustMark c w office).established false :=
  by decide +kernel

private def resolution := e "Tatsächlich gefasste Weisung zur rechtlich passenden Abwicklung bei Mehrheit" 175
private def received := e "Clara empfängt konkret diese Weisung" 199
private def actualConsent := e "Gesonderte konkrete Zustimmung des Insolvenzverwalters" 166
private def administratorAt (requiredFor : Occurrence) : EstateAuthority := ⟨r,"Lena","2 IN 55 Lena privat",.administrator,"Oliver",
  e "Persönliches Verfahren eröffnet" 140,e "Oliver gerichtlich als Verwalter bestellt" 148,
  requiredFor.name,requiredFor.atTime,.yes,.yes,.unknown,.unknown⟩
private def approval : ApprovalPosition := ⟨r,p.key,"K. Beschluss zur bestellten Liquidatorin",
  .administrator ⟨r,"Lena",175,.yes⟩ (administratorAt resolution),"Oliver",.found (some actualConsent),
  .yes,.yes,.unknown,.unknown,.found (administratorAt actualConsent)⟩
private def instructions (a : ApprovalPosition) : Instruction := ⟨p.key,a.resolution,"Wirksam angeordnete Erhaltung der Rückstellungen",resolution,
  "Clara",received,.majority .yes .yes [a] .yes,.yes,.unknown,.unknown,.yes⟩
private def beforeOffice := e "Erklärung vermeintlich schon vor Beginn des Amtes" 145
private def earlyApproval := {approval with assent := .found (some beforeOffice),authorityAtConsent := .found (administratorAt beforeOffice)}

theorem the_court_appointed_administrator_must_have_the_matching_authority_at_the_actual_separate_approval :
    ((instructions approval).mustFollow c w office (rules .instructions)).established ∧
    ((instructions approval).wasCommunicated c w office (rules .instructions)).established ∧
    ((instructions earlyApproval).mustFollow c w office (rules .instructions)).established false ∧
    unresolved ((instructions {approval with authorityAtConsent := .unknown}).mustFollow c w office (rules .instructions)) ∧
    unresolved ((instructions {approval with authorityAtConsent := .found {administratorAt actualConsent with
      proceeding := "Fremdes Verfahren"}}).mustFollow c w office (rules .instructions)) :=
  by decide +kernel

#print axioms independent_creditor_classifications_and_the_original_value_of_the_performed_contribution_are_distinct
#print axioms exact_surplus_keeps_reserves_single_and_distributes_only_after_the_separately_observed_prior_steps
#print axioms only_the_uncollected_remainder_is_allocated_using_exact_ratios_of_the_other_members
#print axioms new_business_for_the_old_contract_and_actual_signature_require_the_specific_context
#print axioms the_court_appointed_administrator_must_have_the_matching_authority_at_the_actual_separate_approval

end GermanLegalLean.Verification.IndependentPartnershipLiquidationAccounting
