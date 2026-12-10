import GermanLegalLean.Statutes.BGB.FractionalPartitionSettlement

namespace GermanLegalLean.Verification.IndependentPartitionSettlement

open GermanLegalLean.BGB

open FractionalCommunity FractionalPartitionDemand FractionalPartitionDistribution FractionalPartitionSettlement
open FractionalCommunityTransactions (CommunityCharge)
open OwnershipProtectionAndCoownership
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

private def key : CommunityKey := ⟨"Durch Aufhebung zu beendende Bruchteilsgemeinschaft L19","Vermögensmasse C74"⟩
private def az := "Erste Teilhaberin Leyla Hahn"
private def bz := "Zweiter Teilhaber Roland Heim"
private def snapshot (time : Tick) : Community := ⟨key,time,[az,bz],.jointlyHeldRight .yes,.yes⟩
private def scope (time : Tick) (issue : CommunityIssue) : StatutoryReview := ⟨key,time,issue,.no,""⟩
private def ratios (time n : Nat) : ShareReview :=
  ⟨key,time,.specified [⟨az,mkRat n 100⟩,⟨bz,mkRat (100-n) 100⟩] .yes .yes⟩
private def e (desc : String) (time : Tick) : Occurrence := ⟨desc,time,.yes⟩
private def unanswered (g : Guard) : Bool := !g.established && !g.established false
private def wanted (time : Tick) : MemberDemand := ⟨key,time,az,"",.no⟩

private def now := snapshot 836
private def division := scope 836 .dissolution
private def allocation := scope 836 .shareSize
private def disagreement : NaturalImpossibility := ⟨key,836,"Vollständige Prüfung aller möglichen rechtlich zulässigen Naturalteilungen",.yes⟩
private def noNatural := NaturalReview.impossibility disagreement
private def first : NaturalPortion := ⟨"Plan-Teil A88",az,mkRat 4 1,40000⟩
private def second : NaturalPortion := ⟨"Plan-Teil B44",bz,mkRat 6 1,60000⟩
private def organized : NaturalPlan := ⟨key,836,"Tatsächlich geprüfte Teilskizze TP61",[first,second],.found 99000,"EUR",.yes,.yes,.yes⟩
private def equalHalves : NaturalPlan := {organized with portions :=
  [{first with comparableQuantity := mkRat 5 1, assessedValue := 50000},
   {second with comparableQuantity := mkRat 5 1, assessedValue := 50000}]}
private def draw : EqualPortions := ⟨key,organized.planId,first.id,second.id,836,.yes⟩

theorem natural_division_depends_on_legal_proportions_and_no_value_loss_and_draw_requires_equal_portions :
    (organized.feasible now division allocation (ratios 836 40)).established ∧
    (organized.feasible now division allocation (ratios 836 50)).established false ∧
    ({organized with existingOverallValue := .found 100001}.feasible now division allocation (ratios 836 40)).established false ∧
    unanswered ((NaturalReview.plan {organized with existingOverallValue := .found 100001}).canDivide now division allocation (ratios 836 40)) ∧
    (draw.requiresDraw equalHalves now division allocation (ratios 836 50)).established ∧
    (draw.requiresDraw organized now division allocation (ratios 836 40)).established false := by decide

private def commonClaim : CollectionReview := ⟨key,"Rechtlich gemeinschaftliche bestimmte Forderung ZZ3",836,.yes,.yes⟩
private def pendingClaim := {commonClaim with currentlyCollectible := .no}
private def claimSale : PartitionSale := ⟨key,commonClaim.claimId,836,.claim,.yes,.yes,.yes,some commonClaim⟩
private def objectSale := {claimSale with asset := "Gemeinsame Maschine T71", kind := .otherThing, collectibility := none}
private def landSale := {objectSale with asset := "Bezeichnetes Grundstück G25", kind := .land}
private def noOutside := {landSale with saleToThirdPartyPermitted := .no}
private def exercise (sale : PartitionSale) (method : SaleProcedure) (n := noNatural) :=
  sale.eligibleProcedure method n now division allocation (ratios 836 40)
private def permittedEarlier := {claimSale with collectibility := some pendingClaim}
private def saleBasis (sale : PartitionSale) : SaleBasis := ⟨sale,noNatural,now,division,allocation,ratios 836 40⟩
private def result : SaleResult :=
  ⟨landSale.asset,key,e "Tatsächlich verifizierte Grundstücksversteigerung" 843,.compulsoryAuction,855,.found 850,.yes,.found 70125,"EUR"⟩
private def exact (amount : Rat) : Rat → Guard := fun n => .check "Konkret geprüfter exakter Erlösanteil" (n == amount)


private def caseRecord : PartitionProceeding := ⟨key,"Tatsächlich laufende Aufhebung P61",e "Beginn der Teilungsabwicklung" 805,836,.yes⟩
private def creditor := "Externer Gläubiger der Reparatur"
private def debt : OutstandingDebt := ⟨"Schadensbehebung T18",creditor,.yes,836,.found 80000,"EUR"⟩
private def repairCost : CommunityCharge := ⟨key,"Werterhaltungsmaßnahme R27",812,e "Entstehung der konkreten Gemeinschaftsausgabe" 809,
  .found 812,.preservation,.yes,.yes,.found 80000,"EUR"⟩
private def jointDebt : JointSettlement :=
  ⟨caseRecord,debt,snapshot 809,repairCost.arose,.yes,repairCost,snapshot 812,scope 812 .expenses,.directCharge .yes⟩
private def shortfall : DebtSaleNeed :=
  ⟨caseRecord.id,debt.id,key,836,.found 30000,"EUR",.yes,.yes,saleBasis objectSale,.pledgeProcedure⟩
private def necessaryEvenWhenDivisible := {shortfall with basis.natural := .plan organized}
private def cents (expected : Nat) : Nat → Guard := fun n => .check "Rechtlich geprüfter Eurocent-Betrag" (n == expected)

theorem need_to_pay_the_joint_debt_is_compatible_with_a_plan_for_later_natural_partition :
    (jointDebt.mayRequireSatisfaction (wanted 836) now division).established ∧
    (jointDebt.requiresSale shortfall (wanted 836) now division (cents 50000)).established ∧
    (organized.feasible now division allocation (ratios 836 40)).established ∧
    (jointDebt.requiresSale necessaryEvenWhenDivisible (wanted 836) now division (cents 50000)).established ∧
    (jointDebt.requiresSale {shortfall with fundsAlreadyAvailable := .found 80001} (wanted 836) now division (cents 0)).established false :=
  by decide

private def personalClaim : OutstandingDebt := ⟨"Nur zwischen den Teilhabern zu erfüllende Innenausgleichsschuld L68",az,.yes,836,.found 25000,"EUR"⟩
private def privateDebt : SeparateSettlement := ⟨caseRecord,personalClaim,bz,.yes,.yes,.found 17000⟩
private def limitedSale : DebtorsShareSale :=
  ⟨{shortfall with debtId := personalClaim.id, fundsAlreadyAvailable := .found 8000},bz,.yes⟩
private def allotted : AllocatedObject :=
  ⟨caseRecord,"Tatsächlich bei der Teilung zugewiesene gemeinschaftliche Maschine",az,e "Beschlossene und vollzogene Zuteilung" 836,.yes,
    "Einschlägiger Rechtsmangel G77",.defectOfTitle .yes,.found 836⟩
private def fraction (expected : Rat) : Rat → Guard := fun n => .check "Nachgewiesener Gewährleistungsanteil" (n == expected)

theorem the_single_member_debt_and_warranty_use_only_the_persons_actual_share_and_legal_defect :
    (privateDebt.mayRequireSatisfaction (wanted 836) now division).established ∧
    (privateDebt.appliedFromTheDebtorsPart (wanted 836) now division (cents 17000)).established ∧
    (privateDebt.requiresSale limitedSale (wanted 836) now division (cents 9000)).established ∧
    ({privateDebt with claimBasedOnThisCommunity := .no}.mayRequireSatisfaction (wanted 836) now division).established false ∧
    (allotted.warrantsAsSeller bz now division).established ∧
    (allotted.warrantsAsSeller az now division).established false ∧
    (allotted.warrantyRatio bz now now division allocation (ratios 836 40) (fraction (mkRat 6 10))).established ∧
    unanswered ({allotted with defect := .unknown}.warrantsAsSeller bz now division) ∧
    ({allotted with defect := .noDefect .yes}.warrantsAsSeller bz now division).established false :=
  by decide

private def replacing := "Nachfolgerin der früheren zweiten Quote Pia Mose"
private def newRoster := {now with members := [az,replacing]}
private def transfer : SettlementSuccessor := ⟨snapshot 812,newRoster,bz,replacing,"Betroffener Bruchteil II",
  e "Tatsächliche Sondernachfolge auf demselben unregistrierten Anteil" 820,.particular,.yes,.nonLand .yes⟩

theorem settlement_can_follow_a_later_successor_on_an_established_historical_joint_debt :
    (transfer.scope debt.id az .jointDebt (scope 812 .dissolution) division successorShareSource).established ∧
    (jointDebt.againstSuccessor transfer (wanted 836) (scope 812 .dissolution) division).established ∧
    ({jointDebt with originalJointDebtors := snapshot 810}.againstSuccessor transfer (wanted 836) (scope 812 .dissolution) division).established false ∧
    ({jointDebt with jointLiabilityOfOriginalParticipants := .no}.againstSuccessor transfer (wanted 836) (scope 812 .dissolution) division).established false :=
  by decide

private def lot : Possession.Thing := ⟨key.subject,.land⟩
private def firstQuota := "Unverändert im aktuellen Grundbuch zugeordneter erster Anteil L8"
private def secondQuota := transfer.affectedShare
private def ancestors : FractionalOwnership :=
  ⟨lot,[⟨firstQuota,az,.yes⟩,⟨secondQuota,bz,.yes⟩],812,.yes,.yes⟩
private def currentTitle : FractionalOwnership :=
  ⟨lot,[⟨firstQuota,az,.yes⟩,⟨secondQuota,replacing,.yes⟩],836,.yes,.yes⟩
private def previousLand : Community := ⟨key,812,[az,bz],.coownership ancestors,.yes⟩
private def currentLand : Community := ⟨key,836,[az,replacing],.coownership currentTitle,.yes⟩
private def qualifyingSuccession : ShareSuccession :=
  ⟨ancestors,836,key.subject,secondQuota,bz,replacing,transfer.reached,.particular,.yes⟩
private def genuineEntry : ShareRegistryEntry :=
  ⟨e "Tatsächliche wirksame Eintragung für die geprüfte Schuld" 827,key.subject,secondQuota,.partitionClaim debt.id,.yes⟩
private def burden : SuccessorDebtRegister :=
  ⟨qualifyingSuccession,debt.id,az,.jointDebt,⟨some genuineEntry,.yes⟩⟩
private def landTransfer : SettlementSuccessor :=
  {transfer with previous := previousLand, current := currentLand, property := .registeredLand burden}
private def nobodyEntered := {landTransfer with property := .registeredLand {burden with registry := ⟨none,.yes⟩}}
private def falseReference :=
  {landTransfer with property := .registeredLand {burden with
    registry := ⟨some {genuineEntry with subject := .partitionClaim "Anderer separat eingetragener Anspruch"},.yes⟩}}
private def sameEntryWithWrongDebtKind :=
  {landTransfer with property := .registeredLand {burden with kind := .participantDebt}}
private def individualBurden : SuccessorDebtRegister := {
  burden with
  claim := personalClaim.id
  kind := .participantDebt
  registry := ⟨some {genuineEntry with subject := .partitionClaim personalClaim.id},.yes⟩
}
private def personalRegistered := {landTransfer with property := .registeredLand individualBurden}
private def replacedQuotaDate := {allotted with shareDate := .found 850}
private def wrongShareDay := snapshot 850

theorem actual_debt_registration_matches_the_legal_claim_and_the_reported_warranty_uses_the_exact_share_day :
    (jointDebt.againstSuccessor landTransfer (wanted 836) (scope 812 .dissolution) division).established ∧
    (jointDebt.againstSuccessor nobodyEntered (wanted 836) (scope 812 .dissolution) division).established false ∧
    (jointDebt.againstSuccessor falseReference (wanted 836) (scope 812 .dissolution) division).established false ∧
    (privateDebt.againstSuccessor personalRegistered (wanted 836) (scope 812 .dissolution) division).established ∧
    (privateDebt.againstSuccessor landTransfer (wanted 836) (scope 812 .dissolution) division).established false ∧
    (allotted.warrantyRatio bz now wrongShareDay division (scope 850 .shareSize) (ratios 850 75) (fraction (mkRat 1 4))).established false ∧
    (replacedQuotaDate.warrantyRatio bz now now division allocation (ratios 836 40) (fraction (mkRat 6 10))).established false :=
  by decide

theorem the_register_must_match_the_actual_debt_type_and_the_sale_must_reach_the_debtors_part :
    (jointDebt.againstSuccessor sameEntryWithWrongDebtKind (wanted 836) (scope 812 .dissolution) division).established false ∧
    (privateDebt.requiresSale limitedSale (wanted 836) now division (cents 9000)).established ∧
    unanswered ({limitedSale with proceedsAllocatedToThisDebtorsPart := .unknown}.need.underSection753
      caseRecord {personalClaim with balance := .unknown} referredEffectsSource (cents 9000)) ∧
    unanswered (privateDebt.requiresSale {limitedSale with proceedsAllocatedToThisDebtorsPart := .unknown}
      (wanted 836) now division (cents 9000)) ∧
    (privateDebt.requiresSale {limitedSale with debtor := az} (wanted 836) now division (cents 9000)).established false ∧
    (privateDebt.requiresSale {limitedSale with proceedsAllocatedToThisDebtorsPart := .no}
      (wanted 836) now division (cents 9000)).established false :=
  by decide

#print axioms actual_debt_registration_matches_the_legal_claim_and_the_reported_warranty_uses_the_exact_share_day
#print axioms the_register_must_match_the_actual_debt_type_and_the_sale_must_reach_the_debtors_part

#print axioms natural_division_depends_on_legal_proportions_and_no_value_loss_and_draw_requires_equal_portions
#print axioms need_to_pay_the_joint_debt_is_compatible_with_a_plan_for_later_natural_partition
#print axioms the_single_member_debt_and_warranty_use_only_the_persons_actual_share_and_legal_defect
#print axioms settlement_can_follow_a_later_successor_on_an_established_historical_joint_debt

end GermanLegalLean.Verification.IndependentPartitionSettlement
