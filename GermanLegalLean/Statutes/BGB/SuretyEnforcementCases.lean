import GermanLegalLean.Statutes.BGB.SuretyEnforcement
import GermanLegalLean.Statutes.BGB.SuretyRecourse

namespace GermanLegalLean.BGB.SuretyEnforcementCases

open SuretyAgreement SuretyScopeAndDefences SuretyEnforcement SuretyRecourse
open PerformanceBreach (Occurrence)

private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def moment : Tick := 100
private def debt : PrincipalKey := ⟨"Offene Hauptschuld ZA2","Kaufvertrag ZA2","Luca","Nora"⟩
private def key : SuretyKey := ⟨"Bürgschaft ZA17","Daria",debt⟩
private def key2 : SuretyKey := ⟨"Bürgschaft ZA19","Kian",debt⟩
private def undertaking (k : SuretyKey) : Undertaking :=
  ⟨k,k.forDebt.creditor,event ("Annahme " ++ k.contract) 18,.existing .yes,.yes,.yes,.yes⟩
private def paper (k : SuretyKey) : Declaration :=
  ⟨k,k.surety,k.forDebt.creditor,event ("Erklärung " ++ k.surety) 12,
    some (.assessed ⟨"Erklärung " ++ k.surety,k.forDebt.creditor,⟨12,13,.yes,.yes⟩,.yes⟩),
    .paper {actualDocument := .yes,handwrittenNameSignature := .yes},.yes⟩
private def reviewer (k : SuretyKey := key) : Review := ⟨undertaking k,paper k,.nonCommercial .yes⟩
private def balance : Component := ⟨debt,"Kaufpreisrest",event debt.relation 4,.principalBalance,.found 100000,.yes,.yes⟩
private def ledger (asOf : Tick) : LiabilityLedger :=
  ⟨key,asOf,.yes,[balance],.yes,.agreedCeiling (.found 80000) .yes⟩
private def required (asOf : Tick) : Locations :=
  ⟨debt,asOf,.found "Arolsen" .yes,.found "Lichtenau" .yes,.unknown⟩
private def whereabouts (asOf : Tick) : Locations :=
  ⟨debt,asOf,.absent .yes,.absent .yes,.found "Rodenberg" .yes⟩
private def tried (place : String) (time : Tick) : Attempt :=
  ⟨debt,.movablePropertyAt place,event ("Vollstreckung in " ++ place) time,.yes,.yes⟩
private def noTrial : ExecutionLog := ⟨[],.yes⟩
private def allTrials : ExecutionLog := ⟨[tried "Arolsen" 55,tried "Lichtenau" 80],.yes⟩
private def disputedTrials : ExecutionLog :=
  ⟨[tried "Arolsen" 55,{tried "Arolsen" 55 with actuallyFailedForThisOutstandingDebt := .no},
    tried "Lichtenau" 80],.yes⟩
private def disputedTrialTime : ExecutionLog :=
  ⟨[tried "Arolsen" 55,tried "Arolsen" 120,tried "Lichtenau" 80],.yes⟩
private def anotherIndependentTrial := {tried "Arolsen" 60 with attempt.name := "Späterer eigener Versuch in Arolsen"}
private def clearAssets : SecurityFile := ⟨[],.yes,.yes⟩
private def otherDebt : PrincipalKey := ⟨"Ausgabenrest K9","Aufwendungserstattungsvertrag",debt.creditor,"Funda"⟩
private def vehicle : MovableSecurity := ⟨debt,debt.debtor,"Maschine Kennung M9",.pledge,moment,
  .yes,.yes,.yes,.found 50000,.found 55000,.secured otherDebt (.found 5000) .yes⟩
private def belowBoundary := {vehicle with realisableValueCents := .found 54999}
private def secured : SecurityFile := ⟨[vehicle],.yes,.yes⟩
private def base (asOf : Tick := moment) : BenefitFacts :=
  ⟨reviewer key,ledger asOf,asOf,.money .yes (required asOf),noTrial,clearAssets,
     .absent .yes,.absentOrNotSubstantial .yes,.noneOperative .yes,⟨debt,asOf,.no⟩⟩
private def entered (asOf : Tick := moment) : BenefitFacts := {
  base asOf with
  insolvency := .opened debt.debtor "Gerichtliche Insolvenz H11" (event "Eröffnetes Verfahren" 75) .yes
}
private def collected : BenefitFacts := {base moment with execution := allTrials}
private def invoked : RaisedBenefit := ⟨key,event "Wirksame Einredeerhebung" 70,.yes,.yes,base 70⟩
private def expensePaid : CurePayment := ⟨key,key.surety,debt.creditor,event "Erfüllung durch die Bürgin" 85,.found 40000,.yes,.unknown,.unknown⟩
private def transfer : PaymentTransition := ⟨expensePaid,ledger 85,.found 100000,.yes,.found 40000,.yes⟩
private def overAllocated : PaymentTransition := {
  transfer with
  consideration.principalDischargedCents := .found 90000
  actuallyPaidUnderThisGuaranteeCents := .found 90000
}
private def asserting : AssertionOfAssignedClaim :=
  ⟨key,expensePaid.payment.name,key.surety,event "Befriedigung aus dem übergegangenen Teil" 93,.found 35000,.no,.unknown⟩
private def internalDefence : PrincipalDefenceAfterTransfer :=
  ⟨key,moment,debt.debtor,key.surety,"Leistungsabrede zwischen Hauptschuldner und Bürgin",.yes⟩
private def overlaps : SharedLiability := ⟨key,key2,"Gemeinsame Geldposition",.found 80000,.found 30000,.yes⟩
private def joined : MultipleObligors.JointDebt :=
  ⟨debt.obligation,debt.creditor,[key.surety,key2.surety],overlaps.part,event "Beide Bürgschaften" 19,
    moment,.yes,.yes,.yes,.yes⟩
private def recourse : JointDebtorContribution.TransferReview :=
  ⟨joined,
    ⟨JointDebtorContribution.RelationRef.of joined,key.surety,debt.creditor,expensePaid.payment,
      .ordinaryPerformance,.found ⟨40000,"Cent"⟩,.independent .yes .yes,.yes⟩,
    ⟨JointDebtorContribution.RelationRef.of joined,expensePaid.payment.name,key.surety,key2.surety,expensePaid.payment.atTime,
      .found ⟨14000,"Cent"⟩,.yes⟩⟩
private def actualContribution : CosuretyContribution := ⟨overlaps,recourse,.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def contested (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 17000
set_option maxHeartbeats 29000000

theorem prescribed_locations_and_actual_attempts_control_the_advance_execution_defence :
    ((required moment).required (reviewer key) moment).2 = some ["Arolsen","Lichtenau"] ∧
    ((whereabouts moment).required (reviewer key) moment).2 = some ["Rodenberg"] ∧
    ((base moment).fullDefence).established ∧
    ({base moment with execution.entries := [tried "Arolsen" 55]}.fullDefence).established ∧
    contested {base moment with execution := disputedTrials}.unsuccessful ∧
    openIssue {base moment with execution := disputedTrials}.fullDefence ∧
    contested {base moment with execution := disputedTrialTime}.unsuccessful ∧
    ({base moment with execution.entries := anotherIndependentTrial :: disputedTrialTime.entries}.unsuccessful).established ∧
    collected.unsuccessful.established ∧ collected.fullDefence.established false :=
  by decide

theorem an_asserted_defence_can_suspend_limitation_until_the_verified_unsuccessful_execution :
    (invoked.start (base moment)).established ∧
    (invoked.suspendsAt (base moment)).established ∧
    (invoked.suspendsAt collected).established false ∧
    openIssue ({invoked with legallyRaisedForTheExactClaim := .unknown}.suspendsAt (base moment)) := by decide

theorem insolvency_allows_only_the_qualifying_realisable_security_and_earlier_waiver_still_bars_it :
    ((entered moment).fullDefence).established false ∧
    ({entered moment with security := secured}.retainedDefence).2 = some 50000 ∧
    ({entered moment with security.assets := [belowBoundary]}.retainedDefence).2 = none ∧
    (vehicle.coversBoth).established ∧ (belowBoundary.coversBoth).established false ∧
    ({entered moment with security := secured,waiver := .principalDebtorClause key (event "Selbstschuldnerisch" 16) .yes}
      |>.retainedDefence).2 = none :=
  by decide

theorem substantially_harder_debtor_relocation_and_independent_futility_and_commercial_character_have_distinct_bases :
    ({base moment with relocation := .moved debt .businessEstablishment "Arolsen" "Lichtenau" (event "Verlegung" 60) .yes .unknown}
      |>.fullDefence).established false ∧
    ({base moment with prospects.expectedNotToSatisfyThisCreditor := .yes,security := secured}.retainedDefence).2 = some 50000 ∧
    ({base moment with review.commercial := .commercial key .yes}.fullDefence).established false ∧
    openIssue ({base moment with review.commercial := .commercial key2 .yes}.fullDefence) :=
  by decide

theorem the_amount_passes_by_actual_satisfaction_and_a_later_assertion_must_respect_the_creditor :
    (transfer.transfers (reviewer key) moment).2 = some 40000 ∧
    ({transfer with consideration.paidBy := debt.debtor}.transfers (reviewer key) moment).2 = none ∧
    ({transfer with paymentPortionLegallyAllocatedToThisSuretyship := .no}.transfers (reviewer key) moment).2 = none ∧
    contested (overAllocated.transfers (reviewer key) moment).1 ∧
    ({overAllocated with actuallyPaidUnderThisGuaranteeCents := .found 78000}.transfers (reviewer key) moment).2 = some 78000 ∧
    (asserting.allowedWithoutPrejudice transfer (reviewer key) moment).established ∧
    ({asserting with enforcementWouldPrejudiceOriginalCreditor := .yes}
      |>.allowedWithoutPrejudice transfer (reviewer key) moment).established false ∧
    (internalDefence.retained transfer (reviewer key) moment).established :=
  by decide

theorem co_sureties_recourse_uses_the_actual_426_amount_for_the_shared_obligation :
    (actualContribution.amount (reviewer key) (reviewer key2) moment).2 = some 14000 ∧
    ({actualContribution with common.part := "Anderer gedeckter Teil"}.amount (reviewer key) (reviewer key2) moment).2 = none ∧
    ({actualContribution with recourse.recourse.againstDebtor := debt.debtor}.amount
      (reviewer key) (reviewer key2) moment).2 = none :=
  by decide

private def prefixId := "surety-enforcement-"
private def output (name source phrase : String) (g : Guard) : Branch String :=
  ⟨prefixId ++ name,[source],key.contract ++ " · " ++ debt.obligation,phrase,g,none⟩

private def enforcement (id story : String) (b : BenefitFacts := base moment) (a : RaisedBenefit := invoked) : PackageCase :=
  let (protect,scope) := b.retainedDefence
  let commonCoverage := b.security.assets.head?.elim (gap dualAssetSource "Für diesen Fall ist keine Einzelsicherheit bezeichnet")
    (fun asset => match asset.other with
      | .secured .. => asset.coversBoth
      | .noneSecured .yes => .bottom
      | _ => gap dualAssetSource "Weitere gesicherte Forderung und gemeinsamer Sachwert")
  let locations := match b.performance with
    | .money _ sites => (sites.required b.review b.asOf).1
    | _ => .bottom
  ⟨prefixId ++ id,story,[
    output "full-defence" benefitSource "Die Einrede der Vorausklage besteht für den geprüften Umfang." b.fullDefence,
    output "suspension" suspensionSource "Die für diese Forderung erhobene Einrede hemmt im Prüfpunkt die Verjährung."
      (a.suspendsAt b),
    output "locations" placesSource "Die für die Vollstreckung in bewegliche Sachen maßgeblichen Orte sind bestimmt." locations,
    output "secured-item" assetsSource "Aus der erfassten beweglichen Sicherheit ist vor Inanspruchnahme Befriedigung zu suchen."
      (b.security.assets.head?.elim (gap assetsSource "Für diesen Fall ist keine Einzelsicherheit bezeichnet")
        (fun asset => asset.pursue b.review b.asOf)),
    output "dual-coverage" dualAssetSource "Die zusätzlich gesicherte Forderung und die Hauptforderung sind vom Sachwert gemeinsam gedeckt."
      commonCoverage,
    output "waiver" SuretyEnforcement.waiverSource "Wirksamer Verzicht schließt die Einrede der Vorausklage aus."
      (b.waiver.bars b.review b.asOf),
    output "moved" moveSource "Nachträglicher Ortswechsel erschwert die konkrete Rechtsverfolgung wesentlich."
      (b.relocation.bars b.review b.asOf),
    output "insolvency" insolventSource "Das belegte eröffnete Insolvenzverfahren betrifft den Hauptschuldner."
      (b.insolvency.bars b.review b.asOf),
    output "expected-futility" futileSource "Die belegte Aussichtslosigkeit eröffnet den gesetzlichen Ausnahmeweg."
      (b.prospects.bars b.review b.asOf),
    output "reserved-extent" reserveSource
      (scope.elim "Der besondere Anteil aus einer beweglichen Sicherheit ist zu prüfen."
        (fun cents => s!"Die Ausnahme erhält die Einrede für einen Betrag von {cents} Cent.")) protect,
    output "reserved-coverage" reserveCoverageSource "Für die Rückausnahme deckt derselbe Sachwert die beiden gesicherten Forderungen."
      (.all [b.insolvencyOrFutility,commonCoverage])
  ],some b.asOf,[],[]⟩

private def recourseCase (id story : String) (p : PaymentTransition := transfer)
    (a : AssertionOfAssignedClaim := asserting) (d : PrincipalDefenceAfterTransfer := internalDefence)
    (c : Option CosuretyContribution := some actualContribution) : PackageCase :=
  let (effect,amount) := p.transfers (reviewer key) moment
  let (shared,value) := c.elim (gap cosuretySource "Für diesen Fall ist kein Ausgleich zwischen Mitbürgen belegt",none)
    (fun solution => solution.amount (reviewer key) (reviewer key2) moment)
  ⟨prefixId ++ id,story,[
    output "transfer" transferSource
      (amount.elim "Übergang und Betrag bleiben zu beurteilen."
        (fun cents => s!"Mit der Erfüllung geht ein Forderungsteil von {cents} Cent über.")) effect,
    output "without-prejudice" prioritySource "Die konkret geprüfte Durchsetzung wahrt den Schutz des ursprünglichen Gläubigers."
      (a.allowedWithoutPrejudice p (reviewer key) moment),
    output "debtor-defence-remains" independentDefenceSource "Die Einwendung aus dem Verhältnis zum Bürgen bleibt dem Hauptschuldner erhalten."
      (d.retained p (reviewer key) moment),
    output "co-surety-contribution" cosuretySource
      (value.elim "Ausgleich zwischen Mitbürgen bleibt zu prüfen."
        (fun cents => s!"Der Ausgleich nach der geprüften §-426-Akte beträgt {cents} Cent.")) shared
  ],some moment,[],[]⟩

def package : Package := ⟨"surety-enforcement-and-recourse","Vorausklage, Vollstreckungsorte und Rückgriff nach §§ 771–774 BGB",[
  enforcement "untested-sites" "Wohnsitz und Niederlassung liegen in unterschiedlichen Orten. Die vollständige Akte belegt keinen erforderlichen Vollstreckungsversuch.",
  enforcement "one-of-two-sites" "Nur am Wohnsitz wurde erfolglos in bewegliche Sachen vollstreckt."
    {base moment with execution.entries := [tried "Arolsen" 55]},
  enforcement "unsuccessful-two-sites" "Wohnsitz und Niederlassung wurden erfolglos geprüft. Die bereits wirksam erhobene Einrede hat insoweit ihre Hemmungswirkung verloren."
    collected,
  enforcement "disputed-single-attempt" "Zum selben Versuch am Wohnsitz widersprechen sich Befund über Erfolg und Befund über Ausbleiben eines Erfolgs."
    {base moment with execution := disputedTrials},
  enforcement "disputed-attempt-time" "Der einzige für den Wohnsitz bezeichnete Versuch trägt zwei widersprüchliche Zeitangaben. Eine liegt nach dem Bewertungszeitpunkt."
    {base moment with execution := disputedTrialTime},
  enforcement "place-of-stay" "Wohnsitz und Niederlassung fehlen nach vollständiger Prüfung. Maßgeblich ist der rechtlich zugeordnete Aufenthaltsort."
    {base moment with performance := .money .yes (whereabouts moment)},
  enforcement "security-exact-value" "In der eröffneten Insolvenz deckt die bewegliche Sicherheit 500 Euro Hauptforderung und 50 Euro weitere Forderung bei 550 Euro Wert."
    {entered moment with security := secured},
  enforcement "security-below-value" "Dieselbe Sache deckt beide Forderungen bei einem Wert von 549,99 Euro nicht vollständig."
    {entered moment with security.assets := [belowBoundary]},
  enforcement "subject-to-waiver" "Die Bürgin hat sich im konkreten Bürgschaftsvertrag wirksam als Selbstschuldnerin verpflichtet."
    {base moment with waiver := .principalDebtorClause key (event "Selbstschuldnerklausel" 16) .yes},
  enforcement "difficult-after-move" "Nach Übernahme der Bürgschaft wechselt der Hauptschuldner den Ort seiner Niederlassung. Dadurch wird die konkrete Rechtsverfolgung wesentlich erschwert."
    {base moment with relocation := .moved debt .businessEstablishment "Arolsen" "Lichtenau" (event "Niederlassung verlegt" 60) .yes .unknown},
  enforcement "futility-and-security" "Die gewöhnliche Vollstreckung ist voraussichtlich aussichtslos. Eine bewegliche Sicherheit eröffnet den bezeichneten Ausnahmeanteil."
    {base moment with prospects.expectedNotToSatisfyThisCreditor := .yes,security := secured},
  enforcement "commercial-surety" "Die Prüfung belegt ein Handelsgeschäft gerade auf Seiten der Bürgin."
    {base moment with review.commercial := .commercial key .yes},
  recourseCase "satisfied" "Die Bürgin zahlt 400 Euro auf genau diese Verbindlichkeit. Ein §-426-Ausgleich von 140 Euro ist für das getrennte Mitbürgenverhältnis ausgewiesen.",
  recourseCase "prejudice" "Der Forderungsteil ist übergegangen. Seine konkret begehrte Durchsetzung würde den ursprünglichen Gläubiger beeinträchtigen."
    (a := {asserting with enforcementWouldPrejudiceOriginalCreditor := .yes}),
  recourseCase "someone-else-paid" "Eine andere Person hat die Hauptforderung erfüllt. Die Bürgin hat diese Zahlung nicht geleistet."
    {transfer with consideration.paidBy := debt.debtor} (c := none),
  recourseCase "paid-in-another-capacity" "Die Bürgin hat die Zahlung nach der konkret geprüften Zuordnung für einen davon verschiedenen Rechtsgrund geleistet."
    {transfer with paymentPortionLegallyAllocatedToThisSuretyship := .no} (c := none),
  recourseCase "paid-over-guarantee-cover" "Die Akte setzt den gesamten gezahlten Betrag von 900 Euro für die auf 800 Euro beschränkte Bürgschaft an."
    overAllocated (c := none),
  recourseCase "unrelated-debtor" "Die Unterlagen richten den verlangten Innenausgleich gegen eine Person, die hier keine Mitbürgin ist."
    (c := some {actualContribution with recourse.recourse.againstDebtor := debt.debtor})
]⟩

end GermanLegalLean.BGB.SuretyEnforcementCases
