import GermanLegalLean.Statutes.BGB.WorkCompletionAndSecurity

namespace GermanLegalLean.BGB.WorkCompletionAndSecurityCases

open Std.Time
open AvoidanceGrounds (Moment)
open WorkContracts (Review WorkRef)
open WorkAcceptance (Scope ActualAcceptance)
open WorkRemuneration (Fee)
open WorkRiskAndEnding (LossReview AllocableWorkFailure PriorWorkCosts)
open WorkCompletionAndSecurity
open WorkContracts.Examples (day)

private def atDay (d : Day.Ordinal) : Moment := day 2031 4 d
private def work : WorkRef :=
  ⟨"W-23", "Werkstatt Gruber", "Mina Schäfer", "Ausbesserung der Antriebseinheit X71"⟩
private def review : Review := ⟨work,atDay 27,.occurred (atDay 3),.yes,.yes,.yes⟩
private def scope : Scope := ⟨review,.whole,.unknown⟩
private def substitute : CompletionInLieu :=
  ⟨"Vollendung A25",⟨scope.key,.occurred (atDay 18),.yes⟩,.yes,.yes⟩
private def noCompletion : CompletionInLieu :=
  {substitute with completion := ⟨scope.key,.absent,.no⟩, legallyCompleteForThisQuestion := .no}
private def fee : Fee := ⟨scope.key,"Vergütung W-23 R4",.yes,.unknown,.yes,.found 22800⟩
private def interest : InterestAtCompletion := ⟨scope.key,fee.id,.yes,.no⟩
private def loss (date : Moment) : LossReview :=
  ⟨scope.key,.occurred date,.yes,.unknown,.found none,.found none⟩
private def failure (date : Moment) : AllocableWorkFailure :=
  ⟨loss date,.deteriorated,"Spannungsfehler im gelieferten Stoff F18",.yes,.yes,.no⟩
private def acceptance : ActualAcceptance :=
  ⟨scope.key,"Abnahme A11",work.customer,.occurred (atDay 11),.yes⟩

private def limitationScenario := WorkDefectLimitation.Examples.thing
private def limitationScope : Scope := ⟨limitationScenario.review,.whole,.unknown⟩
private def limitationCompletion : CompletionInLieu :=
  ⟨"Vollendung der zugeordneten Sache Y33",
    ⟨limitationScope.key,.occurred (day 2029 6 10),.yes⟩,.yes,.yes⟩

private def limitationEnd (c : CompletionInLieu) : Option PlainDate := do
  let trigger ← c.forLimitation limitationScope
  let clock := {limitationScenario.clock with beginning := trigger}
  clock.lastDay limitationScenario.defect limitationScenario.review

private def claim : WorkClaim := ⟨scope.key,"Restvergütung Bahn 3",.yes⟩
private def lien : LienFacts :=
  ⟨claim,"Drehbank D48",work.contractor,.occurred (atDay 2),.occurred (atDay 6),.yes,.yes,.yes,.yes,.forRepair .yes⟩
private def vesselWork : WorkRef :=
  ⟨"W-26","Werft Gruber","Mina Schäfer","Rumpfbau für Schiffsbauwerk S21"⟩
private def vesselScope : Scope := {scope with context.ref := vesselWork}
private def vesselClaim : WorkClaim := ⟨vesselScope.key,"Vergütung Rumpfarbeiten W-26",.yes⟩
private def yard : ShipyardFacts :=
  ⟨vesselScope.key,"Schiffsbauwerk S21",vesselWork.contractor,"Werft Ost 9",.yes,.yes,.shipbuilding .yes,.yes⟩
private def shipLien : LienFacts :=
  {lien with
    claim := vesselClaim
    physicalThing := yard.vesselId
    holder := yard.personOperatingYard
    tookPossession := .occurred (atDay 6)
    route := .duringManufacture .yes}
private def repairScope : Scope :=
  {vesselScope with context.ref.id := "W-27",context.ref.work := "Ausbesserung Schiff Weserbogen"}
private def repairClaim : WorkClaim := ⟨repairScope.key,"Ausbesserungsvergütung W-27",.yes⟩
private def yardRepair : ShipyardFacts :=
  {yard with key := repairScope.key,vesselId := "Schiff Weserbogen",nature := .repair .yes}
private def unfinished : ShipyardFacts := {yard with wholeWorkComplete := .no}
private def expenses : PriorWorkCosts := ⟨vesselScope.key,.found 87500,.found 3700,.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

theorem legal_completion_drives_the_designated_limitation_maturity_and_interest :
    limitationEnd limitationCompletion = some (day 2031 6 10).day ∧
    limitationEnd {limitationCompletion with acceptanceExcludedByNature := .no} = none ∧
    (substitute.forRemuneration fee scope).guard.established ∧
    (substitute.forRemuneration fee scope).payableBy.map (·.day) = some (atDay 18).day ∧
    (substitute.forInterest interest fee scope).established ∧
    ({substitute with acceptanceExcludedByNature := .no}.forRemuneration fee scope).guard.established false ∧
    openGuard ({substitute with acceptanceExcludedByNature := .unknown}.forRemuneration fee scope).guard ∧
    (substitute.forInterest {interest with deferred := .yes} fee scope).established false := by decide

theorem risk_and_fee_follow_the_position_of_loss_relative_to_completion :
    (substitute.contractorRisk (loss (atDay 14)) scope).established ∧
    (substitute.forFailure (failure (atDay 14)) scope).established ∧
    (substitute.exposureBeforeLoss (loss (atDay 21)) scope).established ∧
    (substitute.contractorRisk (loss (atDay 21)) scope).established false ∧
    (substitute.forFailure (failure (atDay 21)) scope).established false ∧
    openGuard (substitute.forFailure (failure (atDay 18)) scope) ∧
    let contradictory := {failure (atDay 14) with incident.acceptance := .found (some (.actual acceptance))}
    openGuard (substitute.forFailure contradictory scope) ∧
    (substitute.forFailure {failure (atDay 14) with contractorResponsibleCauseContributed := .yes} scope).established false :=
  by decide

theorem rejecting_one_candidate_does_not_establish_absence_of_legal_completion :
    let incident := failure (atDay 14)
    let rejected := {substitute with completion.occurred := .occurred (atDay 13),legallyCompleteForThisQuestion := .no}
    let future := {substitute with completion.occurred := .occurred (atDay 28)}
    openGuard (rejected.contractorRisk incident.incident scope) ∧
    openGuard (rejected.forFailure incident scope) ∧
    openGuard (future.forFailure incident scope) ∧
    (noCompletion.contractorRisk incident.incident scope).established ∧
    (noCompletion.forFailure incident scope).established ∧
    openGuard ({noCompletion with completion.workActuallyFinished := .yes}.forFailure incident scope) :=
  by decide

theorem work_lien_needs_this_customer_thing_and_purpose_but_taking_may_precede_the_contract :
    (lien.arises scope (.inapplicable .yes)).established ∧
    ({lien with route := .duringManufacture .yes}.arises scope (.inapplicable .yes)).established ∧
    ({lien with route := .other}.arises scope (.inapplicable .yes)).established false ∧
    ({lien with customerOwnsThingAtCreation := .no}.arises scope (.inapplicable .yes)).established false ∧
    ({lien with claim.key.contract.id := "Dritter Vertrag"}.arises scope (.inapplicable .yes)).established false ∧
    openGuard (lien.arises scope .unknown) := by decide

theorem secured_mortgage_demand_is_subject_to_extent_and_exact_shipyard_exception :
    (yard.demand vesselScope vesselClaim).established ∧
    (yard.fullCoverage vesselScope vesselClaim).established ∧
    (yard.toDate vesselScope vesselClaim).established false ∧
    (unfinished.demand vesselScope vesselClaim).established ∧
    (unfinished.fullCoverage vesselScope vesselClaim).established false ∧
    unfinished.partialCoverage vesselScope vesselClaim expenses = some 91200 ∧
    unfinished.partialCoverage vesselScope vesselClaim {expenses with bothCalculatedWithoutOverlap := .no} = none ∧
    ({yardRepair with nature := .repair .no}.demand repairScope repairClaim).established false ∧
    (yardRepair.demand repairScope repairClaim).established ∧
    (yard.excludesLien vesselScope).established ∧
    (shipLien.arises vesselScope (.documented yard)).established false ∧
    openGuard (lien.arises scope (.documented yard)) ∧
    openGuard ({yard with wholeWorkComplete := .unknown}.fullCoverage vesselScope vesselClaim) := by decide

private def stem := "work-completion-and-security-"
private def finding (s : Scope) (id source subject message : String)
    (guard : Guard) (time : Option Moment := none) : Branch String :=
  ⟨stem ++ id,[source],s.subject ++ " · " ++ subject,message,guard,time.bind Moment.tick?⟩

private def demo (s : Scope) (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨stem ++ id,description,findings,s.context.asOf.tick?,[],issues⟩

private def remunerationCase (id description : String) (c : CompletionInLieu) (i : InterestAtCompletion) : PackageCase :=
  demo scope id description [
    finding scope "maturity" completionSource fee.id
      "Die bezeichnete Vergütung wird mit der rechtlich maßgeblichen Vollendung fällig."
      (c.forRemuneration fee scope).guard c.completion.occurred.when?,
    finding scope "interest" completionSource fee.id "Die Geldvergütung ist ab Vollendung zu verzinsen."
      (c.forInterest i fee scope) c.completion.occurred.when?]

private def lossCase (id description : String) (f : AllocableWorkFailure) (issues : List String := [])
    (c : CompletionInLieu := substitute) : PackageCase :=
  demo scope id description [
    finding scope "before-loss" completionSource "Vergütungsgefahr" "Die rechtlich maßgebliche Vollendung ging dem Verlust voraus."
      (c.exposureBeforeLoss f.incident scope) f.incident.loss.when?,
    finding scope "contractor-risk" completionSource "Vergütungsgefahr" "Die Vergütungsgefahr für diesen zufälligen Verlust lag beim Unternehmer."
      (c.contractorRisk f.incident scope) f.incident.loss.when?,
    finding scope "costs" completionSource "Bisherige Vergütung und Auslagen" "Die Voraussetzungen des § 645 Abs. 1 Satz 1 sind mit Vollendung als Zeitgrenze erfüllt."
      (c.forFailure f scope) f.incident.loss.when?] issues

private def lienCase (id description : String) (l : LienFacts) (a : ShipyardAssessment) (s : Scope := scope) : PackageCase :=
  demo s id description [
    finding s "lien" pledgeSource l.physicalThing "Das Unternehmerpfandrecht entsteht am bezeichneten Gegenstand."
      (l.arises s a) l.atCreation.when?,
    finding s "displacement" excludesPledgeSource l.physicalThing "Die Werftvorschrift schließt das Pfandrecht am bezeichneten Gegenstand aus."
      (l.shipyardException s a) l.atCreation.when?]

private def mortgageCase (id description : String) (y : ShipyardFacts) (c : PriorWorkCosts)
    (s : Scope := vesselScope) (debt : WorkClaim := vesselClaim) : PackageCase :=
  let part := y.partialCoverage s debt c
  demo s id description [
    finding s "mortgage" shipMortgageSource y.vesselId "Der Werftinhaber kann die Einräumung der Schiffshypothek verlangen."
      (y.demand s debt),
    finding s "mortgage-full" shipMortgageSource y.vesselId "Die geprüfte Forderung kann nach Fertigstellung in voller Höhe gesichert werden."
      (y.fullCoverage s debt),
    finding s "mortgage-part" unfinishedShipSource y.vesselId
      (part.elim "Die Sicherheit vor Vollendung ist auf den Wert bisheriger Arbeit und die gesonderten Auslagen begrenzt."
        (fun value => s!"Die Sicherheit vor Vollendung ist für {value} Cent aus bisheriger Arbeit und gesonderten Auslagen verlangt."))
      (y.toDate s debt)]

def package : Package := ⟨"work-completion-and-security","Vollendung, Unternehmerpfandrecht und Schiffshypothek nach §§ 646–647a BGB",[
  demo limitationScope "limitation-on-completion" "Der Beginn der zweijährigen Frist ist bei bestätigter Vollendung am 10. Juni 2029 zu prüfen."
    [finding limitationScope "limitation" completionSource limitationScenario.clock.claim.id
      ((limitationEnd limitationCompletion).elim "Der letzte Tag der Sonderfrist bleibt offen."
        (fun last => s!"Mit Vollendung beginnt die Frist. Ihr letzter Tag ist {last}."))
      (limitationCompletion.qualified limitationScope) limitationCompletion.completion.occurred.when?],
  remunerationCase "maturity-at-completion" "Die nach der Beschaffenheit ausgeschlossene Abnahme und die Vollendung am 18. April sind im Fall festgelegt."
    substitute interest,
  remunerationCase "acceptance-possible" "Eine Abnahme ist ihrer Art nach möglich. Der geprüfte Ersatz durch Vollendung scheidet aus."
    {substitute with acceptanceExcludedByNature := .no} interest,
  remunerationCase "nature-unresolved" "Ob die Beschaffenheit eine Abnahme ausschließt, ist in der Fallakte offen."
    {substitute with acceptanceExcludedByNature := .unknown} interest,
  remunerationCase "other-work" "Die Akte belegt eine Vollendung, aber für einen anderen Vertrag."
    {substitute with completion.key.contract.id := "Werkvertrag eines Dritten"} interest,
  remunerationCase "money-deferred" "Die noch unbezahlte Geldvergütung war bei Vollendung wirksam gestundet."
    substitute {interest with deferred := .yes},
  lossCase "loss-before-completion" "Mangelhafter Stoff des Bestellers verursacht die Verschlechterung am 14. April vor Vollendung."
    (failure (atDay 14)),
  lossCase "loss-after-completion" "Dieselbe Ursache wirkt erst am 21. April nach Vollendung." (failure (atDay 21)),
  lossCase "same-unclear-time" "Vollendung und Verschlechterung sind mit derselben Zeitmarke erfasst." (failure (atDay 18)),
  lossCase "rejected-completion-candidate" "Der einzelne vorgelegte Vorgang war keine rechtliche Vollendung. Weitere Vollendungsbefunde fehlen."
    (failure (atDay 14)) (c := {substitute with
      completion.occurred := .occurred (atDay 13)
      legallyCompleteForThisQuestion := .no}),
  lossCase "complete-file-no-completion" "Für das bezeichnete Werk ist eine Vollendung bis zum Prüfzeitpunkt ausdrücklich ausgeschlossen."
    (failure (atDay 14)) (c := noCompletion),
  lossCase "contradictory-acceptance" "Eine rechtswirksame Abnahme und ihr Ausschluss nach der Beschaffenheit sind für dasselbe Werk belegt."
    {failure (atDay 14) with incident.acceptance := .found (some (.actual acceptance))}
    ["Die Belege zur möglichen Abnahme desselben Werks sind widersprüchlich."],
  lienCase "repair-purpose" "Die frühere Übergabe erfolgte zwecks der bezeichneten Ausbesserung. Die Forderung und das Eigentum sind zum Entstehungszeitpunkt festgestellt."
    lien (.inapplicable .yes),
  lienCase "manufacturing-possession" "Der Unternehmer erlangte Besitz bei Herstellung der beweglichen Sache für den Besteller."
    {lien with route := .duringManufacture .yes,tookPossession := .occurred (atDay 5)} (.inapplicable .yes),
  lienCase "thing-owned-by-another" "Die Sache gehört nachweislich einer dritten Person."
    {lien with customerOwnsThingAtCreation := .no} (.inapplicable .yes),
  lienCase "unconnected-possession" "Der Besitz war vom Herstellungs- oder Ausbesserungsvorgang verschieden."
    {lien with route := .other} (.inapplicable .yes),
  lienCase "same-shipyard-thing" "Das belegte Werftgeschäft betrifft genau den Gegenstand des geprüften Pfandrechts."
    shipLien (.documented yard) vesselScope,
  lienCase "other-shipyard-thing" "Der beigefügte Werftbefund betrifft eine andere Sache. Der einschlägige Befund fehlt."
    lien (.documented yard),
  mortgageCase "completed-vessel" "Das zugeordnete Schiffsbauwerk ist fertiggestellt. Die Forderung stammt aus dem Bau." yard expenses,
  mortgageCase "vessel-work-not-finished" "Der belegte bisherige Vergütungsanteil beträgt 875 Euro und die zusätzlichen Auslagen 37 Euro."
    unfinished expenses,
  mortgageCase "vessel-completion-open" "Die Forderung und der Werftvertrag sind festgestellt. Der Stand der Vollendung bleibt offen."
    {yard with wholeWorkComplete := .unknown} expenses,
  mortgageCase "repair-of-anothers-vessel" "Das ausgebesserte Schiff gehört nachweislich einem anderen Eigentümer."
    {yardRepair with nature := .repair .no} {expenses with key := repairScope.key} repairScope repairClaim
]⟩

end GermanLegalLean.BGB.WorkCompletionAndSecurityCases
