import GermanLegalLean.Statutes.BGB.PartnershipInternalEffects

namespace GermanLegalLean.Verification.IndependentInternalPartnershipEffects

open GermanLegalLean GermanLegalLean.BGB
open PartnershipFormationAndSeat PartnershipLiquidationBasis PartnershipInternalScope PartnershipInternalEnding
open PartnershipInternalEffects PartnershipLiquidationOperations PartnershipLiquidationAccounting
open PerformanceBreach (Occurrence)
open Std.Internal (Rat)

set_option maxRecDepth 20000
set_option maxHeartbeats 150000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def karla := "Karla Ahrens"
private def ngo := "Ngo Lan"
private def franka := "Franka Evers"
private def agreement : Ref := ⟨"Innenabrede Gewächshaus", "Rechtlich bestätigter Vertrag N6"⟩
private def created : Formation := ⟨agreement,event "Wirksamer Vertrag N6" 33,[karla,ngo,franka],
  "Private Abrechnung der gemeinsam übernommenen Gewächshausausgaben",129,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨agreement,event "Belegt ausschließlich vereinbarte interne Abrechnung" 38,.yes,.unknown,.no,.yes,.unknown⟩
private def company : Company := ⟨created,.found (some will),.found none⟩
private def internalAt (t : Tick) : InternalContext := ⟨agreement,t,.notEntered agreement .society t .yes,.yes,.yes⟩
private def member (person : String) (t : Tick := 88) : MemberAt := ⟨agreement,person,t,.yes⟩
private def death : EndingCase := ⟨internalAt 88,.death (member karla) (event "Wirklicher Todesfall Karla" 88),.found none,.yes⟩
private def insolvency : EndingCase := ⟨internalAt 88,.memberInsolvency (member karla)
  (event "Wirksame Eröffnung über Karlas Privatvermögen" 88) "Rechtlich bestätigtes Insolvenzgericht" "IN 618" .yes,.found none,.yes⟩
private def endByTerm : EndingCase := ⟨internalAt 88,.expiry (event "Bestätigter Ablauf der vereinbarten Dauer" 88) .yes,.found none,.yes⟩
private def clause : ContinuanceClause := ⟨death.key,"Fortsetzung des Innenverhältnisses beim Tod der Karla",
  event "Wirksam vereinbarte Fortsetzung" 50,.yes,.unknown,.unknown,.yes⟩
private def continuingDeath := {death with clause := .found (some clause)}

private def notification : InterimNotice := ⟨death.key,karla,"Hernan als Karla tatsächlich nachfolgender Erbe",member ngo,
  .yes,.found (event "Dem bestimmten Gesellschafter tatsächlich zugegangene Todesanzeige" 90),.yes,.unknown⟩
private def temporary (ending : EndingCase) : InterimProtection := ⟨ending.key,ngo,.otherMember (member ngo),
  "Unabweisbare Sicherung des bereits geöffneten Bewässerungskreislaufs", "Konkrete Verpflichtung in dieser Innenbeziehung",
  event "Tatsächlicher prüfbarer Zeitpunkt für die Sicherung" 94,.yes,.yes,.unknown,.stillNotPossibleThrough 99 .yes,.yes,.unknown⟩

private def heirTemporary : InterimProtection := {temporary death with
  person := notification.heir
  role := .heir karla .yes}

private def inherited : TemporaryInternalPower := ⟨death.key,heirTemporary.business,karla,
  "Genau zugeordnete frühere Sicherungsbefugnis",event "Wirksame frühere rechtliche Beauftragung von Karla" 63,.yes,.yes,.unknown⟩

theorem death_notice_and_temporary_duty_follow_different_conditions_in_the_internal_relationship :
    (notification.mustAdvise death company 100).established ∧
    (notification.advisedPromptly death company 100).established ∧
    (notification.mustAdvise continuingDeath company 100).established false ∧
    unresolved ({notification with sentAndReceived := .unknown}.advisedPromptly death company 100) ∧
    ((temporary death).mustActForNow death company).established ∧
    ((temporary death).otherMayActForNow death company).established ∧
    (heirTemporary.mustActForNow death company).established ∧
    (heirTemporary.otherMayActForNow death company).established false ∧
    (inherited.preserved heirTemporary death company).established ∧
    (inherited.preserved (temporary death) death company).established false ∧
    ({temporary death with delayEndangersThisConcreteInternalInterest := .no}.mustActForNow death company).established false ∧
    (InterimProtection.mustActForNow
      {temporary death with alternativeCare := .firstAlternativeProvision (event "Tatsächlich mögliche anderweitige Fürsorge" 93) .yes .unknown}
      death company).established false := by decide +kernel

private def priorAuthority : EarlierInternalAuthority := ⟨insolvency.key,ngo,(temporary insolvency).business,
  "Begrenzte Befugnis für genau den laufenden Bewässerungskreislauf",event "Im Gesellschaftsvertrag wirksam zugeordnete Innenbefugnis" 67,
  .yes,.yes,.unknown⟩
private def inInsolvency (authority : EarlierInternalAuthority) : InterimProtection :=
  {temporary insolvency with priorInsolvencyAuthority := .found authority}

theorem provisional_duty_and_authority_in_insolvency_need_a_proven_matching_earlier_mandate :
    unresolved ((temporary insolvency).mustActForNow insolvency company) ∧
    unresolved ((temporary insolvency).otherMayActForNow insolvency company) ∧
    ((inInsolvency priorAuthority).mustActForNow insolvency company).established ∧
    ((inInsolvency priorAuthority).otherMayActForNow insolvency company).established ∧
    ((inInsolvency {priorAuthority with heldImmediatelyBeforeEnding := .no}).mustActForNow insolvency company).established false ∧
    unresolved ((inInsolvency {priorAuthority with holder := franka}).otherMayActForNow insolvency company) ∧
    ((inInsolvency {priorAuthority with granted.atTime := 89}).otherMayActForNow insolvency company).established false := by decide +kernel

theorem an_ending_event_cannot_itself_serve_as_a_prior_mandate :
    disputed ((inInsolvency {priorAuthority with granted := insolvency.ground.event}).otherMayActForNow insolvency company) ∧
    disputed ({inherited with assignedAt := death.ground.event}.preserved heirTemporary death company) ∧
    unresolved ((inInsolvency {priorAuthority with granted.atTime := 88}).otherMayActForNow insolvency company) ∧
    (InterimProtection.otherMayActForNow (inInsolvency {priorAuthority with granted.atTime := 88,grantedBeforeEndingAtSharedMarker := .yes})
      insolvency company).established ∧
    (TemporaryInternalPower.preserved {inherited with assignedAt.atTime := 88,assignedBeforeDeathAtSharedMarker := .yes}
      heirTemporary death company).established := by decide +kernel

private def settlement : InteriorSettlement := ⟨endByTerm,103,.yes⟩
private def recordedPrivateDebt : CreditorPosition := ⟨settlement.stage,"Tatsächlich zugeordnete private Schuld N11 der Mitglieder",
  "Lena als Gläubigerin",event "Bereits fällige und genau zugeordnete Schuld" 95,.satisfy,.found 30000,.yes,.yes⟩
private def privateContribution : ContributionPosition := ⟨settlement.stage,"Bezifferter Geldbeitrag von Karla zu dieser Innenabrede",
  karla,event "Tatsächlich von Karla geleisteter persönlicher Beitrag" 71,.cash (.found 45000),.found 0,.yes,.yes⟩
private def creditorStageDone : CreditorStageClosed := ⟨settlement.stage,event "Geldzahlungen der Beteiligten tatsächlich erledigt" 98,.yes,.yes⟩
private def books : Ledger := ⟨settlement.stage,"Einheitliche Rechnung für privat gehaltene Positionen",.found 275000,
  [recordedPrivateDebt],[privateContribution],.yes,.yes⟩
private def paidBeforeDistribution : DistributionReady := ⟨settlement.stage,books.id,event "Geprüfter tatsächlicher Abschluss der vorigen Stufen" 101,.yes,.yes⟩
private def shares : AllocationWeights := ⟨settlement.stage,books.id,[⟨karla,3⟩,⟨ngo,2⟩,⟨franka,0⟩],.yes,.yes⟩
private def projection (rule : SettlementRule) (question : String) (party : List String := [karla,ngo,franka]) : CorrespondingSettlement :=
  ⟨settlement,rule,103,question,party,.yes,.yes⟩
private def isAmount (expected received : Nat) : Guard := .check "Rechtlich zugeordneter Betrag in Eurocent" (expected == received)
private def isShare (expected received : Rat) : Guard := .check "Anteil gemäß vollständiger Schlussrechnung" (expected == received)

theorem settlement_of_private_holdings_can_be_due_and_distributed_without_own_assets_of_the_partnership :
    ((internalAt 88).lacksOwnAssets company).established ∧
    (settlement.owedBetweenMembers company).established ∧
    ({settlement with ending := continuingDeath}.owedBetweenMembers company).established false ∧
    ((projection .priority recordedPrivateDebt.debt [karla,ngo,recordedPrivateDebt.creditor]).privateCreditorPriority
      company recordedPrivateDebt .satisfy (isAmount 30000)).established ∧
    ((projection .repayment privateContribution.position).privateReimbursement company privateContribution creditorStageDone
      (isAmount 45000)).established ∧
    ((projection .surplus books.id).privateSurplus company books paidBeforeDistribution shares karla (isShare 120000)).established ∧
    ((projection .surplus books.id).privateSurplus company books paidBeforeDistribution shares ngo (isShare 80000)).established ∧
    ((projection .surplus books.id [karla,agreement.company]).privateSurplus company books paidBeforeDistribution shares karla
      (isShare 120000)).established false ∧
    unresolved ((projection .surplus books.id).privateSurplus company books
      {paidBeforeDistribution with contributionsWereActuallyPaidBackWhenDue := .unknown} shares karla (isShare 120000)) := by decide +kernel

#print axioms death_notice_and_temporary_duty_follow_different_conditions_in_the_internal_relationship
#print axioms provisional_duty_and_authority_in_insolvency_need_a_proven_matching_earlier_mandate
#print axioms an_ending_event_cannot_itself_serve_as_a_prior_mandate
#print axioms settlement_of_private_holdings_can_be_due_and_distributed_without_own_assets_of_the_partnership

end GermanLegalLean.Verification.IndependentInternalPartnershipEffects
