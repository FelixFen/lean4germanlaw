import GermanLegalLean.Statutes.BGB.PartnershipInternalMemberExit

namespace GermanLegalLean.Verification.IndependentInternalMemberExit

open GermanLegalLean GermanLegalLean.BGB
open PartnershipFormationAndSeat PartnershipInternalScope PartnershipInternalMemberExit
open PartnershipMemberExit (ExpulsionKey ExpulsionResolution)
open PartnershipMembershipTermination (MemberKey MaterialDutyCase)
open PartnershipExitAccounting (AccountKey Remedy Terms Valuation Amount BalanceEntry ExitBalance)
open PerformanceBreach (Occurrence)
open Std.Internal (mkRat)

set_option maxRecDepth 20000
set_option maxHeartbeats 160000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def seda := "Seda Vogt"
private def holm := "Holm Freitag"
private def aila := "Aila Neuhaus"
private def group : Ref := ⟨"Innenvereinbarung Werkräume K7", "Gesellschaftsvertrag für Werkräume"⟩
private def formed : Formation := ⟨group,event "Rechtlich wirksame private Abrechnungsvereinbarung" 31,[seda,holm,aila],
  "Nur gemeinsame Auslagen für drei privat getrennt betriebene Werkräume intern verteilen",123,.yes,.yes,.yes⟩
private def internalWill : ActualWill := ⟨group,event "Tatsächlich und rechtlich ausdrücklich nur interner Zweck" 35,.yes,.unknown,.no,.yes,.unknown⟩
private def company : Company := ⟨formed,.found (some internalWill),.found none⟩
private def scope (atTime : Tick) : InternalContext := ⟨group,atTime,.notEntered group .society atTime .yes,.yes,.yes⟩
private def soughtMembership : MemberKey := ⟨group,seda,"Einzige hier zu prüfende Mitgliedschaft von Seda"⟩
private def decisionKey : ExpulsionKey := ⟨soughtMembership,"Konkreter Ausschließungsbeschluss K7-S"⟩
private def importantBreach : MaterialDutyCase := ⟨soughtMembership,seda,
  "Individuell geschuldete wesentliche Offenlegung bereits ausgezahlter Rückstellungen",
  event "Konkret vorsätzliche Verletzung der bezeichneten Offenlegungspflicht" 69,.yes,.yes,⟨group,seda,69,.yes⟩⟩
private def decision : ExpulsionResolution := ⟨decisionKey,event "Tatsächliche Abstimmung der übrigen Gesellschafter" 80,
  ⟨group,80,[seda,holm,aila],.yes⟩,[holm,aila],.yes,.defaultUnanimity .yes,.intentionalBreach importantBreach .yes,.yes⟩
private def onlyOtherVoted : ExpulsionResolution := {decision with roster.people := [seda,holm], votedInFavour := [holm]}
private def expulsion (vote : ExpulsionResolution) : InternalExpulsion := ⟨scope 80,vote⟩
private def notified := event "Rechtlich wirksame persönliche Mitteilung des Beschlusses an Seda" 86
private def effective : EffectiveExpulsion := ⟨expulsion decision,decisionKey,seda,notified,.yes,.unknown,
  .communicated seda notified .yes .unknown .unknown⟩

theorem the_affected_member_does_not_vote_and_separate_legal_effect_follows_the_qualified_decision :
    ((expulsion decision).qualified company).established ∧
    ((expulsion {decision with votedInFavour := [seda,holm]}).qualified company).established false ∧
    ((expulsion {decision with votedInFavour := [holm]}).qualified company).established false ∧
    unresolved ((expulsion {decision with cause := .intentionalBreach importantBreach .unknown}).qualified company) ∧
    ((expulsion onlyOtherVoted).allowedWithOneOther company).established ∧
    (effective.ended company 99).established ∧
    !(effective.ended company 82).established ∧
    unresolved ({effective with thisDecisionActuallyEndsThisMembership := .unknown}.ended company 99) ∧
    unresolved ({effective with route := .unknown}.ended company 99) ∧
    ({effective with route := .communicated holm notified .yes .unknown .unknown}.ended company 99).established false ∧
    (EffectiveExpulsion.ended {effective with route := .communicated seda (event "Spätere tatsächliche Mitteilung an Seda" 92) .yes .unknown .unknown}
      company 99).established false ∧
    ({effective with affected := holm}.ended company 99).established false := by decide +kernel

private def account : AccountKey := ⟨soughtMembership,notified.name,86⟩
private def exit : InternalExit := ⟨account,.exclusion effective,.yes⟩
private def terms (q : Remedy) : Terms := ⟨account,q,"Konkret ausgewerteter Vertrag der Beteiligten ohne abweichende Regel",.yes⟩
private def other (q : Remedy) (position : String) : PrivateExitParty := ⟨account,⟨group,holm,86,.yes⟩,q,position,.yes⟩
private def debt : PersonalExitDebt := ⟨account,"Einzeln zugeordnete privat bestehende Schuld S18", "Eigenständiger Gläubiger",
  seda,event "Schuld aus der konkret festgestellten persönlichen Verpflichtung von Seda" 74,.unknown,.yes,.yes⟩
private def release : InteriorRelease := ⟨exit,terms .release,debt,other .release debt.id⟩
private def maturity : DebtMaturity := ⟨account,debt.id,110,.yes⟩

theorem release_and_security_require_the_actual_former_members_debt_and_a_personal_counterparty :
    (release.owed company 110).established ∧
    (release.mayGiveSecurity company 110 maturity).established ∧
    ({release with debt.liableFormerMember := holm}.owed company 110).established false ∧
    ({release with debt.incurred.atTime := 92}.owed company 110).established false ∧
    ({release with party.counterparty.person := seda}.owed company 110).established false ∧
    unresolved ({release with party.counterparty.legalMembershipAtMarker := .unknown}.owed company 110) ∧
    (release.mayGiveSecurity company 110 {maturity with notYetDue := .no}).established false ∧
    unresolved (release.mayGiveSecurity company 110 {maturity with debt := "Andere Schuld"}) := by decide +kernel

theorem the_internal_partnership_cannot_supply_a_personally_liable_counterparty :
    ({release with party.counterparty.person := group.company}.owed company 110).established false := by decide +kernel

private def valuation : Valuation := ⟨⟨account,"Vier getrennt rechtlich zugeordnete private Beteiligungspositionen",86⟩,.yes,
  .estimate "Rechtlich genau dieser Mitgliedschaft zugeordnete geeignete Bewertung" ⟨125000,"EUR"⟩ .yes .yes⟩
private def compensation : InteriorCompensation := ⟨exit,terms .compensation,valuation,other .compensation valuation.key.interest,.yes⟩
private def isAmount (expected : Amount) (received : Amount) : Guard := .check "Genau der bestimmte Betrag in Eurocent" (received == expected)

private def position (label : String) (amount : Amount) : BalanceEntry := ⟨account,label,.found amount,86,.yes⟩
private def balance : ExitBalance := ⟨account,86,"EUR",[position "Privat gehaltene tatsächlich anzurechnende Aktivposition" ⟨150000,"EUR"⟩],
  [position "Eigene abzurechnende Verbindlichkeit der Beteiligten" ⟨210000,"EUR"⟩],.yes⟩
private def loss : InteriorExitDeficit := ⟨exit,terms .deficit,balance,"Persönlicher Fehlbetragsanteil gegenüber Holm",
  other .deficit "Persönlicher Fehlbetragsanteil gegenüber Holm",.yes,
  .otherwiseLegallyEstablished account "Diesem Innenausgleich konkret zugeordneter Gewinn- und Verlustanteil" (mkRat 3 10) .yes⟩

theorem a_supported_valuation_and_loss_share_produce_separate_personal_amounts :
    (compensation.estimateUsed company 110).established ∧
    (compensation.withAmount company 110 (isAmount ⟨125000,"EUR"⟩)).established ∧
    (compensation.withAmount company 110 (isAmount ⟨124000,"EUR"⟩)).established false ∧
    ({compensation with valuation.key.valuationTime := 85}.withAmount company 110 (isAmount ⟨125000,"EUR"⟩)).established false ∧
    (loss.withDebt company 110 (isAmount ⟨18000,"EUR"⟩)).established ∧
    (loss.withDebt company 110 (isAmount ⟨17999,"EUR"⟩)).established false ∧
    unresolved ({loss with lossAllocation := .unknown}.withDebt company 110 (isAmount ⟨18000,"EUR"⟩)) ∧
    (InteriorExitDeficit.withDebt {loss with balance.existingAssets := [position "Anzurechnende Aktivposition" ⟨210000,"EUR"⟩]}
      company 110 (isAmount ⟨18000,"EUR"⟩)).established false := by decide +kernel

#print axioms the_affected_member_does_not_vote_and_separate_legal_effect_follows_the_qualified_decision
#print axioms release_and_security_require_the_actual_former_members_debt_and_a_personal_counterparty
#print axioms the_internal_partnership_cannot_supply_a_personally_liable_counterparty
#print axioms a_supported_valuation_and_loss_share_produce_separate_personal_amounts

end GermanLegalLean.Verification.IndependentInternalMemberExit
