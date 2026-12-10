import GermanLegalLean.Statutes.BGB.PartnershipMemberContributions
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases

namespace GermanLegalLean.BGB.PartnershipMemberContributionsCases

open PartnershipFormationAndSeat PartnershipMemberContributions
open PartnershipFormationAndSeatCases (subject formation time active noKnownMode foundingMembers isOpen)
open Std.Internal (Rat mkRat)

def allocationTime : Tick := 30
def contributionMembers := foundingMembers allocationTime
def issue : DeviationIssue := .allocation .profit
def exception : Deviation := ⟨subject,issue,"Vertragliche Gewinnverteilung G2",time "Teilungsabrede wirksam geändert" 18,.yes,.yes,.unknown,.unknown,.noApplicableLimit .yes,.unknown,.unknown⟩
def barredException := {exception with issue := .increaseWithoutConsent}
def earlierException := {exception with adopted := time "Früher beschlossene Teilungsabrede" 8,clausePreviouslyAgreedButAdoptedInThisContract := .yes}
def emergencyException := {exception with issue := .excludeEmergencyManagement}
def informationException := {exception with issue := .restrictMemberInformation}
def services (member : String) : Contribution := ⟨subject,member,formation.founded,.services "Gemeinsam vereinbarte Reparaturdienste",.yes,.yes,.unknown⟩
def equality : ContributionEquality := ⟨contributionMembers,allocationTime,
  .noOperativeDeviation subject (.chapter .section709) allocationTime .yes,
  [services "Alma",services "Béa",services "Caro"],.yes,.yes⟩
def weights (a b c : Rat) : WeightTable := ⟨subject,formation.founded,
  [⟨"Alma",.found a⟩,⟨"Béa",.found b⟩,⟨"Caro",.found c⟩],.yes,.yes,.unknown,.unknown⟩
def allShares := weights 3 2 1
def allValues := weights 600 300 100
def reserve : QuotaReview := ⟨contributionMembers,allocationTime,.profit,
  .noOperativeDeviation subject issue allocationTime .yes,.found (some allShares),.found (some allValues)⟩
def noShareAgreement : QuotaReview := {reserve with stakeAgreement := .found none}
def onlyEqual : QuotaReview := {noShareAgreement with agreedContributionValues := .found none}
def inapplicableFutureTable := {allShares with agreed := time "Erst später wirksam vereinbarte Beteiligungsquoten" 40}
def laterQuota := {reserve with stakeAgreement := .found (some inapplicableFutureTable)}
def unknownComparison := {noShareAgreement with agreedContributionValues := .found (some {allValues with weightsAreComparableForThisPurpose := .unknown})}
def determines (expected actual : Rat) : Guard := .check "Der aus den konkreten Bezugsgrößen berechnete Anteil entspricht der geprüften Quote" (expected == actual)

def increase : Increase := ⟨subject,"Alma","Aufstockung M7",time "Wirksamkeit einer Aufstockung wird beansprucht" 31,.yes,.yes⟩
def consent : IncreaseConsent := ⟨subject,"Alma",increase.proposal,formation.founded,.yes,.unknown⟩
def lateConsent := {consent with tookEffect := time "Erst später wirksame Zustimmung" 33}
def exitLoss : DeficitReview := ⟨subject,"Edda","Geprüfter Fehlbetrag nach Ausscheiden F1",.onExit,time "Fehlbetrag nach Ausscheiden geprüft" 40,.yes⟩
def liquidationLoss : DeficitReview := ⟨subject,"Alma","Geprüfter Fehlbetrag in Liquidation L2",.inLiquidation,time "Fehlbetrag der beendeten Liquidation geprüft" 43,.yes⟩

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem deviation_has_a_concrete_limit_and_the_equal_contribution_rule_needs_existing_obligations :
    (exception.permitted active issue allocationTime).established ∧
    (barredException.permitted active .increaseWithoutConsent allocationTime).established false ∧
    (earlierException.permitted active issue allocationTime).established ∧
    (emergencyException.permitted active .excludeEmergencyManagement allocationTime).established false ∧
    isOpen (informationException.permitted active .restrictMemberInformation allocationTime) ∧
    ({informationException with informationNeededForTheMembersOwnRights := .yes}.permitted active .restrictMemberInformation allocationTime).established false ∧
    ((services "Alma").canBeOwed active contributionMembers allocationTime).established ∧
    (equality.owesEqualContributions noKnownMode).established ∧
    ({equality with adoptedObligations := [services "Alma",services "Béa"]}.owesEqualContributions active).established false ∧
    isOpen ({equality with comparableKindForThisEqualization := .unknown}.owesEqualContributions active) := by decide +kernel

theorem quota_tiers_preserve_distinct_priorities_and_compute_nontrivial_ratios :
    (reserve.byStakes active "Alma" (determines (mkRat 1 2))).established ∧
    (reserve.byValues active "Alma" (determines (mkRat 3 5))).established false ∧
    (noShareAgreement.byValues active "Alma" (determines (mkRat 3 5))).established ∧
    (onlyEqual.equal active "Béa" (determines (mkRat 1 3))).established ∧
    (onlyEqual.equal active "Béa" (determines (mkRat 1 2))).established false ∧
    isOpen ({onlyEqual with stakeAgreement := .unknown}.equal active "Béa" (determines (mkRat 1 3))) ∧
    isOpen (laterQuota.withStatutoryQuota active "Alma" (determines (mkRat 3 5))) ∧
    isOpen (unknownComparison.withStatutoryQuota active "Alma" (determines (mkRat 3 4))) := by decide +kernel

theorem raise_needs_the_occupied_members_consent_and_keeps_the_two_deficit_rules_separate :
    (increase.requiresConsent active (foundingMembers 31)).established ∧
    (increase.effectiveWithConsent active (foundingMembers 31) (.found (some consent))).established ∧
    (increase.effectiveWithConsent active (foundingMembers 31) (.found (some lateConsent))).established false ∧
    isOpen (increase.effectiveWithConsent active (foundingMembers 31) (.found (some {consent with member := "Béa"}))) ∧
    (exitLoss.unaffectedByIncreaseRule active .onExit).established ∧
    (exitLoss.unaffectedByIncreaseRule active .inLiquidation).established false ∧
    (liquidationLoss.unaffectedByIncreaseRule active .inLiquidation).established := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (items : List (Branch String)) : PackageCase :=
  ⟨id,desc,items,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "708-709-ABWEICHUNG-UND-BEITRAG" "Drei Mitglieder haben vergleichbare Reparaturleistungen vertraglich übernommen. In einer separaten Variante haben sie den Anteil am Gewinn durch eine wirksame Abrede geregelt." allocationTime [
    result "vertragsabweichung" "Die konkret vereinbarte gesetzlich zulässige Gewinnverteilung kann den gesetzlichen Maßstab verdrängen"
      [deviationSource] (exception.permitted active issue allocationTime),
    result "zustimmungsgrenze" "Eine Vertragsklausel darf diese Erhöhung ohne notwendige individuelle Zustimmung begründen"
      [deviationSource,increaseSource] (barredException.permitted active .increaseWithoutConsent allocationTime),
    result "dienste" "Almas tatsächlich vereinbarte Reparaturleistung kann als Förderung des gemeinsamen Zwecks ihr Beitrag sein"
      [possibleContributionSource] ((services "Alma").canBeOwed active contributionMembers allocationTime),
    result "beitragsgleichheit" "Bei bereits übernommenen gleichartigen Pflichten und verbleibendem Auslegungszweifel sind die Beiträge gleich"
      [equalContributionSource] (equality.owesEqualContributions noKnownMode),
    result "keine-weitere-pflicht" "Bei zwei belegten übernommenen Verpflichtungen wird durch die Gleichheitsregel eine dritte Beitragspflicht begründet"
      [equalContributionSource] ({equality with adoptedObligations := [services "Alma",services "Béa"]}.owesEqualContributions active)],
  demo "709-DREI-QUOTENSTUFEN" "Stimmen, Gewinn und Verlust folgen dem nachweislich einschlägigen gesetzlichen Maßstab. Die Fälle unterscheiden Werte im Verhältnis 3:2:1, vereinbarte Beitragswerte 600:300:100 und die Gleichheit ohne solche Vereinbarungen." allocationTime [
    result "vorrangige-quote" "Für den ausdrücklich vereinbarten Beteiligungsmaßstab beträgt Almas Anteil ein Halb"
      [stakeSource] (reserve.byStakes active "Alma" (determines (mkRat 1 2))),
    result "werte-für-diesen-vertrag" "Ohne Beteiligungsabrede trägt das Verhältnis der vertraglich bestimmten Beitragswerte für Alma drei Fünftel"
      [valuesSource] (noShareAgreement.byValues active "Alma" (determines (mkRat 3 5))),
    result "gleichmäßig" "Ohne Beteiligungsabrede und ohne vereinbarte Beitragswerte gilt für Béa ein Drittel"
      [equalSource] (onlyEqual.equal active "Béa" (determines (mkRat 1 3))),
    result "späterer-vertrag" "Die später vereinbarte Beteiligungsquote klärt die vorherigen Beteiligungsverhältnisse oder deren Fehlen abschließend"
      [stakeSource,valuesSource] (laterQuota.withStatutoryQuota active "Alma" (determines (mkRat 3 5)))],
  demo "710-ZUSTIMMUNG-UND-BEIDE-FEHLBETRÄGE" "Die Gesellschaft erwägt eine zusätzliche Pflicht für Alma. Die konkrete Zustimmung ist in einer Variante schon Teil der Vertragsvereinbarung. Fehlbeträge bei Ausscheiden und Liquidation sind unabhängig rechtlich zugeordnet." 43 [
    result "individuelle-zustimmung" "Die wirkliche Erhöhung von Almas bisherigem Beitrag setzt ihre eigene Zustimmung voraus"
      [increaseSource] (increase.requiresConsent active (foundingMembers 31)),
    result "vorausgehende-zustimmung" "Die schon vertraglich erklärte und für genau diese Änderung wirksame Zustimmung trägt die Erhöhung"
      [increaseSource] (increase.effectiveWithConsent active (foundingMembers 31) (.found (some consent))),
    result "spätere-zustimmung" "Die erst später wirksame Zustimmung trägt bereits zum konkret behaupteten früheren Zeitpunkt die Beitragserhöhung"
      [increaseSource] (increase.effectiveWithConsent active (foundingMembers 31) (.found (some lateConsent))),
    result "fehlbetrag-ausscheiden" "Die bereits rechtlich geprüfte Fehlbetragsregel beim Ausscheiden bleibt anwendbar"
      [exitDeficitSource] (exitLoss.unaffectedByIncreaseRule active .onExit),
    result "fehlbetrag-liquidation" "Die gesondert rechtlich geprüfte Fehlbetragsregel der Liquidation bleibt anwendbar"
      [liquidationDeficitSource] (liquidationLoss.unaffectedByIncreaseRule active .inLiquidation)]]

def package : Package := ⟨"partnership-member-contributions","Vertragliche Abweichungen, Beiträge und Stimm-, Gewinn- und Verlustanteile nach §§ 708–710 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipMemberContributionsCases
