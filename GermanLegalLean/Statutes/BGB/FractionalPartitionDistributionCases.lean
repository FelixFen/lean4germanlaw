import GermanLegalLean.Statutes.BGB.FractionalPartitionDistribution
import GermanLegalLean.Statutes.BGB.FractionalPartitionDemandCases

namespace GermanLegalLean.BGB.FractionalPartitionDistributionCases

open FractionalCommunity FractionalPartitionDemand FractionalPartitionDistribution
open FractionalCommunityCases (club common event regime portions openIssue)
open FractionalPartitionDemandCases (ordinaryDemand ordinaryDissolution)
open Std.Internal (Rat mkRat)

def fractions := regime .shareSize
def plan : NaturalPlan := ⟨common,30,"Aufteilung der konkreten Bauteile",
  [⟨"Teil I", "Ida", mkRat 6 1, 14400⟩, ⟨"Teil K", "Kai", mkRat 2 1, 4800⟩, ⟨"Teil L", "Liv", mkRat 2 1, 4800⟩],
  .found 24000,"EUR-Cent",.yes,.yes,.yes⟩
def badValue : NaturalPlan := {plan with portions := [
  ⟨"Teil I", "Ida", mkRat 6 1, 14400⟩, ⟨"Teil K", "Kai", mkRat 2 1, 800⟩, ⟨"Teil L", "Liv", mkRat 2 1, 8800⟩]}
def valueLoss := {plan with existingOverallValue := .found 26000}
def pairing : EqualPortions := ⟨common,plan.planId,"Teil K","Teil L",30,.yes⟩
def nonePossible : NaturalReview := .impossibility ⟨common,30,"Vollständig geprüfte Verwertungsalternative desselben Rechts",.yes⟩
def vehicleSale : PartitionSale := ⟨common,"Ein einziger rechtlich gebundener Gegenstand",30,.otherThing,.yes,.yes,.yes,none⟩
def standardSale : SaleBasis := ⟨vehicleSale,nonePossible,club,ordinaryDissolution,fractions,portions⟩
def closedToThird := {standardSale with sale := {vehicleSale with saleToThirdPartyPermitted := .no}}
def stillCollectible : CollectionReview := ⟨common,"Forderung F-90",30,.yes,.yes⟩
def saleOfClaim : SaleBasis := {standardSale with sale := {
  vehicleSale with
  asset := stillCollectible.claimId
  kind := .claim
  collectibility := some stillCollectible}}
def cannotCollect := {stillCollectible with currentlyCollectible := .no}
def earlySaleOfClaim : SaleBasis := {saleOfClaim with sale := {saleOfClaim.sale with collectibility := some cannotCollect}}
def saleResult : SaleResult := ⟨vehicleSale.asset,common,event "Veräußerung abgeschlossen" 32,.pledgeProcedure,
  39,.found 30,.yes,.found 20000,"EUR-Cent"⟩
def failed : SaleAttempt := ⟨common,vehicleSale.asset,.pledgeProcedure,event "Versuch 1 misslingt" 23,.yes,.no⟩
def claimAttempt : SaleAttempt := {failed with asset := stillCollectible.claimId}
def failedRepeat : RepeatFailure := {
  previous := failed
  repeated := {failed with completion := event "Versuch 2 misslingt" 30}
  requestedBy := "Ida"
  request := event "Verlangen nach genau diesem zweiten Versuch" 25
  communityAtRequest := {club with asOf := 25}
  thisIsTheRequestedRepeat := .yes
  incurredCosts := .found 5400
  costsOfThisRepetition := .yes
  currency := "EUR-Cent"
}

def equals (n : Nat) (actual : Nat) : Guard := .check s!"Euro-Cent-Betrag {actual}" (actual == n)
def exactRational (n : Nat) (actual : Rat) : Guard := .check s!"Rational berechneter Euro-Cent-Betrag {actual}" (actual == mkRat n 1)

set_option maxRecDepth 25000
set_option maxHeartbeats 100000000

theorem comparable_quantity_total_value_and_exact_shares_are_each_checked :
    (plan.feasible club ordinaryDissolution fractions portions).established ∧
    (badValue.feasible club ordinaryDissolution fractions portions).established false ∧
    (valueLoss.feasible club ordinaryDissolution fractions portions).established false ∧
    (pairing.requiresDraw plan club ordinaryDissolution fractions portions).established ∧
    ({pairing with second := "Teil I"}.requiresDraw plan club ordinaryDissolution fractions portions).established false := by decide +kernel

theorem an_unsuccessful_plan_does_not_create_a_legal_sale_route :
    (standardSale.permits .pledgeProcedure).established ∧
    openIssue ({standardSale with natural := .plan badValue}.permits .pledgeProcedure) ∧
    ({standardSale with natural := .plan plan}.permits .pledgeProcedure).established false ∧
    openIssue ({standardSale with natural := .impossibility ⟨common,29,"Historisch andere Prüfung",.yes⟩}.permits .pledgeProcedure) ∧
    ({standardSale with sale := {vehicleSale with kind := .land}}.permits .compulsoryAuction).established ∧
    (closedToThird.permits .pledgeProcedure).established false ∧ (closedToThird.permits .participantAuction).established := by decide +kernel

theorem proceeds_repeat_authority_and_cost_duty_follow_distinct_events :
    (saleResult.memberProceeds standardSale club portions fractions "Ida" (exactRational 12000)).established ∧
    ({saleResult with procedure := .compulsoryAuction}.memberProceeds standardSale club portions fractions "Ida" (exactRational 12000)).established false ∧
    (failed.mayDemandRepeat ordinaryDemand club ordinaryDissolution standardSale .pledgeProcedure).established ∧
    (failedRepeat.costAmount club ordinaryDissolution (equals 5400)).established ∧
    ({failedRepeat with repeated := {failedRepeat.repeated with succeeded := .yes}}.costDuty club ordinaryDissolution).established false := by decide +kernel

theorem collectible_claim_has_a_joint_collection_route_instead_of_a_renewed_sale :
    (stillCollectible.mayDemandJointCollection ordinaryDemand club ordinaryDissolution).established ∧
    (claimAttempt.mayDemandRepeat ordinaryDemand club ordinaryDissolution saleOfClaim .pledgeProcedure).established false ∧
    (claimAttempt.mayDemandRepeat ordinaryDemand club ordinaryDissolution earlySaleOfClaim .pledgeProcedure).established ∧
    (cannotCollect.mayDemandJointCollection ordinaryDemand club ordinaryDissolution).established false ∧
    openIssue ({stillCollectible with currentlyCollectible := .unknown}.saleAllowedByCollectibility club) := by decide +kernel

theorem limitation_does_not_bar_this_kind_of_claim_at_a_later_reference_time :
    (partitionClaimNoLimitation ordinaryDemand club ordinaryDissolution).established ∧
    (partitionClaimNoLimitation {ordinaryDemand with atTime := 1500} {club with asOf := 1500}
      (regime .dissolution {club with asOf := 1500})).established ∧
    (partitionClaimNoLimitation {ordinaryDemand with participant := "Fremder"} club ordinaryDissolution).established false := by decide +kernel

private def result (id description : String) (sources : List String) (guard : Guard) : Branch String :=
  ⟨id,sources,common.subject,description,guard,none⟩

private def checkCase (id description : String) (time : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,description,findings,some time,[],[]⟩

def cases : List PackageCase := [
  checkCase "752-NATURALTEILUNG-UND-LOS" "Die quotengemäßen Pakete haben Maß und Wert im Verhältnis 6 zu 2 zu 2. Ein zweiter Plan verteilt den Wert trotz gleichen Gesamtwerts auf Kai und Liv ungleich. Das Modell prüft die quotentreue Teilung und das Los für gleiche Teile." 30 [
    result "reale-teilung" "Die konkret geprüfte wertgleiche und quotengemäße Teilung in Natur ist möglich." [naturalSource]
      (plan.feasible club ordinaryDissolution fractions portions),
    result "gleiches-mass-ungleicher-wert" "Dieser Plan wahrt trotz der festgestellten ungleichen Wertquoten die Anteile." [naturalSource]
      (badValue.feasible club ordinaryDissolution fractions portions),
    result "wertminderung" "Der Plan mit festgestellter Wertminderung erfüllt die gesetzlichen Voraussetzungen." [naturalSource]
      (valueLoss.feasible club ordinaryDissolution fractions portions),
    result "los-verteilung" "Die beiden nach Maß und Wert gleichen Teile für Kai und Liv werden per Los verteilt." [drawSource]
      (pairing.requiresDraw plan club ordinaryDissolution fractions portions),
    result "ungleiche-teile" "Das Gesetz verlangt in derselben Weise ein Los für Idas und Kais ungleiche Teile." [drawSource]
      ({pairing with second := "Teil I"}.requiresDraw plan club ordinaryDissolution fractions portions)],
  checkCase "753-VERKAUFSWEGE-UND-ERLOES" "Die Naturalteilung wurde auf einem Teil der Belege vollständig ausgeschlossen. Bei einem anderen Beleg ist erst ein einzelner Plan gescheitert. Die Fälle unterscheiden bewegliche Sache, Grundstück und rechtlich unzulässigen Drittverkauf." 39 [
    result "pfandverkaufsweg" "Der Verkauf dieses Gegenstands richtet sich bei ausgeschlossener Naturalteilung nach dem Pfandverkaufsweg." [saleSource]
      (standardSale.permits .pledgeProcedure),
    result "ein-fehlender-plan-genuegt" "Schon ein einziger gescheiterter Aufteilungsplan eröffnet den Verkaufsweg." [saleSource,naturalSource]
      ({standardSale with natural := .plan badValue}.permits .pledgeProcedure),
    result "bewiesene-naturalteilung" "Der Verkaufsweg wird trotz nachweislich möglicher Teilung in Natur eröffnet." [saleSource,naturalSource]
      ({standardSale with natural := .plan plan}.permits .pledgeProcedure),
    result "grundstuecksversteigerung" "Das nicht teilbare Grundstück wird bei rechtlich zulässiger Drittveräußerung zwangsversteigert." [landSaleSource]
      ({standardSale with sale := {vehicleSale with kind := .land}}.permits .compulsoryAuction),
    result "pfandverkauf-bei-grundstueck" "Nach der Regel für andere Gegenstände kann das Grundstück im gewöhnlichen Pfandverkaufsverfahren veräußert werden." [landSaleSource]
      ({standardSale with sale := {vehicleSale with kind := .land}}.permits .pledgeProcedure),
    result "nur-an-teilhaber" "Das nachgewiesene Drittverkaufsverbot führt zur Versteigerung unter den Teilhabern." [internalSaleSource]
      (closedToThird.permits .participantAuction),
    result "dritter-trotz-verbot" "Der Drittverkauf ist trotz der nachgewiesenen Schranke als Verwertungsweg eröffnet." [internalSaleSource]
      (closedToThird.permits .pledgeProcedure),
    result "erlösanteil" "Von 200 Euro festgestelltem Verteilungserlös fallen bei drei Fünfteln 120 Euro Ida zu." [saleSource]
      (saleResult.memberProceeds standardSale club portions fractions "Ida" (exactRational 12000))],
  checkCase "753-WIEDERHOLUNG-UND-KOSTEN" "Der erste Verkaufsversuch misslingt. Ida verlangt eine neue Veräußerung und diese scheitert ebenfalls. Für den zweiten Versuch sind 54 Euro Kosten belegt." 30 [
    result "wiederholungsrecht" "Ida kann den erneuten gesetzlich zulässigen Verkauf verlangen." [retrySource]
      (failed.mayDemandRepeat ordinaryDemand club ordinaryDissolution standardSale .pledgeProcedure),
    result "erster-versuch-gelingt" "Ida kann die Wiederholung des belegt erfolgreichen ersten Verkaufs verlangen." [retrySource]
      ({failed with succeeded := .yes}.mayDemandRepeat ordinaryDemand club ordinaryDissolution standardSale .pledgeProcedure),
    result "zweiter-misserfolg" "Die gescheiterte Wiederholung begründet bei Ida die Pflicht, die 54 Euro Kosten zu tragen." [retryCostsSource]
      (failedRepeat.costAmount club ordinaryDissolution (equals 5400)),
    result "kosten-trotz-erfolg" "Die Sonderregel greift auch bei einem erfolgreichen zweiten Versuch ein." [retryCostsSource]
      ({failedRepeat with repeated := {failedRepeat.repeated with succeeded := .yes}}.costDuty club ordinaryDissolution)],
  checkCase "754-FORDERUNG-EINZIEHEN-ODER-VERKAUFEN" "Dieselbe gemeinschaftliche Forderung ist erst noch nicht einziehbar. Im Vergleich kann sie inzwischen eingezogen werden. Ein weiterer Fall lässt die Einziehbarkeit offen." 30 [
    result "zulaessiger-verkauf" "Die noch nicht einziehbare Forderung ist nach den belegten weiteren Voraussetzungen als Verkaufsgegenstand zulässig." [claimsSaleSource,saleSource]
      (earlySaleOfClaim.permits .pledgeProcedure),
    result "spaeter-einziehbar" "Nach Beginn der Einziehbarkeit kann Ida den erneuten Verkauf verlangen." [claimsSaleSource,retrySource]
      (claimAttempt.mayDemandRepeat ordinaryDemand club ordinaryDissolution saleOfClaim .pledgeProcedure),
    result "gemeinsame-einziehung" "Ida kann die gemeinschaftliche Einziehung der nun einziehbaren Forderung verlangen." [claimsCollectionSource]
      (stillCollectible.mayDemandJointCollection ordinaryDemand club ordinaryDissolution),
    result "einziehung-verfrueht" "Ida kann die gemeinschaftliche Einziehung auch schon vor belegter Einziehbarkeit verlangen." [claimsCollectionSource]
      (cannotCollect.mayDemandJointCollection ordinaryDemand club ordinaryDissolution),
    result "einziehbarkeit-offen" "Bei ungeklärter Einziehbarkeit ist die besondere Voraussetzung eines Verkaufs bereits belegt." [claimsSaleSource]
      ({stillCollectible with currentlyCollectible := .unknown}.saleAllowedByCollectibility club)],
  checkCase "758-KEINE-VERJAEHRUNG-DER-AUFHEBUNG" "Ida ist im ersten und zum deutlich späteren Prüfzeitpunkt Teilhaberin. Eine andere Person hält keinen Anteil. Beide Personen berufen sich auf den Aufhebungsanspruch." 1500 [
    result "kein-zeitablauf" "Der Aufhebungsanspruch einer Teilhaberin unterliegt auch bei dem späteren Prüfzeitpunkt keiner Verjährung." [noLimitSource]
      (partitionClaimNoLimitation {ordinaryDemand with atTime := 1500} {club with asOf := 1500}
        (regime .dissolution {club with asOf := 1500})),
    result "keine-teilhaberschaft" "Eine fremde Person kann sich ebenso auf den unverjährbaren Aufhebungsanspruch aus dieser Teilhaberschaft stützen." [noLimitSource]
      (partitionClaimNoLimitation {ordinaryDemand with participant := "Fremder"} club ordinaryDissolution)]
]

def package : Package := ⟨"fractional-partition-distribution","Naturalteilung, Verwertung und Verjährung",cases⟩

end GermanLegalLean.BGB.FractionalPartitionDistributionCases
