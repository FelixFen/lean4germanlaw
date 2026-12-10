import GermanLegalLean.Statutes.BGB.PostDivorceAdjustment

namespace GermanLegalLean.BGB.PostDivorceAdjustmentCases

open PostDivorceAdjustment
open PostDivorceCare (ClaimKey Review Child)
open PostDivorceNeed (AmountContext)
open PostDivorceMeasure (LivingNeed Cost)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe A2","Nele Fischer","Amir Lang"⟩
private def caseFile : DivorceRequirements.Case := ⟨spouses,"Scheidung P55","Familiengericht",100,890,.no,.yes⟩
private def parties : ClaimKey := ⟨spouses,caseFile.proceeding,spouses.first,spouses.second,"Unterhaltsumfang U22"⟩
private def request : DivorceRequirements.Petition :=
  ⟨spouses,caseFile.proceeding,"Scheidungsantrag I20",spouses.second,.known 225,.yes,.yes⟩
private def divorce : DivorceRequirements.Decision :=
  ⟨spouses,caseFile.proceeding,caseFile.familyCourt,request.petition,"Scheidung H51",.known 319,.known 350,.yes,.unknown,.unknown⟩
private def assessed (t : Tick := 620) : Review := ⟨parties,caseFile,request,divorce,t,.yes⟩
private def scopeAt (t : Tick) : AmountContext := ⟨parties,t⟩
private def child : Child := ⟨parties,"Gemeinschaftliches Kind R3",.known 200,.yes⟩
private def safeguards (t : Tick) : ChildSafeguards := ⟨scopeAt t,[⟨child,t,.yes,.yes⟩],.yes⟩
private def f (t : Tick) : Factors := ⟨scopeAt t,.yes,.yes,.yes,.yes,.yes⟩
private def measured (t : Tick) : LivingNeed :=
  ⟨⟨scopeAt t,.yes⟩,[⟨scopeAt t,"Konkret vor Herabsetzung bestätigter ehelicher Gesamtbedarf",
    .ordinary "Geprüfte Gesamtposition" .yes,some ⟨scopeAt t,"Konkret vor Herabsetzung bestätigter ehelicher Gesamtbedarf",150000,.yes⟩⟩],
    .yes,.yes,.unknown⟩
private def needAfterChange (t : Tick) : Reduction :=
  ⟨⟨scopeAt t,.monetary,.yes,safeguards t,f t,.yes⟩,measured t,some ⟨scopeAt t,100000,.yes⟩⟩
private def finite (t : Tick) : TimeLimit :=
  ⟨⟨scopeAt t,.duration,.yes,safeguards t,f t,.yes⟩,some ⟨scopeAt t,370,660,.yes⟩⟩
private def combined (t : Tick) : CombinedLimit :=
  ⟨needAfterChange t,finite t,safeguards t,.yes⟩
private def welfareBlocked : Reduction := {needAfterChange 620 with
  assessment.childSafeguards.children := [⟨child,620,.yes,.no⟩]}
private def separatelyGood : CombinedLimit := {combined 620 with
  jointChildSafeguards.children := [⟨child,620,.yes,.no⟩]}
private def onlyStartsInTheFuture : CombinedLimit := {combined 620 with
  limit.cutoff := some ⟨scopeAt 620,630,660,.yes⟩}
private def uncheckedChild : TimeLimit := {finite 620 with
  assessment.childSafeguards.allPotentiallyEntrustedCommonChildrenConsidered := .unknown}
private def moreExpensive : Reduction := {needAfterChange 620 with amount := some ⟨scopeAt 620,152000,.yes⟩}
private def contradictoryChild : Reduction := {needAfterChange 620 with
  assessment.childSafeguards.children := [⟨child,620,.yes,.yes⟩,⟨child,620,.yes,.no⟩]}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 35000
set_option maxHeartbeats 250000000

theorem reduction_requires_considered_factors_safeguarded_children_and_proved_reasonable_amount :
    ((needAfterChange 620).established (assessed 620)).established ∧
    (needAfterChange 620).adjustedCents (assessed 620) = some 100000 ∧
    (welfareBlocked.established (assessed 620)).established false ∧ disputed (contradictoryChild.established (assessed 620)) ∧
    disputed (moreExpensive.measured (assessed 620)) ∧
    (({needAfterChange 620 with amount := none} : Reduction).established (assessed 620)).established ∧
    openGuard (({needAfterChange 620 with amount := none} : Reduction).measured (assessed 620)) ∧
    openGuard (({needAfterChange 620 with assessment.maritalFactors.householdArrangementInMarriageConsidered := .unknown} :
      Reduction).established (assessed 620)) :=
  by decide

theorem the_time_limit_is_independently_justified_and_has_explicit_time_effects :
    ((finite 620).established (assessed 620)).established ∧ ((finite 620).lapsed (assessed 620)).established false ∧
    ((finite 660).lapsed (assessed 660)).established ∧ ((finite 677).lapsed (assessed 677)).established ∧
    openGuard (uncheckedChild.established (assessed 620)) ∧
    (({finite 620 with cutoff := none} : TimeLimit).established (assessed 620)).established ∧
    openGuard (({finite 620 with cutoff := none} : TimeLimit).lapsed (assessed 620)) :=
  by decide

theorem combined_reduction_is_timed_and_child_welfare_is_checked_for_the_combination :
    ((combined 620).applies (assessed 620)).established ∧ (combined 620).extentCents (assessed 620) = some 100000 ∧
    (combined 680).extentCents (assessed 680) = some 0 ∧
    (separatelyGood.reduction.established (assessed 620)).established ∧
    (separatelyGood.limit.established (assessed 620)).established ∧
    (separatelyGood.applies (assessed 620)).established false ∧
    separatelyGood.extentCents (assessed 620) = none ∧
    disputed (onlyStartsInTheFuture.limit.measured (assessed 620)) ∧
    onlyStartsInTheFuture.extentCents (assessed 620) = none :=
  by decide

private def demo (name story : String) (results : List (Branch String)) (t : Tick := 620) : PackageCase :=
  ⟨"HERAB-" ++ name,story,results,some t,[],[]⟩

def cases : List PackageCase := [
  demo "ANGEMESSENER-BEDARF-UND-KINDESBELANGE" "Bei konkret bestätigtem Bedarf nach ehelichen Verhältnissen von 150.000 Cent rechtfertigt Billigkeit eine Herabsetzung auf den angemessenen Bedarf von 100.000 Cent. Ungewahrte oder widersprüchlich beurteilte Kindesbelange und eine widersprechende Betragsbewertung werden angezeigt."
    ((needAfterChange 620).rules (assessed 620) ++ welfareBlocked.rules (assessed 620) ++
      moreExpensive.rules (assessed 620) ++ contradictoryChild.rules (assessed 620)),
  demo "ZEITLICHE-BEGRENZUNG-VOR-GRENZE" "Die eigenständig geprüfte Befristung mit bestätigtem Ende 660 lässt den betrachteten früheren Unterhaltszeitraum 620 noch zu. Offene Prüfung weiterer Kindesbelange bleibt sichtbar."
    ((finite 620).rules (assessed 620) ++ uncheckedChild.rules (assessed 620)),
  demo "ZEITLICHE-BEGRENZUNG-AB-RECHTLICHEM-ENDE" "Am rechtlich festgestellten ersten nicht mehr erfassten Zeitpunkt 660 ist der maßgebliche Anspruchsteil nach dem zeitlichen Zusammenwirken der beiden Voraussetzungen beendet."
    ((finite 660).rules (assessed 660) ++ [(combined 660).rule (assessed 660)]) 660,
  demo "VERBINDUNG-NUR-BEI-GEMEINSAM-GEPRUEFTER-WIRKUNG" "Vor Fristablauf bleibt nach zulässiger Kombination der herabgesetzte Bedarf. Die beiden Einzelmaßnahmen können in einer Vergleichsakte gestützt sein, während die gewahrten Kindesbelange ihrer gemeinsamen Anwendung entgegenstehen."
    ([(combined 620).rule (assessed 620),separatelyGood.rule (assessed 620)] ++
      onlyStartsInTheFuture.limit.rules (assessed 620) ++ [onlyStartsInTheFuture.rule (assessed 620)])]

def package : Package := ⟨"post-divorce-adjustment","Herabsetzung und Befristung des Unterhalts nach § 1578b BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceAdjustmentCases
