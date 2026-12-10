import GermanLegalLean.Statutes.BGB.ContinuedCommunityCharges
import GermanLegalLean.Statutes.BGB.ContinuedCommunityDistributionCases

namespace GermanLegalLean.BGB.ContinuedCommunityChargesCases

open FamilySupport ContinuedCommunityCharges ContinuedCommunityDistribution ContinuedCommunitySettlement
open ContinuedCommunitySettlementCases (survivor child interest oldPool survivorSide)
open ContinuedCommunityDistributionCases (pendingDistribution exact payable)

private def entryDebt : EntryDebtAssessment :=
  ⟨payable.key,oldPool.review.death.former.agreement.contract.id,410,.yes,.no,.unknown⟩
private def priorOutsidePool : SurvivorDebtCharge := ⟨pendingDistribution,payable,.entry entryDebt⟩
private def priorInward : SurvivorDebtCharge := {priorOutsidePool with origin := .entry {entryDebt with
  formerMatrimonialPoolLiableToCreditor := .yes, formerSoleInternalBurdenOfSurvivor := .yes}}
private def bothAlternativesRefuted : SurvivorDebtCharge := {priorOutsidePool with origin := .entry {entryDebt with
  formerMatrimonialPoolLiableToCreditor := .yes, formerSoleInternalBurdenOfSurvivor := .no}}
private def wrongEntryDate : SurvivorDebtCharge := {priorOutsidePool with origin := .entry {entryDebt with onEntry := 411}}
private def laterDebt : LaterDebtAssessment :=
  ⟨payable.key,.known 475,entryDebt.priorAgreement,survivor,"Frühere Innenlast für konkret beurteilte Sondergutsverbindlichkeit",.unknown,.yes⟩
private def laterCharge : SurvivorDebtCharge := ⟨pendingDistribution,payable,.afterEntry laterDebt⟩
private def laterNoHypotheticalCharge : SurvivorDebtCharge := {laterCharge with origin := .afterEntry {laterDebt with
  legallyAssignedAsSoleBurdenInThisCounterfactual := .no}}
private def sameDayUncertain : SurvivorDebtCharge := {laterCharge with origin := .afterEntry {laterDebt with arose := .known 410}}
private def sameDayAfter : SurvivorDebtCharge := {laterCharge with origin := .afterEntry {laterDebt with
  arose := .known 410, aroseAfterEntryWithinSameTick := .yes}}
private def retroactiveCharge : SurvivorDebtCharge := {laterCharge with origin := .afterEntry {laterDebt with arose := .known 400}}

private def promisedParent : EndowmentCharge :=
  ⟨pendingDistribution,"Ausstattung T2",survivor,child,.promised (.known 475) .yes,.yes,.participating interest,475,.yes,
    exact 12000,exact 9000,.unknown⟩
private def givenParent : EndowmentCharge := {promisedParent with conferral := .given (.known 475) .yes}
private def limitOpen : EndowmentCharge := {promisedParent with properLevel := ⟨9000,.unknown⟩}
private def excessNotYetMeasured : EndowmentCharge := {limitOpen with independentlyEstablishedAmountWasExcessive := .yes}
private def disputedExcess : EndowmentCharge := {promisedParent with independentlyEstablishedAmountWasExcessive := .no}
private def noExcess : EndowmentCharge := {promisedParent with properLevel := exact 12000}
private def otherChild := "Nicht anteilsberechtigter Abkömmling M4"
private def givenNonparticipant : EndowmentCharge := {givenParent with
  recipient := otherChild
  participation := .outsideParticipation otherChild .yes .no
  properLevel := ⟨0,.unknown⟩}
private def mismatchedParticipant : EndowmentCharge := {givenNonparticipant with participation := .participating interest}
private def nonparticipantAmountOpen : EndowmentCharge := {givenNonparticipant with value := ⟨12000,.unknown⟩}
private def statusOpen : EndowmentCharge := {givenNonparticipant with participation := .outsideParticipation otherChild .yes .unknown}
private def noConferral : EndowmentCharge := {givenNonparticipant with conferral := .unknown}
private def notAnEndowment : EndowmentCharge := {givenNonparticipant with legalCharacterOfEndowment := .no}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 56000
set_option maxHeartbeats 210000000

theorem liability_at_entry_uses_either_earlier_nonrecourse_or_sole_inward_charge :
    priorOutsidePool.applies.established ∧ priorInward.applies.established ∧
    bothAlternativesRefuted.applies.established false ∧ openGuard wrongEntryDate.applies ∧
    (priorOutsidePool.inwardBurden.soleTo true entryDebtSource).established :=
  by decide

theorem later_liability_requires_real_time_of_origin_and_confirmed_old_regime_counterfactual :
    laterCharge.applies.established ∧ laterNoHypotheticalCharge.applies.established false ∧
    retroactiveCharge.applies.established false ∧ openGuard sameDayUncertain.applies ∧ sameDayAfter.applies.established :=
  by decide

theorem participating_descendant_only_uses_the_proved_excess_in_both_conferral_routes :
    promisedParent.forParticipant.established ∧ givenParent.forParticipant.established ∧
    promisedParent.excess = 3000 ∧ noExcess.forParticipant.established false ∧ openGuard limitOpen.forParticipant ∧
    excessNotYetMeasured.forParticipant.established ∧ openGuard excessNotYetMeasured.amountsKnown ∧ openGuard disputedExcess.forParticipant ∧
    promisedParent.forNonparticipant.established false :=
  by decide

theorem nonparticipation_is_specific_and_uses_the_full_proved_endowment :
    givenNonparticipant.forNonparticipant.established ∧ givenNonparticipant.forParticipant.established false ∧
    givenNonparticipant.value.cents = 12000 ∧ notAnEndowment.forNonparticipant.established false ∧
    nonparticipantAmountOpen.forNonparticipant.established ∧ openGuard (nonparticipantAmountOpen.value.checked otherEndowmentSource "Menge") ∧
    openGuard mismatchedParticipant.forNonparticipant ∧ openGuard statusOpen.forNonparticipant ∧ openGuard noConferral.forNonparticipant :=
  by decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGLL-" ++ id,story,branches,some pendingDistribution.point.atTime,[],[]⟩

def cases : List PackageCase := [
  demo "EINTRITTSSCHULD-AUSSERHALB-FRUEHERER-GESAMTGUTSHAFTUNG" "Die bei Eintritt dem Überlebenden obliegende Schuld wurde vorher nicht vom ehelichen Gesamtgut gedeckt."
    (priorOutsidePool.rule :: ({payable with internal := priorOutsidePool.inwardBurden}.rules pendingDistribution survivorSide)),
  demo "EINTRITTSSCHULD-TRAEGT-FRUEHERER-INNENLAST" "Das eheliche Gesamtgut haftete. Der Überlebende trug die Schuld im Verhältnis der Ehegatten trotzdem allein."
    [priorInward.rule],
  demo "EINTRITTSSCHULD-OHNE-GESETZLICHE-ALTERNATIVE" "Die frühere Gesamtgutshaftung ist belegt und die alleinige Innenlast des Überlebenden ausdrücklich ausgeschlossen."
    [bothAlternativesRefuted.rule,wrongEntryDate.rule],
  demo "SPAETERE-SCHULD-EIGENLAST-IN-ALTER-GEGENLAGE" "Die neue konkrete Gesamtgutsverbindlichkeit ist später entstanden. Für die Gegenlage im früheren Güterstand würde sie in seiner Person dem Überlebenden allein zur Last fallen."
    [laterCharge.rule,laterNoHypotheticalCharge.rule],
  demo "ENTSTEHUNG-IN-GLEICHER-MARKE-WIE-EINTRITT" "Die Rollenbeurteilung der späteren Schuld steht fest. Innerhalb der geteilten Zeitmarke wird der Nachweis der Reihenfolge variiert."
    [sameDayUncertain.rule,sameDayAfter.rule],
  demo "AUSSTATTUNG-AN-BETEILIGTES-KIND-UEBERSCHREITET-MASS" "Eine Ausstattung von 12.000 Cent wurde versprochen oder gewährt. Für das anteilsberechtigte Kind ist das entsprechende Maß mit 9.000 Cent konkret ermittelt."
    (promisedParent.rules ++ givenParent.rules),
  demo "AUSSTATTUNG-AN-ANTEILSBERECHTIGTES-KIND-GRENZE-OFFEN" "Die Einordnung als Ausstattung ist belegt. Das in dieser Lage der Masse entsprechende Maß bleibt offen."
    (limitOpen.rules ++ excessNotYetMeasured.rules),
  demo "AUSSTATTUNG-AN-NICHT-BETEILIGTEN-ABKOEMMLING" "Eine belegte Ausstattung von 12.000 Cent erhält ein Abkömmling mit ausdrücklich geklärter Nichtberechtigung. Das der Masse entsprechende Maß wird für diesen Zweig nicht benötigt."
    (givenNonparticipant.rules ++ nonparticipantAmountOpen.rules ++ statusOpen.rules)]

def package : Package :=
  ⟨"continued-community-charges","Innenlast des Überlebenden bei Auseinandersetzung (§ 1499 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityChargesCases
