import GermanLegalLean.Statutes.BGB.ContinuedCommunityOffsets
import GermanLegalLean.Statutes.BGB.ContinuedCommunityDistributionCases

namespace GermanLegalLean.BGB.ContinuedCommunityOffsetsCases

open FamilySupport ContinuedCommunitySuccession ContinuedCommunitySettlement ContinuedCommunityDistribution ContinuedCommunityOffsets
open ContinuedCommunitySettlementCases (survivor child interest oldPool)
open ContinuedCommunityDistributionCases (pendingDistribution exact surplus)

private def earlier := oldPool.review.death
private def earlierAgreement := earlier.former.agreement.contract.id
def charged : FormerChargedAmount := ⟨.individualDebt ⟨"Schuld A4",earlier.whoDied,"Gläubiger K4"⟩ .yes,
  earlier.whoDied,earlierAgreement,.known 350,.unknown,exact 9000,.yes⟩
private def recovery : EstateCoverage := ⟨earlier.estateId,survivor,"Erbin F9",charged.origin.key,560,.yes,exact 2500,.yes⟩
def offset : DeceasedOffset := ⟨pendingDistribution,charged,recovery⟩
private def entireRecovery : DeceasedOffset := {offset with estate.exactCoverageObtainedOrObtainable := exact 9000}
private def unstatedRecovery : DeceasedOffset := {offset with estate.exhaustedLegalScopeOfCoverageIsKnown := .unknown}
private def tooMuchRecovery : DeceasedOffset := {offset with estate.exactCoverageObtainedOrObtainable := exact 9500}
private def sameIdDifferentCreditor : DeceasedOffset := {offset with
  estate.charge := .debt ⟨"Schuld A4",earlier.whoDied,"Anderer Gläubiger A7"⟩}
private def sameIdButReplacement : DeceasedOffset := {offset with
  estate.charge := .replacement "Schuld A4" "Anderer Rechtsgrund"}
private def wrongEstate : DeceasedOffset := {offset with estate.formerEstate := "Früherer fremder Nachlass"}
private def replaced : FormerChargedAmount := ⟨.replacementOwedToFormerPool "Ersatzposition E8" "Nachgewiesene Ersatzpflicht bei vorangegangener Verwendung" .yes,
  earlier.whoDied,earlierAgreement,.known 355,.unknown,exact 7000,.yes⟩
private def replacedOffset : DeceasedOffset := ⟨pendingDistribution,replaced,⟨earlier.estateId,survivor,"Erbin F9",
  replaced.origin.key,560,.yes,exact 1500,.yes⟩⟩
private def fakeFormerReplacement : DeceasedOffset := {replacedOffset with former.person := survivor}

def remainingChild : ContinuedInterest := ⟨oldPool.continuedPool,"Gemeinsamer Abkömmling R5","Anteil M1",
  .earlierReplacement "Anteil M1" (.known 450) .yes,.yes⟩
def newChild : ContinuedInterest := ⟨oldPool.continuedPool,"Gemeinsame Enkelin S7","Anteil W3",
  .earlierReplacement "Anteil W3" (.known 500) .yes,.yes⟩
private def replacementAtEnd : ContinuedInterest := {newChild with origin := .earlierReplacement newChild.share (.known 520) .yes}
private def exit : DescendantExit := ⟨oldPool,interest,.known 470,.yes,.unknown,⟨[interest,remainingChild],.yes⟩⟩
private def declaration : WaiverDeclaration := ⟨child,interest.share,earlier.estateId,"Zuständiges Nachlassgericht","Verzicht J87",
  .known 470,.yes,.yes,.yes⟩
def waiver : WaiverReview := ⟨exit,.declaration declaration,.own .yes,none⟩
private def pay : WaiverPayment := ⟨exact 5000,"Abfindung D8",.known 475,child,oldPool.continuedPool,.yes,.yes,.unknown⟩
def compensated : WaiverCompensation := ⟨pendingDistribution,waiver,pay⟩
private def privateCompensation : WaiverCompensation := {compensated with payment.actuallyGrantedFromPreciselyThisPool := .no}
private def noActualPayment : WaiverCompensation := {compensated with payment.whenPaid := ⟨.no,none⟩}
private def foreignPaymentRecipient : WaiverCompensation := {compensated with payment.toWhom := remainingChild.person}
private def nonoperativeWaiver : WaiverCompensation := {compensated with waiver.route := .unknown}
private def notarizedAgreement : CompensationAgreement := ⟨"Abfindungsabrede R7",oldPool.continuedPool,pay.payment,.known 480,
  ⟨[remainingChild],.yes⟩,
  [⟨remainingChild.person,"Abfindungsabrede R7",478,"Notarielle Erklärung B5",.yes⟩],.yes,.yes,.yes,⟨[.includeInPool,.debitDescendants],.yes⟩,.unknown,.unknown⟩
private def limitedNotarialAgreement : CompensationAgreement := {notarizedAgreement with
  permittedVariation := ⟨[.debitDescendants],.yes⟩}
private def unnotarized : CompensationAgreement := {notarizedAgreement with actuallyNotarized := .no}
private def separatelyMissingSignature : CompensationAgreement := {notarizedAgreement with signatures := []}
private def priorAgreementPartyAbsent : CompensationAgreement := {notarizedAgreement with others := ⟨[],.yes⟩}
private def contractLate : CompensationAgreement := {notarizedAgreement with closed := .known 525}
def statutory : RestatedSurplus := ⟨compensated,surplus,.noDeparture .yes,.yes⟩
private def amountUnpriced : RestatedSurplus := {statutory with compensation.payment.amount := ⟨5000,.unknown⟩}
private def partialRestatement : RestatedSurplus := {statutory with plan := .notarialDeparture limitedNotarialAgreement .yes}
private def laterPlanStillOpen : RestatedSurplus := {statutory with plan := .notarialDeparture contractLate .yes}
private def distinctLegalBasis : SeparatelyQualifiedSettlementAgreement :=
  ⟨"Abrede A8",oldPool.continuedPool,pay.payment,⟨[.includeInPool],.yes⟩,"Anwendung der Vorschriften einer konkreten Auseinandersetzungsabrede gesondert bestätigt",.yes⟩
private def laterSeparatePlan : RestatedSurplus := {laterPlanStillOpen with plan := .separatelyReviewedSettlement distinctLegalBasis}
private def unknownAlternative : RestatedSurplus := {statutory with plan := .noDeparture .no}
private def reallocatedByAgreement : RestatedSurplus := {statutory with plan := .notarialDeparture notarizedAgreement .yes}
private def invalidCandidateUnclearFile : RestatedSurplus := {statutory with plan := .notarialDeparture unnotarized .unknown}
private def invalidCandidateCompleteFile : RestatedSurplus := {statutory with plan := .notarialDeparture unnotarized .yes}
private def sameAmountAlreadyAccounted : RestatedSurplus := {statutory with alreadyPaidAmountNotYetInLedger := .no}
private def computedOverhang : RestatedSurplus := {statutory with compensation.payment.amount := exact 30000}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 58000
set_option maxHeartbeats 250000000

theorem different_former_charges_credit_only_the_legally_uncovered_amount :
    offset.applies.established ∧ offset.uncoveredCents = 6500 ∧ (offset.matches surplus).established ∧
    offset.creditHalfCents surplus = 13000 ∧ replacedOffset.applies.established ∧ replacedOffset.uncoveredCents = 5500 ∧
    replacedOffset.creditHalfCents surplus = 11000 ∧
    openGuard fakeFormerReplacement.applies ∧ entireRecovery.applies.established false ∧
    openGuard unstatedRecovery.applies ∧ openGuard wrongEstate.applies ∧ openGuard tooMuchRecovery.quantified ∧
    openGuard sameIdDifferentCreditor.applies ∧ openGuard sameIdButReplacement.applies :=
  by decide

theorem payment_for_the_effective_waiver_reconstructed_and_debited_to_collective_half :
    compensated.applies.established ∧ statutory.statutory.established ∧
    statutory.reconstructedCents = 31501 ∧ statutory.descendantNetHalfCents = 21501 ∧
    privateCompensation.applies.established false ∧ noActualPayment.applies.established false ∧
    foreignPaymentRecipient.applies.established false ∧ openGuard nonoperativeWaiver.applies ∧
    sameAmountAlreadyAccounted.statutory.established false ∧ computedOverhang.statutory.established ∧
    (amountUnpriced.statutoryFor .includeInPool).established ∧ (amountUnpriced.statutoryFor .debitDescendants).established ∧
    openGuard amountUnpriced.amountsReady ∧
    computedOverhang.descendantNetHalfCents = 0 ∧ computedOverhang.uncoveredDebitHalfCents = 3499 :=
  by decide

theorem advance_departure_is_notarial_and_its_rights_extend_to_qualifying_later_member :
    (notarizedAgreement.bound compensated).established ∧
    (notarizedAgreement.followingMember compensated newChild .unknown .unknown).established ∧
    (notarizedAgreement.followingMember compensated remainingChild .unknown .unknown).established false ∧
    (unnotarized.bound compensated).established false ∧
    openGuard (separatelyMissingSignature.bound compensated) ∧ (contractLate.bound compensated).established false ∧
    (priorAgreementPartyAbsent.bound compensated).established false ∧
    openGuard (notarizedAgreement.followingMember compensated replacementAtEnd .unknown .unknown) ∧
    (notarizedAgreement.followingMember compensated replacementAtEnd .unknown .yes).established ∧
    (reallocatedByAgreement.plan.displacement compensated .includeInPool).established ∧ reallocatedByAgreement.statutory.established false ∧
    (partialRestatement.statutoryFor .includeInPool).established ∧ (partialRestatement.statutoryFor .debitDescendants).established false ∧
    openGuard (laterPlanStillOpen.statutoryFor .includeInPool) ∧
    (laterSeparatePlan.statutoryFor .includeInPool).established false ∧ (laterSeparatePlan.statutoryFor .debitDescendants).established ∧
    openGuard unknownAlternative.statutory ∧ openGuard invalidCandidateUnclearFile.statutory ∧
    invalidCandidateCompleteFile.statutory.established :=
  by decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGAN-" ++ id,story,branches,some pendingDistribution.point.atTime,[],[]⟩

def cases : List PackageCase := [
  demo "ERBE-DECKT-TEIL-EINER-FRUEHEREN-EIGENSCHULD" "Der Verstorbene trug die Schuld im früheren Innenverhältnis allein. Von 9.000 Cent sind nachweislich 2.500 Cent durch seine Erbin deckbar."
    (offset.rules surplus),
  demo "ERBE-DECKT-FRUEHERE-SCHULD-VOLL" "Die derzeit noch relevante frühere Belastung wird vollständig durch die rechtlich zuständige Erbin gedeckt."
    (entireRecovery.rules surplus),
  demo "UMFANG-DER-ERBENDECKUNG-OFFEN" "Die frühere Innenlast steht fest. Der abzugsfähige Umfang tatsächlich erlangbarer Deckung bleibt offen."
    (unstatedRecovery.rules surplus ++ sameIdDifferentCreditor.rules surplus),
  demo "ERSATZPFLICHT-DES-VERSTORBENEN-NACH-ERBENDECKUNG" "Der Verstorbene schuldete dem ursprünglichen Gesamtgut konkret 7.000 Cent zum Ersatz. Die Erbin kann nachweislich 1.500 Cent decken."
    (replacedOffset.rules surplus),
  demo "ABFINDUNG-AUS-MASSE-FUER-WIRKSAMEN-VERZICHT" "Das Kind hat wirksam auf seinen Anteil verzichtet und erhielt dafür 5.000 Cent aus dem Gesamtgut. Die Zahlung wurde im vorgelegten Ausgangswert noch nicht hinzugerechnet."
    (statutory.rules ++ amountUnpriced.rules),
  demo "PRIVATE-ZAHLUNG-ODER-ZAHLUNG-NUR-VERSPROCHEN" "In zwei Varianten fehlt die Herkunft aus dem Gesamtgut oder es fehlt die tatsächliche Erbringung der zugesagten Abfindung."
    ({statutory with compensation := privateCompensation}.rules ++ {statutory with compensation := noActualPayment}.rules),
  demo "ABFINDUNG-UEBERHALB-DES-RECHNERISCHEN-ANTEILS" "Eine bestätigte Abfindung von 30.000 Cent übersteigt die unter Einrechnung des Betrags ermittelte Hälfte der Abkömmlinge."
    computedOverhang.rules,
  demo "NOTARIELLE-ABWEICHUNG-UND-SPAETERER-ANTEIL" "Der Überlebende und der weitere Berechtigte schließen vor der Aufhebung die konkret zugeordnete notarielle Abrede. Anschließend tritt eine weitere Person anstelle eines Vorgängers ein."
    (notarizedAgreement.rules compensated newChild ++ reallocatedByAgreement.rules),
  demo "TEILABREDE-AENDERT-NUR-DIE-ANRECHNUNG" "Der wirksame notarielle Vertrag betrifft bei derselben Abfindung allein den Abzug von der Abkömmlingshälfte."
    partialRestatement.rules,
  demo "SPAETERE-ABREDE-MIT-EIGENSTAENDIGEM-RECHTSGRUND" "Ein Vertrag nach Aufhebung wird für dieselbe Abfindung auf eigenständiger Grundlage rechtlich geprüft. In der Vergleichsvariante bleibt sein Rechtsgrund offen."
    (laterPlanStillOpen.rules ++ laterSeparatePlan.rules),
  demo "ABWEICHUNG-OHNE-NOTARIELLE-FORM" "Der gesetzlich vorgesehenen notariellen Form der abweichenden Abrede wurde nachweislich nicht entsprochen."
    (unnotarized.rules compensated newChild ++ invalidCandidateUnclearFile.rules ++ invalidCandidateCompleteFile.rules),
  demo "WIRKSAME-MITWIRKUNG-EINER-PERSON-OFFEN" "Eine weitere vorhandene anteilsberechtigte Person ist festgestellt. Eine im Abschluss wirksame notarielle Erklärung dieser Person bleibt offen."
    (separatelyMissingSignature.rules compensated newChild)]

def package : Package :=
  ⟨"continued-community-offsets","Frühere Belastungen und Abfindung für Anteilsverzicht (§§ 1500–1501 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityOffsetsCases
