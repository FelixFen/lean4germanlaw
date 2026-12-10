import GermanLegalLean.Statutes.BGB.ContinuedCommunityDistribution
import GermanLegalLean.Statutes.BGB.ContinuedCommunitySettlementCases

namespace GermanLegalLean.BGB.ContinuedCommunityDistributionCases

open FamilySupport ContinuedCommunitySuccession ContinuedCommunityJudicial ContinuedCommunitySettlement ContinuedCommunityDistribution
open ContinuedCommunitySettlementCases (survivor child oldPool endContext retained divided interest descendantSide survivorSide pointAt)

def pendingDistribution : Distribution := ⟨retained,pointAt 560⟩
def distributed : Distribution := ⟨divided,pointAt 630⟩
def exact (n : Nat) : MeasuredAmount := ⟨n,.yes⟩

def payable : MassDebt := {
  key := ⟨"Gesamtgutsschuld L6",survivor,"Gläubiger Z9"⟩
  pool := pendingDistribution.subject
  observedAt := 560
  liabilityOfExactlyThisMass := .yes
  outstanding := exact 9000
  alreadyDue := .yes
  contested := .no
  requiredReserve := exact 0
  reserveActuallyHeld := exact 0
  internal := .pool .yes}
private def notMature : MassDebt := {payable with alreadyDue := .no, requiredReserve := exact 2000}
private def contingent : MassDebt := {payable with
  key := ⟨"Streitige Forderung R2",survivor,"Gläubigerin C4"⟩
  contested := .yes
  liabilityOfExactlyThisMass := .unknown
  outstanding := ⟨0,.unknown⟩
  disputedClaimQualifiesForReserve := .yes
  requiredReserve := exact 2000
  reserveActuallyHeld := exact 2000}
private def soleCharge : MassDebt := {payable with internal := .soleSide true .yes}
private def unpaidLedger : DebtLedger := ⟨pendingDistribution,[payable],.yes,exact 3000⟩
private def paidLedger : DebtLedger := ⟨pendingDistribution,[{payable with outstanding := exact 0},contingent],.yes,exact 3000⟩
private def contradictoryPositiveAmount : DebtLedger := {unpaidLedger with
  debts := [{payable with positiveBalanceIndependentOfExactValue := .no}]}
private def pendingExpenseMeasure : DebtLedger := {unpaidLedger with debts := [{payable with outstanding := ⟨9000,.unknown⟩}]}
private def duplicateDebtFile : DebtLedger := {unpaidLedger with debts := [payable,payable]}

def surplus : Surplus := ⟨paidLedger,exact 8500,.owed "Ersatz R5" (exact 20001) .yes,.noneOwed .yes⟩
private def moreUncertain : Surplus := {surplus with descendantReplacement := .unknown}
private def contradictoryZeroAmount : Surplus := {surplus with
  ledger.debts := [{payable with outstanding := exact 0, positiveBalanceIndependentOfExactValue := .yes},contingent]}
private def tooLittleReserved : Surplus := {surplus with
  ledger.debts := [{payable with outstanding := exact 0},{contingent with reserveActuallyHeld := exact 1999}]}
private def actualOffset : ResolvedCredit := ⟨distributed,26501,.yes,.yes⟩
private def fromSurvivor : Reimbursement := ⟨surplus,survivorSide,some actualOffset⟩
private def fromDescendant : Reimbursement :=
  ⟨⟨paidLedger,exact 8500,.noneOwed .yes,.owed "Ersatz R6" (exact 20001) .yes⟩,descendantSide,some actualOffset⟩
private def actualOffsetMissing : Reimbursement := {fromSurvivor with completedOffset := none}

private def dividedInKind : DivisionSubject := ⟨surplus,"Teilbarer Vorrat T8",.movable,.yes,.yes,.yes,.no,.unknown⟩
private def publicSale : DivisionSubject := ⟨surplus,"Unteilbare Maschine Z2",.movable,.yes,.no,.no,.no,.unknown⟩
private def internalSale : DivisionSubject := {publicSale with thirdPartySaleForbidden := .yes}
private def collect : DivisionSubject := {publicSale with
  kind := .receivable
  currentlyCollectible := .yes
  dividesWithoutLossIntoCorrespondingLikeParts := .yes}
private def failedFirst : FailedAttempt := ⟨publicSale.item,.known 540,.yes,.unknown,.unknown⟩
private def failedAgain : FailedAttempt := {failedFirst with wasAt := .known 555}
private def retrySale : RetryForObject := ⟨descendantSide,failedFirst,.known 550,some failedAgain,.yes,.yes,.unknown,.unknown⟩
private def wrongSecondAttempt : RetryForObject := {retrySale with repeated := some {failedAgain with wasAt := .known 545}}
private def alreadyDivided : DivisionSubject := {publicSale with
  available.ledger.distribution := distributed}

private def oldPetition : ActualPetition := ⟨"Antrag J8",child,survivor,"Familiengericht L9","Akte A6",.known 480,.yes,.unknown,.unknown⟩
private def entitlement : PetitionReview := ⟨oldPool,interest,survivor,480,.yes,none,none,none,none⟩
private def court : CourtTerminationDecision := ⟨oldPetition.court,oldPetition.docket,"Beschluss X4",child,oldPetition.application,
  .known 530,.known 550,.yes,.yes,.unknown,.unknown⟩
def judicialEnding : JudicialTerminationReview := ⟨{endContext with effectsAt := .known 550},entitlement,oldPetition,court⟩
private def judicialCase : Distribution :=
  ⟨⟨.courtOrder judicialEnding,.stillUndivided .yes⟩,pointAt 570⟩
private def demandStichtag : CourtCutoffDemand := ⟨descendantSide,.known 560,.yes,.unknown⟩
private def wrongStichtagDemand : CourtCutoffDemand := {demandStichtag with invokedBy := survivorSide}

def liabilityAtSplit : AtDivisionDebt := ⟨distributed,{payable with observedAt := 590}⟩
def secondDebtor : AdditionalDebtor := ⟨liabilityAtSplit,descendantSide,.no⟩
def allocated : AllocatedAsset := ⟨"In Teilung übertragenes Gerät A5",distributed.subject,child,590,.yes⟩
private def noAllocation : AllocatedAsset := {allocated with preciselyThisItemAllocatedToThisParty := .no}
private def insufficient : InsufficiencyReview := ⟨secondDebtor,.insolvencyNotAppropriate,.yes,exact 9000,exact 4500,.known 615,.yes,.unknown⟩
private def invokedSameMark : InsufficiencyReview := {insufficient with exercisedAt := .known 590}
private def laterSecurity : ConsequenceOfDefence := .laterSecurity allocated "Pfand X2" (.known 610) .yes .unknown
private def priorSecurity : ConsequenceOfDefence := .laterSecurity allocated "Pfand X2" (.known 580) .yes .unknown
private def creditorUse : DebtDemand := ⟨payable.key,child,.known 600,exact 4000,.yes,.unknown⟩
private def guarantees : Indemnity := ⟨liabilityAtSplit,survivorSide,descendantSide,exact 3000,some creditorUse⟩
private def claimAtSameMark : Indemnity := {guarantees with
  demand := some {creditorUse with demandedAt := .known 590}}
private def orderedClaimAtSameMark : Indemnity := {guarantees with
  demand := some {creditorUse with demandedAt := .known 590, demandAfterDivisionWithinSameTick := .yes}}
private def protectionWithOpenReceipts : Indemnity := {guarantees with totalValueReceivedByProtectedParty := ⟨3000,.unknown⟩}
private def highClaim : Indemnity := {protectionWithOpenReceipts with demand := some {creditorUse with amount := exact 4800}}
private def specificSole : Indemnity := {guarantees with matter.debt.internal := .soleSide true .yes}
private def incompleteAmountAtSplit : AdditionalDebtor := {secondDebtor with
  matter.debt := {liabilityAtSplit.debt with outstanding := ⟨0,.unknown⟩, positiveBalanceIndependentOfExactValue := .yes}}

private def bguard (r : List (Branch String)) (id : String) : Guard :=
  (r.find? (fun b => b.id == id)).map (·.guard) |>.getD .bottom
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 56000
set_option maxHeartbeats 220000000

theorem debt_priority_contested_reserve_and_liquidation_are_independent :
    (payable.preferred pendingDistribution).established ∧
    (notMature.reserveApplies pendingDistribution).established ∧
    (contingent.reserveApplies pendingDistribution).established ∧ openGuard (contingent.preferred pendingDistribution) ∧
    (bguard (soleCharge.rules pendingDistribution survivorSide) "intern-allein-belastete-seite-kann-zahlung-nicht-verlangen").established ∧
    (bguard (soleCharge.rules pendingDistribution descendantSide) "intern-allein-belastete-seite-kann-zahlung-nicht-verlangen").established false ∧
    unpaidLedger.realization.guard.established ∧ unpaidLedger.cashDeficit = 6000 ∧
    openGuard pendingExpenseMeasure.realization.guard ∧ openGuard duplicateDebtFile.realization.guard ∧
    openGuard contradictoryPositiveAmount.realization.guard :=
  by decide

theorem exact_half_and_only_survivor_remains_liable_after_actual_credit :
    surplus.positive.established ∧ surplus.ledger.reservedCents = 2000 ∧ surplus.halfInHalfCents = 26501 ∧
    openGuard moreUncertain.positive ∧ tooLittleReserved.positive.established false ∧ openGuard contradictoryZeroAmount.positive ∧
    fromSurvivor.creditInHalfCents = 26501 ∧ fromSurvivor.residualInHalfCents = 13501 ∧
    fromSurvivor.remains.established ∧ fromDescendant.applies.established ∧
    fromDescendant.remains.established false ∧ openGuard actualOffsetMissing.remains :=
  by decide

theorem community_division_methods_and_historical_retry_costs :
    (bguard (dividedInKind.rules survivorSide none) "gleichartige-gleiche-teile-durch-los-verteilen").established ∧
    (bguard (publicSale.rules survivorSide none) "verkauf-und-teilung-des-erloeses").established ∧
    (bguard (internalSale.rules survivorSide none) "versteigerung-unter-den-beteiligten").established ∧
    (bguard (collect.rules survivorSide none) "beteiligte-person-kann-gemeinsame-einziehung-verlangen").established ∧
    (bguard (collect.rules survivorSide none) "ueberschuss-in-natur-teilen").established false ∧
    (retrySale.costs publicSale).established ∧ (retrySale.costs alreadyDivided).established ∧
    (wrongSecondAttempt.costs publicSale).established false :=
  by decide

theorem applicant_may_invoke_actual_filing_date_without_moving_judicial_finality :
    (demandStichtag.rule judicialCase).guard.established ∧
    (demandStichtag.rule judicialCase).eventAt = some 480 ∧
    judicialEnding.formal.effectsAt.time = some 550 ∧
    (wrongStichtagDemand.rule judicialCase).guard.established false ∧
    (demandStichtag.rule pendingDistribution).guard.established false :=
  by decide

theorem additional_external_liability_depends_on_historic_balance_and_allocated_item :
    secondDebtor.applies.established ∧
    ({secondDebtor with alreadyLiableAtDivision := .yes}.applies).established false ∧
    incompleteAmountAtSplit.applies.established ∧
    (allocated.within secondDebtor).established ∧ (noAllocation.within secondDebtor).established false ∧
    insufficient.limit.established ∧ (bguard (insufficient.rules (.releaseForExecution allocated)) "konkrete-anschlussfolge-der-begrenzten-haftung").established ∧
    openGuard invokedSameMark.exercised ∧
    {invokedSameMark with exercisedAfterDivisionWithinSameTick := .no}.exercised.established false ∧
    (bguard (insufficient.rules laterSecurity) "konkrete-anschlussfolge-der-begrenzten-haftung").established ∧
    (bguard (insufficient.rules priorSecurity) "konkrete-anschlussfolge-der-begrenzten-haftung").established false :=
  by decide

theorem two_indemnity_limits_and_separate_sole_charge_use_distinct_legal_roles :
    (bguard (distributed.roles survivorSide) "ueberlebendenseite-tritt-an-stelle-des-alleinverwalters").established ∧
    (bguard (distributed.roles descendantSide) "anteilsberechtigte-treten-an-stelle-des-anderen-ehegatten").established ∧
    guarantees.protection.established ∧ guarantees.concreteExcess.established ∧
    openGuard claimAtSameMark.concreteExcess ∧ orderedClaimAtSameMark.concreteExcess.established ∧
    openGuard protectionWithOpenReceipts.concreteExcess ∧ highClaim.concreteExcess.established ∧
    specificSole.protection.established false ∧
    (bguard specificSole.rules "allein-belastete-seite-hat-andere-seite-voll-freizuhalten").established :=
  by decide

private def demo (id story : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"FGVT-" ++ id,story,rules,some retained.lastReview,[],[]⟩

def cases : List PackageCase := [
  demo "INNENLAST-UND-VORRANG-DER-SCHULD" "Von der fälligen, unstreitigen Gesamtgutsschuld trägt der Überlebende nachweislich die alleinige Innenlast."
    (soleCharge.rules pendingDistribution survivorSide),
  demo "NICHT-FAELLIGE-SCHULD-UND-STREITIGE-FORDERUNG" "Für eine bereits bestätigte nicht fällige und eine für die Sicherung ausreichend festgestellte streitige Schuld sind jeweils 2.000 Cent zurückzubehalten."
    (notMature.rules pendingDistribution survivorSide ++ contingent.rules pendingDistribution survivorSide),
  demo "DECKUNGSLUECKE-SECHSTAUSEND-CENT" "Der vollständig belegten fälligen Schuld von 9.000 Cent stehen 3.000 liquide Cent gegenüber."
    [unpaidLedger.realization],
  demo "BEI-OFFENEM-SCHULDBETRAG-FEHLBETRAG-OFFEN" "Die Schuld ist rechtlich zugeordnet, ihr genauer Betrag ist nicht vollständig festgestellt."
    [pendingExpenseMeasure.realization],
  demo "WIDERSTREITENDE-SCHULDRESTBETRAEGE" "Die genaue Zahl eines offenen Schuldrests und der eigenständige Nachweis, ob ein Rest überhaupt besteht, sind widersprüchlich."
    [contradictoryZeroAmount.halves,contradictoryPositiveAmount.realization],
  demo "UEBERSCHUSS-NACH-SICHERUNG-UND-ERSATZPOSITION" "Aus 8.500 Cent Restbestand, 2.000 Cent belegter Sicherung und 20.001 Cent zugeordnetem Ersatz wird der Überschuss berechnet."
    [surplus.halves,moreUncertain.halves],
  demo "ERSATZREST-NACH-WIRKSAMER-ANRECHNUNG" "Bei beiden Seiten wird je eine gleiche Anrechnungslage geprüft. Die gewählte Verteilung ist tatsächlich vollzogen und ein Ersatzrest offen."
    (fromSurvivor.rules ++ fromDescendant.rules),
  demo "TEILUNGSVOLLZUG-FUER-RESTANSPRUCH-OFFEN" "Der Überschuss und die darauf anzurechnende Ersatzforderung sind ermittelt. Die tatsächliche abschließende Verrechnung ist noch nicht belegt."
    actualOffsetMissing.rules,
  demo "NATURALTEILUNG-GLEICHER-TEILE" "Der bezeichnete Gegenstand lässt sich ohne Wertverlust in gleichartige, gleichwertige Teile zerlegen."
    (dividedInKind.rules survivorSide none),
  demo "OEFFENTLICHER-VERKAUF-UND-HISTORISCHE-WIEDERHOLUNG" "Die Maschine ist nicht ohne Wertminderung teilbar. Zwei zulässige Verkaufsversuche blieben erfolglos, der zweite wurde von einem Beteiligten verlangt."
    (publicSale.rules survivorSide (some retrySale)),
  demo "DRITTVERKAUF-AUSGESCHLOSSEN" "Die unteilbare Sache darf nicht an Dritte veräußert werden."
    (internalSale.rules survivorSide none),
  demo "EINZIEHBARE-FORDERUNG-IM-UEBERSCHUSS" "Die konkret im Überschuss enthaltene Forderung kann bereits eingezogen werden."
    (collect.rules survivorSide none),
  demo "ANTRAGSSTICHTAG-WIRD-VON-ERFOLGREICHEM-KIND-VERLANGT" "An Tag 480 stellt das Kind den erfolgreichen Antrag, an Tag 550 wird die Aufhebung rechtskräftig und an Tag 560 verlangt das Kind die Behandlung zum Antragsstichtag."
    [demandStichtag.rule judicialCase,wrongStichtagDemand.rule judicialCase],
  demo "ROLLEN-DER-BEIDEN-SEITEN" "Bei der Auseinandersetzung stehen der Überlebende und das anteilsberechtigte Kind auf den gesetzlich bezeichneten Seiten."
    (distributed.roles survivorSide ++ distributed.roles descendantSide),
  demo "ZUSAETZLICHE-HAFTUNG-NUR-AUS-ZUGEWIESENEN-GEGENSTAENDEN" "Bei der Teilung blieb eine konkret zugeordnete Schuld bestehen. Das prozessbeteiligte Kind haftete persönlich bisher nicht. Das bestimmte Gerät ist ihm zugewiesen."
    (secondDebtor.rules allocated ++ secondDebtor.rules noAllocation),
  demo "DUERFTIGKEIT-EINREDE-UND-VOLLSTRECKUNG" "Der erwiesene Restanspruch von 9.000 Cent übersteigt die zur Deckung verfügbaren 4.500 Cent. Die konkret zugeordnete Einrede wurde geltend gemacht."
    (insufficient.rules (.releaseForExecution allocated) ++ insufficient.rules laterSecurity),
  demo "NUR-EINE-ODER-BEIDE-HAFTUNGSGRENZEN-BEKANNT" "Eine konkrete Inanspruchnahme erreicht 4.000 Cent. Das sind weniger als die halbe Schuld, aber mehr als der zunächst erwiesene Erlangenswert von 3.000 Cent."
    (guarantees.rules ++ protectionWithOpenReceipts.rules),
  demo "INANSPRUCHNAHME-IN-GLEICHER-ZEITMARKE" "Teilung und konkrete Inanspruchnahme liegen in derselben Zeitmarke. Der Nachweis, dass die Inanspruchnahme auf die Teilung folgt, wird variiert."
    (claimAtSameMark.rules ++ orderedClaimAtSameMark.rules),
  demo "INNEN-ALLEINLAST-SCHUETZT-GEGENUEBER-GLAEUBIGER" "Die im Teilungszeitpunkt noch offene Schuld entfällt im Innenverhältnis allein auf den Überlebenden."
    specificSole.rules]

def package : Package :=
  ⟨"continued-community-distribution","Abrechnungs- und Haftungsregeln bei Auseinandersetzung der fortgesetzten Gütergemeinschaft (§ 1498 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityDistributionCases
