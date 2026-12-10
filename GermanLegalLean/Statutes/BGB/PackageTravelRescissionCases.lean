import GermanLegalLean.Statutes.BGB.PackageTravelRescission
import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChangesCases

namespace GermanLegalLean.BGB.PackageTravelRescissionCases

open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick event rider openIssue)
open PackageTravelUnilateralChangesCases (day expedition booking schedule delivery)
open PackageTravelRescission
open PackageTravelChangeEvidence (Booking Schedule)
open Obligations (Datum)

def travellerExit : ExitNotice :=
  ⟨delivery "Rücktritt Reisender R9" expedition.traveller rider.organiser (8 * day) (9 * day),.yes,.unknown⟩
def organiserAt (when : Nat) : ExitNotice :=
  ⟨delivery "Rücktritt Veranstalter V8" rider.organiser expedition.traveller (when - 60) when,.yes,.unknown⟩
def noException : TravellerExceptionFile := .absent .yes
def strike : ExtraordinaryCircumstances :=
  ⟨rider.id,expedition.traveller,event "Zugeordnete außergewöhnliche Umstände" (6 * day),.yes,.yes⟩
def affected : TravellerException :=
  ⟨strike,travellerExit.declaration.issued.name,.found .immediateVicinity,.no,.yes,.yes⟩
def closedWith (x : TravellerException) : TravellerExceptionFile := .recorded x .yes

def tariff : AgreedFlatRate :=
  ⟨rider.id,travellerExit.declaration.issued.name,"Rücktrittspauschale Stufe 3",.found 8000,.yes,.yes,.yes,.yes,.yes⟩
def individual : IndividualCompensation :=
  ⟨rider.id,travellerExit.declaration.issued.name,.yes,.found 11000,.found 4000,.yes⟩
def demand : CompensationDemand := ⟨
  delivery "Konkret verlangte Entschädigung D3" rider.organiser expedition.traveller (9 * day + 120) (9 * day + 180),
  travellerExit.declaration.issued.name,.found 43000,.yes⟩
def query : CompensationRequest :=
  ⟨delivery "Begründungsverlangen E1" expedition.traveller rider.organiser (10 * day) (10 * day + 30),
    travellerExit.declaration.issued.name,demand.notice.issued.name,.yes⟩

def minimum : MinimumParticipation :=
  ⟨rider.id,.found 10,.found 9,.yes,.found (tick (34 * day)),.yes,.found .longerThanSix,.found (tick (28 * day)),.yes⟩
def byMinimum (m : MinimumParticipation) : OrganiserGrounds := ⟨.found m,.no,.unknown,.yes⟩
def blocked : OrganiserObstacle := ⟨
  {strike with invokingParty := rider.organiser},event "Veranstalter erfährt vom Hindernis" (6 * day + 30),.yes,.yes,.yes,.unknown⟩
def laterObstacle : OrganiserObstacle :=
  {blocked with circumstances.circumstance := event "Hindernis wird erst nach dem Rücktritt tatsächlich wirksam" (8 * day)}
def byObstacle (o : OrganiserObstacle) : OrganiserGrounds := ⟨.unknown,.yes,.found o,.no⟩

def refund : RefundAccount := ⟨rider.id,travellerExit.declaration.issued.name,.found 15000,.yes⟩
def fullRefund : RefundPayment := ⟨rider.id,refund.withdrawal,expedition.traveller,event "Erstattung geleistet" (12 * day),
  .found 15000,.found (tick (23 * day)),.yes,.yes,.unknown⟩
def paidToOther : RefundPayment := {fullRefund with actualRecipient := "Dritter N8"}

set_option maxRecDepth 4096
set_option maxHeartbeats 30000000

theorem traveller_may_withdraw_without_a_reason_only_before_departure :
    (travellerMayWithdraw booking schedule {expedition with asOf := tick (35 * day - 1)}).established ∧
    (travellerMayWithdraw booking schedule {expedition with asOf := tick (35 * day)}).established false ∧
    (travellerExit.travellerExercised booking schedule expedition).established ∧
    (travellerExit.travellerPriceLost booking schedule expedition).established ∧
    ({travellerExit with
      declaration := delivery "Rücktritt zur Abfahrt" expedition.traveller rider.organiser (34 * day) (35 * day)
     }.travellerExercised booking schedule expedition).established false ∧
    ({travellerExit with
      declaration := delivery "Schreiben vor Vertrag" expedition.traveller rider.organiser 190 (9 * day)
     }.travellerExercised booking schedule expedition).established false := by decide

theorem extraordinary_events_are_a_defence_for_material_transport_or_trip_impairment_with_exact_scope :
    (travellerExit.compensationMayBeDemanded noException booking schedule expedition).established ∧
    (travellerExit.noCompensation (closedWith affected) booking schedule expedition).established ∧
    (travellerExit.compensationMayBeDemanded (closedWith affected) booking schedule expedition).established false ∧
    (travellerExit.noCompensation (closedWith {affected with
      materiallyAffectsPackageTravel := .yes
      materiallyAffectsPassengerTransportToDestination := .no}) booking schedule expedition).established ∧
    (travellerExit.compensationMayBeDemanded (closedWith {affected with placeOfOccurrence := .found .elsewhere})
      booking schedule expedition).established ∧
    (travellerExit.compensationMayBeDemanded
      (closedWith {affected with circumstance.effectsUnavoidableEvenWithAllReasonablePrecautions := .no})
      booking schedule expedition).established ∧
    openIssue (travellerExit.compensationMayBeDemanded .unknown booking schedule expedition) := by decide

theorem different_statutory_compensation_methods_produce_checked_amounts_and_explanation_is_a_duty :
    (CompensationMethod.flat tariff).amountCents travellerExit noException booking schedule expedition = some 8000 ∧
    (CompensationMethod.flat {tariff with timeFromNoticeToDepartureDeterminesRate := .no}).amountCents
      travellerExit noException booking schedule expedition = none ∧
    (CompensationMethod.flat {tariff with reasonablyExpectedSavingsReflected := .no}).amountCents
      travellerExit noException booking schedule expedition = none ∧
    (CompensationMethod.flat {tariff with reasonablyExpectedOtherEarningsReflected := .no}).amountCents
      travellerExit noException booking schedule expedition = none ∧
    (CompensationMethod.individual individual).amountCents travellerExit noException booking schedule expedition = some 43000 ∧
    (CompensationMethod.individual individual).amountCents travellerExit (closedWith affected) booking schedule expedition = none ∧
    openIssue ((CompensationMethod.individual {individual with actualOtherEarnings := .unknown}).calculated
      travellerExit noException booking schedule expedition) ∧
    (query.explanationOwed travellerExit demand booking schedule expedition).established ∧
    ({query with asksForReasoningOfTheAmount := .no}.explanationOwed
      travellerExit demand booking schedule expedition).established false := by decide

theorem duty_to_explain_a_demanded_amount_does_not_require_established_material_liability :
    openIssue (travellerExit.compensationMayBeDemanded .unknown booking schedule expedition) ∧
    (travellerExit.compensationMayBeDemanded (closedWith affected) booking schedule expedition).established false ∧
    (query.explanationOwed travellerExit demand booking schedule expedition).established ∧
    (query.explanationOwed travellerExit
      {demand with expresslyDemandsCompensationForThisWithdrawal := .no} booking schedule expedition).established false ∧
    ({query with concerningDemand := "Andere konkrete Forderung"}.explanationOwed travellerExit demand
      booking schedule expedition).established false := by decide

theorem individually_assessed_compensation_cannot_exceed_the_agreed_price
    (a : IndividualCompensation) (n : ExitNotice) (x : TravellerExceptionFile) (b : Booking) (s : Schedule)
    (t : PackageTravelContracts.Trip) (price due : Nat) (original : b.priceValue = some price)
    (computed : (CompensationMethod.individual a).amountCents n x b s t = some due) : due ≤ price := by
  unfold CompensationMethod.amountCents at computed
  split at computed
  · simp at computed
  · cases savings : a.actualSavings with
    | found saved =>
      cases earnings : a.actualOtherEarnings with
      | found earned =>
        simp [original,savings,earnings,Datum.value?] at computed
        rw [← computed]
        exact Nat.le_trans (Nat.sub_le (price - saved) earned) (Nat.sub_le price saved)
      | unknown => simp [original,savings,earnings,Datum.value?] at computed
      | disputed => simp [original,savings,earnings,Datum.value?] at computed
    | unknown => simp [original,savings,Datum.value?] at computed
    | disputed => simp [original,savings,Datum.value?] at computed

theorem organiser_minimum_respects_count_contract_and_each_statutory_boundary :
    ((organiserAt (15 * day)).organiserExercised (byMinimum minimum) booking schedule expedition).established ∧
    ((organiserAt (15 * day + 1)).organiserExercised (byMinimum minimum) booking schedule expedition).established false ∧
    ((organiserAt (15 * day)).organiserExercised (byMinimum {minimum with participantsAtWithdrawal := .found 10})
      booking schedule expedition).established false ∧
    ((organiserAt (15 * day)).organiserExercised (byMinimum {minimum with latestContractualDeclaration := .found (tick (15 * day - 1))})
      booking schedule expedition).established false ∧
    ((organiserAt (28 * day)).organiserExercised (byMinimum {minimum with duration := .found .fromTwoThroughSix})
      booking schedule expedition).established ∧
    ((organiserAt (28 * day + 1)).organiserExercised (byMinimum {minimum with duration := .found .fromTwoThroughSix})
      booking schedule expedition).established false ∧
    ((organiserAt (33 * day)).organiserExercised (byMinimum {minimum with duration := .found .underTwo})
      booking schedule expedition).established ∧
    ((organiserAt (33 * day + 1)).organiserExercised (byMinimum {minimum with duration := .found .underTwo})
      booking schedule expedition).established false ∧
    openIssue ((organiserAt (15 * day)).organiserExercised
      (byMinimum {minimum with participantsAtWithdrawal := .unknown}) booking schedule expedition) := by decide

theorem organiser_obstacle_requires_prevention_promptness_and_correct_party :
    ((organiserAt (7 * day)).organiserExercised (byObstacle blocked) booking schedule expedition).established ∧
    ((organiserAt (7 * day)).organiserPriceLost (byObstacle blocked) booking schedule expedition).established ∧
    ((organiserAt (7 * day)).organiserExercised
      (byObstacle {blocked with preventsThisOrganiserFromPerformingThisContract := .no}) booking schedule expedition).established false ∧
    ((organiserAt (7 * day)).organiserExercised
      (byObstacle {blocked with withdrawalLegallyPromptAfterKnowledge := .no}) booking schedule expedition).established false ∧
    ((organiserAt (7 * day)).organiserExercised
      (byObstacle {blocked with circumstances.invokingParty := expedition.traveller}) booking schedule expedition).established false ∧
    openIssue ((organiserAt (7 * day)).organiserExercised (byObstacle laterObstacle) booking schedule expedition) ∧
    ((organiserAt (7 * day)).organiserExercised
      (byObstacle {laterObstacle with laterObstacleLegallyEstablishedByForecastAtWithdrawal := .yes})
      booking schedule {expedition with asOf := tick (7 * day + 1)}).established ∧
    ((organiserAt (35 * day)).organiserExercised (byObstacle blocked) booking schedule expedition).established false := by decide

theorem separate_refund_duty_requires_promptness_as_well_as_the_outer_time_limit :
    (travellerExit.travellerRefundOwed refund booking schedule expedition).established ∧
    (fullRefund.travellerRefundTimely refund travellerExit booking schedule expedition).established ∧
    ({fullRefund with paid := event "Zahlung genau am letzten Tag" (23 * day)}.travellerRefundTimely
      refund travellerExit booking schedule expedition).established ∧
    ({fullRefund with paid := event "Zu späte Erstattung" (23 * day + 1)}.travellerRefundTimely
      refund travellerExit booking schedule expedition).established false ∧
    ({fullRefund with legallyPrompt := .no}.travellerRefundTimely refund travellerExit booking schedule expedition).established false ∧
    ({fullRefund with totalCents := .found 14999}.travellerRefundTimely refund travellerExit booking schedule expedition).established false ∧
    openIssue (paidToOther.travellerRefundTimely refund travellerExit booking schedule expedition) ∧
    ({paidToOther with paymentToOtherPersonDischargesThisTravelClaim := .no}.travellerRefundTimely
      refund travellerExit booking schedule expedition).established false ∧
    ({paidToOther with paymentToOtherPersonDischargesThisTravelClaim := .yes}.travellerRefundTimely
      refund travellerExit booking schedule expedition).established ∧
    openIssue (travellerExit.travellerRefundOwed {refund with legallyOwedBecauseOfThatWithdrawal := .unknown}
      booking schedule expedition) := by decide

private def travellerCase (id description : String) (n : ExitNotice) (x : TravellerExceptionFile)
    (m : CompensationMethod := .individual individual) : PackageCase := caseFor expedition id description [
  finding expedition "traveller-withdrew-before-departure" [travellerSource]
    "Der Reisende hat rechtzeitig vor Reisebeginn von seinem Rücktrittsrecht Gebrauch gemacht."
    (n.travellerExercised booking schedule expedition),
  finding expedition "organiser-loses-agreed-price-after-traveller-withdrawal" [lossSource]
    "Der Veranstalter verliert den Anspruch auf den vereinbarten Reisepreis." (n.travellerPriceLost booking schedule expedition),
  finding expedition "organiser-may-demand-compensation" [compensationSource,exceptionSource]
    "Der Veranstalter darf dem Grunde nach eine angemessene Entschädigung verlangen."
    (n.compensationMayBeDemanded x booking schedule expedition),
  finding expedition "extraordinary-circumstances-block-compensation" [exceptionSource,extraordinarySource]
    "Qualifizierte außergewöhnliche Umstände schließen eine Entschädigung des Veranstalters aus."
    (n.noCompensation x booking schedule expedition),
  finding expedition "compensation-computed" [lumpSource,timeFactorSource,savingsFactorSource,alternativeFactorSource,individualSource]
    ((m.amountCents n x booking schedule expedition).elim "Die Höhe der verlangbaren rechtlichen Entschädigung ist beziffert."
      (fun cents => s!"Die ermittelte Entschädigung beträgt {cents} Cent.")) (m.calculated n x booking schedule expedition),
  finding expedition "organiser-must-explain-compensation-on-request" [explanationSource]
    "Der Veranstalter muss auf das zugeordnete Verlangen die Höhe der Entschädigung begründen."
    (query.explanationOwed n demand booking schedule expedition)]

private def organiserCase (id description : String) (n : ExitNotice) (g : OrganiserGrounds) : PackageCase :=
  caseFor expedition id description [
    finding expedition "organiser-validly-withdrew" [organiserSource,minimumSource,longerSource,mediumSource,shorterSource,obstacleSource]
      "Der Veranstalter hat vor Reisebeginn einen gesetzlichen Rücktrittsgrund fristgerecht ausgeübt."
      (n.organiserExercised g booking schedule expedition),
    finding expedition "organiser-loses-agreed-price-after-own-withdrawal" [organiserLossSource]
      "Nach seinem wirksamen Rücktritt verliert der Veranstalter den Anspruch auf den vereinbarten Reisepreis."
      (n.organiserPriceLost g booking schedule expedition)]

private def refundCase (id description : String) (a : RefundAccount) (p : RefundPayment) : PackageCase :=
  caseFor expedition id description [
    finding expedition "organiser-owes-identified-refund" [repaymentSource]
      "Infolge des belegten wirksamen Rücktritts ist der Reisepreis in dem rechtlich festgestellten Umfang zu erstatten."
      (travellerExit.travellerRefundOwed a booking schedule expedition),
    finding expedition "organiser-performs-refund-promptly-and-within-fourteen-days" [repaymentSource]
      "Der gesamte geschuldete Reisepreis wurde unverzüglich und innerhalb der gesetzlichen Höchstfrist zurückgezahlt."
      (p.travellerRefundTimely a travellerExit booking schedule expedition)]

def cases : List PackageCase := [
  travellerCase "651h-FREIER-RUECKTRITT-EINZELBETRAG" "Nach wirksamem Rücktritt errechnen sich 430 Euro aus 580 Euro Reisepreis abzüglich ersparter Aufwendungen und Erwerbs."
    travellerExit noException,
  travellerCase "651h-WIRKSAME-PAUSCHALE" "Die rechtlich angemessene Pauschale berücksichtigt Zeitraum, erwartete Ersparnis und erwarteten Erwerb."
    travellerExit noException (.flat tariff),
  travellerCase "651h-PAUSCHALE-OHNE-ERWARTETEN-ERWERB" "Die sonst geregelte Entschädigungspauschale verfehlt einen der gesetzlich genannten Faktoren."
    travellerExit noException (.flat {tariff with reasonablyExpectedOtherEarningsReflected := .no}),
  travellerCase "651h-HINDERNIS-NAHE-REISEZIEL" "Außergewöhnliche nicht beherrschbare Umstände in unmittelbarer Nähe beeinträchtigen die Beförderung erheblich."
    travellerExit (closedWith affected),
  travellerCase "651h-HINDERNIS-FERN-DES-REISEZIELS" "Umstände liegen nach der Feststellung weder am Bestimmungsort noch in unmittelbarer Nähe."
    travellerExit (closedWith {affected with placeOfOccurrence := .found .elsewhere}),
  travellerCase "651h-HINDERNIS-UND-PROGNOSE-OFFEN" "Die Sachlage zu den außergewöhnlichen Umständen bleibt offen."
    travellerExit .unknown,
  travellerCase "651h-REISENDENRUECKTRITT-ZU-REISEBEGINN" "Die Erklärung erreicht den Veranstalter erst zum Reisebeginn."
    {travellerExit with declaration := delivery "Erklärung im Abfahrtsmoment" expedition.traveller rider.organiser (34 * day) (35 * day)} noException,
  organiserCase "651h-MINDESTBELEGUNG-20-TAGE-GENAU" "Bei einer Reisedauer über sechs Tagen ist die Anmeldung unter der Mindestzahl und der Zugang genau am Zwanzigtage-Stichtag."
    (organiserAt (15 * day)) (byMinimum minimum),
  organiserCase "651h-MINDESTBELEGUNG-20-TAGE-ZU-SPAET" "Bei einer Reisedauer über sechs Tagen geht der Rücktritt erst nach der gesetzlichen Grenze zu."
    (organiserAt (15 * day + 1)) (byMinimum minimum),
  organiserCase "651h-TEILNEHMERZAHL-GENAU-MINDESTZAHL" "Die Zahl der angemeldeten Personen erreicht die vertragliche Mindestzahl."
    (organiserAt (15 * day)) (byMinimum {minimum with participantsAtWithdrawal := .found 10}),
  organiserCase "651h-MINDESTBELEGUNG-7-TAGE-GENAU" "Die Reise dauert zwei bis sechs Tage und der Zugang liegt am Siebentage-Stichtag."
    (organiserAt (28 * day)) (byMinimum {minimum with duration := .found .fromTwoThroughSix}),
  organiserCase "651h-MINDESTBELEGUNG-48-STUNDEN-GENAU" "Die Reise dauert weniger als zwei Tage und der Zugang erfolgt genau 48 Stunden vor Beginn."
    (organiserAt (33 * day)) (byMinimum {minimum with duration := .found .underTwo}),
  organiserCase "651h-MINDESTBELEGUNG-48-STUNDEN-ZU-SPAET" "Die Unterrichtung bleibt einen Moment hinter der gesetzlichen 48-Stunden-Grenze zurück."
    (organiserAt (33 * day + 1)) (byMinimum {minimum with duration := .found .underTwo}),
  organiserCase "651h-VERTRAGSFRIST-FRUEHER-ALS-GESETZLICHE" "Die vertragliche Grenze ist früher abgelaufen als die gesetzliche Höchstgrenze."
    (organiserAt (15 * day)) (byMinimum {minimum with latestContractualDeclaration := .found (tick (15 * day - 1))}),
  organiserCase "651h-VERANSTALTER-AN-ERFUELLUNG-GEHINDERT" "Unvermeidbare außergewöhnliche Umstände hindern den Veranstalter an der Vertragserfüllung. Er erklärt rechtlich unverzüglich den Rücktritt."
    (organiserAt (7 * day)) (byObstacle blocked),
  organiserCase "651h-VERANSTALTER-ERKLAERT-NICHT-UNVERZUEGLICH" "Der Erfüllung steht dasselbe Hindernis entgegen. Die Erklärung ist rechtlich verspätet."
    (organiserAt (7 * day)) (byObstacle {blocked with withdrawalLegallyPromptAfterKnowledge := .no}),
  organiserCase "651h-SPAETERES-HINDERNIS-PROGNOSE-OFFEN" "Das Leistungshindernis tritt erst nach dem Rücktritt ein. Seine Relevanz für die Prognose bleibt offen."
    (organiserAt (7 * day)) (byObstacle laterObstacle),
  refundCase "651h-RECHTZEITIGE-VOLLSTAENDIGE-RUECKERSTATTUNG" "Die nach Rücktritt geschuldete Zahlung erfolgt unverzüglich in voller Höhe und vor der Höchstfrist."
    refund fullRefund,
  refundCase "651h-ERSTATTUNG-IN-14-TAGEN-ABER-NICHT-UNVERZUEGLICH" "Die Zahlung erreicht die Höchstfrist, die nach den Umständen geforderte Unverzüglichkeit ist widerlegt."
    refund {fullRefund with paid := event "Erstattung am Ende der Höchstfrist" (23 * day),legallyPrompt := .no},
  refundCase "651h-ERSTATTUNGSBETRAG-OFFEN" "Für die infolge des Rücktritts bestehende Pflicht bleibt die geschuldete Höhe offen."
    {refund with owedCents := .unknown} fullRefund,
  refundCase "651h-ZAHLUNG-AN-UNBEFUGTEN-DRITTEN" "Der Betrag wurde rechtzeitig an einen Dritten ohne festgestellte Erfüllungsbefugnis überwiesen."
    refund {paidToOther with paymentToOtherPersonDischargesThisTravelClaim := .no},
  refundCase "651h-DRITTEMPFANG-ERFUELLUNG-OFFEN" "Die Zahlung ging an einen Dritten. Ihre Erfüllungswirkung für diesen Reiseanspruch bleibt offen."
    refund paidToOther]

def package : Package := ⟨"package-travel-rescission","Rücktritt vor Reisebeginn nach § 651h BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelRescissionCases
