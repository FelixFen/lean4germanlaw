import GermanLegalLean.Statutes.BGB.PackageTravelChangeEvidence

namespace GermanLegalLean.BGB.PackageTravelRescission

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking Schedule Declaration orderedAfter)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev travellerSource := "bgb.651h.1.1.traveller-may-withdraw-before-departure"
abbrev lossSource := "bgb.651h.1.2.organiser-loses-price-after-traveller-withdrawal"
abbrev compensationSource := "bgb.651h.1.3.organiser-may-demand-reasonable-compensation"
abbrev lumpSource := "bgb.651h.2.1.agreed-reasonable-flat-rate"
abbrev timeFactorSource := "bgb.651h.2.1.1.time-to-scheduled-start"
abbrev savingsFactorSource := "bgb.651h.2.1.2.expected-cost-savings"
abbrev alternativeFactorSource := "bgb.651h.2.1.3.expected-alternative-earnings"
abbrev individualSource := "bgb.651h.2.2.individual-travel-price-minus-savings-and-other-use"
abbrev explanationSource := "bgb.651h.2.3.organiser-must-justify-amount-on-request"
abbrev exceptionSource := "bgb.651h.3.1.no-compensation-in-qualifying-exceptional-circumstances"
abbrev extraordinarySource := "bgb.651h.3.2.circumstances-outside-control-with-unavoidable-effects"
abbrev organiserSource := "bgb.651h.4.1.organiser-may-withdraw-on-designated-grounds"
abbrev minimumSource := "bgb.651h.4.1.1.minimum-participants-and-contractual-notice-period"
abbrev longerSource := "bgb.651h.4.1.1a.at-least-twenty-days-for-more-than-six-days"
abbrev mediumSource := "bgb.651h.4.1.1b.at-least-seven-days-for-two-through-six-days"
abbrev shorterSource := "bgb.651h.4.1.1c.at-least-forty-eight-hours-for-less-than-two-days"
abbrev obstacleSource := "bgb.651h.4.1.2.unavoidable-obstacle-and-prompt-withdrawal-after-knowledge"
abbrev organiserLossSource := "bgb.651h.4.2.organiser-loses-price-after-own-withdrawal"
abbrev repaymentSource := "bgb.651h.5.1.reimburse-promptly-and-within-fourteen-days"

structure ExitNotice where
  declaration : Declaration
  expressesWithdrawalFromThisTrip : Evidence := .unknown
  issuedAfterConclusionAtEqualMark : Evidence := .unknown
  deriving Repr

def ExitNotice.byParty (n : ExitNotice) (b : Booking) (s : Schedule) (t : Trip) (sender recipient source : String)
    (ruleAtReceipt : Tick → Guard) : Guard := .all [
  b.withConclusion t source (fun concluded =>
    orderedAfter source "Rücktritt richtet sich auf einen bereits geschlossenen Reisevertrag" concluded
      n.declaration.issued n.issuedAfterConclusionAtEqualMark),
  fact source "Erklärung betrifft den Rücktritt von genau diesem Pauschalreisevertrag" n.expressesWithdrawalFromThisTrip,
  n.declaration.withReceipt b t sender recipient source (fun atTime =>
    .all [s.beforeStart b source atTime,ruleAtReceipt atTime])]

def travellerMayWithdraw (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  b.withConclusion t travellerSource (fun _ => .top),
  s.beforeStart b travellerSource t.asOf]

def ExitNotice.travellerExercised (n : ExitNotice) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  n.byParty b s t t.traveller b.organiser travellerSource (fun _ => .top)

def ExitNotice.travellerPriceLost (n : ExitNotice) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  n.travellerExercised b s t

structure ExtraordinaryCircumstances where
  contract : String
  invokingParty : String
  circumstance : Occurrence
  outsideTheInvokingPartysControl : Evidence := .unknown
  effectsUnavoidableEvenWithAllReasonablePrecautions : Evidence := .unknown
  deriving Repr

def ExtraordinaryCircumstances.criteria (x : ExtraordinaryCircumstances) (b : Booking) (t : Trip)
    (party : String) : Guard := .all [
  b.applies t,
  .check "Umstände sind bezeichnet und genau diesem Vertrag und der sich darauf berufenden Partei zugeordnet"
    (x.contract == b.contractId && !x.circumstance.name.isEmpty && x.invokingParty == party),
  fact extraordinarySource "Umstand unterliegt nicht der Kontrolle der Partei, die sich hierauf beruft"
    x.outsideTheInvokingPartysControl,
  fact extraordinarySource "Folgen wären trotz aller zumutbaren Vorkehrungen unvermeidbar gewesen"
    x.effectsUnavoidableEvenWithAllReasonablePrecautions]

def ExtraordinaryCircumstances.qualify (x : ExtraordinaryCircumstances) (b : Booking) (t : Trip)
    (party : String) : Guard := .all [
  x.criteria b t party,x.circumstance.observed t.asOf "Die betreffenden Umstände sind festgestellt" [extraordinarySource]]

inductive AffectedPlace where
  | destination | immediateVicinity | elsewhere
  deriving Repr

structure TravellerException where
  circumstance : ExtraordinaryCircumstances
  withdrawalNotice : String
  placeOfOccurrence : Datum AffectedPlace
  materiallyAffectsPackageTravel : Evidence := .unknown
  materiallyAffectsPassengerTransportToDestination : Evidence := .unknown
  legallyRelevantToThisWithdrawalAtTheOperativeTime : Evidence := .unknown
  deriving Repr

def TravellerException.blocksCompensation (x : TravellerException) (n : ExitNotice) (b : Booking) (t : Trip) : Guard :=
  .all [
    x.circumstance.qualify b t t.traveller,
    .check "Außergewöhnlicher Umstand ist demselben Rücktrittsfall zugeordnet"
      (x.withdrawalNotice == n.declaration.issued.name && x.circumstance.circumstance.name != x.withdrawalNotice),
    x.placeOfOccurrence.checked "Ort der außergewöhnlichen Umstände ist auf das Reiseziel bezogen" [exceptionSource]
      fun place => match place with
        | .destination | .immediateVicinity => .top
        | .elsewhere => .check "Umstände treten am Reiseziel oder in dessen unmittelbarer Nähe auf" false,
    .any [fact exceptionSource "Durchführung der Pauschalreise ist erheblich beeinträchtigt" x.materiallyAffectsPackageTravel,
      fact exceptionSource "Beförderung von Personen an den Bestimmungsort ist erheblich beeinträchtigt"
        x.materiallyAffectsPassengerTransportToDestination],
    fact exceptionSource "Umstände und Auswirkungen sind für genau diesen Rücktritt bei der rechtlich maßgeblichen Tatsachen- oder Prognoselage erheblich"
      x.legallyRelevantToThisWithdrawalAtTheOperativeTime]

inductive TravellerExceptionFile where
  | recorded (reason : TravellerException) (otherQualifyingEventsExcludedThroughWithdrawal : Evidence)
  | absent (allQualifyingEventsExcludedThroughWithdrawal : Evidence)
  | unknown | disputed
  deriving Repr

def TravellerExceptionFile.blocks (x : TravellerExceptionFile) (n : ExitNotice) (b : Booking) (t : Trip) : Guard :=
  let otherwise := fun closed => fact exceptionSource "Weitere einschlägige Umstände sind für diesen Rücktritt festgestellt"
    (absentEvidence closed)
  match x with
  | .recorded reason closed => .any [reason.blocksCompensation n b t,otherwise closed]
  | .absent closed => otherwise closed
  | .unknown => gap exceptionSource "Unvermeidbare außergewöhnliche Umstände und erhebliche Beeinträchtigung sind geprüft"
  | .disputed => fact exceptionSource "Unvermeidbare außergewöhnliche Umstände sind streitig" .disputed

def ExitNotice.noCompensation (n : ExitNotice) (x : TravellerExceptionFile) (b : Booking)
    (s : Schedule) (t : Trip) : Guard := .all [n.travellerExercised b s t,x.blocks n b t]

def ExitNotice.compensationMayBeDemanded (n : ExitNotice) (x : TravellerExceptionFile) (b : Booking)
    (s : Schedule) (t : Trip) : Guard := .all [n.travellerExercised b s t,.deny (x.blocks n b t)]

structure AgreedFlatRate where
  contract : String
  withdrawal : String
  clause : String
  grossCents : Datum Nat
  agreedAndEffectiveForThisWithdrawal : Evidence := .unknown
  legallyReasonable : Evidence := .unknown
  timeFromNoticeToDepartureDeterminesRate : Evidence := .unknown
  reasonablyExpectedSavingsReflected : Evidence := .unknown
  reasonablyExpectedOtherEarningsReflected : Evidence := .unknown
  deriving Repr

def AgreedFlatRate.assessed (r : AgreedFlatRate) (n : ExitNotice) (b : Booking) : Guard := .all [
  .check "Konkrete Pauschale und Stufe betreffen genau diesen Vertrag und Rücktritt"
    (r.contract == b.contractId && r.withdrawal == n.declaration.issued.name && !r.clause.isEmpty),
  fact lumpSource "Die Entschädigungspauschale ist wirksamer Vertragsinhalt. Sie kann auch vorformuliert sein."
    r.agreedAndEffectiveForThisWithdrawal,
  fact lumpSource "Die bezeichnete Pauschale ist für genau diesen Rücktritt nach rechtlicher Würdigung angemessen"
    r.legallyReasonable,
  fact timeFactorSource "Die Pauschale bemisst sich nach der Zeit von Rücktrittserklärung bis Reisebeginn"
    r.timeFromNoticeToDepartureDeterminesRate,
  fact savingsFactorSource "Die zu erwartende Ersparnis des Veranstalters ist in der Pauschale berücksichtigt"
    r.reasonablyExpectedSavingsReflected,
  fact alternativeFactorSource "Der erwartete Erwerb aus anderweitiger Verwendung ist in der Pauschale berücksichtigt"
    r.reasonablyExpectedOtherEarningsReflected,
  r.grossCents.checked "Für diesen Rücktritt vorgesehene Entschädigungspauschale in Cent" [lumpSource] (fun _ => .top)]

structure IndividualCompensation where
  contract : String
  withdrawal : String
  noBindingFlatRateForThisWithdrawal : Evidence := .unknown
  actualSavings : Datum Nat
  actualOtherEarnings : Datum Nat
  amountsCompleteAndAllocatedWithoutOverlap : Evidence := .unknown
  deriving Repr

def IndividualCompensation.assessed (i : IndividualCompensation) (n : ExitNotice) (b : Booking) (t : Trip) : Guard := .all [
  .check "Aufwendungs- und Erwerbskonto gehört zu demselben Rücktritt"
    (i.contract == b.contractId && i.withdrawal == n.declaration.issued.name),
  fact individualSource "Für diesen Rücktritt ist keine bindende Entschädigungspauschale festgelegt"
    i.noBindingFlatRateForThisWithdrawal,
  b.withPrice t individualSource (fun _ => .top),
  i.actualSavings.checked "Wert der tatsächlich ersparten Aufwendungen in Cent" [individualSource] (fun _ => .top),
  i.actualOtherEarnings.checked "Erwerb aus anderweitiger Verwendung der Reiseleistungen in Cent" [individualSource]
    (fun _ => .top),
  fact individualSource "Beiträge gehören zu diesem Rücktritt, sind vollständig und werden nur einmal abgezogen"
    i.amountsCompleteAndAllocatedWithoutOverlap]

def individualAmount (price savings earnings : Nat) : Nat := price - savings - earnings

inductive CompensationMethod where
  | flat (chosen : AgreedFlatRate)
  | individual (account : IndividualCompensation)
  | unknown | disputed
  deriving Repr

def CompensationMethod.assessed (m : CompensationMethod) (n : ExitNotice) (b : Booking) (t : Trip) : Guard :=
  match m with
  | .flat chosen => chosen.assessed n b
  | .individual account => account.assessed n b t
  | .unknown => gap individualSource "Vereinbarte Pauschale oder Einzelberechnung für den Rücktritt ist festgestellt"
  | .disputed => fact individualSource "Abrechnungsart der Entschädigung ist streitig" .disputed

def CompensationMethod.calculated (m : CompensationMethod) (n : ExitNotice) (x : TravellerExceptionFile) (b : Booking)
    (s : Schedule) (t : Trip) : Guard :=
  .all [n.compensationMayBeDemanded x b s t,m.assessed n b t]

def CompensationMethod.amountCents (m : CompensationMethod) (n : ExitNotice) (x : TravellerExceptionFile) (b : Booking)
    (s : Schedule) (t : Trip) : Option Nat := do
  if !(m.calculated n x b s t).established then none else
    match m with
    | .flat chosen => chosen.grossCents.value?
    | .individual account =>
      let price ← b.priceValue
      let savings ← account.actualSavings.value?
      let earnings ← account.actualOtherEarnings.value?
      return individualAmount price savings earnings
    | _ => none

structure CompensationDemand where
  notice : Declaration
  withdrawal : String
  amountCents : Datum Nat
  expresslyDemandsCompensationForThisWithdrawal : Evidence := .unknown
  deriving Repr

def CompensationDemand.received (d : CompensationDemand) (n : ExitNotice) (b : Booking)
    (s : Schedule) (t : Trip) : Guard := .all [
  n.travellerExercised b s t,
  .check "Verlangter Entschädigungsbetrag gehört zu diesem Rücktritt und wird eigenständig geltend gemacht"
    (d.withdrawal == n.declaration.issued.name && d.notice.issued.name != d.withdrawal),
  fact explanationSource "Der Veranstalter fordert für diesen Rücktritt tatsächlich eine Entschädigung mit benanntem Betrag"
    d.expresslyDemandsCompensationForThisWithdrawal,
  (match d.amountCents with
   | .found cents => .check "Der konkret verlangte Entschädigungsbetrag ist positiv" (0 < cents)
   | .unknown => .top
   | .disputed => .top),
  n.declaration.withReceipt b t t.traveller b.organiser explanationSource fun withdrewAt => .all [
    .check "Der Veranstalter macht die Entschädigung bei oder nach dem wirksamen Rücktritt geltend"
      (withdrewAt ≤ d.notice.issued.atTime),
    (d.notice.delivered b t b.organiser t.traveller explanationSource).1]]

structure CompensationRequest where
  request : Declaration
  concerningWithdrawal : String
  concerningDemand : String
  asksForReasoningOfTheAmount : Evidence := .unknown
  deriving Repr

def CompensationRequest.explanationOwed (q : CompensationRequest) (n : ExitNotice)
    (d : CompensationDemand) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  d.received n b s t,
  .check "Begründungsverlangen gehört zur konkreten Entschädigung aus diesem Rücktritt"
    (q.concerningWithdrawal == n.declaration.issued.name && q.concerningDemand == d.notice.issued.name &&
      q.request.issued.name != q.concerningWithdrawal && q.request.issued.name != q.concerningDemand),
  fact explanationSource "Der Reisende verlangt eine Begründung der Entschädigungshöhe" q.asksForReasoningOfTheAmount,
  d.notice.withReceipt b t b.organiser t.traveller explanationSource fun demandedAt => .all [
    .check "Die bereits empfangene Entschädigungsforderung ist bei Abgabe des Begründungsverlangens konkret zugeordnet"
      (demandedAt ≤ q.request.issued.atTime),
    (q.request.delivered b t t.traveller b.organiser explanationSource).1]]

inductive TripDuration where
  | longerThanSix
  | fromTwoThroughSix
  | underTwo
  deriving Repr

structure MinimumParticipation where
  contract : String
  minimumStatedInContract : Datum Nat
  participantsAtWithdrawal : Datum Nat
  participantCountIsCompleteForThatWithdrawal : Evidence := .unknown
  latestContractualDeclaration : Datum Tick
  contractualBoundaryLegallyDetermined : Evidence := .unknown
  duration : Datum TripDuration
  sevenDayBoundary : Datum Tick := .unknown
  sevenDayBoundaryLegallyDetermined : Evidence := .unknown
  deriving Repr

def MinimumParticipation.statutoryLimit (m : MinimumParticipation) (b : Booking) (s : Schedule) (when : Tick) : Guard :=
  m.duration.checked "Gesetzlich relevante Dauer der Reise ist bestimmt" [minimumSource] fun duration =>
    match duration with
    | .longerThanSix => s.twentyDayLimit b longerSource when
    | .fromTwoThroughSix => s.withStart b mediumSource fun start => .all [
      .check "Rücktritt liegt vor Reisebeginn" (when < start),
      fact mediumSource "Siebentagesgrenze ist für diesen Reisebeginn rechtlich ermittelt"
        m.sevenDayBoundaryLegallyDetermined,
      m.sevenDayBoundary.checked "Letzter zulässiger Zeitpunkt nach der Siebentagesgrenze" [mediumSource] fun cutoff =>
        if cutoff ≥ start then fact mediumSource "Siebentagesgrenze widerspricht dem Reisebeginn" .disputed
        else .check "Rücktritt liegt spätestens an der gesetzlichen Siebentagesgrenze" (when ≤ cutoff)]
    | .underTwo => s.withStart b shorterSource fun start =>
      .check "Zwischen Rücktritt und Reisebeginn liegen mindestens 48 verstrichene Stunden" (when + 48 * 60 * 60 ≤ start)

def MinimumParticipation.allows (m : MinimumParticipation) (b : Booking) (s : Schedule) (when : Tick) : Guard :=
  .all [
    .check "Mindestbelegung wurde für denselben Reisevertrag bestimmt" (m.contract == b.contractId),
    m.minimumStatedInContract.checked "Im Vertrag angegebene Mindestteilnehmerzahl" [minimumSource] fun minimum =>
      m.participantsAtWithdrawal.checked "Angemeldete Personen im maßgeblichen Zeitpunkt und für dieselbe Reise"
        [minimumSource] fun enrolled =>
          .check "Weniger Personen als die vertraglich angegebene Mindestzahl sind angemeldet" (enrolled < minimum),
    fact minimumSource "Teilnehmerzahl erfasst alle bis zum Rücktritt für genau diese Pauschalreise angemeldeten Personen"
      m.participantCountIsCompleteForThatWithdrawal,
    fact minimumSource "Die vereinbarte Rücktrittsfrist ist als für diesen Vertrag maßgeblicher Stichtag ermittelt"
      m.contractualBoundaryLegallyDetermined,
    m.latestContractualDeclaration.checked "Vertraglich späteste Rücktrittserklärung" [minimumSource] fun cutoff =>
      .check "Rücktritt ist spätestens an der vertraglichen Grenze wirksam erklärt" (when ≤ cutoff),
    m.statutoryLimit b s when]

structure OrganiserObstacle where
  circumstances : ExtraordinaryCircumstances
  knew : Occurrence
  knowledgeIsAboutTheseCircumstancesAndObstacle : Evidence := .unknown
  preventsThisOrganiserFromPerformingThisContract : Evidence := .unknown
  withdrawalLegallyPromptAfterKnowledge : Evidence := .unknown
  laterObstacleLegallyEstablishedByForecastAtWithdrawal : Evidence := .unknown
  deriving Repr

def OrganiserObstacle.allows (o : OrganiserObstacle) (n : ExitNotice) (b : Booking) (t : Trip) (when : Tick) : Guard :=
  .all [
    (if o.circumstances.circumstance.atTime ≤ when then o.circumstances.qualify b t b.organiser
     else .all [
       o.circumstances.criteria b t b.organiser,
       fact obstacleSource "Das spätere Leistungshindernis trägt nach rechtlich festgestellter Prognose schon im Rücktrittszeitpunkt den Rücktritt"
         o.laterObstacleLegallyEstablishedByForecastAtWithdrawal]),
    o.knew.observed t.asOf "Veranstalter hat den Rücktrittsgrund erkannt" [obstacleSource],
    fact obstacleSource "Kenntnis betrifft gerade die festgestellten unvermeidbaren Umstände und deren Leistungshindernis"
      o.knowledgeIsAboutTheseCircumstancesAndObstacle,
    .check "Der Rücktritt wurde nach maßgeblicher Kenntnis erklärt und ist bis zur Bewertung zugegangen"
      (o.knew.atTime ≤ n.declaration.issued.atTime && n.declaration.issued.atTime ≤ when &&
        !o.knew.name.isEmpty && o.knew.name != n.declaration.issued.name),
    fact obstacleSource "Gerade die außergewöhnlichen Umstände hindern den Reiseveranstalter an der Erfüllung dieses Vertrags"
      o.preventsThisOrganiserFromPerformingThisContract,
    fact obstacleSource "Die Rücktrittserklärung erfolgt rechtlich unverzüglich nach Kenntnis" o.withdrawalLegallyPromptAfterKnowledge]

structure OrganiserGrounds where
  minimum : Datum MinimumParticipation := .unknown
  minimumNotApplicable : Evidence := .unknown
  obstacle : Datum OrganiserObstacle := .unknown
  obstacleNotApplicable : Evidence := .unknown
  deriving Repr

def OrganiserGrounds.allows (g : OrganiserGrounds) (n : ExitNotice) (b : Booking) (s : Schedule) (t : Trip)
    (when : Tick) : Guard :=
  let evaluate := fun {α : Type} (d : Datum α) (excluded : Evidence) (label source : String) (check : α → Guard) =>
    match d with
    | .found known =>
      if excluded == .yes then fact source ("Widersprüchlicher Ausschluss eines dokumentierten Rücktrittsgrundes. " ++ label) .disputed
      else check known
    | .unknown => fact source label (absentEvidence excluded)
    | .disputed => fact source label .disputed
  .any [
    evaluate g.minimum g.minimumNotApplicable "Einschlägiger Fall der vertraglichen Mindestteilnehmerzahl" minimumSource
      (fun rule => rule.allows b s when),
    evaluate g.obstacle g.obstacleNotApplicable "Berechtigung wegen unvermeidbarer Hindernisse" obstacleSource
      (fun rule => rule.allows n b t when)]

def ExitNotice.organiserExercised (n : ExitNotice) (g : OrganiserGrounds) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  n.byParty b s t b.organiser t.traveller organiserSource (g.allows n b s t)

def ExitNotice.organiserPriceLost (n : ExitNotice) (g : OrganiserGrounds) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  n.organiserExercised g b s t

structure RefundAccount where
  contract : String
  withdrawal : String
  owedCents : Datum Nat
  legallyOwedBecauseOfThatWithdrawal : Evidence := .unknown
  deriving Repr

def RefundAccount.obligationFor (a : RefundAccount) (b : Booking) (exitDeclaration : Declaration) : Guard := .all [
  .check "Rückzahlung gehört zu demselben Vertrag und zu genau diesem wirksamen Rücktritt"
    (a.contract == b.contractId && a.withdrawal == exitDeclaration.issued.name),
  fact repaymentSource "Der Reiseveranstalter schuldet infolge dieses Rücktritts die Rückzahlung von Reisepreis"
    a.legallyOwedBecauseOfThatWithdrawal]

def ExitNotice.travellerRefundOwed (n : ExitNotice) (a : RefundAccount) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  .all [n.travellerExercised b s t,a.obligationFor b n.declaration]

def ExitNotice.organiserRefundOwed (n : ExitNotice) (g : OrganiserGrounds) (a : RefundAccount) (b : Booking)
    (s : Schedule) (t : Trip) : Guard := .all [n.organiserExercised g b s t,a.obligationFor b n.declaration]

structure RefundPayment where
  contract : String
  withdrawal : String
  actualRecipient : String
  paid : Occurrence
  totalCents : Datum Nat
  finalFourteenDayBoundary : Datum Tick
  boundaryLegallyDeterminedForThisWithdrawal : Evidence := .unknown
  legallyPrompt : Evidence := .unknown
  paymentToOtherPersonDischargesThisTravelClaim : Evidence := .unknown
  deriving Repr

def RefundPayment.timelyFrom (p : RefundPayment) (a : RefundAccount) (b : Booking) (t : Trip) (receiptAt : Tick) : Guard :=
  .all [
    .check "Erstattungszahlung gehört zum selben Reisevertrag und zu demselben Rücktritt"
      (p.contract == b.contractId && p.withdrawal == a.withdrawal && !p.paid.name.isEmpty && p.paid.name != p.withdrawal),
    p.paid.observed t.asOf "Ein für die Rückerstattung benannter Zahlungsvorgang ist erfolgt" [repaymentSource],
    (if p.actualRecipient.isEmpty then gap repaymentSource "Tatsächlicher Zahlungsempfänger ist festgestellt"
     else if p.actualRecipient == t.traveller then
       .check "Die Zahlung wird an den Reisenden geleistet" true
     else fact repaymentSource "Die Zahlung an den anderen Empfänger erfüllt rechtlich genau diese Forderung des Reisenden"
       p.paymentToOtherPersonDischargesThisTravelClaim),
    .check "Rückzahlung erfolgt frühestens beim Rücktritt" (receiptAt ≤ p.paid.atTime),
    fact repaymentSource "Die Vierzehntagesgrenze ist für genau diesen wirksamen Rücktritt rechtlich festgestellt"
      p.boundaryLegallyDeterminedForThisWithdrawal,
    p.finalFourteenDayBoundary.checked "Ende der gesetzlichen Vierzehntagesfrist" [repaymentSource] fun limit =>
      if limit < receiptAt then fact repaymentSource "Rückzahlungstermin liegt vor dem Rücktritt" .disputed
      else .check "Der Reisepreis wird spätestens an der Vierzehntagesgrenze zurückbezahlt" (p.paid.atTime ≤ limit),
    fact repaymentSource "Die Rückzahlung erfolgte außerdem rechtlich unverzüglich" p.legallyPrompt,
    a.owedCents.checked "Vom Veranstalter infolge Rücktritts geschuldeter Rückzahlungsbetrag in Cent" [repaymentSource] fun owed =>
      p.totalCents.checked "Für diesen Rücktritt zurückgezahlte Gesamtsumme in Cent" [repaymentSource] fun paid =>
        .check "Die vollständige geschuldete Rückzahlung ist bewirkt" (owed ≤ paid)]

def RefundPayment.travellerRefundTimely (p : RefundPayment) (a : RefundAccount) (n : ExitNotice)
    (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  n.travellerRefundOwed a b s t,
  n.declaration.withReceipt b t t.traveller b.organiser repaymentSource (p.timelyFrom a b t)]

def RefundPayment.organiserRefundTimely (p : RefundPayment) (a : RefundAccount) (n : ExitNotice) (g : OrganiserGrounds)
    (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  n.organiserRefundOwed g a b s t,
  n.declaration.withReceipt b t b.organiser t.traveller repaymentSource (p.timelyFrom a b t)]

end GermanLegalLean.BGB.PackageTravelRescission
