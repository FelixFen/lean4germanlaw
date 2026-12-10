import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.BrokerFees

open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev feeSource := "bgb.652.1.1.successful-brokerage-required-for-the-promised-fee"
abbrev conditionSource := "bgb.652.1.2.condition-must-be-fulfilled-before-demanding-payment"
abbrev expensesSource := "bgb.652.2.1.reimbursement-requires-an-agreement"
abbrev noDealExpensesSource := "bgb.652.2.2.agreed-expenses-independent-of-conclusion"
abbrev tacitSource := "bgb.653.1.1.fee-deemed-agreed-in-expected-paid-engagement"
abbrev tariffSource := "bgb.653.2.1.applicable-tariff-sets-unspecified-fee"
abbrev customarySource := "bgb.653.2.1.customary-fee-if-no-tariff-applies"
abbrev forfeitureSource := "bgb.654.1.fee-and-expenses-barred-for-contractually-prohibited-dual-work"
abbrev reductionSource := "bgb.655.1.judgment-on-debtors-application-can-reduce-disproportionate-fee"
abbrev paidSource := "bgb.655.2.payment-bars-reduction"
abbrev marriageDebtSource := "bgb.656.1.1.marriage-brokerage-promise-creates-no-obligation"
abbrev marriageRefundSource := "bgb.656.1.2.performance-not-recoverable-solely-for-absence-of-obligation"
abbrev marriageUndertakingSource := "bgb.656.2.1.same-rules-for-an-obligation-undertaken-to-fulfil-the-promise"

def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
def gap (source label : String) : Guard := fact source label .unknown

inductive Service where
  | demonstrateOpportunity | mediateConclusion
  deriving BEq, Repr

inductive Subject where
  | serviceContract | otherContract | marriage | unknown | disputed
  deriving BEq, Repr

def Subject.test (subject expected : Subject) (source label : String) : Guard :=
  match subject with
  | .unknown => gap source label
  | .disputed => fact source label .disputed
  | established => fact source label (if established == expected then .yes else .no)

structure BrokerageKey where
  mandate : String
  broker : String
  client : String
  otherParty : Option String := none
  intendedTransaction : String
  deriving BEq, Repr

def BrokerageKey.distinct (k : BrokerageKey) : Bool :=
  !k.mandate.isEmpty && !k.intendedTransaction.isEmpty &&
    k.broker != k.client && !k.broker.isEmpty && !k.client.isEmpty &&
    k.otherParty.all (fun other => !other.isEmpty && k.broker != other && k.client != other)

def BrokerageKey.sameMandate (actual intended : BrokerageKey) : Bool :=
  {actual with otherParty := intended.otherParty} == intended

def BrokerageKey.compatibleTarget (actual intended : BrokerageKey) : Bool :=
  actual.sameMandate intended &&
    intended.otherParty.all (fun other => actual.otherParty.all (· == other))

def BrokerageKey.actualTargetFor (actual intended : BrokerageKey) : Bool :=
  actual.distinct && actual.otherParty.isSome && actual.compatibleTarget intended

structure Mandate where
  key : BrokerageKey
  engagement : Occurrence
  requested : Service
  subject : Subject
  applicableVersion : Evidence := .unknown
  otherwiseEffective : Evidence := .unknown
  deriving Repr

def Mandate.identified (m : Mandate) (asOf : Tick) (source : String) : Guard := .all [
  .check "Makler, Auftraggeber und Zielgeschäft sind bestimmt. Eine bereits bekannte Gegenseite ist von beiden verschieden." m.key.distinct,
  m.engagement.observed asOf "Bezeichnung und Abschluss des Auftrags" [source],
  fact source "Die geprüfte Normfassung ist für diesen Auftrag und den maßgeblichen Zeitraum anwendbar" m.applicableVersion]

def Mandate.applies (m : Mandate) (asOf : Tick) (source : String) : Guard := .all [
  m.identified asOf source,
  fact source "Der konkrete Maklerauftrag ist nach den sonstigen Voraussetzungen wirksam" m.otherwiseEffective]

def Mandate.contractWork (m : Mandate) (source : String) : Guard := .any [
  m.subject.test .serviceContract source "Beauftragte Tätigkeit betrifft den Abschluss eines Dienstvertrags",
  m.subject.test .otherContract source "Beauftragte Tätigkeit betrifft den Abschluss eines sonstigen Vertrags"]

inductive Promise where
  | explicit (actuallyPromised : Evidence)
  | implicit (noContraryCompensationAgreement : Evidence) (expectsOnlyPaidService : Evidence)
  | gratuitous (otherwiseEffective : Evidence)
  | absent | unknown | disputed
  deriving Repr

def Promise.tacit (p : Promise) (m : Mandate) (asOf : Tick) : Guard := match p with
  | .implicit noContrary expected => .all [m.applies asOf tacitSource,m.contractWork tacitSource,
      fact tacitSource "Für dieselbe übertragene Tätigkeit liegt keine entgegenstehende Vergütungsabrede vor" noContrary,
      fact tacitSource "Die übertragene Leistung ist unter den festgestellten Umständen nur gegen Vergütung zu erwarten" expected]
  | .unknown => gap tacitSource "Umstände und Vergütungsabrede des Auftrags"
  | .disputed => fact tacitSource "Umstände und Vergütungsabrede des Auftrags sind streitig" .disputed
  | _ => .bottom

def Promise.agreed (p : Promise) (m : Mandate) (asOf : Tick) : Guard := match p with
  | .explicit proof => .all [m.applies asOf feeSource,fact feeSource "Maklerlohn wurde für diese Vermittlung oder diesen Nachweis versprochen" proof]
  | .implicit .. => p.tacit m asOf
  | .gratuitous proof => .all [m.applies asOf feeSource,
      fact feeSource "Lohn ist im wirksam als unentgeltlich vereinbarten Auftrag nicht versprochen" (absentEvidence proof)]
  | .absent => .bottom
  | .unknown => gap feeSource "Maklerlohnversprechen für die konkret beauftragte Tätigkeit"
  | .disputed => fact feeSource "Lohnversprechen ist streitig" .disputed

inductive AmountTerm where
  | determined (amount : Datum Nat)
  | notDetermined (legallyNoAmountSpecified : Evidence)
  | unknown | disputed
  deriving Repr

inductive Tariff where
  | applicable (file : String) (amount : Datum Nat) (inForceAppliesToThisMandate : Evidence)
  | absent (noApplicableTariffEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure FeeRate where
  key : BrokerageKey
  term : AmountTerm
  tariff : Tariff
  customaryCents : Datum Nat := .unknown
  customsAssessedForTheMandate : Evidence := .unknown
  deriving Repr

def FeeRate.undetermined (r : FeeRate) (m : Mandate) (source : String) : Guard := .all [
  .check "Die Vergütungsbemessung betrifft denselben Auftrag" (r.key == m.key),
  match r.term with
  | .notDetermined verified => fact source "Eine Höhe ist in der wirksamen Vergütungsabrede nicht bestimmt" verified
  | .determined _ => .bottom
  | .unknown => gap source "Ob die Vergütungshöhe bestimmt wurde"
  | .disputed => fact source "Vereinbarung über die Vergütungshöhe ist streitig" .disputed]

def FeeRate.tariffAmount (r : FeeRate) (m : Mandate) : Guard × Option Nat := match r.tariff with
  | .applicable file amount legal =>
    let g := Guard.all [r.undetermined m tariffSource,.check "Die einschlägige Taxe ist bezeichnet" !file.isEmpty,
      fact tariffSource "Die bezeichnete Taxe ist auf diesen Maklerauftrag anwendbar" legal,
      amount.checked "Rechtlich ermittelter taxmäßiger Lohn in Cent" [tariffSource] (fun _ => .top)]
    (g,if g.established then amount.value? else none)
  | .absent verified => (fact tariffSource "Anwendbare Taxe liegt nach der Prüfung vor" (absentEvidence verified),none)
  | .unknown => (gap tariffSource "Bestehen und Anwendbarkeit einer Taxe",none)
  | .disputed => (fact tariffSource "Anwendbarkeit der Taxe ist streitig" .disputed,none)

def FeeRate.customaryAmount (r : FeeRate) (m : Mandate) : Guard × Option Nat :=
  let absent := match r.tariff with
    | .absent verified => fact customarySource "Es besteht keine einschlägige Taxe" verified
    | .applicable _ _ .yes => .bottom
    | .applicable _ _ .disputed => fact customarySource "Bestehen der Taxe ist streitig" .disputed
    | .applicable .. => gap customarySource "Das Ausbleiben auch einer anderen anwendbaren Taxe ist nicht festgestellt"
    | .unknown => gap customarySource "Ob eine anwendbare Taxe fehlt"
    | .disputed => fact customarySource "Bestehen der Taxe ist streitig" .disputed
  let g := Guard.all [r.undetermined m customarySource,absent,
    fact customarySource "Übliche Vergütung ist nach Tätigkeit, Zeit und Markt diesem Auftrag zugeordnet" r.customsAssessedForTheMandate,
    r.customaryCents.checked "Der ermittelte übliche Lohn in Cent" [customarySource] (fun _ => .top)]
  (g,if g.established then r.customaryCents.value? else none)

structure Trigger where
  key : BrokerageKey
  clause : String
  event : Occurrence
  legallyFulfilsThisCondition : Evidence := .unknown
  deriving Repr

inductive Condition where
  | unconditional (confirmed : Evidence)
  | suspensive (clause : String) (classified : Evidence) (fulfilled : Option Trigger)
      (nonOccurrenceThroughAssessment : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

structure Deal where
  key : BrokerageKey
  action : Occurrence
  servicePerformed : Service
  conclusion : Occurrence
  concludesTheIntendedContract : Evidence := .unknown
  causedByThisBrokerage : Evidence := .unknown
  performedAfterEngagementIfSameTime : Evidence := .unknown
  conclusionAfterWorkIfSameTime : Evidence := .unknown
  condition : Condition := .unknown
  priorActLegallyCoveredByThisLaterPromise : Evidence := .unknown
  negativeConclusionCoversEntireMandate : Evidence := .unknown
  deriving Repr

def ordered (first second : Occurrence) (onTie : Evidence) (source : String) : Guard :=
  if first.name == second.name then fact source "Dieselbe Ereigniskennung ist für zwei verschiedene Handlungen belegt" .disputed
  else if first.atTime == second.atTime then fact source "Reihenfolge zweier Handlungen an derselben Zeitmarke ist belegt" onTie
  else .check "Die erste Handlung liegt vor der zweiten" (first.atTime < second.atTime)

def Deal.success (d : Deal) (m : Mandate) (asOf : Tick) : Guard := .all [
  .check "Nachweis oder Vermittlung und der Vertrag betreffen denselben Makler, Auftrag und Gegenstand"
    (d.key.actualTargetFor m.key && d.servicePerformed == m.requested),
  d.action.observed asOf "Tatsächlicher Nachweis oder tatsächliche Vermittlung" [feeSource],
  d.conclusion.observed asOf "Zustandekommen des bezeichneten Zielvertrags" [feeSource],
  (if d.action.atTime < m.engagement.atTime && d.action.name != m.engagement.name then
    fact feeSource "Die vor dem Auftrag erbrachte konkrete Tätigkeit ist von der später wirksam begründeten Lohnvereinbarung rechtlich erfasst"
      d.priorActLegallyCoveredByThisLaterPromise
   else ordered m.engagement d.action d.performedAfterEngagementIfSameTime feeSource),
  ordered d.action d.conclusion d.conclusionAfterWorkIfSameTime feeSource,
  fact feeSource "Der tatsächlich geschlossene Vertrag entspricht in der geprüften Hinsicht dem Zielvertrag"
    d.concludesTheIntendedContract,
  fact feeSource "Gerade dieser Nachweis oder diese Vermittlung war für den Vertragsschluss ursächlich" d.causedByThisBrokerage]

def Deal.canDemandAt (d : Deal) (asOf : Tick) : Guard := match d.condition with
  | .unconditional proven => fact conditionSource "Zielvertrag steht unter keiner aufschiebenden Bedingung" proven
  | .suspensive clause classified fulfilled absent =>
    let withoutProof :=
      fact conditionSource "Für diesen Vertrag und diese Klausel ist der Eintritt bis zur Prüfung festgestellt"
        (absentEvidence absent)
    let event := match fulfilled with
      | none => withoutProof
      | some proof =>
        if proof.key != d.key || proof.clause != clause || asOf < proof.event.atTime then withoutProof
        else if proof.event.established == .disputed || proof.legallyFulfilsThisCondition == .disputed then
          fact conditionSource "Der zugeordnete Bedingungseintritt ist streitig" .disputed
        else if proof.event.established != .yes || proof.legallyFulfilsThisCondition != .yes then withoutProof
        else if proof.event.atTime < d.conclusion.atTime then
          fact conditionSource "Erfasster erstmaliger Eintritt liegt vor dem bedingten Vertragsschluss" .disputed
        else if absent == .yes || absent == .disputed then
          fact conditionSource "Der positiv belegte Eintritt und das bescheinigte Ausbleiben stehen im Widerspruch" .disputed
        else proof.event.observed asOf "Der bezeichneten Klausel zugeordneter Bedingungseintritt" [conditionSource]
    .all [.check "Die aufschiebende Bedingung ist dieser Einzelfallakte zugeordnet" !clause.isEmpty,
      fact conditionSource "Die im Vertrag bezeichnete Klausel ist in diesem Fall eine aufschiebende Bedingung" classified,event]
  | .unknown => gap conditionSource "Bedingungsstatus des Zielvertrags"
  | .disputed => fact conditionSource "Bedingungsstatus des Zielvertrags ist streitig" .disputed

structure Expenses where
  key : BrokerageKey
  incurred : Occurrence
  agreed : Evidence := .unknown
  actuallyIncurredWithinThisAgreement : Evidence := .unknown
  amount : Datum Nat := .unknown
  deriving Repr

def Expenses.reimbursement (e : Expenses) (m : Mandate) (asOf : Tick) : Guard := .all [
  m.applies asOf expensesSource,m.contractWork expensesSource,
  .check "Die geltend gemachten Aufwendungen gehören zum selben Auftrag" (e.key == m.key),
  e.incurred.observed asOf "Diese Aufwendung ist bereits entstanden" [expensesSource],
  fact expensesSource "Aufwendungsersatz für diese Tätigkeit ist wirksam vereinbart" e.agreed,
  fact expensesSource "Die bestimmten Aufwendungen sind im vereinbarten Umfang tatsächlich entstanden" e.actuallyIncurredWithinThisAgreement,
  e.amount.checked "Belegter Aufwand in Cent" [expensesSource] (fun value => .check "Positiver Aufwand" (0 < value))]

inductive DualService where
  | confirmedAbsentOfProhibitedWork (completeFile : Evidence)
  | record (key : BrokerageKey) (otherParty : String) (activity : Occurrence)
      (actuallyWorkedForOtherParty : Evidence) (contraryToThisBrokerContract : Evidence)
      (chronologyOfActivityIfSameTime : Evidence := .unknown)
      (otherRelevantActsFullyChecked : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

def DualService.forfeits (d : DualService) (m : Mandate) (asOf : Tick) : Guard := match d with
  | .record key other act worked contrary sameMark complete =>
    if !(key.actualTargetFor m.key) || key.otherParty != some other then
      gap forfeitureSource "Vollständiger Tätigkeitsbefund für diese Maklersache"
    else
      let assessed := Guard.all [m.applies asOf forfeitureSource,
        act.observed asOf "Tätigkeit für die andere Partei" [forfeitureSource],
        ordered m.engagement act sameMark forfeitureSource,
        fact forfeitureSource "Der Makler ist bei dieser Sache auch für die andere Partei tätig geworden" worked,
        fact forfeitureSource "Genau diese Tätigkeit verstößt gegen den Inhalt des bezeichneten Maklervertrags" contrary]
      if assessed.established false && complete != .yes then
        fact forfeitureSource "Weitere maßgebliche Tätigkeiten für die andere Partei sind geprüft" (absentEvidence complete)
      else assessed
  | .confirmedAbsentOfProhibitedWork complete =>
    fact forfeitureSource "Eine vertragswidrige Tätigkeit für die andere Partei ist nach der vollständigen Akte festgestellt"
      (absentEvidence complete)
  | .unknown => gap forfeitureSource "Vertragspflicht und Verhalten gegenüber der anderen Partei"
  | .disputed => fact forfeitureSource "Tätigkeit oder Vertragswidrigkeit ist streitig" .disputed

def feeDue (m : Mandate) (p : Promise) (d : Deal) (dual : DualService) (asOf : Tick) : Guard := .all [
  m.contractWork feeSource,p.agreed m asOf,d.success m asOf,d.canDemandAt asOf,
  .deny (dual.forfeits {m with key.otherParty := d.key.otherParty} asOf)]

def expensesDue (m : Mandate) (e : Expenses) (dual : DualService) (asOf : Tick) : Guard :=
  .all [e.reimbursement m asOf,.deny (dual.forfeits m asOf)]

def expensesDespiteNoDeal (m : Mandate) (e : Expenses) (d : Deal) (dual : DualService) (asOf : Tick) : Guard :=
  let coverage := if m.key.otherParty.isSome then .top
    else match d.negativeConclusionCoversEntireMandate with
    | .yes => .top
    | .disputed => fact noDealExpensesSource "Der gesamte Suchauftrag ist hinsichtlich seines Erfolgs streitig" .disputed
    | _ => gap noDealExpensesSource "Ein Negativbefund zum Abschluss, der den gesamten Suchauftrag erfasst"
  let noConclusion := if d.key.compatibleTarget m.key && d.conclusion.atTime ≤ asOf then
    .all [coverage,.deny (fact noDealExpensesSource "Für diesen Auftrag und Prüfzeitpunkt ist der Zielvertrag zustande gekommen"
      d.conclusion.established)]
  else gap noDealExpensesSource "Tatsächlicher Abschluss oder dessen belegtes Ausbleiben für genau dieses Zielgeschäft"
  .all [expensesDue m e dual asOf,noConclusion]

structure ReductionApplication where
  key : BrokerageKey
  debtor : String
  request : Occurrence
  applicationForThisFee : Evidence := .unknown
  deriving Repr

inductive PaidFee where
  | fullyPaid (key : BrokerageKey) (paid : Occurrence) (dischargesThisFee : Evidence)
      (paymentAfterReviewIfSameTime : Evidence := .unknown)
  | noFullPaymentBy (key : BrokerageKey) (through : Tick) (complete : Evidence)
  | unknown | disputed
  deriving Repr

def PaidFee.before (p : PaidFee) (m : Mandate) (review : Occurrence) (asOf : Tick) : Guard := match p with
  | .fullyPaid key paid discharges afterIfTie =>
    if key != m.key || paid.atTime > asOf then
      gap paidSource "Vollständige Erfüllung dieses Lohns bis zur Prüfung"
    else if paid.established == .disputed || discharges == .disputed then
      fact paidSource "Tatsächliche oder vollständige Entrichtung dieses Lohns ist streitig" .disputed
    else if paid.established != .yes || discharges != .yes then
      gap paidSource "Vollständige Erfüllung dieses Lohns bis zur Prüfung"
    else
      let ordering := if paid.name == review.name then
        fact paidSource "Entrichtung und gerichtlicher Bezugspunkt teilen eine unvereinbare Ereigniskennung" .disputed
      else if paid.atTime == review.atTime then
        .deny (fact paidSource "Die Entrichtung liegt an dieser Zeitmarke nach dem gerichtlichen Ereignis" afterIfTie)
      else .check "Entrichtung liegt bis zum maßgeblichen Prüfpunkt vor" (paid.atTime < review.atTime)
      .all [fact paidSource "Die Zahlung hat diese Lohnpflicht vollständig erfüllt" discharges,ordering]
  | .noFullPaymentBy key through complete =>
    if key == m.key && review.atTime ≤ through then
      fact paidSource "Vollständige Entrichtung des Lohns bis zum gerichtlichen Bezugspunkt ist festgestellt" (absentEvidence complete)
    else gap paidSource "Zahlungsakte für diesen Lohn bis zum rechtlich maßgeblichen Zeitpunkt"
  | .unknown => gap paidSource "Ob und wann gerade dieser Maklerlohn entrichtet wurde"
  | .disputed => fact paidSource "Entrichtung dieses Maklerlohns ist streitig" .disputed

structure ReductionReview where
  promise : Promise
  application : ReductionApplication
  amountAgreed : Datum Nat := .unknown
  amountAdequate : Datum Nat := .unknown
  disproportionateForThisServiceContract : Evidence := .unknown
  adequacyForThisCaseEstablished : Evidence := .unknown
  payment : PaidFee := .unknown
  deriving Repr

def ReductionReview.eligible (r : ReductionReview) (m : Mandate) (review : Occurrence) (asOf : Tick)
    (requestBeforeDecisionIfSameTime : Evidence := .unknown) : Guard := .all [
  m.applies asOf reductionSource,m.subject.test .serviceContract reductionSource "Ziel ist ein Dienstvertrag",
  r.promise.agreed m asOf,
  .check "Antrag, Schuldner und Urteil betreffen die konkrete Vergütung"
    (r.application.key == m.key && r.application.debtor == m.key.client),
  r.application.request.observed asOf "Antrag des Schuldners auf gerichtliche Herabsetzung" [reductionSource],
  fact reductionSource "Der Schuldnerantrag betrifft ausschließlich diesen Maklerlohn" r.application.applicationForThisFee,
  review.observed asOf "Zeitpunkt der gerichtlichen Prüfung" [reductionSource],
  ordered r.application.request review requestBeforeDecisionIfSameTime reductionSource,
  fact reductionSource "Die vereinbarte Vergütung ist für diese Dienstvertragsvermittlung unverhältnismäßig hoch"
    r.disproportionateForThisServiceContract,
  fact reductionSource "Die Angemessenheit des konkreten Betrags wurde für diese Leistung rechtlich festgestellt"
    r.adequacyForThisCaseEstablished,
  r.amountAgreed.checked "Vereinbarter Lohn in Cent" [reductionSource] (fun agreed =>
    r.amountAdequate.checked "Angemessener Lohn in Cent" [reductionSource] (fun adequate =>
      .check "Angemessener Betrag ist niedriger als der vereinbarte Lohn" (adequate < agreed))),
  .deny (r.payment.before m review asOf)]

structure ReductionJudgment where
  key : BrokerageKey
  requestName : String
  issue : Occurrence
  awardedCents : Datum Nat := .unknown
  operativeJudgmentOnThisFee : Evidence := .unknown
  requestBeforeDecisionIfSameTime : Evidence := .unknown
  deriving Repr

def ReductionJudgment.reducedTo (j : ReductionJudgment) (r : ReductionReview) (m : Mandate)
    (asOf : Tick) : Guard × Option Nat :=
  let g := Guard.all [r.eligible m j.issue asOf j.requestBeforeDecisionIfSameTime,
    .check "Wirksames Urteil gehört zum selben Auftrag und zum konkreten Antrag"
      (j.key == m.key && j.requestName == r.application.request.name),
    fact reductionSource "Ein wirksames Urteil hat die konkrete Herabsetzung ausgesprochen" j.operativeJudgmentOnThisFee,
    j.awardedCents.checked "Im Urteil herabgesetzter Betrag in Cent" [reductionSource] (fun awarded =>
      r.amountAdequate.checked "Für diesen Fall festgestellter angemessener Betrag" [reductionSource] (fun adequate =>
        .check "Tenor entspricht dem im Verfahren bestimmten angemessenen Betrag" (awarded == adequate)))]
  (g,if g.established then j.awardedCents.value? else none)

structure MarriagePromise where
  key : BrokerageKey
  promise : Occurrence
  agreedFeeForIntroducingOrArrangingMarriage : Evidence := .unknown
  deriving Repr

def MarriagePromise.noBindingDebt (p : MarriagePromise) (m : Mandate) (asOf : Tick) : Guard := .all [
  m.identified asOf marriageDebtSource,m.subject.test .marriage marriageDebtSource "Gegenstand ist Nachweis oder Vermittlung einer Ehe",
  .check "Lohnversprechen ist der Ehemaklertätigkeit in diesem Auftrag zugeordnet" (p.key == m.key),
  p.promise.observed asOf "Versprechen des Ehemaklerlohns" [marriageDebtSource],
  fact marriageDebtSource "Der versprochene Lohn betrifft gerade den Nachweis oder die Vermittlung einer Ehe"
    p.agreedFeeForIntroducingOrArrangingMarriage]

structure MarriageUndertaking where
  key : BrokerageKey
  promiseName : String
  issue : Occurrence
  undertakenByClientTowardBrokerToFulfilPromise : Evidence := .unknown
  afterPromiseIfSameTime : Evidence := .unknown
  deriving Repr

def MarriageUndertaking.noBindingDebt (u : MarriageUndertaking) (p : MarriagePromise)
    (m : Mandate) (asOf : Tick) : Guard := .all [
  p.noBindingDebt m asOf,
  .check "Anerkenntnis oder andere Vereinbarung gehört zu derselben Person, demselben Ehemakler und demselben Lohnversprechen"
    (u.key == p.key && u.promiseName == p.promise.name),
  u.issue.observed asOf "Belegte weitere Vereinbarung zur Erfüllung" [marriageUndertakingSource],
  ordered p.promise u.issue u.afterPromiseIfSameTime marriageUndertakingSource,
  fact marriageUndertakingSource "Der Kunde ging die bezeichnete weitere Verbindlichkeit gegenüber dem Ehemakler zur Erfüllung ein"
    u.undertakenByClientTowardBrokerToFulfilPromise]

inductive MarriageBasis where
  | promise | further (agreement : MarriageUndertaking)
  deriving Repr

structure MarriagePayment where
  key : BrokerageKey
  paidOn : Occurrence
  compensatedPromiseOrAgreement : String
  actualPerformanceOnThatBasis : Evidence := .unknown
  recoveryOnlyForAbsenceOfDebt : Evidence := .unknown
  paymentAfterBasisIfSameTime : Evidence := .unknown
  deriving Repr

def MarriagePayment.recoveryBarred (pay : MarriagePayment) (p : MarriagePromise) (m : Mandate)
    (basis : MarriageBasis) (asOf : Tick) : Guard :=
  let (concreteDebt,missingDebt) := match basis with
    | .promise => (p.promise,p.noBindingDebt m asOf)
    | .further agreement => (agreement.issue,agreement.noBindingDebt p m asOf)
  .all [missingDebt,
    .check "Zahlung gehört zu demselben konkreten Ehemaklerlohn oder Erfüllungsversprechen"
      (pay.key == p.key && pay.compensatedPromiseOrAgreement == concreteDebt.name),
    pay.paidOn.observed asOf "Tatsächlich erbrachte Leistung" [marriageRefundSource],
    ordered concreteDebt pay.paidOn pay.paymentAfterBasisIfSameTime marriageRefundSource,
    fact marriageRefundSource "Leistung wurde genau auf Grundlage dieses Versprechens erbracht" pay.actualPerformanceOnThatBasis,
    fact marriageRefundSource "Rückforderung stützt sich ausschließlich auf das Fehlen einer Verbindlichkeit"
      pay.recoveryOnlyForAbsenceOfDebt]

end GermanLegalLean.BGB.BrokerFees
