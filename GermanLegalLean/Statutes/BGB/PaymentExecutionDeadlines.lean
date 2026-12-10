import GermanLegalLean.Statutes.BGB.PaymentOrderRefusal
import GermanLegalLean.Statutes.BGB.PaymentTransferAmounts

namespace GermanLegalLean.BGB.PaymentExecutionDeadlines

open PaidBusinessManagement (fact gap chronology)
open PaymentTransferAmounts (ComponentReference)
open PaymentOrderAccess (Calendar DailyCutoff Receipt Schedule before lastMoment)
open PaymentServiceAgreements (DatedEvent ordered)
open PaymentOrderRefusal (Refusal ExecutionReview ExecutionNoticeLimit)
open SmallValuePaymentInstruments (SmallInstrument Deviation AlternativeSchedule)
open Deadlines (Date)
open AvoidanceGrounds (Moment)
open Obligations (Datum)

abbrev ordinarySource := "bgb.675s.1.1.amount-reaches-recipients-provider-by-following-business-day"
abbrev nonEuroSource := "bgb.675s.1.2.agreed-no-more-than-four-business-days-for-eea-non-euro-payment"
abbrev paperSource := "bgb.675s.1.3.paper-initiation-may-add-one-business-day-to-sentence-one"
abbrev forwardingSource := "bgb.675s.2.1.payees-provider-forwards-by-agreed-deadline"
abbrev collectionSource := "bgb.675s.2.2.direct-debit-order-must-allow-settlement-on-reported-due-date"
abbrev shortExcludedSource := "bgb.675s.3.1.default-and-paper-periods-excluded-in-designated-eea-component"
abbrev agreedExcludedSource := "bgb.675s.3.2.1.non-euro-agreed-period-excluded-in-specific-eea-component"
abbrev forwardingDepartureSource := "bgb.675s.3.2.2.forwarding-deviation-possible-only-for-specific-eea-component"

def shortPeriodExcluded (c : PaymentTransferContext.Context) : Guard := .all [
  c.bound shortExcludedSource,c.insideNamedException shortExcludedSource]

def agreedPeriodExcluded (c : PaymentTransferContext.Context) : Guard := .all [
  c.bound agreedExcludedSource,c.insideExceptionalCurrency agreedExcludedSource]

def forwardingMayDepartInEea (c : PaymentTransferContext.Context) : Guard := .all [
  c.bound forwardingDepartureSource,c.insideExceptionalCurrency forwardingDepartureSource]

structure FourDayTerms where
  subject : ComponentReference
  order : String
  concluded : DatedEvent
  days : Datum Nat
  wholePaymentIsWithinEea : Evidence := .unknown
  legallyAgreedForThisPayment : Evidence := .unknown
  inForceWhenOrderReceivedAtSharedMark : Evidence := .unknown
  deriving Repr

def FourDayTerms.withAgreedLength (a : FourDayTerms) (c : PaymentTransferContext.Context) (r : Receipt)
    (next : Nat → Guard) : Guard := .all [
  a.subject.matches c nonEuroSource,
  .check "Verlängerungsabrede gehört genau zu diesem Auftrag des Zahlers" (a.order == c.order.order.id),
  c.geographic.currency.notEuro nonEuroSource,
  (if c.geographic.placeOfComponent == .outsideEea && a.wholePaymentIsWithinEea == .yes then
    fact nonEuroSource "Feststehender Außenteil widerspricht dem Befund, dass der ganze Zahlungsvorgang im EWR stattfindet" .disputed
  else fact nonEuroSource "Der ganze betreffende Zahlungsvorgang wird innerhalb des EWR ausgeführt" a.wholePaymentIsWithinEea),
  .deny (agreedPeriodExcluded c),
  a.concluded.observed c.order.context.contract.asOf "Konkrete Frist ist zwischen Zahler und seinem Zahlungsdienstleister vereinbart"
    nonEuroSource,
  chronology nonEuroSource [c.order.context.contract.concluded,c.order.order.issued,r.actual.event,a.concluded.event],
  ordered a.concluded.event r.actual.event a.inForceWhenOrderReceivedAtSharedMark
    "Konkrete längere Frist war für diesen Auftrag bei Zugang bereits wirksam vereinbart" nonEuroSource,
  fact nonEuroSource "Abrede gilt für den konkreten Zahlungsvorgang und die gesetzliche Fristfrage" a.legallyAgreedForThisPayment,
  a.days.checked "Im konkreten Fall vereinbarte Anzahl Geschäftstage" [nonEuroSource] fun days =>
    .all [.check "Vereinbarte Geschäftstagsfrist liegt zwischen einem und vier Geschäftstagen, einschließlich der Grenzen"
      (0 < days && days ≤ 4),next days]]

structure PaperExtension where
  subject : ComponentReference
  order : String
  originalInitiation : DatedEvent
  originatedOnPaper : Evidence := .unknown
  extensionLawfullyExercisedForThisOrder : Evidence := .unknown
  orderAndRecordAreTheSameLegallyRelevantInitiation : Evidence := .unknown
  deriving Repr

def PaperExtension.applies (p : PaperExtension) (c : PaymentTransferContext.Context) : Guard := .all [
  p.subject.matches c paperSource,
  .check "Papierprüfung betrifft die tatsächliche ursprüngliche Auslösung des konkreten Auftrags"
    (p.order == c.order.order.id && p.originalInitiation.event.atTime == c.order.order.issued.atTime),
  p.originalInitiation.observed c.order.context.contract.asOf "Ursprünglicher Initiierungsvorgang ist tatsächlich belegt" paperSource,
  chronology paperSource [c.order.context.contract.concluded,c.order.order.issued,p.originalInitiation.event],
  fact paperSource "Erfasste Papierverwendung betrifft genau den ursprünglichen Auslösevorgang"
    p.orderAndRecordAreTheSameLegallyRelevantInitiation,
  fact paperSource "Der ausdrücklich bezeichnete Vorgang wurde tatsächlich ursprünglich in Papierform ausgelöst" p.originatedOnPaper,
  fact paperSource "Zusätzlicher Geschäftstag wurde für diesen beleggebundenen Vorgang rechtlich wirksam genutzt"
    p.extensionLawfullyExercisedForThisOrder]

inductive Clearance where
  | noLawfulExecutionRefusal (affirmativelyReviewed : Evidence)
  | actualRefusal (refusal : Refusal) (review : ExecutionReview)
  | unknown | disputed
  deriving Repr

def Clearance.removesReceipt (rules : Clearance) (c : PaymentTransferContext.Context) : Guard :=
  match rules with
  | .noLawfulExecutionRefusal confirmed => .deny (fact PaymentOrderRefusal.fictionSource
      "Für diesen Auftrag liegt nach der Zustandsakte bis zur Bewertung keine berechtigte Ausführungsablehnung vor" confirmed)
  | .actualRefusal refusal review =>
    if refusal.scope != c.order.context.scope || refusal.order != c.order.order.id then
      gap PaymentOrderRefusal.fictionSource "Ablehnungsprüfung gehört zu genau diesem Auftrag und Ausführungszeitraum"
    else refusal.consideredNotReceived review c.order .execution675s
  | .unknown => gap PaymentOrderRefusal.fictionSource "Auswirkung einer tatsächlich berechtigten Ausführungsablehnung auf den Ausführungszugang"
  | .disputed => fact PaymentOrderRefusal.fictionSource "Berechtigte Ausführungsablehnung für genau diesen Auftrag ist streitig" .disputed

inductive InstrumentClock where
  | statutory (noDeviationApplicable : Evidence)
  | agreed (instrument : SmallInstrument) (deviation : Deviation)
  | unknown | disputed
  deriving Repr

structure PayerPlan where
  receipt : Receipt
  calendar : Calendar
  closeOfBusiness : Datum (Option DailyCutoff)
  appointment : Datum (Option Schedule)
  extension : Datum (Option FourDayTerms)
  paper : Datum (Option PaperExtension)
  instrument : InstrumentClock
  clearance : Clearance
  deriving Repr

def PayerPlan.withAnchor (p : PayerPlan) (c : PaymentTransferContext.Context) (next : Date → Guard) : Guard :=
  p.receipt.withExecutionAnchor c.order p.calendar p.closeOfBusiness p.appointment next

private def PayerPlan.agreedTerms (p : PayerPlan) (c : PaymentTransferContext.Context) (next : Nat → Guard) : Guard :=
  p.extension.checked "Geprüfte Fristabrede für Nicht-Euro-Zahlung nach § 675s Abs. 1 Satz 2" [nonEuroSource] fun
    | none => fact nonEuroSource "Zu genau diesem Auftrag ist keine solche längere Frist vereinbart" .no
    | some agreed => agreed.withAgreedLength c p.receipt next

private def PayerPlan.withOrdinaryDeadline (p : PayerPlan) (c : PaymentTransferContext.Context)
    (day : Date) (next : Moment → Guard) : Guard := .all [
  .deny (shortPeriodExcluded c),
  .deny (p.agreedTerms c (fun _ => .top)),
  p.paper.checked "Konkret wirksame Ausnutzung der Papierverlängerung oder belegtes Fehlen dieser Verlängerung" [paperSource] fun
    | none => p.calendar.withBusinessDay .forward day 1 ordinarySource (next ∘ lastMoment)
    | some extension =>
      let paper := extension.applies c
      .any [
        .all [paper,p.calendar.withBusinessDay .forward day 2 paperSource (next ∘ lastMoment)],
        .all [.deny paper,p.calendar.withBusinessDay .forward day 1 ordinarySource (next ∘ lastMoment)]]]

private def PayerPlan.withStatutoryDeadline (p : PayerPlan) (c : PaymentTransferContext.Context)
    (next : Moment → Guard) : Guard := .all [
  .deny c.geographic.thirdStateScope,
  p.withAnchor c fun day =>
    .any [p.agreedTerms c fun days => p.calendar.withBusinessDay .forward day days nonEuroSource (next ∘ lastMoment),
          p.withOrdinaryDeadline c day next]]

private def PayerPlan.withInstrumentOrStatutoryDeadline (p : PayerPlan) (c : PaymentTransferContext.Context)
    (next : Moment → Guard) : Guard :=
  match p.instrument with
  | .statutory standard => .all [
    fact ordinarySource "Für genau diesen Auftrag greift keine wirksame Kleinbetragsabweichung von der Ausführungsfrist" standard,
    p.withStatutoryDeadline c next]
  | .agreed small deviation =>
    if deviation.caseId != c.order.order.id || deviation.affected.name != c.order.order.issued.name ||
        deviation.affected.atTime != c.order.order.issued.atTime then
      gap SmallValuePaymentInstruments.deadlinesSource "Abweichende Frist muss für genau den vorgelegten ausgeführten Auftrag vereinbart sein"
    else
      match deviation.basis with
      | .deadline assigned =>
        let allowed := deviation.permitted small c.order.context .executionPeriods
        .any [
          .all [allowed,
            p.withAnchor c fun day =>
              assigned.differingDeadline.checked "Konkret bestimmter abweichender Fristablauf für diesen Kleinbetragsauftrag"
                [SmallValuePaymentInstruments.deadlinesSource] fun deadline =>
                  .all [.check "Vereinbarte Ablauffrist liegt frühestens am maßgeblichen Zugangstag" (compare day deadline.day != .gt),next deadline]],
          .all [.deny allowed,p.withStatutoryDeadline c next]]
      | .unknown => gap SmallValuePaymentInstruments.deadlinesSource "Abweichender Inhalt genau der für die Ausführungsfrist geprüften Vereinbarung"
      | .disputed => fact SmallValuePaymentInstruments.deadlinesSource "Inhalt der Abweichung von der Ausführungsfrist ist streitig" .disputed
      | _ => p.withStatutoryDeadline c next
  | .unknown => gap ordinarySource "Mögliche wirksame Abweichung für ein konkret zugeordnetes Kleinbetragsinstrument"
  | .disputed => fact ordinarySource "Kleinbetragsvereinbarung über die Ausführungsfrist dieses Auftrags ist streitig" .disputed

def PayerPlan.withExecutionDeadline (p : PayerPlan) (c : PaymentTransferContext.Context)
    (next : Moment → Guard) : Guard := .all [
  c.bound ordinarySource,
  .deny (p.clearance.removesReceipt c),
  p.withInstrumentOrStatutoryDeadline c next]

private def PayerPlan.withAppointmentKnownAtRefusal (p : PayerPlan) (c : PaymentTransferContext.Context)
    (r : Refusal) (beforeAtSameMark : Evidence) (next : PayerPlan → Guard) : Guard :=
  p.appointment.checked "Im Zeitpunkt der konkreten Ablehnung geltende oder ausdrücklich fehlende Terminabrede" [ordinarySource] fun
    | none => next p
    | some scheduled =>
      let valid := ordered scheduled.agreement r.refused.event beforeAtSameMark
        "Konkrete Ausführungsabrede war bei Eintritt der Ablehnung schon vereinbart" ordinarySource
      if valid.established then next p
      else if valid.established false && scheduled.agreement.established == .yes then
        next {p with appointment := .found none}
      else .all [c.bound ordinarySource,valid]

/-- Die Obergrenze für eine Mitteilung bezieht sich auf die bei der Ablehnung
    maßgebliche Ausführungsfrist. Sie verwendet nicht rückwirkend die gesonderte
    Nichtzugangsfiktion für Schadensersatz und Leistungspflichten. -/
def PayerPlan.noticeLimitAtRefusal (p : PayerPlan) (c : PaymentTransferContext.Context) (r : Refusal)
    (candidate : Moment) (receiptBeforeRefusalAtSharedMark : Evidence)
    (appointmentInForceAtSameMark : Evidence := .unknown) : Guard × Option ExecutionNoticeLimit :=
  let condition : Guard := .all [
    c.bound ordinarySource,r.actuallyOccurred c.order,
    p.receipt.observed c.order,
    chronology ordinarySource [c.order.order.issued,p.receipt.actual.event,r.refused.event],
    ordered p.receipt.actual.event r.refused.event receiptBeforeRefusalAtSharedMark
      "Die Fristbestimmung für diese Mitteilung setzt bereits zugegangenen Auftrag voraus" ordinarySource,
    p.withAppointmentKnownAtRefusal c r appointmentInForceAtSameMark fun anchored =>
      anchored.withInstrumentOrStatutoryDeadline c fun deadline =>
        .check "Vorgelegtes Fristende entspricht genau dem für diese Mitteilung ermittelten Ende" (candidate.tick? == deadline.tick?)]
  (condition, if condition.established then
    some ⟨c.order.context.scope,c.order.order.id,r.id,.found candidate,.yes⟩ else none)

inductive ArrivalStage where
  | fundsAvailableToRecipientProvider | paymentMessage | creditedToCustomer | unknown | disputed
  deriving Repr

structure Arrival where
  subject : ComponentReference
  recipientProvider : String
  posted : DatedEvent
  stage : ArrivalStage
  moneyArrivedMinorUnits : Datum Nat
  legalAndCurrencyBasisAgrees : Evidence := .unknown
  postingAfterOrderAtSameMark : Evidence := .unknown
  deriving Repr

def Arrival.withCountablePayment (entry : Arrival) (c : PaymentTransferContext.Context) (ending : Moment)
    (next : Nat → Guard) : Guard :=
  if entry.subject.scope != c.order.context.scope || entry.subject.payment != c.order.payment.id ||
      entry.subject.part != c.geographic.component || entry.recipientProvider != c.recipientProvider then .bottom
  else match entry.stage with
    | .paymentMessage | .creditedToCustomer => .bottom
    | .unknown => gap ordinarySource "Ist der Eingang tatsächlich Geldzufluss beim Zahlungsdienstleister des Empfängers"
    | .disputed => fact ordinarySource "Art und Wirkung des konkreten Eingangs sind streitig" .disputed
    | .fundsAvailableToRecipientProvider => .all [
      entry.posted.observed c.order.context.contract.asOf "Geldbetrag ist tatsächlich beim zuständigen Empfängerdienstleister angekommen" ordinarySource,
      ordered c.order.order.issued entry.posted.event entry.postingAfterOrderAtSameMark
        "Erfasster Geldeingang gehört zum bereits erteilten Auftrag" ordinarySource,
      entry.posted.localTime.checked "Zeitpunkt des tatsächlichen Geldempfangs beim Empfängerdienstleister" [ordinarySource] fun t =>
        .check "Geldbetrag ist bis zum Ablauf des maßgeblichen letzten Geschäftstags eingegangen" (t.noLaterThan ending),
      fact ordinarySource "Betrag und Rechtsbezug gehören zur Zahlung auf derselben konkreten Vergleichsgrundlage"
        entry.legalAndCurrencyBasisAgrees,
      entry.moneyArrivedMinorUnits.checked "Tatsächlich eingegangener Teilbetrag" [ordinarySource] next]

structure ArrivalFile where
  subject : ComponentReference
  requiredMinorUnits : Datum Nat
  arrivals : List Arrival
  allRelevantArrivalsThroughDeadlineReviewed : Evidence := .unknown
  periodFinishedAtSharedMark : Evidence := .unknown
  deriving Repr

def ArrivalFile.withOutcome (f : ArrivalFile) (c : PaymentTransferContext.Context) (deadline : Moment) : Guard := .all [
  f.subject.matches c ordinarySource,
  f.requiredMinorUnits.checked "Vollständig beim bezeichneten Empfängerdienstleister benötigter Betrag" [ordinarySource] fun required =>
    let entries := f.arrivals.filter (fun a => a.subject.scope == c.order.context.scope &&
      a.subject.payment == c.order.payment.id && a.subject.part == c.geographic.component &&
      a.recipientProvider == c.recipientProvider)
    let knownEvents := (entries.map (·.posted.event)).filter (·.established == .yes)
    let countable := entries.filter (fun a => match a.stage with
      | .paymentMessage | .creditedToCustomer => false
      | _ => a.posted.event.established == .yes)
    let chronologyStatus := chronology ordinarySource (c.order.order.issued :: knownEvents)
    let eligible := entries.map fun entry =>
      (entry.withCountablePayment c deadline (fun _ => .top),entry.moneyArrivedMinorUnits.value?.getD 0)
    let total := eligible.foldl (fun sum (status,amount) => if status.established then sum + amount else sum) 0
    let undecided := eligible.filterMap fun (status,_) =>
      if status.established || status.established false then none else some status
    let complete : Guard := .all [
      fact ordinarySource "Die fristbezogene Eingangsakte für die konkret erforderliche Zahlung ist vollständig geprüft"
        f.allRelevantArrivalsThroughDeadlineReviewed,
      if before deadline c.order.context.evaluated then .top
      else if before c.order.context.evaluated deadline then .bottom
      else fact ordinarySource "Das Ende der Frist ist bei gleicher Zeitmarke tatsächlich bereits erreicht"
        f.periodFinishedAtSharedMark]
    if !chronologyStatus.established then chronologyStatus
    else if !(countable.map (·.posted.event.name)).Nodup then
      fact ordinarySource "Mehrfach eingetragener möglicher Geldeingang verhindert doppelte Zählung" .disputed
    else if required == 0 then
      gap ordinarySource "Der im konkreten Fall zu übermittelnde positive Geldbetrag ist noch einzutragen"
    else if required ≤ total then
      fact ordinarySource s!"Rechtzeitig sind {total} von erforderlichen {required} Untereinheiten beim Empfängerdienstleister angekommen" .yes
    else if complete.established && undecided.isEmpty then
      fact ordinarySource s!"Bis zum Fristablauf sind nur {total} von erforderlichen {required} Untereinheiten nachgewiesen" .no
    else .all ([gap ordinarySource "Rechtzeitiger vollständiger Geldeingang ist bei noch laufender oder unvollständig geprüfter Frist offen"] ++ undecided)]

def ArrivalFile.timely (f : ArrivalFile) (p : PayerPlan) (c : PaymentTransferContext.Context) : Guard :=
  p.withExecutionDeadline c (f.withOutcome c)

structure ForwardingVariance where
  subject : ComponentReference
  recipientRelationship : PaymentServiceScope.Reference
  positionIsSection675sParagraphTwo : Evidence := .unknown
  actuallyConcluded : DatedEvent
  validForThisForwarding : Evidence := .unknown
  joinedBeforeOrderAtSameMark : Evidence := .unknown
  deriving Repr

inductive ForwardingRegime where
  | statutory (noApplicableDeparture : Evidence)
  | variance (agreement : ForwardingVariance)
  | unknown | disputed
  deriving Repr

def ForwardingRegime.applies (d : ForwardingRegime) (c : PaymentTransferContext.Context)
    (r : PaymentServiceAgreements.Context) : Guard :=
  match d with
  | .statutory answer => fact forwardingSource "Keine für diesen Teil wirksame Abweichung von § 675s Abs. 2" answer
  | .variance term =>
    let scope := term.subject.matches c forwardingDepartureSource
    if !scope.established || term.recipientRelationship != r.scope then
      gap forwardingDepartureSource "Abweichende Vereinbarung steht in genau diesem Empfänger-Zahlungsdienstverhältnis"
    else .deny (.all [
      .any [forwardingMayDepartInEea c,c.geographic.thirdStateScope],
      fact forwardingDepartureSource "Vereinbarung betrifft gerade die Weiterleitungsfrist nach Absatz 2"
        term.positionIsSection675sParagraphTwo,
      term.actuallyConcluded.observed r.contract.asOf "Vertragsparteien vereinbaren wirksam die besondere Weiterleitung" forwardingDepartureSource,
      chronology forwardingDepartureSource [r.contract.concluded,term.actuallyConcluded.event,c.order.order.issued],
      ordered term.actuallyConcluded.event c.order.order.issued term.joinedBeforeOrderAtSameMark
        "Maßgebliche Sonderabrede gilt bereits für den konkret eingereichten Auftrag" forwardingDepartureSource,
      fact forwardingDepartureSource "Ausnahmeabrede gilt für genau diesen Zahlungsteil und diese Weiterleitung" term.validForThisForwarding])
  | .unknown => gap forwardingSource "Für das konkret bezeichnete Empfängerverhältnis geltende Fristregelung"
  | .disputed => fact forwardingSource "Abdingbarkeit oder wirksame Abrede in genau diesem Empfängerverhältnis ist streitig" .disputed

structure PayeePlan where
  subject : ComponentReference
  relationship : PaymentServiceAgreements.Context
  pointOfOrderReceiptByRecipientProvider : DatedEvent
  agreement : DatedEvent
  agreedLastForwardingTime : Datum Moment
  agreedDeadlineLegallyAppliesToThisOrder : Evidence := .unknown
  regime : ForwardingRegime
  orderPrecedesReceiptAtSameMark : Evidence := .unknown
  agreementInForceAtSameMark : Evidence := .unknown
  relationshipInForceAtSameMark : Evidence := .unknown
  deriving Repr

def PayeePlan.bound (p : PayeePlan) (c : PaymentTransferContext.Context) : Guard := .all [
  c.bound forwardingSource,p.subject.matches c forwardingSource,
  c.recipientRelationship p.relationship forwardingSource,
  (match c.order.order.route with
    | .throughPayee name => .check "Zahlung wurde vom oder über den konkret bezeichneten Empfänger ausgelöst" (name == c.order.payment.payee)
    | .unknown => gap forwardingSource "Auslösung durch oder über genau den Zahlungsempfänger"
    | .disputed => fact forwardingSource "Auslösung durch oder über den Zahlungsempfänger ist streitig" .disputed
    | _ => .bottom),
  p.pointOfOrderReceiptByRecipientProvider.observed p.relationship.contract.asOf
    "Der Empfängerdienstleister hat den konkret zugeordneten Zahlungsauftrag erhalten" forwardingSource,
  chronology forwardingSource [p.relationship.contract.concluded,c.order.order.issued,p.agreement.event,p.pointOfOrderReceiptByRecipientProvider.event],
  ordered c.order.order.issued p.pointOfOrderReceiptByRecipientProvider.event p.orderPrecedesReceiptAtSameMark
    "Die tatsächlich weiterzuleitende Anweisung ist dem Empfängerdienstleister nach Erteilung zugegangen" forwardingSource,
  ordered p.relationship.contract.concluded p.pointOfOrderReceiptByRecipientProvider.event p.relationshipInForceAtSameMark
    "Das konkret erfasste Zahlungsdienstverhältnis galt bei Erhalt des Auftrags" forwardingSource,
  p.regime.applies c p.relationship]

def PayeePlan.withAgreedDeadline (p : PayeePlan) (c : PaymentTransferContext.Context) (next : Moment → Guard) : Guard := .all [
  p.bound c,
  p.agreement.observed p.relationship.contract.asOf "Vereinbarte Weiterleitungsfrist stammt aus dem konkreten Empfängerverhältnis" forwardingSource,
  ordered p.agreement.event p.pointOfOrderReceiptByRecipientProvider.event p.agreementInForceAtSameMark
    "Weiterleitungsfrist ist bereits beim konkret empfangenen Auftrag vereinbart" forwardingSource,
  fact forwardingSource "Beide Parteien haben die für diesen Auftrag maßgebliche Übermittlungsfrist wirksam bestimmt"
    p.agreedDeadlineLegallyAppliesToThisOrder,
  p.agreedLastForwardingTime.checked "Zeitpunkt der vereinbarten äußersten Weiterleitung dieses Auftrags" [forwardingSource] next]

structure DirectDebitSettlement where
  subject : ComponentReference
  communicatedBy : String
  communicatedTo : String
  notice : DatedEvent
  dueDay : Datum Date
  latestTransmission : Datum Moment
  isLegallyDirectDebit : Evidence := .unknown
  examinationOfClearingCanSettleAtExactDueDay : Evidence := .unknown
  noticeAvailableBeforeTransmissionAtSameMark : Evidence := .unknown
  deriving Repr

def DirectDebitSettlement.withDeadline (d : DirectDebitSettlement) (p : PayeePlan)
    (c : PaymentTransferContext.Context) (next : Moment → Guard) : Guard := .all [
  p.bound c,d.subject.matches c collectionSource,
  .check "Fälligkeitstag stammt vom gesetzlichen Zahlungsempfänger und ist seinem Anbieter mitgeteilt"
    (d.communicatedBy == c.order.payment.payee && d.communicatedTo == c.recipientProvider),
  d.notice.observed p.relationship.contract.asOf "Zahlungsempfänger meldet den Fälligkeitstag tatsächlich" collectionSource,
  chronology collectionSource [p.relationship.contract.concluded,p.pointOfOrderReceiptByRecipientProvider.event,d.notice.event],
  fact collectionSource "Der konkrete zu übermittelnde Auftrag ist rechtlich eine Lastschrift" d.isLegallyDirectDebit,
  fact collectionSource "Verrechnungssystem und benötigter Übermittlungszeitpunkt erlauben rechtlich die Verrechnung genau am gemeldeten Fälligkeitstag"
    d.examinationOfClearingCanSettleAtExactDueDay,
  d.dueDay.checked "Konkret vom Zahlungsempfänger mitgeteilter Fälligkeitstag" [collectionSource] fun due =>
    d.latestTransmission.checked "Maßgeblicher Zeitpunkt für tatsächlich noch taggenaue Verrechnung dieser Lastschrift" [collectionSource] fun cutoff =>
      .all [.check "Ermittelter Übermittlungszeitpunkt liegt spätestens am Fälligkeitstag" (compare cutoff.day due != .gt),next cutoff]]

structure ForwardedOrder where
  subject : ComponentReference
  order : String
  sender : String
  recipient : String
  communicated : DatedEvent
  actualDeliveryOfThisPaymentOrder : Evidence := .unknown
  receivedBeforeForwardingAtSameMark : Evidence := .unknown
  deriving Repr

def ForwardedOrder.inTime (a : ForwardedOrder) (p : PayeePlan) (c : PaymentTransferContext.Context)
    (ending : Moment) (source : String) : Guard := .all [
  a.subject.matches c source,
  .check "Empfängerdienstleister übermittelt genau diesen Zahlungsauftrag an den konkret bestimmten Zahlerdienstleister"
    (a.order == c.order.order.id && a.sender == c.recipientProvider && a.recipient == c.order.context.scope.serviceProvider),
  a.communicated.observed p.relationship.contract.asOf "Konkreter Zahlungsauftrag wird tatsächlich an den Zahlerdienstleister übermittelt" source,
  chronology source [p.pointOfOrderReceiptByRecipientProvider.event,a.communicated.event,p.agreement.event],
  ordered p.pointOfOrderReceiptByRecipientProvider.event a.communicated.event a.receivedBeforeForwardingAtSameMark
    "Tatsächliche Weiterleitung folgt auf den Empfang der konkret übermittelten Anweisung" source,
  fact source "Die Mitteilung war die für diesen Auftrag rechtlich erforderliche Übermittlung" a.actualDeliveryOfThisPaymentOrder,
  a.communicated.localTime.checked "Zeitpunkt des tatsächlich weitergeleiteten Auftrags" [source] fun t =>
    .check "Übermittlung erfolgt mindestens so früh wie für diese Frist rechtlich erforderlich" (t.noLaterThan ending)]

def ForwardedOrder.timelyUnderAgreement (a : ForwardedOrder) (p : PayeePlan) (c : PaymentTransferContext.Context) : Guard :=
  p.withAgreedDeadline c fun t => a.inTime p c t forwardingSource

def ForwardedOrder.timelyForSettlement (a : ForwardedOrder) (d : DirectDebitSettlement) (p : PayeePlan)
    (c : PaymentTransferContext.Context) : Guard :=
  d.withDeadline p c fun t => .all [
    ordered d.notice.event a.communicated.event d.noticeAvailableBeforeTransmissionAtSameMark
      "Für genau diesen Lastschriftauftrag liegt der vom Empfänger gemeldete Fälligkeitstag bereits vor" collectionSource,
    a.inTime p c t collectionSource]

end GermanLegalLean.BGB.PaymentExecutionDeadlines
