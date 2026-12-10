import GermanLegalLean.Statutes.BGB.PaymentOrderAccess
import GermanLegalLean.Statutes.BGB.PaymentAuthorization

namespace GermanLegalLean.BGB.PaymentOrderRevocation

open PaidBusinessManagement (fact gap chronology)
open PaymentOrderAccess (OrderCase Receipt LegalReceiptTime Calendar Schedule lastMoment before)
open PaymentServiceAgreements (DatedEvent Fee ordered)
open PaymentServiceScope (Reference)
open PaymentAuthorization (Grant Withdrawal)
open SmallValuePaymentInstruments (Deviation SmallInstrument)
open AvoidanceGrounds (Moment)
open Deadlines (Date)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev accessSource := "bgb.675p.1.1.ordinary-irrevocability-after-receipt"
abbrev consentSource := "bgb.675p.2.1.cutoff-at-consent-to-initiation-service-or-payee"
abbrev debitSource := "bgb.675p.2.2.direct-debit-until-preceding-business-day"
abbrev agreedDateSource := "bgb.675p.3.1.scheduled-payment-until-preceding-business-day"
abbrev lateSource := "bgb.675p.4.1.late-revocation-requires-agreement-with-relevant-provider"
abbrev payeeSource := "bgb.675p.4.2.payee-must-agree-in-paragraph-two"
abbrev feeSource := "bgb.675p.4.3.fee-agreement-for-processing-such-revocation"
abbrev systemSource := "bgb.675p.5.1.participant-order-irrevocable-at-settlement-system-cutoff"

inductive Coincidence where
  | requestBeforeAnchor | bySameLegalMoment | requestAfterAnchor | unknown | disputed
  deriving Repr

inductive Side where
  | stillRevocable | ordinaryDeadlinePassed
  deriving Repr

private def Side.beforeAnchor : Side → Bool
  | .stillRevocable => true
  | .ordinaryDeadlinePassed => false

structure TimeQuestion where
  scope : Reference
  order : String
  initiatedBy : String
  when : Moment
  relativeOrderAtSharedMark : Coincidence := .unknown
  schedulingAlreadyInForceAtSharedMark : Evidence := .unknown
  deriving Repr

def TimeQuestion.bound (v : TimeQuestion) (q : OrderCase) (source : String) : Guard := .all [
  q.bound source,
  .check "Widerrufsmöglichkeit wird für den konkreten Auftrag und die betreffende Nutzerperson geprüft"
    (v.scope == q.context.scope && v.order == q.order.id && v.initiatedBy == q.payment.payer),
  .check "Prüfzeitpunkt des Widerrufs liegt spätestens beim Bewertungszeitpunkt" (v.when.noLaterThan q.context.evaluated),
  match v.when.tick? with
  | none => gap source "Widerrufszeitpunkt im unterstützten lokalen Kalender"
  | some time => .check "Prüfung betrifft einen zu diesem Zeitpunkt bereits erteilten Auftrag" (q.order.issued.atTime ≤ time)]

private def TimeQuestion.againstExact (v : TimeQuestion) (cutoff : Moment) (side : Side) (source : String) : Guard :=
  if before v.when cutoff then .check "Geprüfter Zeitpunkt liegt vor dem konkreten Grenzereignis" side.beforeAnchor
  else if before cutoff v.when then .check "Geprüfter Zeitpunkt liegt nach dem konkreten Grenzereignis" !side.beforeAnchor
  else match v.relativeOrderAtSharedMark with
    | .requestBeforeAnchor | .bySameLegalMoment =>
      .check "Bei gleicher Marke ist der Widerruf bereits vorher oder gleichzeitig wirksam" side.beforeAnchor
    | .requestAfterAnchor =>
      .check "Bei gleicher Marke folgt der Widerruf nachweislich auf das Grenzereignis" !side.beforeAnchor
    | .unknown => gap source "Rechtliche Reihenfolge des Widerrufs und des Grenzereignisses bei gleicher Zeitmarke"
    | .disputed => fact source "Rechtliche Reihenfolge bei gleicher Zeitmarke ist streitig" .disputed

private def TimeQuestion.againstReceipt (v : TimeQuestion) (r : LegalReceiptTime) (side : Side) : Guard :=
  match r with
  | .exact _ cutoff => v.againstExact cutoff side accessSource
  | .duringDay day =>
    match compare v.when.day day with
    | .lt => .check "Widerrufszeitpunkt liegt vor dem fiktiven Zugangstag" side.beforeAnchor
    | .gt => .check "Widerrufszeitpunkt liegt nach dem fiktiven Zugangstag" !side.beforeAnchor
    | .eq => gap accessSource "Nur der fiktive Zugangstag ist belegt. Die Reihenfolge innerhalb dieses Tages ist offen"

private def TimeQuestion.againstPrecedingDay (v : TimeQuestion) (calendar : Calendar) (day : Date)
    (side : Side) (source : String) : Guard :=
  calendar.withBusinessDay .backward day 1 source fun previous =>
    .check "Widerruf fällt spätestens auf das Ende des vorausgehenden Geschäftstags"
      (side.beforeAnchor == v.when.noLaterThan (lastMoment previous))

inductive InitiationRoute where
  | directFromPayer
  | initiationService (provider : String) (qualifiesUnderZag : Evidence)
  | byOrThroughPayee (payee : String)
  | unknown | disputed
  deriving Repr

structure ConsentCutoff where
  scope : Reference
  order : String
  payer : String
  recipient : String
  received : DatedEvent
  applicableConsentToExactPayment : Evidence := .unknown
  deriving Repr

def ConsentCutoff.bound (a : ConsentCutoff) (q : OrderCase) (expected : String) : Guard := .all [
  .check "Zustimmung wurde genau für diesen Auftrag vom bestimmten Zahler an den gesetzlich maßgeblichen Empfänger erteilt"
    (a.scope == q.context.scope && a.order == q.order.id && a.payer == q.payment.payer &&
      a.recipient == expected && !expected.isEmpty),
  a.received.observed q.context.contract.asOf "Zustimmung erreicht den für diesen Auslösungsweg maßgeblichen Dienstleister oder Empfänger" consentSource,
  chronology consentSource [q.context.contract.concluded,q.order.issued,a.received.event],
  fact consentSource "Bei dieser Erklärung handelt es sich um die einschlägige rechtlich erteilte Zustimmung zu genau diesem Auftrag"
    a.applicableConsentToExactPayment]

structure DirectDebit where
  scope : Reference
  order : String
  agreedDueDate : Datum Date
  legallyClassifiedAsDirectDebit : Evidence := .unknown
  deriving Repr

def DirectDebit.withDueDate (d : DirectDebit) (q : OrderCase) (next : Date → Guard) : Guard := .all [
  .check "Lastschrifttatbestand und vereinbarter Termin betreffen genau diesen Auftrag"
    (d.scope == q.context.scope && d.order == q.order.id),
  fact debitSource "Es handelt sich konkret um eine Lastschrift" d.legallyClassifiedAsDirectDebit,
  d.agreedDueDate.checked "Vereinbarter Fälligkeitstag dieser Lastschrift" [debitSource] next]

structure OrdinaryArrangement where
  scope : Reference
  order : String
  route : InitiationRoute
  routeAppliesToExactlyThisPayment : Evidence := .unknown
  receipt : Datum (Option Receipt)
  consent : Datum (Option ConsentCutoff)
  debit : Datum (Option DirectDebit)
  schedule : Datum (Option Schedule)
  deriving Repr

def OrdinaryArrangement.correctRoute (a : OrdinaryArrangement) (q : OrderCase) : Guard :=
  let same := match a.route,q.order.route with
    | .directFromPayer,.direct _ => true
    | .initiationService name _,.throughInitiation observed _ => name == observed
    | .byOrThroughPayee name,.throughPayee observed => name == observed
    | _,_ => false
  match a.route,q.order.route with
  | .unknown,_ | _,.unknown => gap consentSource "Einander zugeordneter tatsächlicher und rechtlich maßgeblicher Auslösungsweg"
  | .disputed,_ | _,.disputed => fact consentSource "Auslösungsweg genau dieses Zahlungsauftrags ist streitig" .disputed
  | _,_ =>
    if same then .top
    else fact consentSource "Der festgestellte tatsächliche Weg des Zahlungsauftrags widerspricht dem behaupteten §-675p-Auslösungsweg"
      (if a.routeAppliesToExactlyThisPayment == .yes then .disputed else .no)

private def OrdinaryArrangement.forConsent (a : OrdinaryArrangement) (q : OrderCase) (v : TimeQuestion)
    (expected : String) (side : Side) : Guard :=
  a.consent.checked "Rechtlich maßgebliche Zustimmung für genau den konkreten Auslösungsweg" [consentSource] fun
    | none => .check "Rechtlich erteilte Zustimmung ist bis zum geprüften Zeitpunkt ausgeschlossen" side.beforeAnchor
    | some given => .all [given.bound q expected,
      given.received.localTime.checked "Zeitpunkt wirksamer Zustimmung zum konkreten Auslösungsweg" [consentSource] fun cutoff =>
        v.againstExact cutoff side consentSource]

private def OrdinaryArrangement.demandsPayeeApproval (a : OrdinaryArrangement) : Guard :=
  match a.route with
  | .initiationService .. | .byOrThroughPayee _ => fact payeeSource "Geprüfter Auslösungsweg wird von § 675p Abs. 2 erfasst" .yes
  | .directFromPayer => fact payeeSource "Geprüfter Auslösungsweg wird von § 675p Abs. 2 erfasst" .no
  | .unknown => gap payeeSource "Relevanz der Mitwirkung des Empfängers in diesem Auslösungsweg"
  | .disputed => fact payeeSource "Relevanz von § 675p Abs. 2 für spätere Widerrufszulassung ist streitig" .disputed

private def OrdinaryArrangement.routeClock (a : OrdinaryArrangement) (q : OrderCase) (v : TimeQuestion)
    (calendar : Calendar) (side : Side) : Guard :=
  match a.route with
  | .directFromPayer =>
    a.receipt.checked "Tatsächlich zugegangener Auftrag und allgemeiner Zugang nach § 675n" [accessSource] fun
      | none => .check "Rechtlich maßgeblicher Zugang beim Dienstleister des Zahlers fehlt zum geprüften Zeitpunkt" side.beforeAnchor
      | some received => received.withOrdinaryTime q calendar fun time => v.againstReceipt time side
  | .initiationService provider qualifies => .all [
    fact consentSource "Bezeichneter konkreter Dienst erfüllt die Einordnung als Zahlungsauslösedienst nach ZAG" qualifies,
    a.forConsent q v provider side]
  | .byOrThroughPayee payee => .all [
    .check "Dem richtigen Zahlungsempfänger wird für die konkrete Zahlung zugestimmt" (payee == q.payment.payee),
    a.forConsent q v payee side]
  | .unknown => gap consentSource "Gesetzlich maßgeblicher Auslösungsweg dieser Zahlung ist offen"
  | .disputed => fact consentSource "Gesetzlich maßgeblicher Auslösungsweg ist streitig" .disputed

private def OrdinaryArrangement.withScheduledClock (a : OrdinaryArrangement) (appointment : Schedule)
    (q : OrderCase) (next : Date → Guard) : Guard :=
  let receipt := (a.receipt.value?.join).toList.map (·.actual.event)
  let consistent := chronology agreedDateSource ([q.context.contract.concluded,q.order.issued] ++ receipt ++ appointment.events)
  if !consistent.established then consistent else appointment.withAgreedDay q next

private def OrdinaryArrangement.appointmentAt (a : OrdinaryArrangement) (v : TimeQuestion)
    (next : Option Schedule → Guard) : Guard :=
  a.schedule.checked "Einschlägiger vereinbarter Ausführungstermin oder belegtes Fehlen einer solchen Abrede" [agreedDateSource] fun
    | none => next none
    | some appointment =>
      match v.when.tick? with
      | none => gap agreedDateSource "Vereinbarter Ausführungstermin ist zum konkreten Widerrufszeitpunkt zu beurteilen"
      | some atTime =>
        if appointment.agreement.atTime < atTime then next (some appointment)
        else if atTime < appointment.agreement.atTime then next none
        else .any [
          .all [fact agreedDateSource "Terminabrede gilt zum konkreten Widerrufszeitpunkt bei gleicher Marke schon"
            v.schedulingAlreadyInForceAtSharedMark, next (some appointment)],
          .all [.deny (fact agreedDateSource "Terminabrede gilt bei gleicher Marke bereits"
            v.schedulingAlreadyInForceAtSharedMark), next none]]

private def OrdinaryArrangement.windowForEstablishedRoute (a : OrdinaryArrangement) (q : OrderCase)
    (v : TimeQuestion) (calendar : Calendar) (side : Side) : Guard :=
  a.debit.checked "Einschlägige Lastschrift oder belegtes Fehlen dieses besonderen Weges" [debitSource] fun debit =>
    a.appointmentAt v fun scheduled =>
      match debit,scheduled with
      | none,none => a.routeClock q v calendar side
      | some d,none => .all [a.demandsPayeeApproval,
        calendar.bound q q.context.scope.serviceProvider debitSource,
        d.withDueDate q fun date => v.againstPrecedingDay calendar date side debitSource]
      | none,some appointment => .all [
        calendar.bound q q.context.scope.serviceProvider agreedDateSource,
        a.withScheduledClock appointment q fun date => v.againstPrecedingDay calendar date side agreedDateSource]
      | some d,some appointment =>
        let directDebit : Guard := .all [a.demandsPayeeApproval,calendar.bound q q.context.scope.serviceProvider debitSource,
          d.withDueDate q fun date => v.againstPrecedingDay calendar date side debitSource]
        let planned : Guard := .all [calendar.bound q q.context.scope.serviceProvider agreedDateSource,
          a.withScheduledClock appointment q fun date => v.againstPrecedingDay calendar date side agreedDateSource]
        if directDebit.established && planned.established then .all [directDebit,planned]
        else if directDebit.established false && planned.established false then .bottom
        else gap agreedDateSource "Die konkret kollidierenden Lastschrift- und Terminfristen sind in ihrem Verhältnis noch zu beurteilen"

def OrdinaryArrangement.window (a : OrdinaryArrangement) (q : OrderCase) (v : TimeQuestion) (calendar : Calendar)
    (side : Side) : Guard :=
  let route := a.correctRoute q
  if !route.established then route
  else .all [
    .check "Frist- und Auslösungsakte beziehen sich auf denselben bestimmten Auftrag"
      (a.scope == q.context.scope && a.order == q.order.id),
    fact accessSource "Der konkret festgestellte Auslösungsweg gehört zu genau diesem Auftrag"
      a.routeAppliesToExactlyThisPayment,
    a.windowForEstablishedRoute q v calendar side]

structure PayeeAssent where
  scope : Reference
  order : String
  payee : String
  declared : DatedEvent
  consentsSpecificallyToThisRevocation : Evidence := .unknown
  consentAlreadyOperativeAtSharedMark : Evidence := .unknown
  deriving Repr

/-- Die Frage betrifft einen Zeitpunkt, in dem die spätere Zulassung wirksam war.
    Ein vor dieser Zulassung erklärter, später angenommener Widerruf braucht
    für seinen rechtlichen Wirkungszeitpunkt eine eigene Feststellung. -/
structure LateAgreement where
  scope : Reference
  order : String
  paymentUser : String
  actualRelevantProvider : String
  agreed : DatedEvent
  agreementActuallyPermitsThisRevocation : Evidence := .unknown
  legalAtSharedMark : Evidence := .unknown
  assent : Datum (Option PayeeAssent)
  providerIsTheLegallyRelevantPartyForTheLateRevocation : Evidence := .unknown
  completedExecution : Datum (Option DatedEvent) := .unknown
  completedAfterOrderAtSharedMark : Evidence := .unknown
  revocationBeforeCompletionAtSharedMark : Evidence := .unknown
  deriving Repr

private def LateAgreement.providerInRoute (a : OrdinaryArrangement) (q : OrderCase) (who : String) : Guard :=
  match a.route with
  | .initiationService provider _ =>
    .check "Jeweiliger Zahlungsdienstleister ist der bezeichnete Auslösedienst oder der Anbieter des Zahlers"
      (!who.isEmpty && (who == provider || who == q.context.scope.serviceProvider))
  | .directFromPayer | .byOrThroughPayee _ =>
    .check "Jeweiliger Anbieter gehört zum konkreten Zahlungsauftrag des Zahlers" (who == q.context.scope.serviceProvider)
  | .unknown => gap lateSource "Im Zusammenhang mit genau diesem Widerruf maßgeblicher Dienstleister"
  | .disputed => fact lateSource "Für die konkrete Vereinbarung maßgeblicher Dienstleister ist streitig" .disputed

private def LateAgreement.beforeCompletedPull (a : LateAgreement) (o : OrdinaryArrangement) (v : TimeQuestion)
    (q : OrderCase) : Guard :=
  match o.route with
  | .byOrThroughPayee _ =>
    a.completedExecution.checked "Konkreter Vollzug dieser empfängerbezogenen Zahlung zum geprüften Widerrufszeitpunkt" [lateSource] fun
      | none => fact lateSource "Ausführung des konkret geprüften Zahlungsvorgangs ist noch nicht beendet" .yes
      | some completion => .all [
        completion.observed q.context.contract.asOf "Ausführung genau dieser Zahlung wurde beendet" lateSource,
        chronology lateSource [q.context.contract.concluded,q.order.issued,a.agreed.event,completion.event],
        ordered q.order.issued completion.event a.completedAfterOrderAtSharedMark
          "Vollzug des betroffenen Zahlungsauftrags liegt nach seiner Erteilung" lateSource,
        completion.localTime.checked "Rechtlich maßgebliches Ende dieser Zahlung" [lateSource] fun ended =>
          if before v.when ended then .top
          else if before ended v.when then
            fact lateSource "Späte Zulassung erfasst keine beim Widerruf bereits beendete empfängerbezogene Zahlung" .no
          else fact lateSource "Bei gleicher Zeitmarke trat Vollzugsende erst nach dem konkret untersuchten Widerruf ein"
            a.revocationBeforeCompletionAtSharedMark]
  | _ => .top

def LateAgreement.admits (a : LateAgreement) (q : OrderCase) (o : OrdinaryArrangement) (v : TimeQuestion) : Guard :=
  let reachedBy (point : DatedEvent) (sameMark : Evidence) (source : String) :=
    point.localTime.checked "Zeitpunkt, zu dem die Zulassung konkret wirksam vereinbart wurde" [source] fun t =>
      if before t v.when then .top
      else if before v.when t then .bottom
      else fact source "Wirksame Zulassung bestand bei gleicher Marke schon für genau diesen Vorgang" sameMark
  .all [
    .check "Vereinbarung über späteren Widerruf gehört zu diesem Nutzer und konkreten Zahlungsauftrag"
      (a.scope == q.context.scope && a.order == q.order.id && a.paymentUser == q.payment.payer),
    providerInRoute o q a.actualRelevantProvider,
    fact lateSource "Vereinbarung bindet genau den für diesen späteren Widerruf zuständigen Anbieter"
      a.providerIsTheLegallyRelevantPartyForTheLateRevocation,
    a.agreed.observed q.context.contract.asOf "Mit dem maßgeblichen Anbieter vereinbarte Zulassung liegt vor" lateSource,
    chronology lateSource [q.context.contract.concluded,q.order.issued,a.agreed.event],
    reachedBy a.agreed a.legalAtSharedMark lateSource,
    a.beforeCompletedPull o v q,
    fact lateSource "Der Zahlungsdienstnutzer und der jeweilige Anbieter haben späteren Widerruf für genau diesen Auftrag zugelassen"
      a.agreementActuallyPermitsThisRevocation,
    let needs := o.demandsPayeeApproval
    if needs.established then
      a.assent.checked "Zusätzliche Zustimmung des Zahlungsempfängers in dem von § 675p Abs. 2 erfassten Fall" [payeeSource] fun
        | none => fact payeeSource "Zustimmung des Zahlungsempfängers zu genau diesem Widerruf" .no
        | some assent => .all [
          .check "Zustimmung gehört zum Empfänger genau dieser widerrufenen Zahlung"
            (assent.scope == q.context.scope && assent.order == a.order && assent.payee == q.payment.payee),
          assent.declared.observed q.context.contract.asOf "Zustimmung des Zahlungsempfängers zum späteren Widerruf" payeeSource,
          chronology payeeSource [q.context.contract.concluded,q.order.issued,a.agreed.event,assent.declared.event],
          reachedBy assent.declared assent.consentAlreadyOperativeAtSharedMark payeeSource,
          fact payeeSource "Zahlungsempfänger stimmt dem konkret bezeichneten späteren Widerruf zu"
            assent.consentsSpecificallyToThisRevocation]
    else if needs.established false then .top else needs]

structure SystemOrder where
  scope : Reference
  order : String
  system : String
  issuingParticipant : String
  benefitingParticipant : String
  cutoff : Datum Moment
  participantsAndSystemRulesLegallyAssigned : Evidence := .unknown
  deriving Repr

inductive SystemScope where
  | ordinary (confirmedNoRelevantSystemRule : Evidence)
  | systemic (admitted : SystemOrder)
  | unknown | disputed
  deriving Repr

def SystemScope.irrevocable (s : SystemScope) (q : OrderCase) (v : TimeQuestion) : Guard :=
  match s with
  | .ordinary confirmed => .deny (fact systemSource "Kein einschlägiger Teilnehmervorgang in diesem Zahlungssystem festgestellt" confirmed)
  | .systemic actual => .all [
    .check "Regel gehört zum genau bestimmten Teilnehmerauftrag zugunsten einer anderen teilnehmenden Person"
      (actual.scope == q.context.scope && actual.order == q.order.id && !actual.system.isEmpty &&
        actual.issuingParticipant == v.initiatedBy && actual.benefitingParticipant == q.payment.payee &&
        actual.issuingParticipant != actual.benefitingParticipant),
    fact systemSource "Teilnehmerstellung, Systemregeln und zugehöriger Geltungsbereich sind rechtlich festgestellt"
      actual.participantsAndSystemRulesLegallyAssigned,
    actual.cutoff.checked "In dessen Systemregeln für genau diesen Auftrag bestimmter Zeitpunkt" [systemSource] fun cutoff =>
      .check "Systemgrenze ist für diesen Teilnehmerauftrag erreicht" (cutoff.noLaterThan v.when)]
  | .unknown => gap systemSource "Ob besondere Regeln eines Zahlungsverkehrssystems für diesen Auftrag gelten"
  | .disputed => fact systemSource "Zahlungsverkehrssystem und Regelauswirkung sind streitig" .disputed

inductive SmallScope where
  | reviewedNone (confirmedNoApplicableDeparture : Evidence)
  | knownInstrument (small : SmallInstrument) (departure : Deviation)
  | unknown | disputed
  deriving Repr

def SmallScope.removesRevocability (s : SmallScope) (q : OrderCase) (v : TimeQuestion) : Guard :=
  match s with
  | .reviewedNone confirmed => .deny (fact SmallValuePaymentInstruments.revocationSource
      "Wirksam vereinbarte Kleinbetragsabweichung zu diesem Zeitpunkt ist ausgeschlossen" confirmed)
  | .knownInstrument small departure =>
    if departure.caseId != q.order.id || v.when.tick? != some departure.affected.atTime then
      gap SmallValuePaymentInstruments.revocationSource "Abbedingungsprüfung betrifft den konkret geprüften Widerrufszeitpunkt und Auftrag"
    else departure.permitted small q.context .revocation
  | .unknown => gap SmallValuePaymentInstruments.revocationSource "Konkrete Kleinbetragsausnahme zur Widerrufsmöglichkeit"
  | .disputed => fact SmallValuePaymentInstruments.revocationSource "Konkrete Kleinbetragsausnahme ist streitig" .disputed

structure RevocationTerms where
  standard : OrdinaryArrangement
  calendar : Calendar
  lateTerms : Datum (Option LateAgreement)
  system : SystemScope
  smallInstrument : SmallScope
  ordinarySectionApplies : Evidence := .unknown
  deriving Repr

def RevocationTerms.withPermissionScope (terms : RevocationTerms) (q : OrderCase) (v : TimeQuestion)
    (continuation : Guard) : Guard := .all [
  v.bound q accessSource,
  fact accessSource "§ 675p gilt für diesen Auftrag und Zeitpunkt in der überprüften Reichweite" terms.ordinarySectionApplies,
  .deny (terms.system.irrevocable q v),
  .deny (terms.smallInstrument.removesRevocability q v),
  continuation]

def RevocationTerms.lateAllowed (terms : RevocationTerms) (q : OrderCase) (v : TimeQuestion) : Guard := .all [
  terms.standard.window q v terms.calendar .ordinaryDeadlinePassed,
  terms.lateTerms.checked "Konkrete Vereinbarung zum späteren Widerruf" [lateSource] fun
    | none => fact lateSource "Späterer Widerruf wurde wirksam zwischen den maßgeblichen Parteien vereinbart" .no
    | some agreement => agreement.admits q terms.standard v]

def RevocationTerms.possible (terms : RevocationTerms) (q : OrderCase) (v : TimeQuestion) : Guard :=
  terms.withPermissionScope q v (.any [
    terms.standard.window q v terms.calendar .stillRevocable,
    terms.lateAllowed q v])

structure ActualRevocation where
  scope : Reference
  order : String
  payer : String
  addressedTo : String
  reached : DatedEvent
  isLegallyTheRevocationOfThisOrder : Evidence := .unknown
  issuedBeforeRevocationAtSharedMark : Evidence := .unknown
  deriving Repr

def ActualRevocation.bound (a : ActualRevocation) (q : OrderCase) (v : TimeQuestion) : Guard := .all [
  .check "Wirklich erklärte Anweisung widerruft denselben Auftrag zu genau dem geprüften Zeitpunkt"
    (a.scope == v.scope && a.order == v.order && a.payer == v.initiatedBy &&
      !a.addressedTo.isEmpty && v.when.tick? == some a.reached.event.atTime),
  .check "Erklärung erreicht den eigenen Anbieter oder einen konkret beteiligten Empfangs- oder Auslösungsakteur"
    (a.addressedTo == q.context.scope.serviceProvider || match q.order.route with
     | .throughInitiation provider _ => a.addressedTo == provider
     | .throughPayee payee => a.addressedTo == payee
     | _ => false),
  a.reached.observed q.context.contract.asOf "Tatsächliche Erklärung zum Widerruf genau dieses Zahlungsauftrags" accessSource,
  chronology accessSource [q.context.contract.concluded,q.order.issued,a.reached.event],
  ordered q.order.issued a.reached.event a.issuedBeforeRevocationAtSharedMark
    "Tatsächliche Widerrufserklärung betrifft bereits erteilten Auftrag" accessSource,
  fact accessSource "Erklärung ist dem zuständigen Anbieter zugegangen und widerruft rechtlich genau diesen Zahlungsauftrag"
    a.isLegallyTheRevocationOfThisOrder]

def ActualRevocation.operates (a : ActualRevocation) (q : OrderCase) (v : TimeQuestion) (terms : RevocationTerms) : Guard :=
  let ordinary := terms.standard.window q v terms.calendar .stillRevocable
  let late := terms.lateAllowed q v
  .all [a.bound q v,terms.withPermissionScope q v (.any [ordinary,
    .all [late,terms.lateTerms.checked "Die tatsächlich erreichte Stelle ist an die konkrete spätere Abrede gebunden" [lateSource] fun
      | none => .bottom
      | some allowed => .check "Empfänger der Widerrufserklärung ist derselbe Anbieter, der die spätere Zulassung vereinbart hat"
          (a.addressedTo == allowed.actualRelevantProvider)]])]

/-- § 675j prüft eine andere Erklärung. Übernommen wird nur die
    Widerrufsmöglichkeit des Auftrags an dem für die Zustimmung erheblichen Zeitpunkt. -/
def consentWithdrawalUnderSection675j (w : Withdrawal) (g : Grant) (subject : PaymentAuthorization.Subject)
    (q : OrderCase) (v : TimeQuestion) (terms : RevocationTerms) : Guard := .all [
  .check "Widerruf der Zustimmung und zeitliche Prüfung gehören zum rechtlich gleichen Auftrag und Empfangszeitpunkt"
    (w.scope == v.scope && subject.scope == q.context.scope && subject.order.id == q.order.id &&
      subject.transaction.id == q.payment.id && v.when.tick? == some w.received.atTime),
  terms.possible q v,
  ({w with revocable := .decidedUnderSection675p q.order.id .yes} : Withdrawal).revokesIndividual g subject q.context]

structure RevocationFee where
  request : Fee
  handled : Occurrence
  actualWorkForThisLawfulLateRevocation : Evidence := .unknown
  actedAfterRevocationAtSharedMark : Evidence := .unknown
  deriving Repr

def RevocationFee.owed (f : RevocationFee) (actual : ActualRevocation) (q : OrderCase)
    (v : TimeQuestion) (terms : RevocationTerms) : Guard × Option Nat :=
  let allowed := .all [
    actual.operates q v terms,terms.withPermissionScope q v (terms.lateAllowed q v),
    q.context.framework feeSource,
    .check "Bearbeitungsentgelt ist dem widerrufenen Zahlungsauftrag und dem beteiligten Rahmenvertragsanbieter zugeordnet"
      (f.request.item == q.order.id && actual.addressedTo == q.context.scope.serviceProvider),
    f.handled.observed q.context.contract.asOf "Bearbeitung des gesetzlich erlaubten späten Widerrufs ist tatsächlich erfolgt" [feeSource],
    chronology feeSource [q.context.contract.concluded,q.order.issued,actual.reached.event,f.handled,f.request.agreement],
    ordered actual.reached.event f.handled f.actedAfterRevocationAtSharedMark
      "Bearbeitung erfolgt nach dem zugeordneten tatsächlichen Widerruf" feeSource,
    fact feeSource "Genau diese Bearbeitung erfolgte aufgrund eines gesetzlich zugelassenen verspäteten Widerrufs"
      f.actualWorkForThisLawfulLateRevocation]
  let assigned : Fee := {f.request with basis := .ancillary (.specificallyAssessed
    ⟨q.context.scope,q.order.id,.processingLateRevocation,f.handled,if allowed.established then .yes else .unknown,.unknown⟩)}
  let fee := assigned.amountOwed q.context
  let result := .all [allowed,fee.1]
  (result,if result.established then fee.2 else none)

end GermanLegalLean.BGB.PaymentOrderRevocation
