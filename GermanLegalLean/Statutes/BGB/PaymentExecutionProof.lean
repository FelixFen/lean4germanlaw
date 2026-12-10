import GermanLegalLean.Statutes.BGB.PaymentAuthorizationProof
import GermanLegalLean.Statutes.BGB.PaymentTransferAmounts

namespace GermanLegalLean.BGB.PaymentExecutionProof

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceAgreements (DatedEvent ordered)
open PaymentTransferAmounts (ComponentReference)
open SmallValuePaymentInstruments (SmallInstrument Deviation)
open Obligations (Datum)

abbrev burdenSource := "bgb.676.0.1.provider-must-prove-reliable-execution-in-dispute"
abbrev recordingSource := "bgb.676.0.1.proper-transaction-recording"
abbrev bookingSource := "bgb.676.0.1.proper-transaction-booking"
abbrev disturbanceSource := "bgb.676.0.1.no-technical-disruption-to-transaction"

inductive ServiceRelationship where
  | payerProvider
  | payeeProvider
  | initiationProvider
  deriving Repr

def ServiceRelationship.bound (r : ServiceRelationship) (c : PaymentTransferContext.Context)
    (own : PaymentServiceAgreements.Context) (source : String) : Guard :=
  match r with
  | .payerProvider =>
    if own.scope != c.order.context.scope then .check "Fremdes Vertragsverhältnis gehört nicht zum konkreten Zahlerauftrag" false
    else .all [
      own.common source,own.temporal.current c.order.payment.id own.evaluated source,
      .check "Zahlerdienstverhältnis wird zum selben Zeitpunkt wie der konkrete Auftrag ausgewertet"
        (own.evaluated.tick? == c.order.context.evaluated.tick?),
      if own.contract.concluded.name == c.order.context.contract.concluded.name &&
         own.contract.concluded.atTime == c.order.context.contract.concluded.atTime then .top
      else fact source "Zum identisch bezeichneten Zahlungsdienstverhältnis liegen widersprechende Schlussereignisse vor" .disputed]
  | .payeeProvider => c.recipientRelationship own source
  | .initiationProvider => .all [
    own.common source,own.temporal.current c.order.payment.id own.evaluated source,
    .check "Das benannte Auslösedienstverhältnis betrifft denselben Zahler und Bewertungszeitpunkt"
      (own.scope.user == c.order.payment.payer && own.evaluated.tick? == c.order.context.evaluated.tick?),
    match c.order.order.route with
    | .throughInitiation name _ => .check "Konkreter Auslöseanbieter ist identisch mit dem Anbieter des bezeichneten Vertrags"
        (own.scope.serviceProvider == name)
    | .unknown => gap source "Auslösedienstleistung bei genau dieser transaktionsbezogenen Beweisfrage"
    | .disputed => fact source "Auslösedienstleistung bei genau dieser Zahlung streitig" .disputed
    | _ => .bottom]

structure Dispute where
  subject : ComponentReference
  order : String
  role : ServiceRelationship
  relationship : PaymentServiceAgreements.Context
  claimant : String
  provider : String
  disputesProperExecution : Evidence := .unknown
  deriving Repr

def Dispute.bound (r : Dispute) (c : PaymentTransferContext.Context) : Guard :=
  let own := r.relationship
  .all [c.bound burdenSource,r.subject.matches c burdenSource,r.role.bound c own burdenSource,
    .check "Streit erfasst genau diesen Auftrag zwischen dem bezeichneten Nutzer und seinem zuständigen Dienstleister"
      (r.order == c.order.order.id && r.claimant == own.scope.user && r.provider == own.scope.serviceProvider),
    fact burdenSource "Ordnungsgemäße Ausführung dieses Vorgangs ist zwischen Nutzer und zuständigem Anbieter streitig"
      r.disputesProperExecution]

inductive BurdenRule where
  | statutory (ordinaryBurdenApplies : Evidence)
  | smallInstrument (instrument : SmallInstrument) (departure : Deviation) (boundToThisExecutionDispute : Evidence)
  | businessUser (specificTerms : PaymentTermsMandatory.Clause)
  | unknown | disputed
  deriving Repr

def BurdenRule.retains (r : BurdenRule) (d : Dispute) (c : PaymentTransferContext.Context) : Guard :=
  let own := d.relationship
  match r with
  | .statutory verified => fact burdenSource "Gesetzlicher Nachweis wurde für die konkret streitige Beweisfrage nicht wirksam abbedungen" verified
  | .smallInstrument instrument terms linked =>
    if terms.caseId != c.order.payment.id then gap burdenSource "Kleinbetragsabrede für genau den disputierten Zahlungsvorgang"
    else .all [fact burdenSource "Instrumentenabweichung ist auf die konkret streitige Durchführung dieses Vorgangs bezogen" linked,
      .deny (terms.permitted instrument own .proofOfExecution)]
  | .businessUser terms =>
    let targetsSection := match terms.target.location with | .payment676 none => true | _ => false
    let targetsThisDuty := targetsSection && terms.target.paragraph.isNone &&
      (terms.target.sentence.isNone || terms.target.sentence == some 1)
    if !targetsThisDuty || terms.scope != own.scope || terms.payment != c.order.payment.id then
      gap burdenSource "Geschäftskundenabrede betrifft nachweislich § 676 und genau dieses Zahlungsdienstverhältnis"
    else
      let coherent := chronology burdenSource [own.contract.concluded,c.order.order.issued,terms.agreed]
      if coherent.established then .deny (terms.professionalCanExcludeNorm (c.territoryFor own)) else coherent
  | .unknown => gap burdenSource "Anwendbarkeit der gesetzlichen Nachweispflicht für die konkret streitige Durchführung"
  | .disputed => fact burdenSource "Ausnahme von § 676 für diese Beweisfrage ist streitig" .disputed

def Dispute.providerHasBurden (d : Dispute) (c : PaymentTransferContext.Context) (rules : BurdenRule) : Guard := .all [
  d.bound c,rules.retains d c]

/-- Positive evidence is individual per technical subject. A dispute can be legally live
    even with a proved failure to execute, so the proof route never takes completed execution as a premise. -/
structure TechnicalRecords where
  subject : ComponentReference
  order : String
  producer : String
  recording : DatedEvent
  booking : Datum (Option DatedEvent)
  concreteAssignmentToThisProviderAndTransaction : Evidence := .unknown
  properRecording : Evidence := .unknown
  properBooking : Evidence := .unknown
  noRelevantTechnicalDisruption : Evidence := .unknown
  recordingAfterOrderAtSharedMark : Evidence := .unknown
  bookingAfterOrderAtSharedMark : Evidence := .unknown
  deriving Repr

def TechnicalRecords.bound (a : TechnicalRecords) (c : PaymentTransferContext.Context) (provider source : String) : Guard := .all [
  a.subject.matches c source,
  .check "Technische Unterlage gehört zum konkreten Auftrag und Vertragsdienstleister"
    (!provider.isEmpty && a.producer == provider && a.order == c.order.order.id),
  fact source "Technische Protokollierung ist diesem Zahlungsvorgang im eigenen Verantwortungsbereich des bezeichneten Anbieters zugeordnet"
    a.concreteAssignmentToThisProviderAndTransaction]

def TechnicalRecords.provesRecording (a : TechnicalRecords) (c : PaymentTransferContext.Context) (provider source : String) : Guard := .all [
  a.bound c provider source,
  a.recording.observed c.order.context.contract.asOf "Anbieter weist eine tatsächliche Protokollierung genau dieses Vorgangs nach" source,
  chronology source [c.order.context.contract.concluded,c.order.order.issued,a.recording.event],
  ordered c.order.order.issued a.recording.event a.recordingAfterOrderAtSharedMark
    "Technisch protokolliert wurde der bereits erteilte Vorgang in seinem konkreten Verlauf" source,
  fact source "Die tatsächlich vorgelegte Protokollierung bildet genau diesen Vorgang ordnungsgemäß ab" a.properRecording]

def TechnicalRecords.provesBooking (a : TechnicalRecords) (c : PaymentTransferContext.Context) (provider source : String) : Guard := .all [
  a.bound c provider source,
  a.booking.checked "Nachweis der tatsächlichen Verbuchung dieses Zahlungsvorgangs" [source] fun
    | none => .bottom
    | some book => .all [
      book.observed c.order.context.contract.asOf "Anbieter weist die tatsächliche Buchung des bezeichneten Vorgangs nach" source,
      chronology source [c.order.context.contract.concluded,c.order.order.issued,a.recording.event,book.event],
      ordered c.order.order.issued book.event a.bookingAfterOrderAtSharedMark
        "Tatsächliche Buchung gehört in die Durchführung des bereits erteilten Auftrags" source,
      fact source "Die nachgewiesene tatsächliche Buchung ist für genau diesen Vorgang ordnungsgemäß" a.properBooking]]

def TechnicalRecords.provesNoDisruption (a : TechnicalRecords) (c : PaymentTransferContext.Context) (provider source : String) : Guard := .all [
  a.bound c provider source,
  fact source "Der konkrete Vorgang wurde im eigenen Verantwortungsbereich des nachweispflichtigen Dienstleisters durch keine rechtlich erhebliche technische Störung beeinträchtigt"
    a.noRelevantTechnicalDisruption]

def TechnicalRecords.satisfies (a : TechnicalRecords) (d : Dispute) (c : PaymentTransferContext.Context) (r : BurdenRule) : Guard := .all [
  d.providerHasBurden c r,a.provesRecording c d.provider recordingSource,
  a.provesBooking c d.provider bookingSource,a.provesNoDisruption c d.provider disturbanceSource]

end GermanLegalLean.BGB.PaymentExecutionProof
