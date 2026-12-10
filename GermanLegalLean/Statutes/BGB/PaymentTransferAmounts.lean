import GermanLegalLean.Statutes.BGB.PaymentTransferContext

namespace GermanLegalLean.BGB.PaymentTransferAmounts

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceScope (Reference)
open PaymentServiceAgreements (DatedEvent ordered)
open Obligations (Datum)

abbrev transmissionSource := "bgb.675q.1.1.payer-provider-and-intermediaries-transfer-full-amount"
abbrev deductionSource := "bgb.675q.2.1.agreed-own-fee-may-be-deducted-before-credit"
abbrev separateSource := "bgb.675q.2.2.gross-and-fees-separately-disclosed"
abbrev ownChargesSource := "bgb.675q.3.1.each-party-bears-own-provider-charges-for-two-eea-endpoints"
abbrev excludedSource := "bgb.675q.4.1.1.full-transfer-rule-excluded-for-designated-eea-component"
abbrev deviationSource := "bgb.675q.4.1.2.deduction-and-disclosure-may-be-varied-for-designated-eea-component"

structure ComponentReference where
  scope : Reference
  payment : String
  part : String
  deriving Repr

def ComponentReference.matches (r : ComponentReference) (c : PaymentTransferContext.Context) (source : String) : Guard :=
  if r.scope == c.order.context.scope && r.payment == c.order.payment.id && r.part == c.geographic.component then .top
  else gap source "Prüfakte gehört genau zum konkreten Zahlungsauftrag und abgegrenzten Zahlungsteil"

def transferExcluded (c : PaymentTransferContext.Context) : Guard := .all [c.bound excludedSource,c.insideNamedException excludedSource]
def recipientTermsMayDepart (c : PaymentTransferContext.Context) : Guard := .all [c.bound deviationSource,c.insideNamedException deviationSource]

/-- Der Wortlaut regelt ausdrücklich den EWR-Innenteil. Für Außenteile
    legt die Begründung eine weitergehende Lesart nahe. -/
inductive OuterTransferReading where
  | statutoryDefault
  | materialsReadAsExclusion
  | undetermined
  deriving Repr

def OuterTransferReading.applies (r : OuterTransferReading) (c : PaymentTransferContext.Context) : Guard :=
  let third := c.geographic.thirdStateScope
  if third.established false then .top
  else match r with
    | .statutoryDefault => .top
    | .materialsReadAsExclusion => .deny third
    | .undetermined => gap transmissionSource "Anwendbarkeit des § 675q Abs. 1 im Außenteil, Wortlaut und Gesetzesbegründung"

inductive SenderRole where
  | payerProvider | intermediary | unknown | disputed
  deriving Repr

structure Transfer where
  component : ComponentReference
  sender : String
  site : String
  role : SenderRole
  arrivalProvider : String
  exactTransmitted : DatedEvent
  originalMinorUnits : Datum Nat
  forwardedMinorUnits : Datum Nat
  onSameAmountBasis : Evidence := .unknown
  isActualForwardingTowardPayeeProvider : Evidence := .unknown
  legallyExcludedByActualOuterTerm : Evidence := .unknown
  forwardedAfterOrderAtSameMark : Evidence := .unknown
  deriving Repr

def Transfer.identifiedActor (x : Transfer) (c : PaymentTransferContext.Context) : Guard :=
  match x.role with
  | .payerProvider => .all [
    .check "Handelnder Anbieter ist der konkrete Zahlungsdienstleister des Zahlers" (x.sender == c.order.context.scope.serviceProvider),
    c.knownSite x.sender x.site .payersProvider transmissionSource]
  | .intermediary => c.knownSite x.sender x.site .intermediateOnly transmissionSource
  | .unknown => gap transmissionSource "Beteiligung der handelnden Stelle als Zahlerdienstleister oder zwischengeschaltete Stelle"
  | .disputed => fact transmissionSource "Rolle der tatsächlich handelnden Stelle ist streitig" .disputed

def Transfer.fullTransferOwed (x : Transfer) (c : PaymentTransferContext.Context) (outer : OuterTransferReading) : Guard := .all [
  c.bound transmissionSource,x.component.matches c transmissionSource,x.identifiedActor c,
  .check "Übermittlung ist an den Zahlungsdienstleister des bezeichneten Zahlungsempfängers gerichtet"
    (x.arrivalProvider == c.recipientProvider),
  .deny (transferExcluded c),outer.applies c,
  if (c.geographic.thirdStateScope).established false then .top
  else .deny (fact transmissionSource "Für genau diese Übermittlung im Außenteil greift eine wirksame abweichende Abrede nach § 675e Abs. 2 Nr. 2"
      x.legallyExcludedByActualOuterTerm)]

def Transfer.fullAmountArranged (x : Transfer) (c : PaymentTransferContext.Context) (outer : OuterTransferReading) : Guard := .all [
  x.fullTransferOwed c outer,
  x.exactTransmitted.observed c.order.context.contract.asOf "Konkrete Übermittlung der handelnden Stelle" transmissionSource,
  chronology transmissionSource [c.order.context.contract.concluded,c.order.order.issued,x.exactTransmitted.event],
  ordered c.order.order.issued x.exactTransmitted.event x.forwardedAfterOrderAtSameMark
    "Der Zahlungsauftrag wurde vor der tatsächlichen Übermittlung erteilt" transmissionSource,
  fact transmissionSource "Die Übermittlung betrifft genau den Weg zum bezeichneten Empfängerdienstleister"
    x.isActualForwardingTowardPayeeProvider,
  let comparable := fact transmissionSource
    "Zahlungsbetrag und ausgehender Betrag sind auf derselben Währungs- und Vergleichsgrundlage bestimmt" x.onSameAmountBasis
  if !comparable.established then comparable
  else .all [comparable,
    x.originalMinorUnits.checked "Zahlungsbetrag des bezeichneten Vorgangs" [transmissionSource] fun original =>
      x.forwardedMinorUnits.checked "Tatsächlich von dieser Stelle übermittelter Betrag" [transmissionSource] fun sent =>
        .check "Der betreffende Zahlungsbetrag wurde ungekürzt weiterübermittelt" (original == sent)]]

inductive RecipientPosition where
  | priorDeduction | separateInformation
  deriving BEq, Repr

structure RecipientVariance where
  subject : ComponentReference
  relationship : Reference
  position : RecipientPosition
  agreed : DatedEvent
  applicableToThisPosition : Evidence := .unknown
  agreementBeforeRelevantActAtSameMark : Evidence := .unknown
  deriving Repr

inductive RecipientRegime where
  | statutory (noApplicableContraryTermEstablished : Evidence)
  | assessment (variance : RecipientVariance)
  | unknown | disputed
  deriving Repr

def RecipientRegime.ordinaryApplies (r : RecipientRegime) (c : PaymentTransferContext.Context) (payee : PaymentServiceAgreements.Context)
    (position : RecipientPosition) (act : DatedEvent) (source : String) : Guard :=
  match r with
  | .statutory closed => fact source "Für diese konkrete Position gilt der gesetzliche Regelfall" closed
  | .assessment t =>
    let matchScope := t.subject.matches c deviationSource
    if !matchScope.established || t.relationship != payee.scope || t.position != position then
      gap deviationSource "Etwaige Abweichung muss dieselbe Empfängerbeziehung, Zahlungsposition und denselben Teil erfassen"
    else .deny (.all [
      .any [recipientTermsMayDepart c,c.geographic.thirdStateScope],
      t.agreed.observed payee.contract.asOf "Abweichende Regelung ist rechtlich wirksam vereinbart" deviationSource,
      chronology deviationSource [payee.contract.concluded,t.agreed.event,act.event],
      ordered t.agreed.event act.event t.agreementBeforeRelevantActAtSameMark
        "Abweichende Vereinbarung gilt schon für diesen Vorgang" deviationSource,
      fact deviationSource "Abweichung erfasst genau diese gesetzliche Position und den bezeichneten Teil"
        t.applicableToThisPosition])
  | .unknown => gap source "Wirksamkeit einer für die konkrete Position geltenden gesetzlichen oder abweichenden Regelung"
  | .disputed => fact source "Anwendbares vertragliches Regelungsregime für diese Position ist streitig" .disputed

structure FeeDeduction where
  subject : ComponentReference
  payeeRelationship : PaymentServiceAgreements.Context
  agreement : DatedEvent
  received : DatedEvent
  retained : DatedEvent
  credited : DatedEvent
  receivedMinorUnits : Datum Nat
  chargeMinorUnits : Datum Nat
  creditedMinorUnits : Datum Nat
  chargeActuallyOwedToThisProvider : Evidence := .unknown
  deductionSpecificallyAgreedWithPayee : Evidence := .unknown
  sameAmountBasis : Evidence := .unknown
  receiptAfterOrderAtSameMark : Evidence := .unknown
  relationshipBeforeDeductionAtSameMark : Evidence := .unknown
  agreementBeforeDeductionAtSameMark : Evidence := .unknown
  receiptBeforeDeductionAtSameMark : Evidence := .unknown
  deductionBeforeCreditAtSameMark : Evidence := .unknown
  deriving Repr

def FeeDeduction.bound (d : FeeDeduction) (c : PaymentTransferContext.Context) : Guard := .all [
  d.subject.matches c deductionSource,c.recipientRelationship d.payeeRelationship deductionSource,
  d.received.observed d.payeeRelationship.contract.asOf "Betrag erreicht den konkreten Empfängerdienstleister" deductionSource,
  d.retained.observed d.payeeRelationship.contract.asOf "Der konkrete Betrag wird von diesem Anbieter abgezogen" deductionSource,
  d.credited.observed d.payeeRelationship.contract.asOf "Der bezeichnete Nettobetrag wird dem Zahlungsempfänger gutgeschrieben" deductionSource,
  chronology deductionSource [c.order.order.issued,d.payeeRelationship.contract.concluded,d.agreement.event,
    d.received.event,d.retained.event,d.credited.event],
  ordered c.order.order.issued d.received.event d.receiptAfterOrderAtSameMark
    "Übermittelter Zahlungsbetrag gehört zu dem dafür bereits erteilten Auftrag" deductionSource,
  ordered d.payeeRelationship.contract.concluded d.retained.event d.relationshipBeforeDeductionAtSameMark
    "Bei Abzug besteht das konkret geprüfte Zahlungsdienstverhältnis" deductionSource,
  ordered d.received.event d.retained.event d.receiptBeforeDeductionAtSameMark
    "Der abgezogene Betrag gehört zur bereits erhaltenen Übermittlung" deductionSource,
  ordered d.retained.event d.credited.event d.deductionBeforeCreditAtSameMark
    "Abzug von der Übermittlung erfolgt vor Erteilung der Gutschrift" deductionSource]

def FeeDeduction.accounting (d : FeeDeduction) (next : Nat → Nat → Guard) : Guard :=
  let comparable := fact deductionSource
    "Brutto, eigenes Entgelt und Gutschrift sind in derselben maßgeblichen Einheit bestimmt" d.sameAmountBasis
  if !comparable.established then comparable
  else .all [comparable,
    d.receivedMinorUnits.checked "Bruttobetrag beim geprüften Zahlungsempfängeranbieter" [deductionSource] fun total =>
      d.chargeMinorUnits.checked "Abgezogenes konkret geschuldetes Anbieterentgelt" [deductionSource] fun fee =>
        d.creditedMinorUnits.checked "Tatsächlich gutgeschriebener Betrag" [deductionSource] fun net =>
          .all [.check "Positiver Abzug und Gutschrift ergeben zusammen den empfangenen Betrag" (0 < fee && net + fee == total),next total fee]]

def FeeDeduction.allowed (d : FeeDeduction) (c : PaymentTransferContext.Context) (regime : RecipientRegime) : Guard := .all [
  c.bound deductionSource,d.bound c,
  regime.ordinaryApplies c d.payeeRelationship .priorDeduction d.retained deductionSource,
  d.agreement.observed d.payeeRelationship.contract.asOf "Die Abrede mit dem Zahlungsempfänger ist tatsächlich getroffen" deductionSource,
  ordered d.agreement.event d.retained.event d.agreementBeforeDeductionAtSameMark
    "Abzug ist zum konkreten Zeitpunkt bereits mit dem Zahlungsempfänger vereinbart" deductionSource,
  fact deductionSource "Abgezogener Betrag steht genau diesem Dienstleister als Entgelt zu" d.chargeActuallyOwedToThisProvider,
  fact deductionSource "Die Abrede erlaubt für die konkrete Zahlung diesen vorgelagerten Abzug" d.deductionSpecificallyAgreedWithPayee,
  d.accounting (fun _ _ => .top)]

def FeeDeduction.separateInformationOwed (d : FeeDeduction) (c : PaymentTransferContext.Context) (deductionRegime informationRegime : RecipientRegime) : Guard :=
  .all [d.allowed c deductionRegime,
    informationRegime.ordinaryApplies c d.payeeRelationship .separateInformation d.credited separateSource]

inductive DisclosureType where
  | frameworkPayment | separatePayment | unknown | disputed
  deriving Repr

structure RecipientDisclosure where
  subject : ComponentReference
  sender : String
  recipient : String
  received : DatedEvent
  model : DisclosureType
  originalFullAmountMinorUnits : Datum Nat
  grossReported : Datum Nat
  feeReported : Datum Nat
  lineItemsAreSeparateAndUseSameAmountBasis : Evidence := .unknown
  allRelevantArt248TimingAndForm : Evidence := .unknown
  creditBeforeDisclosureAtSameMark : Evidence := .unknown
  originalAmountIndependentlyAssignedToThisPayment : Evidence := .unknown
  deriving Repr

def RecipientDisclosure.fulfilled (r : RecipientDisclosure) (d : FeeDeduction) (c : PaymentTransferContext.Context)
    (deductionRegime informationRegime : RecipientRegime) : Guard := .all [
  d.separateInformationOwed c deductionRegime informationRegime,r.subject.matches c separateSource,
  .check "Bruttoentgelt und Zahlungsbetrag sind dem richtigen Zahlungsempfänger von dessen Anbieter mitgeteilt"
    (r.sender == c.recipientProvider && r.recipient == c.order.payment.payee),
  r.received.observed d.payeeRelationship.contract.asOf "Konkrete Unterrichtung über den Zahlungsvorgang ist angekommen" separateSource,
  chronology separateSource [c.order.order.issued,d.payeeRelationship.contract.concluded,d.agreement.event,
    d.received.event,d.retained.event,d.credited.event,r.received.event],
  ordered d.credited.event r.received.event r.creditBeforeDisclosureAtSameMark
    "Unterrichtung nach Ausführung betrifft die bereits erfolgte konkrete Gutschrift" separateSource,
  (match r.model,d.payeeRelationship.agreement with
    | .frameworkPayment,.framework _ => fact separateSource "Art. 248 § 8 EGBGB gehört zu diesem Rahmenverhältnis" .yes
    | .separatePayment,.single n _ => .check "Art. 248 § 15 EGBGB gehört genau zu dieser Einzelzahlung" (n == c.order.payment.id)
    | .unknown,_ | _,.unknown => gap separateSource "Einschlägige Unterrichtung nach Art. 248 § 8 oder § 15 EGBGB"
    | .disputed,_ | _,.disputed => fact separateSource "Anwendbares Informationsregime nach Art. 248 EGBGB ist streitig" .disputed
    | _,_ => .bottom),
  fact separateSource "Rechtlich einschlägige Zeit und Form nach Art. 248 sind für die konkrete Information erfüllt"
    r.allRelevantArt248TimingAndForm,
  let comparable : Guard := .all [
    fact separateSource "Vollständiger Zahlungsbetrag und Entgelt sind in derselben maßgeblichen Einheit getrennt ausgewiesen"
      r.lineItemsAreSeparateAndUseSameAmountBasis,
    fact separateSource "Ursprünglicher vollständiger Zahlungsbetrag desselben Zahlungsvorgangs ist eigenständig festgestellt"
      r.originalAmountIndependentlyAssignedToThisPayment]
  if !comparable.established then comparable
  else .all [comparable,d.accounting fun _ fee =>
    r.originalFullAmountMinorUnits.checked "Vollständiger Zahlungsbetrag des ursprünglichen Auftrags in der rechtlich einschlägigen Währung"
        [separateSource] fun original =>
      r.grossReported.checked "Als vollständig mitgeteilter Zahlungsbetrag" [separateSource] fun reported =>
        r.feeReported.checked "Getrennt mitgeteilter Entgeltbetrag" [separateSource] fun actualFee =>
          .check "Die getrennten Angaben entsprechen dem vollständigen Zahlungsbetrag und dem eigenen Entgelt"
            (reported == original && actualFee == fee)]]

inductive ChargeSide where
  | payer | payee
  deriving Repr

structure Charge where
  subject : ComponentReference
  side : ChargeSide
  leviedBy : String
  chargedTo : String
  charge : DatedEvent
  individuallyAssignedToThisPayment : Evidence := .unknown
  deriving Repr

def bothEndpointsInEea (c : PaymentTransferContext.Context) : Guard := .all [
  c.bound ownChargesSource,
  c.geographic.endpointIsInEea .payersProvider ownChargesSource,
  c.geographic.endpointIsInEea .payeesProvider ownChargesSource]

def Charge.borneByOwnUser (a : Charge) (c : PaymentTransferContext.Context) : Guard := .all [
  bothEndpointsInEea c,a.subject.matches c ownChargesSource,
  (match a.side with
    | .payer => .check "Entgelt stammt vom eigenen Zahlungsdienstleister des konkret belasteten Zahlers"
        (a.leviedBy == c.order.context.scope.serviceProvider && a.chargedTo == c.order.payment.payer)
    | .payee => .check "Entgelt stammt vom eigenen Zahlungsdienstleister des konkret in Anspruch genommenen Empfängers"
        (a.leviedBy == c.recipientProvider && a.chargedTo == c.order.payment.payee)),
  a.charge.observed c.order.context.contract.asOf "Konkret erhobenes Entgelt des jeweiligen eigenen Dienstleisters" ownChargesSource,
  chronology ownChargesSource [c.order.order.issued,a.charge.event],
  fact ownChargesSource "Entgelt wird für genau diesen konkreten Zahlungsvorgang erhoben" a.individuallyAssignedToThisPayment]

end GermanLegalLean.BGB.PaymentTransferAmounts
