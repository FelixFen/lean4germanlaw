import GermanLegalLean.Statutes.BGB.PaymentServiceAgreements

namespace GermanLegalLean.BGB.PaymentInstrument

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceScope (Reference)
open PaymentServiceAgreements (DatedEvent ordered)
open PerformanceBreach (Occurrence)

structure InstrumentReference where
  scope : Reference
  tool : String
  deriving BEq, Repr

def InstrumentReference.valid (r : InstrumentReference) : Guard := .all [
  r.scope.identified,
  .check "Konkretes Zahlungsinstrument oder vereinbartes Zahlungsauftragsverfahren ist bezeichnet" !r.tool.isEmpty]

inductive Form where
  | personalizedInstrument (instrumentIsPersonalized : Evidence)
  | paymentProcedure (legallyAnAgreedProcedureForGivingPaymentOrders : Evidence)
  | other | unknown | disputed
  deriving Repr

def Form.qualifies (f : Form) (source : String) : Guard :=
  match f with
  | .personalizedInstrument established => fact source "Das konkret bezeichnete Instrument ist personalisiert" established
  | .paymentProcedure established => fact source "Ein im Verhältnis der Beteiligten bestimmtes Verfahren für die Erteilung von Zahlungsaufträgen ist festgestellt"
      established
  | .other => fact source "Geprüftes Mittel oder Verfahren erfüllt den Begriff eines Zahlungsinstruments" .no
  | .unknown => gap source "Einordnung als personalisiertes Instrument oder rechtlich erfasstes Auftragsverfahren nach § 1 Abs. 20 ZAG"
  | .disputed => fact source "Zahlungsinstrument im Sinne des § 1 Abs. 20 ZAG ist streitig" .disputed

structure Instrument where
  ref : InstrumentReference
  form : Form
  agreement : Occurrence
  useAgreedBetweenThisProviderAndUser : Evidence := .unknown
  instrumentIsUsedForGivingPaymentOrders : Evidence := .unknown
  deriving Repr

def Instrument.identifiedFor (i : Instrument) (r : InstrumentReference) (source : String) : Guard := .all [
  r.valid,
  .check "Instrumentprüfung betrifft genau denselben Vertrag, Nutzer und Dienstleister sowie dasselbe Mittel"
    (i.ref == r),
  i.form.qualifies source,
  fact source "Nach § 1 Abs. 20 ZAG ist das konkret bezeichnete Instrument zur Erteilung von Zahlungsaufträgen bestimmt"
    i.instrumentIsUsedForGivingPaymentOrders]

def Instrument.agreedUnder (i : Instrument) (c : PaymentServiceAgreements.Context) (source : String) : Guard := .all [
  c.bound source,
  i.identifiedFor ⟨c.scope,i.ref.tool⟩ source,
  .check "Ereignis der konkreten Instrumentenvereinbarung ist bezeichnet" !i.agreement.name.isEmpty,
  i.agreement.observed c.contract.asOf "Anbieter und Nutzer haben die Verwendung des bestimmten Instruments vereinbart" [source],
  chronology source [c.contract.concluded,i.agreement],
  fact source "Die Parteien vereinbaren die Verwendung gerade dieses Instruments im geprüften Zahlungsdienstverhältnis"
    i.useAgreedBetweenThisProviderAndUser]

def Instrument.agreedByTime (i : Instrument) (c : PaymentServiceAgreements.Context) (act : Occurrence)
    (atSharedMark : Evidence) (source : String) : Guard := .all [
  i.agreedUnder c source,
  act.observed c.contract.asOf "Ausschlaggebender Vorgang für das konkret bezeichnete Zahlungsinstrument" [source],
  ordered i.agreement act atSharedMark "Instrumentenabrede besteht bereits zum maßgeblichen Vorgang" source]

end GermanLegalLean.BGB.PaymentInstrument
