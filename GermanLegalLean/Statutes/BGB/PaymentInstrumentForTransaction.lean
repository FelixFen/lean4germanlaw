import GermanLegalLean.Statutes.BGB.PaymentInstrument

namespace GermanLegalLean.BGB.PaymentInstrumentForTransaction

open PaidBusinessManagement (fact chronology)
open PaymentInstrument (Instrument)
open PaymentServiceAgreements (ordered)
open PerformanceBreach (Occurrence)

/-- Die historische Instrumentenvereinbarung muss tatsächlich fortgelten.
    Der Rechtsstand für die neue Einzelzahlung und der für die ursprüngliche
    allgemeine Vertragsfrage werden jeweils eigenständig aus Art. 229 § 45 bestimmt. -/
def appliesByTime (instrument : Instrument) (context : PaymentServiceAgreements.Context) (payment : String)
    (action : Occurrence) (sameMark : Evidence) (source : String) : Guard := .all [
  context.common source,
  context.temporal.current payment context.evaluated source,
  instrument.identifiedFor ⟨context.scope,instrument.ref.tool⟩ source,
  instrument.agreement.observed context.contract.asOf "Konkrete Instrumentenvereinbarung ist tatsächlich nachgewiesen" [source],
  action.observed context.contract.asOf "Das konkrete Instrument betrifft den bezeichneten Vorgang" [source],
  chronology source [context.contract.concluded,instrument.agreement,action],
  ordered instrument.agreement action sameMark
    "Die konkrete wirksam vereinbarte Instrumentennutzung besteht beim belegten Vorgang bereits" source,
  fact source "Parteien haben genau diese Instrumentennutzung im geprüften Zahlungsdienstverhältnis rechtlich wirksam vereinbart"
    instrument.useAgreedBetweenThisProviderAndUser]

end GermanLegalLean.BGB.PaymentInstrumentForTransaction
