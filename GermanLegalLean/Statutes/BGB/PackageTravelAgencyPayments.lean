import GermanLegalLean.Statutes.BGB.PackageTravelAgency
import GermanLegalLean.Statutes.BGB.TravelPrepaymentAndReturn

namespace GermanLegalLean.BGB.PackageTravelAgencyPayments

open PackageTravelContracts (fact gap)
open PackageTravelChangeEvidence (Declaration orderedAfter)
open PackageTravelInformation (ContractCopy sameConclusion)
open PackageTravelInformationContents (precontractItems confirmationItems)
open PackageTravelAgency (Brokerage)
open TravelPrepaymentAndReturn (DomesticOption ForeignOption)
open EuropeanTravelInsolvency (AuthorityRequirement)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev informationSource := "bgb.651v.2.1.agency-acceptance-conditional-on-section-651t-no-two-information"
abbrev copySource := "bgb.651v.2.2.conforming-contract-copy-establishes-deemed-collection-authority"
abbrev entrustSource := "bgb.651v.2.2.organiser-attributable-entrustment-establishes-deemed-authority"
abbrev exclusionSource := "bgb.651v.2.3.prominently-communicated-exclusion-of-agency-payment-acceptance"

structure ReceivedPrice where
  contract : String
  traveller : String
  agent : String
  accepted : Occurrence
  acceptedForThePriceOfThatContract : Evidence := .unknown
  legallyAttributedToSubsequentBookingIfBeforeIt : Evidence := .unknown
  withinCorrespondingScopeOfPaymentInformationDuty : Evidence := .unknown
  deriving Repr

def ReceivedPrice.bound (p : ReceivedPrice) (m : Brokerage) (c : PackageTravelInsolvency.Context) (source : String) : Guard := .all [
  m.formed c.booking c.trip source,
  .check "Zahlung wurde vom bezeichneten Vermittler für den Reisenden und für denselben Reisevertrag angenommen"
    (p.contract == c.booking.contractId && p.agent == m.agent && p.traveller == c.trip.traveller && !p.accepted.name.isEmpty),
  p.accepted.observed c.trip.asOf "Der Vermittler hat die konkret bezeichnete Zahlung tatsächlich angenommen" [source],
  fact source "Annahme betrifft den Reisepreis dieser Pauschalreise" p.acceptedForThePriceOfThatContract,
  c.booking.withConclusion c.trip source fun concluded => .all [
    LinkedOnlineTravel.evidenceTimeline [concluded,p.accepted] source,
    if p.accepted.atTime < concluded.atTime then
      fact source "Die schon vor Vertragsschluss eingegangene Zahlung ist der späteren Pauschalreise rechtlich zugeordnet"
        p.legallyAttributedToSubsequentBookingIfBeforeIt
    else .top]]

structure ContactFile where
  domestic : Datum (Option DomesticOption) := .unknown
  foreign : Datum (Option ForeignOption) := .unknown
  deriving Repr

def ContactFile.informationAvailable (f : ContactFile) (p : ReceivedPrice) (c : PackageTravelInsolvency.Context) : Guard := .any [
  f.domestic.checked "Angaben zum konkret zugeordneten innerstaatlichen Absicherer" [informationSource] fun
    | none => fact informationSource "Angaben zum einschlägigen innerstaatlichen Absicherer wurden bereitgestellt" .no
    | some domestic => domestic.informedAt c p.accepted,
  f.foreign.checked "Angaben zur zuständigen ausländischen Einrichtung und gegebenenfalls Behörde" [informationSource] fun
    | none => fact informationSource "Angaben zur einschlägigen ausländischen Sicherung wurden bereitgestellt" .no
    | some foreign => foreign.informedAt c p.accepted]

def ReceivedPrice.informationRequired (p : ReceivedPrice) (m : Brokerage) (c : PackageTravelInsolvency.Context) : Guard := .all [
  p.bound m c informationSource,
  fact informationSource "Die konkrete Zahlungsannahme fällt in den entsprechenden Anwendungsbereich des § 651t Nr. 2"
    p.withinCorrespondingScopeOfPaymentInformationDuty]

def ReceivedPrice.contactsSufficient (p : ReceivedPrice) (m : Brokerage) (c : PackageTravelInsolvency.Context)
    (f : ContactFile) : Guard := .all [p.informationRequired m c,f.informationAvailable p c]

def ReceivedPrice.missingRequiredContacts (p : ReceivedPrice) (m : Brokerage) (c : PackageTravelInsolvency.Context)
    (f : ContactFile) : Guard := .all [p.informationRequired m c,.deny (f.informationAvailable p c)]

structure SuppliedContractCopy where
  document : ContractCopy
  beforeAcceptanceAtSharedTime : Evidence := .unknown
  confirmsActualContractNotAProposal : Evidence := .unknown
  deriving Repr

def SuppliedContractCopy.operative (k : SuppliedContractCopy) (p : ReceivedPrice) (m : Brokerage)
    (c : PackageTravelInsolvency.Context) : Guard :=
  let doc := k.document
  .all [
    p.bound m c copySource,
    doc.delivered.between m.offer c.trip m.agent copySource,
    doc.contractConclusion.observed c.trip.asOf "Vertragsschluss der vom Vermittler bestätigten Pauschalreise" [copySource],
    c.booking.withConclusion c.trip copySource fun concluded => .all [
      sameConclusion doc.contractConclusion concluded copySource,
      LinkedOnlineTravel.evidenceTimeline [concluded,doc.delivered.receipt,p.accepted] copySource,
      .check "Die bestätigte Abschrift ist bei oder nach Zustandekommen des Reisevertrags bereitgestellt"
        (concluded.atTime ≤ doc.delivered.receipt.atTime)],
    orderedAfter copySource "Vertragsbestätigung ist bereits vor der ausgeübten Zahlungsannahme bereitgestellt"
      doc.delivered.receipt p.accepted k.beforeAcceptanceAtSharedTime,
    fact copySource "Die bereitgestellte Abschrift oder Bestätigung wurde beim Vertragsschluss oder rechtlich unverzüglich danach übermittelt"
      doc.atConclusionOrLegallyPrompt,
    fact copySource "Das Dokument ist eine Bestätigung des tatsächlich geschlossenen Vertrags"
      k.confirmsActualContractNotAProposal,
    fact copySource "Das Dokument gibt den vollständigen Vertragsinhalt wieder" doc.contentIsCompleteContract,
    doc.quality.explained copySource,doc.paper.mediumAcceptable doc.medium,
    precontractItems doc.priorTopics copySource,confirmationItems doc.addedTopics copySource]

structure Entrustment where
  contract : String
  organiser : String
  mediator : String
  factEvent : Occurrence
  legallyAttributableToThisOrganiser : Evidence := .unknown
  revealsMandateToBrokerThisOrganisersPackageContracts : Evidence := .unknown
  alreadyExistedAtAcceptanceIfSameTime : Evidence := .unknown
  deriving Repr

def Entrustment.operative (e : Entrustment) (p : ReceivedPrice) (m : Brokerage)
    (c : PackageTravelInsolvency.Context) : Guard := .all [
  p.bound m c entrustSource,
  .check "Die Umstände betreffen denselben Veranstalter, Vermittler und Reisevertrag"
    (e.contract == c.booking.contractId && e.organiser == c.booking.organiser && e.mediator == m.agent && !e.factEvent.name.isEmpty),
  e.factEvent.observed c.trip.asOf "Der bezeichnete Umstand der Vermittlungsbetrauung lag tatsächlich vor" [entrustSource],
  c.booking.withConclusion c.trip entrustSource (fun concluded =>
    LinkedOnlineTravel.evidenceTimeline [concluded,m.establishedOnThisTrip,p.accepted,e.factEvent] entrustSource),
  orderedAfter entrustSource "Vermittlungsbetrauung ist bei Annahme des Reisepreises bereits feststellbar"
    e.factEvent p.accepted e.alreadyExistedAtAcceptanceIfSameTime,
  fact entrustSource "Die Umstände sind dem bezeichneten Veranstalter rechtlich zuzurechnen" e.legallyAttributableToThisOrganiser,
  fact entrustSource "Aus den Umständen ergibt sich, dass der Vermittler Pauschalreiseverträge gerade für diesen Veranstalter vermitteln soll"
    e.revealsMandateToBrokerThisOrganisersPackageContracts]

structure HighlightedExclusion where
  agent : String
  explanation : Declaration
  explicitlyExcludesPaymentAcceptanceForThisBroker : Evidence := .unknown
  displayedProminently : Evidence := .unknown
  alreadyAvailableWhenAcceptedAtSharedTime : Evidence := .unknown
  legallyAttributedToOrganiser : Evidence := .unknown
  deriving Repr

def HighlightedExclusion.operative (e : HighlightedExclusion) (p : ReceivedPrice) (m : Brokerage)
    (c : PackageTravelInsolvency.Context) : Guard := .all [
  .check "Mitteilung schließt gegebenenfalls gerade die Annahme durch den beurteilten Vermittler aus"
    (e.agent == m.agent),
  fact exclusionSource "Der Ausschluss ist der verantwortlichen Seite dieses Reisevertrags rechtlich zurechenbar"
    e.legallyAttributedToOrganiser,
  e.explanation.withReceipt c.booking c.trip e.explanation.sender c.trip.traveller exclusionSource fun received =>
    if e.explanation.issued.name == p.accepted.name then
      fact exclusionSource "Ausschlusserklärung und Zahlungsannahme dürfen nicht dieselbe Ereigniskennung tragen" .disputed
    else if received == p.accepted.atTime then
      fact exclusionSource "Der hervorgehobene Ausschluss ging bei gleicher Zeitmarke vor der Annahme zu"
        e.alreadyAvailableWhenAcceptedAtSharedTime
    else .check "Der hervorgehobene Ausschluss war dem Reisenden vor Annahme zugänglich"
      (received < p.accepted.atTime),
  fact exclusionSource "Die Kommunikation schließt die Zahlungsannahme durch diesen Vermittler ausdrücklich aus"
    e.explicitlyExcludesPaymentAcceptanceForThisBroker,
  fact exclusionSource "Der betreffende Ausschluss wurde gegenüber dem Reisenden hervorgehoben" e.displayedProminently]

structure AuthorityFile where
  copy : Datum (Option SuppliedContractCopy) := .unknown
  entrustment : Datum (Option Entrustment) := .unknown
  exclusion : Datum (Option HighlightedExclusion) := .unknown
  deriving Repr

def AuthorityFile.copyBasis (f : AuthorityFile) (p : ReceivedPrice) (m : Brokerage)
    (c : PackageTravelInsolvency.Context) : Guard :=
  f.copy.checked "Abschrift oder Bestätigung, die dieser Vermittler für den Vertrag bereitgestellt hat" [copySource] fun
    | some doc => doc.operative p m c
    | none => fact copySource "Eine einschlägige Vertragsbestätigung ist nach festgestellter Aktenlage durch den Vermittler übermittelt" .no

def AuthorityFile.otherBasis (f : AuthorityFile) (p : ReceivedPrice) (m : Brokerage)
    (c : PackageTravelInsolvency.Context) : Guard :=
  f.entrustment.checked "Weitere Umstände über die Betrauung mit der Vermittlung" [entrustSource] fun
    | some shown => shown.operative p m c
    | none => fact entrustSource "Betrauung ergibt sich aus sonstigen einschlägigen Umständen" .no

def AuthorityFile.excluded (f : AuthorityFile) (p : ReceivedPrice) (m : Brokerage)
    (c : PackageTravelInsolvency.Context) : Guard :=
  f.exclusion.checked "Hervorgehobener Ausschluss gegenüber diesem Reisenden" [exclusionSource] fun
    | some exclusion => exclusion.operative p m c
    | none => fact exclusionSource "Ein einschlägiger nachgewiesener Ausschluss der Annahme liegt vor" .no

def AuthorityFile.deemedAuthority (f : AuthorityFile) (p : ReceivedPrice) (m : Brokerage)
    (c : PackageTravelInsolvency.Context) : Guard := .all [
  p.bound m c copySource,.any [f.copyBasis p m c,f.otherBasis p m c],.deny (f.excluded p m c)]

end GermanLegalLean.BGB.PackageTravelAgencyPayments
