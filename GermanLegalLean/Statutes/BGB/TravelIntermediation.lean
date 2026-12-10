import GermanLegalLean.Statutes.BGB.PackageTravelContracts

namespace GermanLegalLean.BGB.TravelIntermediation

open PackageTravelContracts (Trip ServiceFile fact gap)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev generalSource := "bgb.651b.1.1.general-mediation-law-subject-to-sections-651v-and-651w"
abbrev processSource := "bgb.651b.1.2.1.single-sales-outlet-same-booking-before-payment"
abbrev priceSource := "bgb.651b.1.2.2.total-price-offer-promise-or-invoice"
abbrev designationSource := "bgb.651b.1.2.3.package-travel-designation-advertisement-or-promise"
abbrev organiserSource := "bgb.651b.1.3.deemed-organiser-and-no-mediation-defence"
abbrev adviceSource := "bgb.651b.1.4.inquiry-and-advice-do-not-start-booking"
abbrev businessOutletSource := "bgb.651b.2.1.1.fixed-and-mobile-business-premises"
abbrev onlineOutletSource := "bgb.651b.2.1.2.ecommerce-websites-and-similar-platforms"
abbrev telephoneOutletSource := "bgb.651b.2.1.3.telephone-services"
abbrev unifiedSource := "bgb.651b.2.2.common-appearance-of-multiple-websites"

inductive OutletKind where
  | fixedBusiness (premisesUsedForBusiness : Evidence)
  | mobileBusiness (premisesUsedForBusiness : Evidence)
  | website (providesElectronicCommerce : Evidence)
  | platform (similarOnlineSalesPlatform : Evidence)
  | telephone (isBusinessTelephoneService : Evidence)
  | other | unknown | disputed
  deriving Repr

def OutletKind.qualifies : OutletKind → Guard
  | .fixedBusiness e => fact businessOutletSource "Unbeweglicher Gewerberaum des Unternehmers" e
  | .mobileBusiness e => fact businessOutletSource "Beweglicher Gewerberaum des Unternehmers" e
  | .website e => fact onlineOutletSource "Webseite für den elektronischen Geschäftsverkehr" e
  | .platform e => fact onlineOutletSource "Ähnliche Online-Verkaufsplattform" e
  | .telephone e => fact telephoneOutletSource "Telefondienst des Unternehmers" e
  | .other => fact processSource "Die bezeichnete Vertriebsform gehört zu den Vertriebsstellen" .no
  | .unknown => gap processSource "Vertriebsart der bezeichneten Stelle"
  | .disputed => fact processSource "Vertriebsart der bezeichneten Stelle ist streitig" .disputed

def OutletKind.online (k : OutletKind) : Guard :=
  match k with
  | .website _ | .platform _ => k.qualifies
  | .unknown => gap unifiedSource "Digitale Vertriebsform ist festgestellt"
  | .disputed => fact unifiedSource "Digitale Vertriebsform ist streitig" .disputed
  | _ => fact unifiedSource "Die Vertriebsstelle ist eine Online-Verkaufsplattform oder Webseite" .no

structure Outlet where
  id : String
  trader : String
  kind : OutletKind
  deriving Repr

def Outlet.bound (o : Outlet) (trader : String) : Guard :=
  .all [.check "Vertriebsstelle ist identifiziert und diesem Unternehmer zugeordnet" (!o.id.isEmpty && o.trader == trader),
    o.kind.qualifies]

structure OutletPair where
  first : Outlet
  second : Outlet
  unifiedAppearanceForTheseWebsites : Evidence := .unknown
  identicalLabelsReferToSameOutlet : Evidence := .unknown
  deriving Repr

def OutletPair.unifiedOnline (o : OutletPair) (trader : String) : Guard := .all [
  o.first.bound trader,o.second.bound trader,o.first.kind.online,o.second.kind.online,
  .check "Die einheitlich auftretenden Webseiten oder Plattformen haben verschiedene Kennungen"
    (o.first.id != o.second.id),
  fact unifiedSource "Die bezeichneten Internetangebote erwecken den Anschein eines einheitlichen Vertriebsauftritts"
    o.unifiedAppearanceForTheseWebsites]

def OutletPair.single (o : OutletPair) (trader : String) : Guard := .all [
  o.first.bound trader,o.second.bound trader,
  if o.first.id == o.second.id then
    fact processSource "Beide Auswahlakte finden in der tatsächlich identischen Vertriebsstelle statt"
      o.identicalLabelsReferToSameOutlet
  else o.unifiedOnline trader]

inductive BookingStage where
  | actual (began : Occurrence) (oneBookingProcess : Evidence)
  | enquiryAndAdviceOnly
  | unknown | disputed
  deriving Repr

def BookingStage.started (b : BookingStage) (t : Trip) : Guard :=
  match b with
  | .actual e one => .all [
      .check "Konkreter Beginn des Buchungsvorgangs ist bezeichnet" !e.name.isEmpty,
      e.observed t.asOf "Buchungsvorgang wurde eröffnet" [processSource],
      fact processSource "Die Auswahlen gehören zu demselben Buchungsvorgang" one]
  | .enquiryAndAdviceOnly => fact adviceSource "Reisewunsch und unverbindliche Beratung haben den Buchungsvorgang begonnen" .no
  | .unknown => gap processSource "Beginn und Gegenstand des Buchungsvorgangs sind festgestellt"
  | .disputed => fact processSource "Beginn des Buchungsvorgangs ist streitig" .disputed

def BookingStage.underConsultation (b : BookingStage) : Guard :=
  match b with
  | .enquiryAndAdviceOnly => fact adviceSource "Der Reisende wurde nur nach seinem Wunsch gefragt und unverbindlich beraten" .yes
  | .actual _ _ => fact adviceSource "Der Vorgang erschöpft sich in unverbindlicher Beratung" .no
  | .unknown => gap adviceSource "Vorgang ging über unverbindliche Beratung und Wunschabfrage hinaus"
  | .disputed => fact adviceSource "Art des Beratungsvorgangs ist streitig" .disputed

structure Booking where
  trip : String
  trader : String
  outlets : OutletPair
  stage : BookingStage
  lastSelection : Occurrence
  paymentObligation : Datum (Option Occurrence)
  allSelectionsInSameProcessAndOutlets : Evidence := .unknown
  choiceBeforeObligationAtSameMark : Evidence := .unknown
  deriving Repr

def Booking.selectionBeforePayment (b : Booking) (t : Trip) : Guard :=
  b.paymentObligation.checked "Zeitpunkt der ersten rechtlich bindenden Verpflichtung zur Zahlung" [processSource] fun payment =>
  match payment with
  | none => fact processSource "Bis zum maßgeblichen Zeitpunkt hat sich der Reisende nach belegter Prüfung noch nicht zur Zahlung verpflichtet" .yes
  | some p => .all [
    p.observed t.asOf "Erste rechtlich bindende Verpflichtung zur Zahlung" [processSource],
    if p.name == b.lastSelection.name && p.atTime != b.lastSelection.atTime then
      fact processSource "Auswahl und Zahlungsverpflichtung benutzen dieselbe Kennung mit widersprüchlicher Zeit" .disputed
    else if p.atTime == b.lastSelection.atTime then
      fact processSource "Bei gleicher Zeitmarke war die Auswahl rechtlich vor der ersten Zahlungsverpflichtung abgeschlossen"
        b.choiceBeforeObligationAtSameMark
    else .check "Letzte maßgebliche Auswahl liegt vor der ersten Zahlungsverpflichtung" (b.lastSelection.atTime < p.atTime)]

def Booking.qualifies (b : Booking) (t : Trip) (trader : String) : Guard := .all [
  .check "Buchung gehört zu derselben Reise und demselben Unternehmer" (b.trip == t.id && b.trader == trader),
  b.outlets.single trader,b.stage.started t,
  b.lastSelection.observed t.asOf "Letzte Auswahl der einbezogenen Leistungen" [processSource],
  .check "Bezeichnete Auswahl ist gesondert identifiziert" !b.lastSelection.name.isEmpty,
  fact processSource "Die ausgewählten Leistungen wurden gemeinsam in diesem Vorgang und seinen bezeichneten Vertriebsstellen ausgewählt"
    b.allSelectionsInSameProcessAndOutlets,
  (match b.stage with
   | .actual began _ => .check "Abschluss der Auswahl folgt auf den Beginn des Buchungsvorgangs"
       (began.atTime ≤ b.lastSelection.atTime)
   | _ => .top),
  b.selectionBeforePayment t]

structure SalesStatement where
  trip : String
  trader : String
  act : Occurrence
  offersForTotalPrice : Evidence := .unknown
  promisesForTotalPrice : Evidence := .unknown
  invoicesForTotalPrice : Evidence := .unknown
  advertisesAsPackageOrSimilar : Evidence := .unknown
  promisesAsPackageOrSimilar : Evidence := .unknown
  concernsAllTheRelevantTravelServices : Evidence := .unknown
  deriving Repr

def SalesStatement.bound (s : SalesStatement) (t : Trip) (trader source : String) : Guard := .all [
  .check "Handlung betrifft genau diesen Reiseauftritt und Unternehmer" (s.trip == t.id && s.trader == trader && !s.act.name.isEmpty),
  s.act.observed t.asOf "Vertriebsakt ist festgestellt" [source],
  fact source "Vertriebsakt erfasst die für diese Reise zusammengestellten relevanten Leistungen" s.concernsAllTheRelevantTravelServices]

def SalesStatement.totalPrice (s : SalesStatement) (t : Trip) (trader : String) : Guard :=
  .all [s.bound t trader priceSource,.any [
    fact priceSource "Der Unternehmer bietet die zusammengestellten Leistungen zum Gesamtpreis an" s.offersForTotalPrice,
    fact priceSource "Der Unternehmer verspricht die zusammengestellten Leistungen zum Gesamtpreis zu verschaffen" s.promisesForTotalPrice,
    fact priceSource "Der Unternehmer stellt die zusammengestellten Leistungen zum Gesamtpreis in Rechnung" s.invoicesForTotalPrice]]

def SalesStatement.packageName (s : SalesStatement) (t : Trip) (trader : String) : Guard :=
  .all [s.bound t trader designationSource,.any [
    fact designationSource "Der Unternehmer wirbt mit der Bezeichnung Pauschalreise oder einer ähnlichen Bezeichnung"
      s.advertisesAsPackageOrSimilar,
    fact designationSource "Der Unternehmer verspricht die Verschaffung als Pauschalreise oder ähnlich"
      s.promisesAsPackageOrSimilar]]

structure Mediation where
  traveller : String
  trader : String
  commercialCapacityForThisTrip : Evidence := .unknown
  intermediaryActivityForTheActualProviders : Evidence := .unknown
  planned : ServiceFile
  booking : Booking
  sales : SalesStatement
  deriving Repr

def Mediation.bound (m : Mediation) (t : Trip) : Guard := .all [
  t.inScope generalSource,
  .check "Unternehmer und Reisender desselben Angebots sind bezeichnet"
    (!m.trader.isEmpty && m.trader != m.traveller && m.traveller == t.traveller),
  fact generalSource "Der bezeichnete Akteur handelt in diesem Reisevorgang als Unternehmer" m.commercialCapacityForThisTrip]

def Mediation.asOrganiser (m : Mediation) (t : Trip) : Guard := .all [
  m.bound t,m.planned.twoKinds t,.any [
    m.booking.qualifies t m.trader,m.sales.totalPrice t m.trader,m.sales.packageName t m.trader]]

def Mediation.generalRules (m : Mediation) (t : Trip) : Guard := .all [
  m.bound t,
  fact generalSource "Die Tätigkeit ist die Vermittlung von Reiseleistungen an deren tatsächliche Leistungserbringer"
    m.intermediaryActivityForTheActualProviders,
  .deny (m.asOrganiser t)]

end GermanLegalLean.BGB.TravelIntermediation
