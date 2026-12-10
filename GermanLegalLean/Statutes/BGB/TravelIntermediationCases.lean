import GermanLegalLean.Statutes.BGB.TravelIntermediation
import GermanLegalLean.Statutes.BGB.PackageTravelContractCases

namespace GermanLegalLean.BGB.TravelIntermediationCases

open TravelIntermediation
open PackageTravelContractCases (trip carrier hotel car event)
open PackageTravelContracts (caseFor finding)

def trader := "Reisebüro Linde"
def site : Outlet := ⟨"Shop A7",trader,.website .yes⟩
def app : Outlet := ⟨"App B9",trader,.platform .yes⟩
def outletPair : OutletPair := ⟨site,site,.no,.yes⟩
def joined : OutletPair := ⟨site,app,.yes,.no⟩
def process : Booking := ⟨trip.id,trader,outletPair,.actual (event "Buchungsbeginn" 150) .yes,
  event "Auswahl abgeschlossen" 180,.found (some (event "Zahlungsverpflichtung" 210)),.yes,.unknown⟩
def sales : SalesStatement := ⟨trip.id,trader,event "Vertriebshandlung A7" 210,.no,.no,.no,.no,.no,.yes⟩
def agency : Mediation := ⟨trip.traveller,trader,.yes,.yes,⟨[carrier,hotel],.yes⟩,process,sales⟩
def advice : Mediation := {agency with booking.stage := .enquiryAndAdviceOnly}
def split : Mediation := {agency with booking.outlets := {joined with unifiedAppearanceForTheseWebsites := .no}}
def compelledFirst : Mediation :=
  {agency with booking.paymentObligation := .found (some (event "Zahlungsverpflichtung früher" 165))}
def named : Mediation := {advice with sales.promisesAsPackageOrSimilar := .yes}
def offeredTogether : Mediation := {split with sales.offersForTotalPrice := .yes}
def billedTogether : Mediation := {advice with sales.invoicesForTotalPrice := .yes}
def mobile : Outlet := ⟨"Mobiler Schalter M2",trader,.mobileBusiness .yes⟩
def phone : Outlet := ⟨"Telefondienst T5",trader,.telephone .yes⟩
def store : Outlet := ⟨"Reisebüro H1",trader,.fixedBusiness .yes⟩
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

theorem actual_joint_selection_precedes_payment_and_advice_alone_is_not_booking :
    (agency.asOrganiser trip).established ∧ (agency.generalRules trip).established false ∧
    (advice.asOrganiser trip).established false ∧ (advice.generalRules trip).established ∧
    (advice.booking.stage.underConsultation).established ∧
    (compelledFirst.asOrganiser trip).established false ∧
    openIssue ({agency with booking.paymentObligation := .unknown}.asOrganiser trip) ∧
    ({agency with planned.items := [carrier]}.asOrganiser trip).established false := by decide

theorem total_price_and_package_designation_are_independent_of_single_store_booking :
    (offeredTogether.asOrganiser trip).established ∧
    (billedTogether.asOrganiser trip).established ∧
    (named.asOrganiser trip).established ∧
    ({advice with sales.promisesForTotalPrice := .yes}.asOrganiser trip).established ∧
    ({advice with sales.advertisesAsPackageOrSimilar := .yes}.asOrganiser trip).established ∧
    ({named with planned.items := [carrier]}.asOrganiser trip).established false := by decide

theorem statutory_outlets_and_common_appearance_of_different_web_offers :
    (mobile.bound trader).established ∧ (phone.bound trader).established ∧
    (store.bound trader).established ∧ (site.bound trader).established ∧
    (joined.unifiedOnline trader).established ∧ (joined.single trader).established ∧
    (split.asOrganiser trip).established false ∧
    ({joined with second := phone}.single trader).established false ∧
    openIssue ({joined with unifiedAppearanceForTheseWebsites := .unknown}.single trader) := by decide

private def render (id description : String) (m : Mediation) : PackageCase := caseFor trip id description [
  finding trip "general-mediation-remains-applicable" [generalSource]
    "Allgemeine Regeln gelten für die Vermittlung vorbehaltlich der besonderen Vorschriften der §§ 651v und 651w."
    (m.generalRules trip),
  finding trip "single-outlet-qualifying-booking" [processSource]
    "Für die bezeichneten Leistungen liegt eine Auswahl in demselben Buchungsvorgang vor der Zahlungsverpflichtung vor."
    (m.booking.qualifies trip m.trader),
  finding trip "sales-for-total-price" [priceSource]
    "Die zusammengestellten Leistungen werden zum Gesamtpreis angeboten, versprochen oder abgerechnet."
    (m.sales.totalPrice trip m.trader),
  finding trip "advertised-or-promised-as-package" [designationSource]
    "Der Unternehmer verwendet die Bezeichnung Pauschalreise oder eine ähnliche Bezeichnung."
    (m.sales.packageName trip m.trader),
  finding trip "trader-cannot-rely-on-mediation-only" [organiserSource]
    "Der Unternehmer gilt als Reiseveranstalter und kann sich nicht auf eine reine Vermittlung berufen."
    (m.asOrganiser trip),
  finding trip "advice-is-not-start-of-booking" [adviceSource]
    "Der beobachtete reine Beratungs- und Befragungsvorgang eröffnet die Buchung noch nicht."
    m.booking.stage.underConsultation,
  finding trip "unified-appearance-of-distinct-online-outlets" [unifiedSource]
    "Die gesonderten Internetangebote gelten wegen ihres einheitlichen Auftritts als eine Vertriebsstelle."
    (m.booking.outlets.unifiedOnline m.trader)]

private def outlet (id description : String) (o : Outlet) (src : String) : PackageCase := caseFor trip id description [
  finding trip "legal-sales-outlet" [src] "Der bezeichnete Vertriebskanal ist eine Vertriebsstelle."
    (o.bound trader)]

def cases : List PackageCase := [
  render "651b-GEMEINSAME-AUSWAHL-VOR-ZAHLUNG" "Beförderung und Hotel werden gemeinsam in einem einzigen Online-Buchungsvorgang ausgewählt."
    agency,
  render "651b-NUR-BERATUNG" "Der Reiseberater fragt nach dem Wunsch und schildert Angebote. Die Buchung hat noch nicht begonnen."
    advice,
  render "651b-VERPFLICHTUNG-VOR-AUSWAHL" "Schon vor der letzten Auswahl bestand eine rechtlich bindende Zahlungsverpflichtung."
    compelledFirst,
  render "651b-EINHEITLICHER-WEB-AUFTRITT" "Shop und App treten als ein einheitlicher Onlinevertrieb auf."
    {agency with booking.outlets := joined},
  render "651b-GETRENNTE-ONLINEAUFTRITTE" "Zwei rechtlich festgestellte Vertriebsauftritte bleiben getrennt."
    split,
  render "651b-GESAMTPREIS-TROTZ-GETRENNTER-STELLEN" "Der Unternehmer bietet die Leistungen zum Gesamtpreis an, obwohl die Vertriebsstellen getrennt sind."
    offeredTogether,
  render "651b-GESAMTPREIS-RECHNUNG" "Der Unternehmer rechnet die für dieselbe Reise zusammengestellten Leistungen zum Gesamtpreis ab."
    billedTogether,
  render "651b-PAUSCHALREISE-VERSPROCHEN" "Der Unternehmer verspricht die Verschaffung unter der Bezeichnung Pauschalreise."
    named,
  outlet "651b-GEWERBERAUM" "Die Beratung findet im fest belegten Gewerberaum statt." store businessOutletSource,
  outlet "651b-MOBILER-GEWERBERAUM" "Das Reiseunternehmen betreibt einen mobilen Verkaufsschalter." mobile businessOutletSource,
  outlet "651b-WEBSEITE" "Der Unternehmer verkauft über eine dafür genutzte Internetseite." site onlineOutletSource,
  outlet "651b-TELEFONDIENST" "Das Unternehmen nutzt den bezeichneten Telefondienst im Vertrieb." phone telephoneOutletSource]

def package : Package := ⟨"travel-intermediation","Abgrenzung von Reisevermittlung und Reiseveranstaltung nach § 651b BGB",cases⟩

end GermanLegalLean.BGB.TravelIntermediationCases
