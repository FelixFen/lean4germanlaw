import GermanLegalLean.Statutes.BGB.LinkedOnlineTravel
import GermanLegalLean.Statutes.BGB.PackageTravelContractCases

namespace GermanLegalLean.BGB.LinkedOnlineTravelCases

open LinkedOnlineTravel
open PackageTravelContractCases (trip carrier hotel tour event limits tourism)
open PackageTravelContracts (RegimeLimit caseFor finding)

def portal := "Fahrtenportal O2"
def hotelTrader := "Hotelanbieter H1"
def firstService : ServiceContract := ⟨trip.id,"Fahrvertrag B1",trip.traveller,portal,carrier,
  event "Online-Fahrt abgeschlossen" 500,.found 55000,.yes,.yes⟩
def first : FirstBooking :=
  ⟨portal,.yes,firstService,.directlyConcluded .yes,.yes,.found (event "Fahrtbestätigung zugegangen" 600),.yes⟩
def room : ServiceContract := ⟨trip.id,"Hotelvertrag H8",trip.traveller,hotelTrader,hotel,
  event "Hotel gebucht" (600 + 86400),.found 45000,.yes,.yes⟩
def grant : AccessGrant := ⟨hotelTrader,portal,firstService.id,event "Hotelbuchung geöffnet" 800,.yes,.yes⟩
def transfer : DataTransmission := ⟨portal,hotelTrader,trip.traveller,firstService.id,event "Übermittlung Vorgang D7" 810,
  .yes,.yes,.yes,.yes⟩
def followUp : FollowUp := ⟨room,grant,transfer,.yes,.openInterpretation⟩
def linked : LinkedProcess := ⟨first,[followUp],.yes,tourism⟩
def late : FollowUp := {followUp with contract.concluded := event "Hotel einen Augenblick später gebucht" (601 + 86400)}
def incompleteData : FollowUp := {followUp with transfer.includesEmailAddress := .no}
def premature : FollowUp := {followUp with
  contract.concluded := event "Hotel vor Fahrtbestätigung" 580
  grant.act := event "Erste anschließende Hotelbuchung eröffnet" 520
  transfer.act := event "Weitergabe im frühen Vorgang" 530}
def day : RegimeLimit := {limits with dayTrip := ⟨.found 86399,.no,.found 140000⟩}
def third : FollowUp := ⟨
  ⟨trip.id,"Transfervertrag Z7",trip.traveller,"Transferdienst X8",
    {carrier with id := "Transfer zum Hotel"},event "Transfer gebucht" 890,.found 18000,.yes,.yes⟩,
  {grant with toTrader := "Transferdienst X8"},
  {transfer with recipient := "Transferdienst X8",act.name := "Übermittlung Vorgang R4"},.yes,.openInterpretation⟩
def threeContracts : LinkedProcess := {linked with followUps := [third,followUp]}
def onlyTour : LinkedProcess := {linked with followUps := [{followUp with contract.performance := tour}]}
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 4096
set_option maxHeartbeats 15000000

theorem linked_booking_requires_the_other_type_all_transmitted_fields_and_the_inclusive_limit :
    (linked.asOrganiser trip).established ∧
    (followUp.inTime first trip).established ∧ (late.inTime first trip).established false ∧
    openIssue (premature.inTime first trip) ∧
    (incompleteData.dataForwarded first trip).established false ∧
    ({linked with followUps := [late]}.asOrganiser trip).established false ∧
    ({linked with followUps := [incompleteData]}.asOrganiser trip).established false ∧
    ({linked with followUps := [third]}.asOrganiser trip).established false ∧
    openIssue ({linked with followUps := [{followUp with transfer.includesPaymentData := .unknown}]}.asOrganiser trip) ∧
    openIssue ({linked with first.confirmation := .unknown}.asOrganiser trip) := by decide

theorem early_later_booking_depends_on_profile_and_conflicting_event_dates_are_open :
    let afterOnly := {premature with earlyConfirmationReading := .requiresConfirmationBeforeFurtherContract}
    let upperOnly := {premature with earlyConfirmationReading := .appliesOnlyAnUpperBoundFromConfirmation}
    (afterOnly.qualifies first trip).established false ∧
    (upperOnly.qualifies first trip).established ∧
    ({upperOnly with contract.concluded.atTime := firstService.concluded.atTime - 1}.inTime first trip).established false ∧
    openIssue (premature.qualifies first trip) ∧
    let mismarked := {first with confirmation := .found (event firstService.concluded.name 600)}
    openIssue (followUp.inTime mismarked trip) ∧
    openIssue ({linked with first := mismarked}.asOrganiser trip) ∧
    openIssue ({threeContracts with followUps := [third,{followUp with transfer.act.name := third.contract.concluded.name}]}.asOrganiser trip) :=
  by decide

theorem once_a_different_type_joins_only_the_qualified_linked_contracts_form_the_package :
    (linked.onePackageContract trip).established ∧
    ((threeContracts.provedContracts trip).map (·.id)) = ["Fahrvertrag B1","Transfervertrag Z7","Hotelvertrag H8"] ∧
    (onlyTour.asOrganiser trip).established ∧ (onlyTour.onePackageContract trip).established false ∧
    ({onlyTour with tourism.advertisedAsEssentialFeature := .yes}.onePackageContract trip).established ∧
    ({linked with first.way := .mediated .yes}.onePackageContract trip).established ∧
    ((linked.consumerScopeKind limits trip).inKind .package651c unionSource).established := by decide

theorem linked_day_trip_exclusion_is_independent_of_the_price_but_not_overnight_or_duration :
    (linked.scopeApplies day trip).established false ∧
    (linked.scopeApplies {day with dayTrip.priceCents := .unknown} trip).established false ∧
    (linked.scopeApplies {day with dayTrip.elapsedTravelSeconds := .found 86400} trip).established ∧
    (linked.scopeApplies {day with dayTrip.includesOvernight := .yes} trip).established ∧
    (day.excludes trip .ordinary).established false :=
  by decide

private def render (id description : String) (l : LinkedProcess) (x : RegimeLimit := limits) : PackageCase :=
  caseFor trip id description (l.followUps.flatMap (fun b => [
    finding trip ("different-further-service-" ++ b.contract.id) [otherServiceSource]
      "Über den eröffneten Online-Zugang kommt eine Reiseleistung einer anderen Art zustande." (b.otherService l.first trip),
    finding trip ("three-data-categories-transmitted-" ++ b.contract.id) [dataSource]
      "Name, Zahlungsdaten und E-Mail-Adresse wurden in derselben Buchung an den anderen Unternehmer übermittelt."
      (b.dataForwarded l.first trip),
    finding trip ("within-twenty-four-hours-" ++ b.contract.id) [timeSource]
      "Der weitere Vertrag wurde in dem gesetzlich bestimmten Zeitfenster geschlossen." (b.inTime l.first trip)]) ++ [
    finding trip "online-organiser-status" [firstSource] "Der verbindende Unternehmer gilt im geprüften Buchungsvorgang als Reiseveranstalter."
      (l.asOrganiser trip),
    finding trip "single-linked-package-contract" [unionSource]
      s!"Die gestützte verknüpfte Vertragsgruppe umfasst {String.intercalate ", " ((l.provedContracts trip).map (·.id))}."
      (l.onePackageContract trip),
    finding trip "linked-day-trip-excluded-regardless-of-price" [daySource]
      "Im Online-Verknüpfungsfall greift die Tagesreiseausnahme unabhängig vom Preis."
      (x.dayTrip.excludes .linkedOnline),
    finding trip "linked-package-contract-rules-apply" [unionSource,daySource]
      "Die besonderen Vorschriften für Pauschalreiseverträge sind im vorliegenden verknüpften Fall anwendbar."
      (l.scopeApplies x trip)])

def cases : List PackageCase := [
  render "651c-GENAU-VIERUNDZWANZIG-STUNDEN" "Der weitere Vertrag über das Hotel kommt genau 24 Stunden nach der Bestätigung zustande."
    linked,
  render "651c-EINE-SEKUNDE-NACH-ABLAUF" "Der weitere Vertrag wurde eine Sekunde nach Ablauf der gesetzlichen Höchstfrist geschlossen."
    {linked with followUps := [late]},
  render "651c-FOLGEABSCHLUSS-VOR-BESTAETIGUNG" "Der erste Vertrag steht fest. Der Folgeabschluss liegt vor Zugang der späteren Bestätigung."
    {linked with followUps := [premature]},
  render "651c-PROFIL-BESTAETIGUNG-ZUERST" "Für die frühe Buchung wird die Lesart mit notwendiger vorheriger Bestätigung geprüft."
    {linked with followUps := [{premature with earlyConfirmationReading := .requiresConfirmationBeforeFurtherContract}]},
  render "651c-PROFIL-BESTAETIGUNG-ALS-HOECHSTGRENZE" "Für dieselbe frühe Buchung wird die Lesart mit Höchstgrenze und belegtem Erstabschluss geprüft."
    {linked with followUps := [{premature with earlyConfirmationReading := .appliesOnlyAnUpperBoundFromConfirmation}]},
  render "651c-BESTAETIGUNG-EREIGNISKENNUNG-STREITIG" "Erstabschluss und seine spätere Bestätigung tragen dieselbe Ereigniskennung."
    {linked with first.confirmation := .found (event firstService.concluded.name 600)},
  render "651c-EMAIL-NICHT-UEBERMITTELT" "Name und Zahlungsdaten werden weitergegeben. Die E-Mail-Adresse wurde nicht übermittelt."
    {linked with followUps := [incompleteData]},
  render "651c-ZAHLUNGSDATEN-OFFEN" "Ob auch Zahlungsdaten an den anderen Unternehmer übermittelt wurden, ist nicht festgestellt."
    {linked with followUps := [{followUp with transfer.includesPaymentData := .unknown}]},
  render "651c-ERSTER-VERTRAG-VERMITTELT" "Der erste Online-Buchungsvorgang ist als Vermittlung des dortigen Reiseleistungsvertrags eingeordnet."
    {linked with first.way := .mediated .yes},
  render "651c-NUR-GLEICHE-LEISTUNGSART" "Auch der weitere Vertrag betrifft nur Personenbeförderung."
    {linked with followUps := [third]},
  render "651c-DREI-VERKNUEPFTE-VERTRAEGE" "Ein Hotelvertrag bringt eine andere Art hinzu. Beide Transportverträge gehören zur selben nachgewiesenen Verknüpfung."
    threeContracts,
  render "651c-TOURISTISCHE-NEBENLEISTUNG" "Nur eine Hauptleistungsart und eine nicht wesentliche touristische Leistung sind verknüpft."
    onlyTour,
  render "651c-TEURE-TAGESREISE" "Die Online-Verknüpfung betrifft eine Reise unter 24 Stunden ohne Übernachtung. Der Preis liegt über 500 Euro."
    linked day,
  render "651c-TEURE-REISE-MIT-UEBERNACHTUNG" "Die Online-Verknüpfung umfasst in der qualifizierten Gesamtheit eine Übernachtung."
    linked {day with dayTrip.includesOvernight := .yes}]

def package : Package := ⟨"linked-online-travel","Verbundene Online-Buchungsverfahren nach § 651c BGB",cases⟩

end GermanLegalLean.BGB.LinkedOnlineTravelCases
