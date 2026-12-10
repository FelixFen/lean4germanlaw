import GermanLegalLean.Statutes.BGB.PackageTravelAgencyPayments
import GermanLegalLean.Statutes.BGB.PackageTravelInformationCases
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases

namespace GermanLegalLean.Verification.IndependentTravelAgencyConnections

open GermanLegalLean GermanLegalLean.BGB
open PackageTravelAgency PackageTravelAgencyPayments
open PackageTravelContractCases (event tick rider)
open PackageTravelUnilateralChangesCases (booking expedition delivery day)
open PackageTravelInformationCases (offer)
open PackageTravelCureCases (problem)
open PackageTravelDefectNotification (DefectRef ReportingWindow ReportedDefect)
open EuropeanTravelInsolvency (Establishment ForeignSecurity)
open TravelPrepaymentAndReturn (Contact Disclosure ForeignOption)

private def agent := "Der konkrete Vermittler des tatsächlich gebuchten Pakets"
private def broker : Brokerage := ⟨offer,agent,event "Belegter Vorgang verwirklicht die Vermittlerrolle V33" 70,.yes,.yes⟩
private def reference := DefectRef.ofCase booking problem
private def reported : IncomingDeclaration :=
  ⟨delivery "Konkrete Kundenanzeige M40" expedition.traveller agent (36*day+90) (36*day+170),
    .defectNotice reference .yes,.unknown⟩
private def window : ReportingWindow :=
  ⟨reference,event "Kenntnis gerade des bezeichneten Mangels" (36*day+10),.yes,.found (tick (36*day+210)),.yes⟩
private def forwarded : Forwarding :=
  ⟨reported.delivery.issued.name,delivery "Verspäteter Eingang der Weiterleitung K09" agent rider.organiser
    (36*day+355) (36*day+400),.yes,.unknown,.no⟩

private def context : PackageTravelInsolvency.Context := ⟨booking,expedition,.unknown⟩
private def paid : ReceivedPrice :=
  ⟨rider.id,expedition.traveller,agent,event "Preisannahme nach vollständig belegter Unterrichtung F51" 500,.yes,.unknown,.yes⟩
private def location : Establishment :=
  ⟨rider.id,rider.organiser,"Tatsächlich betriebene feste Einrichtung","Norwegen",.otherEuropeanEconomicAreaParty,
   .found rider.concluded.atTime,.yes,.yes,.yes,.yes⟩
private def foreign : ForeignSecurity :=
  ⟨location,expedition.traveller,"Ausländische Einrichtung O72","Fremde Sicherungsakte A76","Norwegen",
   "Exakt zugeordnetes ausländisches Schutzregime",event "Dokument datiert auf erst späteren Schutzbeginn" 800,
   .unknown,.unknown,.unknown,.unknown,.designated "Zuständige Aufsicht S76"⟩
private def institution : Contact :=
  ⟨foreign.provider,"Einrichtung O72 für die einschlägige Sicherung",["Richtige überprüfte Kontaktadresse"],.yes⟩
private def publicAuthority : Contact :=
  ⟨"Zuständige Aufsicht S76","Vorgeschriebene Aufsicht S76",["Für dieses Verfahren geeignete Telefonnummer"],.yes⟩
private def protectionDisclosure : Disclosure :=
  ⟨foreign.document,delivery "Name und Kontakt der fremden Sicherung sowie der Aufsicht verfügbar" agent expedition.traveller
    300 345,.yes,institution,.found (some publicAuthority),.yes,.yes,.yes,.unknown⟩
private def optionsFor (d : Disclosure) : ContactFile :=
  ⟨.found none,.found (some ⟨foreign,.found (some d)⟩)⟩

set_option maxRecDepth 21000
set_option maxHeartbeats 65000000

theorem the_651v_receipt_supports_the_651o_deadline_even_if_forwarding_occurs_too_late :
    let valid : ReportedDefect := ⟨reference,reported.asTravellerCommunication broker booking expedition,.yes,.unknown⟩
    let notAMediator := {broker with actuallyBrokersThisPackageForThatOrganiser := .no}
    let unsupported : ReportedDefect :=
      ⟨reference,reported.asTravellerCommunication notAMediator booking expedition,.yes,.unknown⟩
    (valid.prompt window problem booking expedition).established &&
    (forwarded.promptlyInformed reported broker booking expedition).established false &&
    (unsupported.prompt window problem booking expedition).established false :=
  by decide +kernel

theorem actual_foreign_contact_information_is_separate_from_effective_protection_and_needs_any_designated_authority :
    let withoutAuthority := {protectionDisclosure with publicAuthority := .found none}
    let withUnknownAuthority := {protectionDisclosure with publicAuthority := .unknown}
    let unproven := paid.contactsSufficient broker context (optionsFor withUnknownAuthority)
    (paid.contactsSufficient broker context (optionsFor protectionDisclosure)).established &&
    (paid.missingRequiredContacts broker context (optionsFor withoutAuthority)).established &&
    !(foreign.inForceAt booking expedition paid.accepted.atTime).established &&
    !unproven.established && !unproven.established false :=
  by decide +kernel

#print axioms the_651v_receipt_supports_the_651o_deadline_even_if_forwarding_occurs_too_late
#print axioms actual_foreign_contact_information_is_separate_from_effective_protection_and_needs_any_designated_authority

end GermanLegalLean.Verification.IndependentTravelAgencyConnections
