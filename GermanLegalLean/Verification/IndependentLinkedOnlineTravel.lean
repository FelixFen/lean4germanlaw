import GermanLegalLean.Statutes.BGB.LinkedOnlineTravel

namespace GermanLegalLean.Independent.PackageTravelC

open GermanLegalLean.BGB.PackageTravelContracts
open GermanLegalLean.BGB.LinkedOnlineTravel
open GermanLegalLean.BGB.PerformanceBreach (Occurrence)

set_option maxRecDepth 4096
set_option maxHeartbeats 20000000

def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
def journey : Trip := ⟨"Inselreise 88","Fatima",230000,.yes⟩
def transport : Service := ⟨journey.id,"Fähre-F8",.passengerTransport,.yes,.no⟩
def lodge : Service := ⟨journey.id,"Hotel-P8",.accommodation .no,.yes,.no⟩
def tour : Service := ⟨journey.id,"Bergführung-B8",.touristOther .yes,.yes,.no⟩
def trader := "Tourenportal A"
def other := "Hotel B"
def bought : ServiceContract :=
  ⟨journey.id,"Erster Buchungsvertrag","Fatima",trader,transport,event "Erster Abschluss" 7000,.found 28000,.yes,.yes⟩
def origin : FirstBooking :=
  ⟨trader,.yes,bought,.directlyConcluded .yes,.yes,.found (event "Bestätigung der ersten Buchung" 7400),.yes⟩
def access : AccessGrant :=
  ⟨other,trader,bought.id,event "Buchungszugang erteilt" 7050,.yes,.yes⟩
def transfer : DataTransmission :=
  ⟨trader,other,"Fatima",bought.id,event "Daten übermittelt" 7070,.yes,.yes,.yes,.yes⟩
def hotelAgreed (time : Tick) : ServiceContract :=
  ⟨journey.id,"Weiterer Buchungsvertrag","Fatima",other,lodge,event "Zweiter Abschluss" time,.found 33000,.yes,.yes⟩
def follow (time : Tick) : FollowUp := ⟨hotelAgreed time,access,transfer,.yes,.openInterpretation⟩
def tourism : TourismException :=
  ⟨⟨journey.id,.found 1700,.found 72000,.yes⟩,
    ⟨journey.id,event "Leistung begonnen" 15000,event "Tour gewählt" 7900,event "Tour gebucht" 7940,.yes,.yes,.unknown⟩,
    .no,.no⟩
def process (followUp : FollowUp) : LinkedProcess := ⟨origin,[followUp],.yes,tourism⟩
def beforeConfirmation := follow 7200
def sameEventTwice : FirstBooking :=
  {origin with confirmation := .found (event bought.concluded.name 7400)}

def opened (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def genuine := follow 7800
def inclusiveUpper := follow (7400 + 24 * 60 * 60)
def afterUpper := follow (7400 + 24 * 60 * 60 + 1)
def usingStricterReading := {beforeConfirmation with earlyConfirmationReading := .requiresConfirmationBeforeFurtherContract}
def usingUpperBoundOnly := {beforeConfirmation with earlyConfirmationReading := .appliesOnlyAnUpperBoundFromConfirmation}
def separateExtension : FollowUp :=
  ⟨⟨journey.id,"Busvertrag","Fatima","Busunternehmen C",{transport with id := "Bus H44"},
      event "Bus gebucht" 8000,.found 9600,.yes,.yes⟩,
   {access with toTrader := "Busunternehmen C",act := event "Busbuchung geöffnet" 7600},
   {transfer with recipient := "Busunternehmen C",act := event "Daten für Busvermittlung übertragen" 7650},.yes,.openInterpretation⟩

theorem cutoff_is_assigned_to_confirmation_and_includes_the_last_second :
    (inclusiveUpper.inTime origin journey).established ∧
    (afterUpper.inTime origin journey).established false ∧
    ((process inclusiveUpper).asOrganiser journey).established ∧
    ((process afterUpper).asOrganiser journey).established false ∧
    opened ({(process genuine) with first.confirmation := .unknown}.asOrganiser journey) := by decide

theorem follow_up_between_first_contract_and_confirmation_has_an_explicit_reading :
    (origin.valid journey).established ∧
    (beforeConfirmation.otherService origin journey).established ∧
    (beforeConfirmation.dataForwarded origin journey).established ∧
    opened (beforeConfirmation.inTime origin journey) ∧
    ((beforeConfirmation.inTime origin journey).gaps.any (·.basis == .interpretation)) ∧
    opened ((process beforeConfirmation).asOrganiser journey) ∧
    ((process usingStricterReading).asOrganiser journey).established false ∧
    ((process usingUpperBoundOnly).asOrganiser journey).established ∧
    ({usingUpperBoundOnly with contract := hotelAgreed 6999}.inTime origin journey).established false := by decide

theorem conflicting_identifiers_in_the_linked_evidence_are_disputed :
    disputed (genuine.inTime sameEventTwice journey) ∧
    disputed ({(process genuine) with first := sameEventTwice}.asOrganiser journey) ∧
    disputed ({genuine with transfer.act.name := access.act.name}.inTime origin journey) ∧
    disputed ({(process genuine) with followUps := [genuine,
      {separateExtension with transfer.act.name := genuine.transfer.act.name}]}.recordsCoherent) ∧
    ({genuine with transfer.act := access.act}.qualifies origin journey).established := by decide

theorem a_data_transfer_must_belong_to_the_right_person_provider_and_booking :
    (genuine.dataForwarded origin journey).established ∧
    ({genuine with transfer.recipient := "Anbieter D"}.dataForwarded origin journey).established false ∧
    ({genuine with transfer.traveller := "Zweite Reisende"}.dataForwarded origin journey).established false ∧
    ({genuine with transfer.firstContract := "Andere Erstleistung"}.dataForwarded origin journey).established false ∧
    ({genuine with transfer.includesName := .no}.dataForwarded origin journey).established false ∧
    opened ((process {genuine with transfer.includesEmailAddress := .unknown}).asOrganiser journey) ∧
    ({genuine with grant.actuallyMediatesThisFurtherContract := .no}.otherService origin journey).established false := by decide

theorem a_booked_other_type_can_establish_the_group_subject_to_the_tourism_exception :
    let extraTour := {genuine with contract.performance := tour}
    let three := {(process genuine) with followUps := [genuine,separateExtension]}
    ((process genuine).onePackageContract journey).established ∧
    ((process separateExtension).asOrganiser journey).established false ∧
    ((process extraTour).asOrganiser journey).established ∧
    ((process extraTour).onePackageContract journey).established false ∧
    ({(process extraTour) with tourism.essentialFeatureOfCombination := .yes}.onePackageContract journey).established ∧
    (three.provedContracts journey).map (·.id) = [bought.id,genuine.contract.id,separateExtension.contract.id] ∧
    (({three with followUps := [genuine,{separateExtension with transfer.includesPaymentData := .no}]}
      : LinkedProcess).provedContracts journey).map (·.id) = [bought.id,genuine.contract.id] := by decide

theorem the_price_threshold_is_disapplied_only_for_qualifying_linked_day_trips :
    let longDay : RegimeLimit :=
      ⟨journey.id,⟨.no,.no,.no⟩,⟨.found 86340,.no,.found 72000⟩,.absent⟩
    (longDay.excludes journey .ordinary).established false ∧
    ((process genuine).scopeApplies longDay journey).established false ∧
    ((process genuine).scopeApplies {longDay with dayTrip.priceCents := .unknown} journey).established false ∧
    ((process genuine).scopeApplies {longDay with dayTrip.elapsedTravelSeconds := .found 86400} journey).established ∧
    ((process genuine).scopeApplies {longDay with dayTrip.includesOvernight := .yes} journey).established := by decide

#print axioms cutoff_is_assigned_to_confirmation_and_includes_the_last_second
#print axioms follow_up_between_first_contract_and_confirmation_has_an_explicit_reading
#print axioms conflicting_identifiers_in_the_linked_evidence_are_disputed
#print axioms a_data_transfer_must_belong_to_the_right_person_provider_and_booking
#print axioms a_booked_other_type_can_establish_the_group_subject_to_the_tourism_exception
#print axioms the_price_threshold_is_disapplied_only_for_qualifying_linked_day_trips

end GermanLegalLean.Independent.PackageTravelC
