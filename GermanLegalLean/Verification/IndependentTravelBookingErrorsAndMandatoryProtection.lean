import GermanLegalLean.Statutes.BGB.TravelBookingErrors
import GermanLegalLean.Statutes.BGB.TravelMandatoryProtection
import GermanLegalLean.Statutes.BGB.PackageTravelContractCases

namespace GermanLegalLean.Verification.IndependentTravelBookingErrorsAndMandatoryProtection

open BGB.TravelBookingErrors
open BGB.TravelMandatoryProtection
open BGB.PackageTravelContracts (Trip)
open BGB.PackageTravelContractCases (tick event openIssue)
open BGB.Obligations (Datum)
open BGB.PerformanceBreach (Occurrence)

private def stay : Trip := ⟨"Geschäftsreise einer privat anreisenden Teilnehmerin", "Reisende K17",tick 2000,.yes⟩
private def booking : Transaction := ⟨"Einzelne Reisepaketbuchung J26",stay,
  event "Zugang zum Buchungsvorgang" 120,.yes,.found (some (event "Abschließende Bestätigung dieser Buchung" 230)),.packageTravel⟩
private def actor : Respondent :=
  ⟨booking.id,stay.traveller,"Anbieterin N26",.organiser,.yes,.contractingParty "Reisevertrag J26-V1" .yes⟩
private def loss : Damage := ⟨booking.id,stay.traveller,"Aufwand aus fehlerhaftem Zeitraum",
  event "Zahlung für notwendigen Platz an anderem Tag" 390,.yes,.found 6000⟩
private def underlying : ErrorRelation := ⟨booking.id,actor.trader,loss.position,event "Falscher Tag im Abschlussformular" 180,.yes,.unknown⟩
private def processing : ProcessReport := ⟨underlying,.yes,.yes,.found none,.found none⟩
private def technical : TechnicalReport := ⟨underlying,"Eigenes System der Anbieterin",.yes,.yes,.no⟩
private def legalClaim : Claim := ⟨booking,actor,loss,.found (some technical),.found (some processing)⟩
private def technicalOnly : Claim := {legalClaim with process := .found none}
private def processOnly : Claim := {legalClaim with technical := .found none}
private def customerError : TravellerFactor := ⟨stay.traveller,
  ⟨booking.id,underlying.event.name,event "Schuldhafte Fehlbedienung dieser Reisenden" 165,.yes,.unknown⟩,.yes⟩
private def impossibleExternalCause : ExceptionalFactor := ⟨
  ⟨booking.id,underlying.event.name,event "Unvermeidbares außergewöhnliches Ereignis" 168,.yes,.unknown⟩,.yes,.yes⟩
private def instantLoss : Occurrence := event "Automatisches Buchungssystem belastet das Konto mit dem falschen Betrag" 190
private def debitLoss : Damage := ⟨booking.id,stay.traveller,"Überhöhter tatsächlich abgeflossener Mehrbetrag",
  instantLoss,.yes,.found 9900⟩
private def debitRelation : ErrorRelation := ⟨booking.id,actor.trader,debitLoss.position,instantLoss,.yes,.yes⟩
private def oneDebitingAct : Claim := {
  technicalOnly with
  damage := debitLoss
  technical := .found (some {technical with relation := debitRelation}) }
private def otherFaults := {processing with
  travellerFault := .found (some customerError)
  extraordinaryCause := .found (some impossibleExternalCause)}

private def protectedContext : BGB.TravelMandatoryProtection.Context := ⟨stay,"Reisevertrag J26-V1",actor.trader,.travellerAndTrader .yes⟩
private def entitlement : ProtectedPosition := ⟨protectedContext.contractOrBooking,stay.traveller,actor.trader,
  "Anteil des Reisepreises für geprüften tagesbezogenen Reisemangel",'m',"Erstattung des geminderten Teilbetrags",.yes⟩
private def againstStatute : Clause := ⟨entitlement,"Vertragliche Abrede P17",event "Minderung wird vereinbart" 280,
  .yes,.moneyForTraveller (.found 6000) (.found 4500),.yes⟩
private def statutoryOnly : OtherProvision := .noneAfterLegalReview .yes
private def device : Arrangement := ⟨entitlement,"Zahlungsaufspaltung P17",event "Abwicklung kommt zum Einsatz" 290,
  "Aufteilung bezeichnet weiterhin eine vom Reisevertrag geschuldete Teilzahlung",.yes,.yes⟩

set_option maxRecDepth 15000
set_option maxHeartbeats 45000000

theorem responsible_system_and_known_amount_yield_one_prejudice_sum :
    legalClaim.fromTechnical.established ∧ legalClaim.fromProcedure.established ∧
    legalClaim.amountCents = some 6000 ∧
    ({technicalOnly with damage.provenAmountCents := .unknown}.owed).established ∧
    ({technicalOnly with damage.provenAmountCents := .unknown}.amountCents) = none ∧
    ({technicalOnly with technical := .found (some {technical with errorInThisSystemOfTheRespondent := .no})}.owed).established false ∧
    ({technicalOnly with respondent.relationship := .outside}.owed).established false := by decide +kernel

theorem each_exclusion_applies_only_in_its_statutory_route :
    ({legalClaim with process := .found (some otherFaults)}.fromTechnical).established ∧
    ({legalClaim with process := .found (some otherFaults)}.fromProcedure).established false ∧
    ({processOnly with process := .found (some {
      processing with travellerFault := .found (some customerError) })}.owed).established false ∧
    ({processOnly with process := .found (some {
      processing with extraordinaryCause := .found (some impossibleExternalCause) })}.owed).established false ∧
    ({technicalOnly with technical := .found (some {
       technical with respondentDoesNotAnswerForTheError := .yes })}.owed).established false ∧
    openIssue ({technicalOnly with technical := .found (some {
       technical with respondentDoesNotAnswerForTheError := .unknown })}.owed) := by decide +kernel

theorem actual_completed_stage_can_precede_the_damage :
    (processOnly.fromProcedure).established ∧
    processOnly.damage.onset.atTime > tick 230 ∧
    ({processOnly with process := .found (some {
      processing with relation.event := event "Mitarbeiter gibt falsche Buchung erst nach Abschluss ein" 240 })}.owed).established false :=
  by decide +kernel

theorem exact_disadvantage_and_bypass_remain_separate :
    (againstStatute.prohibited protectedContext (.other statutoryOnly)).established ∧
    (againstStatute.prohibited {protectedContext with relationship := .amongTraders} (.other statutoryOnly)).established false ∧
    ({againstStatute with compared := .moneyForTraveller (.found 6000) (.found 6900)}.prohibited
      protectedContext (.other statutoryOnly)).established false ∧
    (device.retainsStatutoryProtection protectedContext statutoryOnly).established ∧
    openIssue ({device with bypassesThisExactProvision := .unknown}.retainsStatutoryProtection protectedContext statutoryOnly) ∧
    ({device with target.debtorOrCounterparty := "Fremde Unternehmung"}.retainsStatutoryProtection
      protectedContext statutoryOnly).established false := by decide +kernel

theorem scoped_authorization_is_not_a_general_permission :
    let authorization : SpecificAuthorization :=
      ⟨entitlement.transaction,entitlement.item,againstStatute.id,"Für die Gegenprobe gesetzlich festgestellte Abweichung",.yes⟩
    (againstStatute.permittedDespiteDisadvantage protectedContext (.other (.specificallyAssessed authorization))).established ∧
    (againstStatute.prohibited protectedContext (.other (.specificallyAssessed authorization))).established false ∧
    openIssue (againstStatute.prohibited protectedContext
      (.other (.specificallyAssessed {authorization with arrangement := "Andere Abrede"}))) := by decide +kernel

theorem one_event_may_be_both_the_error_and_the_proved_immediate_loss :
    debitRelation.causesPreciselyThisDamage = .yes ∧ debitRelation.lossFollowsAtSharedMarker = .yes ∧
    debitRelation.event.name = debitLoss.onset.name ∧ oneDebitingAct.owed.established ∧
    oneDebitingAct.amountCents = some 9900 ∧
    openIssue ({oneDebitingAct with damage.onset.atTime := tick 191}.owed) ∧
    openIssue ({oneDebitingAct with technical := .found (some {
      technical with relation := {debitRelation with lossFollowsAtSharedMarker := .unknown} })}.owed) := by decide +kernel

theorem documented_stage_survives_unknown_end_but_not_an_established_earlier_end :
    processing.occurredDuringBooking = .yes ∧ booking.start.atTime < underlying.event.atTime ∧
    ({processOnly with transaction.finish := .unknown}.owed).established ∧
    ({processOnly with transaction.finish := .found none}.owed).established ∧
    openIssue ({processOnly with transaction.finish := .disputed}.owed) ∧
    ({processOnly with transaction.finish := .found (some (event "Nachweislich bereits abgeschlossen" 175))}.owed).established false ∧
    openIssue ({processOnly with
      transaction.finish := .unknown
      process := .found (some {processing with occurredDuringBooking := .unknown})}.owed) := by decide +kernel

#print axioms responsible_system_and_known_amount_yield_one_prejudice_sum
#print axioms each_exclusion_applies_only_in_its_statutory_route
#print axioms actual_completed_stage_can_precede_the_damage
#print axioms exact_disadvantage_and_bypass_remain_separate
#print axioms scoped_authorization_is_not_a_general_permission
#print axioms one_event_may_be_both_the_error_and_the_proved_immediate_loss
#print axioms documented_stage_survives_unknown_end_but_not_an_established_earlier_end
end GermanLegalLean.Verification.IndependentTravelBookingErrorsAndMandatoryProtection
