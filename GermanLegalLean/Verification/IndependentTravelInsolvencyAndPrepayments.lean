import GermanLegalLean.Statutes.BGB.TravelPrepaymentAndReturn
import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChangesCases

namespace GermanLegalLean.Verification.IndependentTravelInsolvencyAndPrepayments

open BGB.TravelPrepaymentAndReturn
open BGB.EuropeanTravelInsolvency (Establishment ForeignSecurity)
open BGB.PackageTravelInsolvency (ProtectionAgreement Turnover)
open BGB.PackageTravelContractCases (rider tick event openIssue)
open BGB.PackageTravelUnilateralChangesCases (expedition booking delivery day)

private def context : BGB.PackageTravelInsolvency.Context := ⟨booking,expedition,.unknown⟩
private def tripEnd : Completion := .ended (event "Ausgewertete Reise beendet" (40 * day))
private def payment (name : String) (moment : Nat) (kind : ActKind := .acceptingPayment .yes) : Act :=
  ⟨booking.contractId,booking.organiser,expedition.traveller,event name moment,kind,.unknown,.unknown⟩
private def registered := payment "Eingegangene Vorauszahlung Institut A" 330
private def requested := payment "Zahlung zum Reisepreis wurde verlangt" 305 (.requestingPayment .yes)
private def returnAtClosing := payment "Rückkehr als Klausel im abgegebenen Vertrag" 210 (.arrangingReturn .yes)
private def endPayment := payment "Abrechnung nach Reiseende" (40 * day + 2)
private def afterCompletionReturn := payment "Noch auszuhandelnde Rückbeförderung" (40 * day + 3) (.arrangingReturn .yes)
private def badInsurer := "Niederlassungsfremdes Versicherungsunternehmen"
private def foundAddress (id : String) : Contact := ⟨id,"Erreichbarer Name " ++ id,["Rechtlich zugeordnete Kontaktadresse"],.yes⟩
private def recipients (id : String) (target : String) (issue receipt : Nat) (official : Option Contact := none) : Disclosure :=
  ⟨id,delivery ("Auskunft zum Schutz " ++ id) booking.organiser expedition.traveller issue receipt,.unknown,
    foundAddress target,.found official,.yes,.yes,.yes,.unknown⟩
private def fiscal : Turnover := ⟨rider.organiser,event "Vorjahr wurde beendet" 2,.found (tick 3),.found (tick (364*day)),.found 25_000_000,.yes,.yes⟩
private def homePolicy : ProtectionAgreement := ⟨booking.contractId,booking.organiser,"Erlaubter Fonds M", "Fund M heute", .fund .yes,
  event "Fondsschutz war wirksam" 120,.found none,.unknown,.yes,.yes⟩
private def contacts := recipients homePolicy.id homePolicy.provider 140 155
private def domestic : DomesticOption := ⟨homePolicy,fiscal,.found (some contacts),.unknown⟩
private def domesticOnly : BGB.TravelPrepaymentAndReturn.Case := ⟨context,tripEnd,.found (some domestic),.found none,.yes⟩
private def settledForeignOffice : Establishment := ⟨booking.contractId,booking.organiser,"Büro bei Abschluss","Beispielstaat DK",
  .anotherEuropeanUnionMember,.found rider.concluded.atTime,.yes,.yes,.yes,.yes⟩
private def european : ForeignSecurity := {
  establishment := settledForeignOffice
  traveller := expedition.traveller
  provider := "Einrichtung D"
  document := "Ausländischer Schutzakt A"
  managingState := settledForeignOffice.state
  localNormSource := "Rechtlich belegte Umsetzung im zugrunde gelegten EWR-Staat"
  provedInForceFrom := event "Wirksamer Auslandsschutz" 135
  ended := .found none
  meetsTheImplementingProvisionsOfThatState := .yes
  actuallyProtectsThisTravellerAndTrip := .yes
  authority := .designated "Behörde B"}
private def outsideContacts := recipients european.document european.provider 210 260 (some (foundAddress "Behörde B"))
private def overseas : ForeignOption := ⟨european,.found (some outsideContacts)⟩
private def overseasOnly : BGB.TravelPrepaymentAndReturn.Case := {domesticOnly with domestic := .found none,foreign := .found (some overseas)}
private def provisionInBetween := recipients homePolicy.id homePolicy.provider 308 320
private def lateDomestic := {domesticOnly with domestic := .found (some {domestic with information := .found (some provisionInBetween)})}
private def missingAuthority := {overseasOnly with foreign := .found (some {overseas with
  information := .found (some {outsideContacts with publicAuthority := .found none})})}
private def mixed := {domesticOnly with
  domestic := .found (some {domestic with information := .found none})
  foreign := .found (some {overseas with policy.ended := .found (some (event "Vor Vorauszahlung beendeter Fremdschutz" 280))})}

set_option maxRecDepth 12000
set_option maxHeartbeats 25000000

theorem actual_eea_establishment_and_matching_protection_as_of_the_exposure :
    (settledForeignOffice.inOtherEeaState booking expedition).established ∧
    ({settledForeignOffice with operatesIndependentCommercialActivity := .no}.inOtherEeaState booking expedition).established false ∧
    ({settledForeignOffice with relationship := .outsideTheseStates}.inOtherEeaState booking expedition).established false ∧
    openIssue ({settledForeignOffice with atConclusion := .found (tick 280)}.inOtherEeaState booking expedition) ∧
    (european.inForceAt booking expedition registered.occurrence.atTime).established ∧
    ({european with managingState := "Anderer rechtlich nicht zuständiger Staat"}.inForceAt booking expedition registered.occurrence.atTime).established false ∧
    ({european with traveller := "Reisender aus anderem Vertrag"}.inForceAt booking expedition registered.occurrence.atTime).established false := by decide +kernel

theorem actual_contact_details_and_protection_suffice_independent_of_standalone_certificate :
    (domesticOnly.permittedUnderSection651t requested).established ∧
    (domesticOnly.permittedUnderSection651t returnAtClosing).established ∧
    (lateDomestic.prohibitedUnderSection651t requested).established ∧
    (lateDomestic.permittedUnderSection651t registered).established ∧
    (missingAuthority.protectedAt registered).established ∧
    (missingAuthority.prohibitedUnderSection651t registered).established ∧
    (overseasOnly.permittedUnderSection651t registered).established ∧
    ({overseasOnly with foreign := .found (some {overseas with policy.authority := .unknown})}.permittedUnderSection651t registered).established false = false := by decide +kernel

theorem exact_checked_action_controls_cover_and_information_without_combining_paths :
    (mixed.protectedAt registered).established ∧ (mixed.informationForAct registered).established ∧
    (mixed.permittedUnderSection651t registered).established false ∧
    (mixed.prohibitedUnderSection651t registered).established ∧
    (domesticOnly.permittedUnderSection651t endPayment).established false ∧
    (domesticOnly.prohibitedUnderSection651t endPayment).established false ∧
    (domesticOnly.permittedUnderSection651t afterCompletionReturn).established ∧
    ({overseasOnly with foreign := .found (some {overseas with information := .found (some {outsideContacts with
      declaration := delivery "Falsch adressierte Auskunft" booking.organiser "Andere Person" 210 260})})}.prohibitedUnderSection651t registered).established := by decide +kernel

private def preContractAccept := payment "Anzahlung in diesem Geschäft als Abschlussbedingung angenommen" 182
private def preContractDemand := payment "Anzahlung in diesem Geschäft als Abschlussbedingung gefordert" 181 (.requestingPayment .yes)
private def uninsured := {domesticOnly with domestic := .found none}

theorem documented_precontract_advance_is_examined_only_as_attributed_to_that_later_contract :
    (domesticOnly.permittedUnderSection651t {preContractAccept with linkedBeforeConclusion := .yes}).established ∧
    (uninsured.prohibitedUnderSection651t {preContractAccept with linkedBeforeConclusion := .yes}).established ∧
    (uninsured.prohibitedUnderSection651t {preContractDemand with linkedBeforeConclusion := .yes}).established ∧
    openIssue (domesticOnly.permittedUnderSection651t preContractAccept) ∧
    openIssue (uninsured.prohibitedUnderSection651t preContractDemand) ∧
    (domesticOnly.permittedUnderSection651t {preContractAccept with linkedBeforeConclusion := .no}).established false := by decide +kernel

private def sameMarkCover := {domestic with policy.operativeFrom := event "Deckungsbeginn mit gleicher Zeitmarke" 330}
private def foreignAtSameTime : ForeignOption := {overseas with
  policy.provedInForceFrom := event "Legal anzuerkennender Auslandsbeginn mit gleicher Zeitmarke" 330}
private def duplicatedHome := {domestic with policy.operativeFrom := event registered.occurrence.name 150}
private def duplicatedForeign := {overseas with policy.provedInForceFrom := event registered.occurrence.name 160}
private def duplicatedEnd := {domestic with policy.ended := .found (some (event registered.occurrence.name 370))}

theorem both_coverage_paths_require_relative_order_if_they_share_the_action_time :
    openIssue ({domesticOnly with domestic := .found (some sameMarkCover)}.permittedUnderSection651t registered) ∧
    ({domesticOnly with domestic := .found (some {sameMarkCover with coverAlreadyEffectiveAtSharedBeginning := .yes})}.permittedUnderSection651t registered).established ∧
    ({domesticOnly with domestic := .found (some {sameMarkCover with coverAlreadyEffectiveAtSharedBeginning := .no})}.prohibitedUnderSection651t registered).established ∧
    openIssue ({overseasOnly with foreign := .found (some foreignAtSameTime)}.permittedUnderSection651t registered) ∧
    ({overseasOnly with foreign := .found (some {foreignAtSameTime with policy.inForceAtSharedMarker := .yes})}.permittedUnderSection651t registered).established := by decide +kernel

theorem conflicting_event_identifiers_yield_disputed_evidence_for_either_route :
    let domesticMismatch := ({domesticOnly with domestic := .found (some duplicatedHome)}.permittedUnderSection651t registered)
    let foreignMismatch := ({overseasOnly with foreign := .found (some duplicatedForeign)}.permittedUnderSection651t registered)
    let endingMismatch := ({domesticOnly with domestic := .found (some duplicatedEnd)}.permittedUnderSection651t registered)
    openIssue domesticMismatch ∧ domesticMismatch.gaps.any (fun p : Premise => p.evidence == Evidence.disputed) ∧
    openIssue foreignMismatch ∧ foreignMismatch.gaps.any (fun p : Premise => p.evidence == Evidence.disputed) ∧
    openIssue endingMismatch ∧ endingMismatch.gaps.any (fun p : Premise => p.evidence == Evidence.disputed) := by decide +kernel

#print axioms actual_eea_establishment_and_matching_protection_as_of_the_exposure
#print axioms actual_contact_details_and_protection_suffice_independent_of_standalone_certificate
#print axioms exact_checked_action_controls_cover_and_information_without_combining_paths
#print axioms documented_precontract_advance_is_examined_only_as_attributed_to_that_later_contract
#print axioms both_coverage_paths_require_relative_order_if_they_share_the_action_time
#print axioms conflicting_event_identifiers_yield_disputed_evidence_for_either_route

end GermanLegalLean.Verification.IndependentTravelInsolvencyAndPrepayments
