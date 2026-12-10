import GermanLegalLean.Statutes.BGB.PackageTravelLiability
import GermanLegalLean.Statutes.BGB.PackageTravelAssistance
import GermanLegalLean.Statutes.BGB.PackageTravelSecurityEnforcement
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases

namespace GermanLegalLean.Verification.IndependentTravelPaymentAllocationsAndSecurity

open GermanLegalLean GermanLegalLean.BGB
open PackageTravelCure (DefectCase)
open PackageTravelDefectNotification
open PackageTravelLiability
open PackageTravelAssistance
open PackageTravelInsolvency
open PackageTravelSecurityEnforcement
open PerformanceBreach (Occurrence)
open Std.Internal (Rat)
open PackageTravelDamages (Grounds ThirdPartyFault ExtraordinaryCause Loss VacationTime Claim PaymentProof AnticipatoryEffect)
open PackageTravelContractCases (tick event hotel rider)
open PackageTravelUnilateralChangesCases (booking expedition delivery day)
open PackageTravelDefectsCases (hotelDue)

private def checkin : Nat := hotelDue + 40
private def when (delta : Nat) : Tick := tick (checkin + delta)
private def observed (name : String) (delta : Nat) := event name (checkin + delta)
private def failure : DefectCase := ⟨"Versäumte Anschlussunterkunft U13",
  ⟨⟨rider.id,hotel.id,"Die zugesicherte Unterkunft wurde bei Fälligkeit nicht gestellt",.yes⟩,
    .unknown,.omitted (.found (tick checkin)) .yes⟩⟩
private def key := DefectRef.ofCase booking failure
private def portion : AffectedPart := ⟨key,"Nacht vom 16. auf 17.",when 500,when 8100⟩
private def window : ReportingWindow :=
  ⟨key,observed "Die verspätete Unterbringung ist ab Ankunft bekannt" 50,.yes,.found (when 370),.yes⟩
private def atReception : ReportedDefect :=
  ⟨key,⟨delivery "E-Mail an Reiseveranstalter Q5" expedition.traveller rider.organiser
    (checkin + 100) (checkin + 170),.unknown⟩,.yes,.unknown⟩
private def throughAgent : ReportedDefect :=
  ⟨key,⟨delivery "Meldung an Reisevermittler QA" expedition.traveller "Vermittlungsstelle P17"
    (checkin + 102) (checkin + 180),.yes⟩,.yes,.unknown⟩
private def noNotice : NoticeHistory := ⟨key,[],.found expedition.asOf,.yes⟩
private def remedy : CureCausation := ⟨portion,.yes,.yes,.yes⟩
private def omitted : Exclusion := ⟨window,noNotice,.yes,remedy⟩
private def timely : Exclusion := {omitted with
  culpablyFailedToNotifyInTime := .no
  history.reported := [atReception] }
private def boundaries : Grounds := ⟨key,.no,[],.yes,[],.yes⟩
private def case : PackageTravelDamages.Case := ⟨booking,expedition,failure,boundaries,.found timely,.found none⟩
private def rejectedBy (exclusion : Exclusion) : PackageTravelDamages.Case :=
  {case with failureToNotify := .found exclusion}
private def fault : ThirdPartyFault :=
  ⟨key,"Außenstehender Herr Grund D13",observed "Nicht zu erwartende Handlung" 0,.no,.no,.yes,.yes,.no⟩
private def boundsWith (f : ThirdPartyFault) : PackageTravelDamages.Case :=
  {case with grounds.thirdParties := [f]}
private def luggage : Loss := ⟨portion,observed "Abschließbare Ersatzunterkunft auf eigene Kosten" 610,
  .yes,.yes,.yes,.found 8900,.yes⟩
private def vacation : VacationTime := ⟨portion,.no,.yes,.yes,.yes,.found 17500,.yes,"Eigenständige Urlaubsentschädigung U16"⟩

private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def requestKey (id : String) : ClaimKey := ⟨rider.id,expedition.traveller,id⟩
private def packageLoss : DamageDemand := ⟨requestKey luggage.injury.name,case,.loss luggage,.yes⟩
private def packageHoliday : DamageDemand := ⟨requestKey vacation.claimId,case,.vacation vacation,.yes⟩
private def travelAuthority := "Berücksichtigter internationaler Leistungsschuldner PL6"
private def compensation : ExternalDemand :=
  ⟨requestKey "Externer Entschädigungsanspruch P33",travelAuthority,.compensation,.passenger .air261,.yes,.found 8000⟩
private def groundsFor (package : DamageDemand) (common : Occurrence) : ComparedEvents :=
  ⟨⟨package.key,common,.yes,.unknown⟩,⟨compensation.key,common,.yes,.unknown⟩⟩
private def sharedGround := event "Konkrete haftungsbegründende Anschlussstörung in diesem Paket" checkin
private def carrierPay : ReceivedPayment :=
  ⟨compensation.key,travelAuthority,expedition.traveller,observed "Zufluss der Entschädigung E51" 900,
    .yes,.unknown,.found 6000,.yes,.found ⟨packageLoss.key,6000,.yes⟩⟩
private def organiserPay : ReceivedPayment :=
  ⟨packageLoss.key,rider.organiser,expedition.traveller,observed "Zufluss des Schadensersatzes S61" 1200,
     .yes,.unknown,.found 5000,.yes,.found ⟨compensation.key,5000,.yes⟩⟩
private def limit : CapAgreement := ⟨packageLoss.key,rider.organiser,"Dreifachgrenze C54",.yes,.no,.no,.yes⟩
private def providerDefence : ProviderDefence :=
  ⟨packageLoss.key,hotel.id,"Bezeichneter internationaler Erbringer",
    .treaty "Geprüftes internationales Übereinkommen zur gebuchten Leistung",
    .limitForEnforcement "Geprüfte Zulässigkeitsgrenze in diesem Fall",.yes,.yes,.yes⟩

private def difficulty : PackageTravelAssistance.Situation :=
  ⟨rider.id,expedition.traveller,"Unerwartete Hilfelage H87",
    .other (observed "Für diese Reisende ist tatsächlich Beistand erforderlich" 500) .yes,.yes⟩
private def measure : Measure :=
  ⟨difficulty.id,"Zugeordnete Fernkommunikation H87A",.remoteCommunication "Telefonhilfe zum benannten Dienst",.yes⟩
private def helped : ProvidedAssistance :=
  ⟨rider.id,difficulty.id,measure.id,rider.organiser,expedition.traveller,
    observed "Die passende Unterstützung wurde ausgeführt" 600,.yes,.unknown,.yes⟩
private def expenses : Expenses :=
  ⟨rider.id,difficulty.id,measure.id,rider.organiser,observed "Tatsächliche Aufwendung für die Hilfe" 799,
    .yes,.yes,.unknown,.found 3900,.found 1100,.yes⟩

private def current : PackageTravelInsolvency.Context := ⟨booking,expedition,.unknown⟩
private def inTrouble := 37 * day
private def insolvency : PackageTravelInsolvency.Insolvency :=
  ⟨rider.id,rider.organiser,event "Beginn dieser nachgewiesenen Insolvenz" inTrouble,.unableToPay,.yes⟩
private def paid : PaidPrice :=
  ⟨rider.id,expedition.traveller,"Gesondert bezahlter Reiseanteil P9",event "Reiseanteil wurde wirklich bezahlt" 640,
    .found 10000,.yes⟩
private def lost : LostService :=
  ⟨rider.id,paid.portion,hotel.id,event "Insolvenzfall betrifft dieses ausgefallene Hotelzimmer" (inTrouble + 400),.yes⟩
private def forLost : PackageTravelInsolvency.Refund := ⟨"Preisrückgewähr für die ausgefallene Unterkunft",paid,.failedService lost,.found 10000,.yes⟩
private def secondPayment : ProviderPayment :=
  ⟨rider.id,paid.portion,hotel.id,"Unbefriedigter Betrieb für genau dieses Hotelzimmer",expedition.traveller,
    event "Diese Unterkunft wurde tatsächlich geleistet" (inTrouble - 600),
    event "Konkrete erneute Zahlungsforderung für 8 Euro" (inTrouble + 90),
    event "Die Reisende zahlt für diese Forderung erneut 8 Euro" (inTrouble + 110),
    .unknown,.yes,.yes,.yes,.found 800⟩
private def forRepeated : PackageTravelInsolvency.Refund :=
  ⟨"Erstattung nach erneuter Zahlung an den Hotelier",paid,.compliedWithProvider secondPayment,.found 800,.yes⟩
private def policy : ProtectionAgreement :=
  ⟨rider.id,rider.organiser,"Zugelassene Versicherung I7","Rechtlich vor der Buchung wirksame Deckungsakte D81",
    .insurance .yes,event "Dokumentierter Beginn der Absicherung" 133,.found none,.unknown,.yes,.yes⟩
private def fiscal : Turnover :=
  ⟨rider.organiser,event "Ende des letzten einschlägigen Geschäftsjahres" 1,
    .found (tick 2),.found (tick (310*day)),.found (threeMillionEuroCents - 1),.yes,.yes⟩
private def risk : RiskResponsibility :=
  ⟨rider.id,policy.provider,policy.id,insolvency.event.name,.yes⟩
private def reimbursementRequest : RefundDemand :=
  ⟨rider.id,forLost.id,expedition.traveller,policy.provider,
    event "Erstattungsverlangen der Reisenden geht dem Absicherer zu" (inTrouble + 1000),
    .yes,.yes,.unknown,.unknown⟩
private def cap : PrivateCap :=
  ⟨rider.id,policy.id,policy.provider,insolvency.event.name,"Konkrete vereinbarte Millionengrenze M24",.yes,
    fiscal,.yes,.found insolvency.event.atTime,fiscal⟩
private def pool : Distribution :=
  ⟨rider.id,insolvency.event.name,policy.id,forLost.id,.found 200000000,.yes⟩
private def named : NamedUnderwriter :=
  ⟨rider.id,policy.provider,policy.id,rider.concluded.name,.yes⟩

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000

theorem the_threefold_cap_requires_both_eligibility_conditions_and_actual_agreement :
    (limit.canLimit packageLoss).established &&
    (limit.amountLimit packageLoss) == (booking.priceValue.map (3 * ·)) &&
    ({limit with bodilyInjury := .yes}.canLimit packageLoss).established false &&
    ({limit with culpableCausation := .yes}.canLimit packageLoss).established false &&
    opened ({limit with culpableCausation := .unknown}.canLimit packageLoss) &&
    ({limit with bothPartiesEffectivelyAgreedToTriplePriceLimitForThisClaim := .no}.canLimit packageLoss).established false &&
    (providerDefence.invocable packageLoss).established &&
    ({providerDefence with service := "Eine andere Anschlussleistung"}.invocable packageLoss).established false &&
    ({providerDefence with legallyCoversTheCausationAtIssue := .no}.invocable packageLoss).established false :=
  by decide +kernel

theorem two_directions_only_count_actual_payment_under_the_correct_basis_and_time :
    let mappings := groundsFor packageLoss sharedGround
    let demand := PackageDemand.damages packageLoss
    let earlier := {carrierPay with receipt.atTime := sharedGround.atTime - 1}
    let unassigned := {carrierPay with claim.id := "Andere Anspruchsposition"}
    let absentPayment := {carrierPay with receipt.established := .no}
    (mappings.creditToPackage demand compensation carrierPay).remainingCents == some (2900 : Rat) &&
    (mappings.creditToExternal demand compensation organiserPay).remainingCents == some (3000 : Rat) &&
    (mappings.creditToPackage demand compensation earlier).applies.established false &&
    (mappings.creditToPackage demand compensation unassigned).applies.established false &&
    (mappings.creditToPackage demand compensation absentPayment).applies.established false &&
    (mappings.creditToExternal demand {compensation with basis := .other} organiserPay).applies.established false &&
    opened (mappings.creditToExternal demand {compensation with remunerationIsLegallyDueUnderThisExactInstrument := .unknown} organiserPay).applies :=
  by decide +kernel

theorem the_same_payment_slice_cannot_be_applied_without_matching_target_allocation :
    let ordinary := groundsFor packageLoss sharedGround
    let holiday := groundsFor packageHoliday sharedGround
    let noAllocation := {carrierPay with allocation := .unknown}
    (ordinary.creditToPackage (.damages packageLoss) compensation carrierPay).creditedCents == some (6000 : Rat) &&
    (holiday.creditToPackage (.damages packageHoliday) compensation carrierPay).creditedCents.isNone &&
    opened (ordinary.creditToPackage (.damages packageLoss) compensation noAllocation).applies :=
  by decide +kernel

theorem an_earlier_payment_cannot_use_a_precontract_event_without_an_established_legal_connection :
    let prior := event "Fremdereignis vor Buchung und Unterbringung" 17
    let early := {carrierPay with receipt := event "Auszahlung vor Abschluss der Pauschalreise" 37}
    let mappings := groundsFor packageLoss prior
    let ruledOut := {mappings with packageEvent.priorEventLegallyGroundsThisLaterPackageClaim := .no}
    early.receipt.atTime < rider.concluded.atTime ∧
    !(mappings.creditToPackage (.damages packageLoss) compensation early).applies.established ∧
    !(ruledOut.creditToPackage (.damages packageLoss) compensation early).applies.established :=
  by decide +kernel

theorem help_and_actual_reasonable_expense_follow_the_specific_difficulty_even_when_self_caused :
    (difficulty.assistanceOwed booking expedition).established &&
    (helped.prompt measure difficulty booking expedition).established &&
    expenses.amount measure difficulty booking expedition == some 1100 &&
    ({helped with situation := "Andere Schwierigkeit"}.prompt measure difficulty booking expedition).established false &&
    ({expenses with travellerCulpablyCausedExactCircumstances := .no}.reimbursable
      measure difficulty booking expedition).established false &&
    opened ({expenses with expenseActuallyIncurredForThisMeasure := .unknown}.reimbursable
      measure difficulty booking expedition) &&
    disputed ({expenses with reasonablePortionCents := .found 3901}.reimbursable measure difficulty booking expedition) :=
  by decide +kernel

theorem distinct_dated_absicherungsvertrag_and_financial_year_meet_the_strict_thresholds :
    let moment := rider.concluded.atTime
    (policy.satisfiesDomesticAt current moment {fiscal with netCoveredTurnoverCents := .found (tenMillionEuroCents - 1)}).established &&
    (policy.satisfiesDomesticAt current moment {fiscal with netCoveredTurnoverCents := .found tenMillionEuroCents}).established false &&
    (cap.available risk policy insolvency current).established &&
    ({cap with qualifyingForSpecificInsolvencyCap.netCoveredTurnoverCents := .found threeMillionEuroCents}
      |>.available risk policy insolvency current).established false &&
    (pool.reducedClaim forLost cap risk policy insolvency current) == some (5000 : Rat) &&
    (pool.reducedClaim forLost cap risk {policy with providerKind := .fund .yes} insolvency current) == none :=
  by decide +kernel

theorem a_protection_agreement_known_not_yet_in_force_does_not_prove_present_responsibility :
    let future := {policy with operativeFrom := ⟨"Deckung beginnt erst nach Auswertung",expedition.asOf+1,.yes⟩}
    (future.inForceAt current expedition.asOf fundSource).established false &&
    !(risk.canOfferContinuation future insolvency current).established &&
    !(reimbursementRequest.promptlyOwed forLost risk future insolvency current).established &&
    (risk.canOfferContinuation policy insolvency current).established :=
  by decide +kernel

theorem an_early_request_cannot_support_immediate_reimbursement_before_the_loss_occurs :
    let tooEarly := {reimbursementRequest with reached.atTime := tick (inTrouble + 200)}
    tooEarly.reached.atTime < lost.failure.atTime ∧
    !(tooEarly.promptlyOwed forLost risk policy insolvency current).established ∧
    (reimbursementRequest.promptlyOwed forLost risk policy insolvency current).established :=
  by decide +kernel

theorem a_small_duplicate_payment_cannot_support_the_entire_larger_price_portion :
    (forRepeated.amount insolvency current) == some 800 &&
    ({forRepeated with legallyCoveredShareCents := .found 10000}.amount insolvency current).isNone :=
  by decide +kernel

theorem the_statutory_cap_and_pure_contract_objections_follow_distinct_branches :
    (cap.available risk policy insolvency current).established &&
    ((DefenceKind.contractObjection cap.term .yes (.invokesSpecificLimit cap risk insolvency)).barred named policy current).established false &&
    ((DefenceKind.contractObjection "Allgemeine Einwendung aus derselben Deckung" .yes (.outsideStatutoryCap .yes))
      |>.barred named policy current).established &&
    pool.reducedClaim forLost cap risk policy insolvency current == some (5000 : Rat) :=
  by decide +kernel

theorem cancellation_before_insolvency_can_still_support_the_covered_loss :
    let earlierCancellation := {lost with failure := event "Reise fiel wegen fehlender Teilnehmerzahl aus" (inTrouble-300)}
    let earlierRefund := {forLost with basis := .failedService earlierCancellation}
    earlierCancellation.failure.atTime < insolvency.event.atTime ∧
    (earlierRefund.amount insolvency current) = some 10000 :=
  by decide +kernel

#print axioms cancellation_before_insolvency_can_still_support_the_covered_loss
#print axioms the_threefold_cap_requires_both_eligibility_conditions_and_actual_agreement
#print axioms two_directions_only_count_actual_payment_under_the_correct_basis_and_time
#print axioms the_same_payment_slice_cannot_be_applied_without_matching_target_allocation
#print axioms an_earlier_payment_cannot_use_a_precontract_event_without_an_established_legal_connection
#print axioms help_and_actual_reasonable_expense_follow_the_specific_difficulty_even_when_self_caused
#print axioms distinct_dated_absicherungsvertrag_and_financial_year_meet_the_strict_thresholds
#print axioms a_protection_agreement_known_not_yet_in_force_does_not_prove_present_responsibility
#print axioms an_early_request_cannot_support_immediate_reimbursement_before_the_loss_occurs
#print axioms a_small_duplicate_payment_cannot_support_the_entire_larger_price_portion
#print axioms the_statutory_cap_and_pure_contract_objections_follow_distinct_branches

end GermanLegalLean.Verification.IndependentTravelPaymentAllocationsAndSecurity
