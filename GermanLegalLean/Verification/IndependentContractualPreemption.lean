import GermanLegalLean.Statutes.BGB.ContractualPreemption

namespace GermanLegalLean.Verification.IndependentContractualPreemption

open GermanLegalLean GermanLegalLean.BGB ContractualPreemption
open AvoidanceGrounds (Moment)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open Std.Time (PlainDate)

set_option maxHeartbeats 90000000
set_option maxRecDepth 12000

private def clock (d : Std.Time.Day.Ordinal) (s : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2026 10 d,s⟩
private def tick (day : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Tick :=
  (clock day second).tick?.getD 0
private def dated (id : String) (day : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : DatedOccurrence :=
  ⟨⟨id,tick day second,.yes⟩,clock day second,.yes⟩
private def unresolved (guard : Guard) : Bool := !guard.established && !guard.established false
private def disputedOnly (guard : Guard) : Bool :=
  unresolved guard && guard.gaps.any (·.evidence == .disputed)
private def right : Right :=
  ⟨"Kaufrecht Küstenfahrer K12","Küstenfahrzeug K12 Grenaa",.registeredShip,
    (dated "Vertrag zur Einräumung R7" 1).occurrence,"Nora Lang","Ivan Schmidt",tick 29,.yes,.yes⟩
private def sale : ThirdSale :=
  ⟨"K12 Verkauf vom 2. Oktober",right.id,right.object,right.obligor,"Sven Pahl",
    dated "Genau geprüfter Drittkauf K12" 2,.yes,.yes,.ordinary,.no,.no,.unknown,.unknown⟩
private def bound := CaseLink.from right sale
private def mortgage (kind : SecuredDebtType) : Deferral :=
  ⟨bound,320000,130000,.yes,.no,.shipMortgage ⟨right.object,.yes,.yes,kind⟩⟩
private def foreign := {mortgage .agreedMortgage with
  collateral := .shipMortgage ⟨"Unbeteiligtes Schiff Fahrwacht K31",.yes,.yes,.agreedMortgage⟩}
private def noMortgage := {mortgage .agreedMortgage with collateral := .noMortgageLegallyConfirmed}

theorem registered_ship_or_ship_under_construction_requires_only_the_proven_security :
    (deferralMortgageExceptionRule right sale (mortgage .agreedMortgage) true).supported = true ∧
    (actualDeferralRule right sale (mortgage .agreedMortgage)).supported = true ∧
    (deferralMortgageExceptionRule {right with subjectClass := .registeredShipUnderConstruction} sale
      (mortgage .debtWithExistingMortgageCreditedTowardPrice) true).supported = true ∧
    (deferralMortgageExceptionRule {right with subjectClass := .movableOrOther} sale
      (mortgage .agreedMortgage) true).guard.established false = true ∧
    (deferralSecurityNecessaryRule right sale noMortgage).supported = true ∧
    (deferralMortgageExceptionRule right sale foreign true).supported = false := by decide +kernel

theorem mismatched_mortgage_keeps_the_security_requirement_open :
    unresolved (deferralSecurityNecessaryRule right sale foreign).guard = true ∧
    (actualDeferralRule right sale {foreign with sufficientSecurityActuallyProvided := .yes}).supported = true ∧
    (deferralMortgageExceptionRule right sale {mortgage .agreedMortgage with
      caseLink := {bound with sale := "Fremder Kauf"}} true).supported = false ∧
    unresolved (deferralMortgageExceptionRule right sale {mortgage .agreedMortgage with
      collateral := .landMortgage ⟨right.object,.yes,.yes,.agreedMortgage⟩} true).guard = true := by decide +kernel

private def notice (caseId receiptId : String) (d : Std.Time.Day.Ordinal) : Notice :=
  ⟨bound,caseId,right.obligor,right.holderReference,.obligor,dated receiptId d 43000,.yes,.unknown,.unknown⟩
private def first := notice "Akte Z12" "Tatsächlicher Empfang Z12" 3
private def laterSame := notice first.id first.received.occurrence.name 6
private def laterDifferent := notice "Akte Z13" "Sachlich getrennte zweite Zustellung" 6
private def cal : CalendarRequest := ⟨.declaration (some "Kiel"),
  [⟨(clock 12).day,"Kiel",.no⟩,⟨(clock 13).day,"Kiel",.no⟩],.yes⟩
private def statutory : NoticePeriod := .statutory .yes cal
private def unknownHoliday : NoticePeriod := .statutory .yes {cal with holidays := []}
private def dossier (entries : List Notice) : NoticeDossier := ⟨entries,right.asOf,.yes,statutory,[]⟩

theorem ship_deadline_observes_actual_receipt_and_the_saturday_successor :
    statutory.fromNotice right first = some (tick 13) ∧
    (statutoryPreemptionDeadlineRule right sale first statutory false .yes).supported = true ∧
    ((dossier [first]).expiredAfterReceipt right sale (.single .yes) (tick 12 86399)).established false = true ∧
    ((dossier [first]).expiredAfterReceipt right sale (.single .yes) (tick 13)).established = true ∧
    ((dossier [laterSame]).expiredAfterReceipt right sale (.single .yes) (tick 13)).established false = true ∧
    ((dossier [first,laterDifferent]).expiredAfterReceipt right sale (.single .yes) (tick 13)).established = true ∧
    (unknownHoliday.fromNotice right first).isNone = true ∧
    unresolved (({dossier [] with earlierNoticesEntirelyKnown := .unknown}).expiredAfterReceipt
      right sale (.single .yes) (tick 13)) = true := by decide +kernel

theorem inconsistent_receipts_remain_disputed_and_earlier_authentic_receipt_can_still_count :
    let review := (dossier [first,laterSame]).expiredAfterReceipt right sale (.single .yes) (tick 13)
    unresolved review = true ∧
    review.gaps.any (·.evidence == .disputed) = true ∧
    ((dossier [first,{first with id := "Authentische zweite Kopie des Empfangs Z12"}]).expiredAfterReceipt
      right sale (.single .yes) (tick 13)).established = true ∧
    ((dossier [first,{laterSame with legalReceiptAndRequiredContent := .no}]).expiredAfterReceipt
      right sale (.single .yes) (tick 13)).established = true ∧
    ((dossier [first,laterSame,notice "Dritte Akte" "Selbständiger rechtlich vollständiger Empfang" 4]).expiredAfterReceipt
      right sale (.single .yes) (tick 13)).established = true := by decide +kernel

private def jo := "Gleichberechtigter Ravi Kaur"
private def recipients : NoticeAudience := .stableJoint [right.holderReference,jo] .yes
private def receivedByOther := { laterDifferent with recipient := jo }
private def authenticatedRepresentative : RepresentedReceipt :=
  ⟨{first with recipient := "Ein und dieselbe gemeinsame Empfangsbevollmächtigte"},[right.holderReference,jo],.yes⟩
private def representedDossier := {dossier [] with represented := [authenticatedRepresentative]}
private def wrongRepScope := {representedDossier with represented := [{authenticatedRepresentative with
  holders := [right.holderReference,"Unbeteiligte Person"]}]}

theorem separate_joint_recipients_and_one_joint_agent_are_different_supported_routes :
    ((dossier [first,receivedByOther]).expiredAfterReceipt right sale recipients (tick 13)).established false = true ∧
    ((dossier [first,receivedByOther]).expiredAfterReceipt right sale recipients (tick 14)).established = true ∧
    (representedDossier.expiredAfterReceipt right sale recipients (tick 13)).established = true ∧
    (wrongRepScope.expiredAfterReceipt right sale recipients (tick 13)).established false = true := by decide +kernel

private def individualExercise : PreemptionExercise :=
  ⟨right,sale,⟨bound,.none,.yes⟩,.single .yes,
    ⟨bound,[right.holderReference],right.obligor,dated "Eigenständiger Zugang der Ausübung" 10,.yes,.yes,.unknown⟩,
    dossier [first]⟩
private def exerciseWithReusedId := {individualExercise with
  declaration := {individualExercise.declaration with received := dated first.received.occurrence.name 10}}
private def noticeWithReusedPurchaseId := {first with received := dated sale.concluded.occurrence.name 3 43000}
private def wronglyDoubleBookedRecipients := dossier [first,{receivedByOther with
  received := dated first.received.occurrence.name 6 43000}]

theorem proved_chronological_aliases_of_notice_case_events_remain_disputed :
    (newPreemptionPurchaseRule individualExercise).supported = true ∧
    disputedOnly (newPreemptionPurchaseRule exerciseWithReusedId).guard = true ∧
    disputedOnly ((dossier [noticeWithReusedPurchaseId]).expiredAfterReceipt right sale (.single .yes) (tick 13)) = true ∧
    (newPreemptionPurchaseRule {individualExercise with notices := dossier [first,{laterSame with
      caseLink := {bound with sale := "Fremder Drittkauf"}}]}).supported = true := by decide +kernel

theorem different_dates_for_one_actual_id_are_disputed_across_joint_holders :
    disputedOnly (wronglyDoubleBookedRecipients.expiredAfterReceipt right sale recipients (tick 14)) = true ∧
    ((dossier [first, {receivedByOther with received := first.received}]).expiredAfterReceipt
      right sale recipients (tick 13)).established = true := by decide +kernel

private def identicalReceiptWithContradictingContent := {first with legalReceiptAndRequiredContent := .no}

theorem opposed_legal_assessments_of_the_same_receipt_remain_disputed :
    disputedOnly ((dossier [first,identicalReceiptWithContradictingContent]).expiredAfterReceipt
      right sale (.single .yes) (tick 13)) = true ∧
    ((dossier [first,identicalReceiptWithContradictingContent,
      {notice "Unabhängige weitere Akte" "Unabhängiger dritter Empfang" 4 with role := .thirdBuyer,sender := sale.buyer}]).expiredAfterReceipt
      right sale (.single .yes) (tick 13)).established = true ∧
    ((dossier [first,{laterDifferent with id := first.id}]).expiredAfterReceipt
      right sale (.single .yes) (tick 13)).established = true := by decide +kernel

#print axioms opposed_legal_assessments_of_the_same_receipt_remain_disputed
private def absolute : FixedExerciseDeadline :=
  ⟨bound,clock 15,(dated "Besonders bestimmte Frist vereinbart" 1).occurrence,.yes⟩
private def absolutePeriod : NoticePeriod := .replacesWithAbsolute absolute (some cal)
private def property := {right with object := "Grundstück Hafenflur 27",subjectClass := .land}
private def purchaseOfProperty := {sale with object := property.object}
private def propertyEntry := {first with caseLink := CaseLink.from property purchaseOfProperty}
private def december (day : Std.Time.Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 12 day,0⟩
private def propertyPeriod : NoticePeriod := .statutory .yes {cal with holidays :=
  [⟨(december 3).day,"Kiel",.no⟩]}

theorem receipt_based_week_months_and_an_independent_replacement_do_not_share_a_boundary :
    (statutory.fromNotice right first = some (tick 13)) ∧
    (propertyPeriod.fromNotice property propertyEntry = (december 4).tick?) ∧
    (({dossier [first] with period := absolutePeriod}).expired right sale (.single .yes) (tick 14)).established false = true ∧
    (({dossier [] with period := absolutePeriod}).expired right sale (.single .yes) (tick 15)).established = true := by decide +kernel

#print axioms receipt_based_week_months_and_an_independent_replacement_do_not_share_a_boundary
#print axioms separate_joint_recipients_and_one_joint_agent_are_different_supported_routes
#print axioms proved_chronological_aliases_of_notice_case_events_remain_disputed
#print axioms different_dates_for_one_actual_id_are_disputed_across_joint_holders
#print axioms registered_ship_or_ship_under_construction_requires_only_the_proven_security
#print axioms mismatched_mortgage_keeps_the_security_requirement_open
#print axioms ship_deadline_observes_actual_receipt_and_the_saturday_successor
#print axioms inconsistent_receipts_remain_disputed_and_earlier_authentic_receipt_can_still_count

end GermanLegalLean.Verification.IndependentContractualPreemption
