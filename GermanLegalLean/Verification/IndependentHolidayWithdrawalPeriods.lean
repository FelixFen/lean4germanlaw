import GermanLegalLean.Statutes.BGB.HolidayWithdrawalPeriods

namespace GermanLegalLean.Verification.IndependentHolidayWithdrawalPeriods

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.HolidayWithdrawalAndPayments
open GermanLegalLean.BGB.HolidayWithdrawalPeriods
open GermanLegalLean.BGB.PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open GermanLegalLean.BGB.PerformanceBreach (Occurrence)
open Std.Time

private def date (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
private abbrev in41 := date 2041
private def tick (time : Moment) : Tick := time.tick?.getD 0
private def dated (time : Moment) (act : String) : DatedOccurrence :=
  ⟨⟨act,tick time,.yes⟩,time,.yes⟩
private def inspection := tick (date 2042 4 12)

private def makeFile (number buyer trader : String) (closing : Moment)
    (kind : HolidayRightsContracts.Family) (status : Evidence := .yes) : HolidayWithdrawalAndPayments.Subject :=
  let agreed : ConsumerContractScope.Contract :=
    ⟨number,buyer,trader,tick closing,status,.yes,.given .yes,.given .yes,.yes⟩
  let commercial : HolidayRightsContracts.ContractContext :=
    ⟨agreed,inspection,some (dated closing (number ++ " Schluss"))⟩
  let price : HolidayRightsContracts.AggregatePrice := ⟨number,buyer,.yes⟩
  let outright : HolidayRightsContracts.TimeshareTerms := {
    price, grant := .granted .yes, duration := ⟨.legalMonths 18 .yes,[],.yes⟩,
    dwelling := .direct (.partOfBuilding "Berghaus E7" "Wohnung 7a" .yes),
    title := .otherRight, conveyedThisLegalUseRight := .yes,
    useForOvernightStays := .yes, repeatedlyUsable := .yes, period := .specified }
  let assignment : HolidayRightsContracts.TargetTransaction :=
    ⟨"Austausch einzelner Nutzungswochen","Ferienwohnrecht N88",buyer,
      .named .timeshare .yes,.individualRights ["Woche 16"] .yes,.dispose .yes⟩
  let sale : HolidayRightsContracts.Terms := match kind with
    | .timeshare => .timeshare outright
    | .longTermHolidayProduct =>
      .longTermHolidayProduct ⟨price,.promised .yes,⟨.legalMonths 19 .yes,[],.yes⟩,
        ⟨"Buchungsvorteil",.priceDiscount,"Alpenhaus E23",.yes,.yes,.yes⟩⟩
    | .mediation => .dealingWithRights ⟨number,{assignment with extent := .contractualPosition .yes},.proveOpportunity .yes,.yes⟩
    | .exchangeSystem => .dealingWithRights ⟨number,assignment,.proveOpportunity .yes,.yes⟩
  ⟨⟨commercial,"Ferienleistung zum Vertrag " ++ number,sale⟩,kind⟩

private def property := makeFile "Bergwohnung N88" "C. Neumann" "Edelweiss KG" (in41 2 11) .timeshare
private def exchange := makeFile "Tausch TA9" "C. Neumann" "Alpentausch GmbH" (in41 2 16) .exchangeSystem
private def thirdPartyExchange :=
  makeFile "Tausch TA9" "Frau D." "Alpentausch GmbH" (in41 2 16) .exchangeSystem
private def notConcludedExchange :=
  makeFile "Tausch TA9" "C. Neumann" "Alpentausch GmbH" (in41 2 16) .exchangeSystem .no

private def rightsCopy (s : HolidayWithdrawalAndPayments.Subject) (time : Moment) : DatedHandover :=
  ⟨s.ref,"Urkunde " ++ s.ref.id,s.ref.consumer,dated time "Urkunde empfangen",.yes,none⟩
private def delivered (s : HolidayWithdrawalAndPayments.Subject) (kind : ReadingPacket) (time : Moment) : Disclosure :=
  ⟨s.ref,s.ref.consumer,"Nachricht " ++ s.ref.id,kind,dated time "Unterlagen ausgehändigt",.yes,.yes,.yes,.unknown,none⟩
private def history (s : HolidayWithdrawalAndPayments.Subject) (kind : ReadingPacket) (time : Moment) : DeliveryHistory :=
  .firstProven (.external (delivered s kind time))
private def regularFile (s : HolidayWithdrawalAndPayments.Subject) (copy : Moment) : ContractChronology :=
  ⟨s,.mainAgreementOnly .yes,⟨some (rightsCopy s copy),.yes⟩,
    history s .priorInformation (in41 2 9),history s .withdrawalAdvisory (in41 2 10),.unknown⟩
private def regular : WithdrawalClock := ⟨regularFile property (in41 2 13),.independent .yes,⟨.other,.other,[]⟩⟩
private def openG (g : Guard) : Bool := !g.established && !g.established false
private def pair (other : ContractChronology) : PairedDetails :=
  ⟨other,⟨"Angebot Ferienrecht",tick (in41 2 8),.yes⟩,
    ⟨"Angebot Ferienrecht-Tausch",tick (in41 2 8),.yes⟩,.yes,.yes⟩
private def offerReview := pair (regularFile exchange (in41 2 21))
private def joined : WithdrawalClock := {regular with pairing := .simultaneous offerReview}
private def otherWay : WithdrawalClock :=
  ⟨offerReview.other,.simultaneous ⟨regular.main,offerReview.offeredOther,offerReview.offeredThis,.yes,.yes⟩,regular.calendar⟩
private def shortCap : WithdrawalClock := {regular with main.priorInformation := .notYetComplete inspection .yes}
private def longCap : WithdrawalClock := {shortCap with main.advisory := .notYetComplete inspection .yes}

private def textDeclaration : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }

private def withdrawal : WithdrawalAct := {
  contract := property.ref, id := "E-Mail W1", consumer := property.ref.consumer, trader := property.ref.trader,
  dispatched := dated (in41 2 24) "Widerruf versandt",
  form := textDeclaration,
  clearlyWithdrawsThisContract := .yes, channel := .ordinary }

set_option maxRecDepth 13000
set_option maxHeartbeats 25000000

theorem readable_retained_declaration_form_does_not_require_actual_receipt :
    (formOfWithdrawal regular withdrawal).established ∧
    (formOfWithdrawal regular {withdrawal with form.sufficientlyAccessibleRetention := .no}).established false ∧
    (formOfWithdrawal regular {withdrawal with form.unchangedReproduction := .no}).established false ∧
    openG (formOfWithdrawal regular {withdrawal with form.declarantNamed := .unknown}) ∧
    openG (withdrawal.effective regular) := by decide +kernel

theorem later_receipt_of_this_copy_changes_the_fourteen_day_anchor :
    let unmatched := {regular with main.contractDocument :=
      ⟨some {rightsCopy property (in41 2 13) with recipient := "Keine Partei"},.unknown⟩}
    let agreement : ProvenClosing := ⟨property.ref,"Vorvertrag N88",dated (in41 2 8) "Bindender Vorvertrag",.yes⟩
    let pre := {regular with main.formation := .earlierBindingAgreement agreement}
    (formationAnchor regular).2 = some (tick (in41 2 11)) ∧
    (formationAnchor pre).2 = some (tick (in41 2 8)) ∧
    (shiftedCopyAnchor regular).2 = some (tick (in41 2 13)) ∧
    (regular.beforeEnd (tick (in41 2 27) + 86399)).established ∧
    (regular.beforeEnd (tick (in41 2 28))).established false ∧
    (shiftedCopyAnchor unmatched).2 = none ∧
    openG (shiftedCopyAnchor unmatched).1 := by decide +kernel

theorem the_original_information_file_requires_all_content_and_the_correct_language :
    let wrongLanguage := {regular with main.priorInformation := .firstProven (.external
      {delivered property .priorInformation (in41 2 9) with languageFitsSection483 := .no})}
    let unknownContent := {regular with main.priorInformation := .firstProven (.external
      {delivered property .priorInformation (in41 2 9) with fullRequiredContentAndForm := .unknown})}
    let late := {regular with main.priorInformation := history property .priorInformation (in41 3 1)}
    (regular.disclosuresBeforeFormation .priorInformation).established ∧
    openG (mustAwaitCorrection wrongLanguage .priorInformation) ∧
    openG (mustAwaitCorrection unknownContent .priorInformation) ∧
    (mustAwaitCorrection late .priorInformation).established ∧
    (firstCompleteStart late .priorInformation).2 = some (tick (in41 3 1)) ∧
    (late.beforeEnd (tick (in41 3 15) + 86399)).established ∧
    (late.beforeEnd (tick (in41 3 16))).established false := by decide +kernel

theorem three_and_twelve_month_extinctions_use_one_copy_anchor_and_distinct_defects :
    let repairedTooLate := {regular with main.priorInformation := history property .priorInformation (in41 6 1)}
    let missingAdvisoryOnly := {regular with main.advisory := .notYetComplete inspection .yes}
    (disclosureCeiling shortCap .priorInformation).2 = some (tick (in41 5 28)) ∧
    (shortCap.beforeEnd (tick (in41 5 27) + 86399)).established ∧
    (shortCap.beforeEnd (tick (in41 5 28))).established false ∧
    (disclosureCeiling longCap .priorInformation).1.established false ∧
    (disclosureCeiling longCap .withdrawalAdvisory).2 = some (tick (date 2042 2 28)) ∧
    (disclosureCeiling missingAdvisoryOnly .withdrawalAdvisory).2 = some (tick (date 2042 2 28)) ∧
    (longCap.beforeEnd (tick (date 2042 2 27) + 86399)).established ∧
    (longCap.beforeEnd (tick (date 2042 2 28))).established false ∧
    (firstCompleteStart repairedTooLate .priorInformation).1.established false := by decide +kernel

theorem equal_clock_requires_each_actual_contract_same_consumer_and_simultaneity :
    let delayed := {offerReview with offeredOther.atTime := tick (in41 2 9)}
    let unbound := pair (regularFile notConcludedExchange (in41 2 21))
    let foreign := pair (regularFile thirdPartyExchange (in41 2 21))
    (sharedAnchor joined).2 = some (tick (in41 2 13)) ∧
    (sharedAnchor otherWay).2 = some (tick (in41 2 13)) ∧
    (shiftedCopyAnchor otherWay).2 = some (tick (in41 2 21)) ∧
    (jointClock {joined with pairing := .simultaneous delayed}).established false ∧
    (jointClock {joined with pairing := .simultaneous unbound}).established false ∧
    (jointClock {joined with pairing := .simultaneous foreign}).established false ∧
    openG (jointClock {joined with pairing := .simultaneous {offerReview with simultaneousLegalOffer := .unknown}}) ∧
    openG (jointClock {joined with pairing := .unknown}) ∧
    (jointClock {joined with pairing := .independent .yes}).established false := by decide +kernel

theorem overdue_advisory_of_exchange_affects_the_common_period :
    let both := {joined with pairing := .simultaneous {offerReview with other.advisory := .notYetComplete inspection .yes}}
    (jointAwaitsDisclosure both .withdrawalAdvisory).established ∧
    (jointDisclosureProtection both .withdrawalAdvisory).2 = some (tick (date 2042 2 28)) ∧
    (jointDisclosureProtection both .priorInformation).1.established false ∧
    (jointAwaitsDisclosure joined .withdrawalAdvisory).established false := by decide +kernel

theorem failed_other_validity_requires_an_independent_determination_of_withdrawal :
    let invalid := {regular with main.subject.classification.context.contract.otherwiseEffective := .no}
    let independent := {invalid with main.withdrawableDespiteOtherValidityIssue := .yes}
    let denied := {invalid with main.withdrawableDespiteOtherValidityIssue := .no}
    openG (formationAnchor invalid).1 ∧
    openG (shiftedCopyAnchor invalid).1 ∧
    (formationAnchor independent).2 = some (tick (in41 2 11)) ∧
    (shiftedCopyAnchor independent).2 = some (tick (in41 2 13)) ∧
    (independent.beforeEnd (tick (in41 2 28))).established false ∧
    (formationAnchor denied).1.established false := by decide +kernel

#print axioms readable_retained_declaration_form_does_not_require_actual_receipt
#print axioms later_receipt_of_this_copy_changes_the_fourteen_day_anchor
#print axioms the_original_information_file_requires_all_content_and_the_correct_language
#print axioms three_and_twelve_month_extinctions_use_one_copy_anchor_and_distinct_defects
#print axioms equal_clock_requires_each_actual_contract_same_consumer_and_simultaneity
#print axioms overdue_advisory_of_exchange_affects_the_common_period
#print axioms failed_other_validity_requires_an_independent_determination_of_withdrawal

end GermanLegalLean.Verification.IndependentHolidayWithdrawalPeriods
