import GermanLegalLean.Statutes.BGB.TestamentaryExecutorRelease
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorHeirRelation

namespace GermanLegalLean.BGB.IndependentExecutor2217to2218

open TestamentaryExecutorAppointment (Context Acceptance)
open TestamentaryExecutorDuties (OfficeState EstateAsset)
open TestamentaryExecutorLitigation (ManagementAt HeirParty)
open TestamentaryExecutorRelease TestamentaryExecutorHeirRelation
open InheritanceAcceptance (Observed)
open MandatePerformance (ThirdPerson PerformanceClaim Point Message InformationReview AssetReceipt AssetReturn)
open MandateExpenses (MoneyUse Outlay)

set_option maxRecDepth 42000
set_option maxHeartbeats 25000000

private def refuted (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def estate : TestamentaryExecutorAppointment.Context :=
  ⟨⟨⟨"Akte K190","Nachlass Anger",301,.yes⟩,"Verfügung D91","Lutz Anger",Observed.at 8⟩,
   "Nachlass N85","Geschäftsanordnung D7",39,Observed.at 39,.yes,"Nachlassgericht Oker",.yes⟩

private def accepted : Acceptance := ⟨estate.key,"Anni Kohl","Testamentsvollstreckung R11",Observed.at 52,.yes⟩
private def active : OfficeState := ⟨estate,accepted,251,.yes⟩
private def inactive : OfficeState := {active with stillHoldsThisOfficeAtTime := .no}
private def heir : HeirParty := ⟨estate.key,"Aleks Anger",.yes,.unknown⟩

private def machine : EstateAsset := ⟨active.ref,"Spezialpresse S17",.yes,.yes⟩
private def demand : ReleaseRequest :=
  ⟨active.ref,"Überlassungsverlangen F19",machine,heir,accepted.person,Observed.at 111,.yes⟩
private def management : ManagementAt := .entrusted ⟨active.ref,.asset machine.id,.yes⟩ .yes
private def unnecessary : ReleaseReview := ⟨demand,management,.yes,none⟩

private def tender : SecurityTender :=
  ⟨active.ref,demand.id,machine.id,"Fällige Position R82","Sicherheit V34",heir.person,Observed.at 130,.yes,.yes⟩

private def secured (kind : RetentionGround) : SecuredLiability :=
  ⟨estate.key,machine.id,tender.liability,kind,.yes⟩

private def retained : ReleaseReview := ⟨demand,management,.no,some ⟨secured .ordinaryEstateDebt,tender,.no⟩⟩

private def handover : Handover :=
  ⟨active.ref,machine.id,accepted.person,heir.person,Observed.at 181,.yes,.yes,.yes,.yes⟩

theorem specific_demand_needs_facts_about_the_asset_and_does_not_end_the_office_power :
    (unnecessary.owed active).established ∧
    refuted ({unnecessary with request.addressedTo := "Nachbar P21"}.owed active) ∧
    refuted ({unnecessary with request.received := Observed.absent}.owed active) ∧
    opened ({unnecessary with evidentlyUnneededForThisOfficesDuties := .unknown}.owed active) ∧
    refuted (retained.owed active) ∧
    refuted ({handover with occurred := Observed.absent}.endsManagement active machine.id heir.person) :=
  by decide +kernel

theorem historical_release_is_sufficient_when_office_existed_then_and_asset_and_heir_match :
    (handover.endsManagement inactive machine.id heir.person).established ∧
    refuted (handover.endsManagement active "Andere Sache S8" heir.person) ∧
    refuted (handover.endsManagement active machine.id "Andere Person") ∧
    refuted ({handover with occurred := Observed.at 48}.endsManagement active machine.id heir.person) ∧
    refuted ({handover with occurred := Observed.at 252}.endsManagement active machine.id heir.person) ∧
    refuted ({handover with legallyReleasedForFreeDisposition := .no}.endsManagement active machine.id heir.person) ∧
    opened ({handover with occurred := Observed.at 251}.endsManagement inactive machine.id heir.person) :=
  by decide +kernel

theorem actual_security_covers_only_the_named_qualifying_ground_and_not_another_retainment :
    (tender.barsRefusal demand (secured .ordinaryEstateDebt) management active).established ∧
    (tender.barsRefusal demand (secured (.legacy .conditional)) management active).established ∧
    (tender.barsRefusal demand (secured (.testamentaryBurden .deferred)) management active).established ∧
    refuted (tender.barsRefusal demand (secured (.legacy .immediatelyUnconditional)) management active) ∧
    refuted (tender.barsRefusal demand (secured (.testamentaryBurden .immediatelyUnconditional)) management active) ∧
    refuted ({tender with given := Observed.at 252}.barsRefusal demand (secured .ordinaryEstateDebt) management active) ∧
    refuted ({tender with liability := "Andere Verbindlichkeit"}.barsRefusal demand
      (secured .ordinaryEstateDebt) management active) ∧
    refuted ({tender with adequateForPaymentOrExecutionOfThisLiability := .no}.barsRefusal demand
      (secured .ordinaryEstateDebt) management active) ∧
    refuted (retained.owed active) ∧
    ({retained with security := some ⟨secured .ordinaryEstateDebt,tender,.yes⟩}.owed active).established :=
  by decide +kernel

private def relation : HeirRelation := ⟨active.ref,heir,"Verwaltung der Werkstätte O14"⟩
private def point (label : String) (time : Tick) : Point := ⟨relation.ref,⟨label,time,.yes⟩⟩

private def message (label sender destination regards : String) (time : Tick) : Message :=
  ⟨point label time,sender,destination,regards,.yes⟩

private def helper : ThirdPerson :=
  ⟨relation.ref,"Mehmet Fliedner","Lagerbuch führen",90,.takesOverExecution,.doubtAfterInterpretation,
    .yes,.no,.no,.no,.no⟩
private def performance : PerformanceClaim := ⟨relation.ref,"Anspruch A72",93,.yes,.doubtAfterInterpretation⟩

theorem delegation_assistance_and_transfer_of_claim_have_distinct_legal_conditions :
    let assisted := {helper with
      role := .assistsAgent
      assistanceActuallyUsed := .yes
      actualFaultAttributableAsOwnUnder278 := .yes}
    (relation.personalExecution active helper).established ∧
    refuted (relation.limitedResponsibilityForTransfer active helper) ∧
    (relation.assistantFault active assisted).established ∧
    refuted (relation.personalExecution active assisted) ∧
    (relation.executionClaimNontransferable active performance).established ∧
    refuted (relation.executionClaimNontransferable active {performance with reviewedAt := 49}) :=
  by decide +kernel

private def statusRequest : Message := message "Auskunft A31" heir.person accepted.person "Bestellung Lagerware" 132
private def progress : InformationReview :=
  ⟨relation.ref,statusRequest.relatesTo,.progressRequest statusRequest,.yes,{},.unknown⟩

theorem reporting_the_progress_depends_on_the_correct_request_but_necessary_news_does_not :
    let completed := {progress with ground := .executionCompleted (point "Geschäft erledigt" 249)}
    let answer := message "Auskunft A32" accepted.person heir.person progress.report 142
    let unrelatedRequest := {statusRequest with relatesTo := "Anderes Geschäft"}
    (relation.informationOwed active progress).established ∧
    refuted (relation.informationOwed active {progress with ground := .progressRequest unrelatedRequest}) ∧
    (relation.informationOwed active {progress with ground := .necessaryUpdate .yes}).established ∧
    (relation.informationOwed inactive completed).established ∧
    refuted (relation.informationOwed inactive {completed with ground := .executionCompleted (point "Erledigung" 275)}) ∧
    (relation.informationSupplied active {progress with supplied := ⟨some answer,.yes⟩,fulfilledContent := .yes}).established :=
  by decide +kernel

private def annual : AnnualAccount :=
  ⟨active.ref,heir.person,"Jahresrechnung R79",69,173,Observed.at 205,.yes,.yes,.yes,.yes⟩

theorem annual_accounting_does_not_require_completed_overall_execution :
    (annual.mayDemand relation active).established ∧
    refuted ({annual with managedForALongerPeriod := .no}.mayDemand relation active) ∧
    opened ({annual with legallyAssignedAnnualPeriod := .unknown}.mayDemand relation active) ∧
    refuted ({annual with requested := Observed.at 265}.mayDemand relation active) ∧
    refuted ({annual with annualDutyStillOutstanding := .no}.mayDemand relation active) := by decide +kernel

theorem an_annual_account_for_a_wholly_future_year_is_not_currently_demandable :
    let future := {annual with period := "Künftiges Rechnungsjahr",periodStart := 260,periodEnd := 296}
    let pending := {annual with periodEnd := 255}
    let receivedEarly := {annual with periodEnd := 235}
    active.atTime < future.periodStart ∧ refuted (future.mayDemand relation active) ∧
    !(future.finding relation active).supported ∧ refuted (pending.mayDemand relation active) ∧
    (receivedEarly.mayDemand relation active).established ∧
    (receivedEarly.finding relation active).eventAt = some 235 ∧
    (annual.finding relation active).eventAt = some 205 := by decide +kernel

private def pressInCustody : AssetReceipt :=
  ⟨point "Empfang der Presse für laufenden Auftrag" 105,machine.id,accepted.person,.forExecution,.unknown⟩
private def properReturn : AssetReturn :=
  ⟨message "Rückgabe nach Erfüllung" accepted.person heir.person pressInCustody.point.event.name 193,
    pressInCustody.asset,.yes⟩

theorem receipt_origin_and_fulfillment_are_independently_identified :
    (relation.surrenderFrom active pressInCustody true).established ∧
    refuted (relation.surrenderFrom active pressInCustody false) ∧
    refuted (relation.surrenderFrom active {pressInCustody with origin := .unrelated} true) ∧
    opened (relation.surrenderFrom active {pressInCustody with point := point "Früherer Empfang" 47} true) ∧
    (relation.surrendered inactive pressInCustody properReturn).established ∧
    refuted (relation.surrendered inactive pressInCustody {properReturn with delivered.recipient := "Andere Person"}) :=
  by decide +kernel

theorem retained_asset_requires_an_independent_precisely_linked_maturity_finding :
    let unfinishedBusiness := {properReturn with effectsReturnOfThisAsset := .no}
    let maturity : SurrenderMaturity := ⟨relation.ref,pressInCustody.point.event.name,pressInCustody.asset,active.atTime,.yes⟩
    let retention := {maturity with owedNowAfterCheckingAdministrationAndAnyRightOfRetention := .no}
    let foreign := {maturity with receipt := "Fremdes Empfangsereignis"}
    (management.covers machine active TestamentaryExecutorRelease.surrenderSource).established ∧
    retained.evidentlyUnneededForThisOfficesDuties = .no ∧ refuted (retained.owed active) ∧
    opened (relation.surrenderDue active pressInCustody unfinishedBusiness true) ∧
    refuted (relation.surrenderDue active pressInCustody unfinishedBusiness true (some retention)) ∧
    (relation.surrenderDue active pressInCustody unfinishedBusiness true (some maturity)).established ∧
    opened (relation.surrenderDue active pressInCustody unfinishedBusiness true (some foreign)) ∧
    refuted (relation.surrenderDue active pressInCustody properReturn true) ∧
    opened (relation.surrenderDue active pressInCustody properReturn true (some maturity)) ∧
    disputed (relation.surrenderDue active pressInCustody properReturn true (some maturity)) := by decide +kernel

private def fund : AssetReceipt :=
  ⟨point "Erlös im Amtsbestand" 104,"Geldposition K18",accepted.person,.fromManagement,.unknown⟩

private def used : MoneyUse :=
  ⟨fund,point "Eigenentnahme L9" 115,"Ein Teil von K18",accepted.person,.yes,.yes,.no,.yes,.found 3000⟩

private def outlay : Outlay := ⟨relation.ref,"Kosten K63",point "Lagerkosten tatsächlich bezahlt" 126,
  accepted.person,.paidOrExpendedAsset,.yes,.yes,.yes⟩

theorem only_lawfully_linked_personal_fund_use_and_reasonably_necessary_expenses_are_covered :
    (relation.interestOwed active used).established ∧
    (relation.interestFinding active used).eventAt = some 115 ∧
    refuted (relation.interestOwed active {used with usedBy := heir.person}) ∧
    refuted (relation.interestOwed active {used with use := point "Künftige Verwendung" 276}) ∧
    refuted (relation.interestOwed active {used with legalDutyToUseForPrincipalAtUse := .no}) ∧
    (relation.reimbursement inactive outlay).established ∧
    refuted (relation.reimbursement active {outlay with couldReasonablyConsiderNecessary := .no}) ∧
    refuted (relation.reimbursement active {outlay with expendedBy := heir.person}) :=
  by decide +kernel

private def death : OfficeEnd :=
  ⟨active.ref,accepted.person,.executorsDeath,⟨"Tod des Amtsinhabers D18",170,.yes⟩,.yes⟩

private def deathReview : ExecutorDeathReview :=
  let successor := ⟨"Heike Kohl",death.event.name,.yes⟩
  let notice := message "Todesanzeige L19" successor.person heir.person death.event.name 176
  ⟨death,successor,⟨some notice,.yes⟩,.yes⟩

private def emergency : EmergencyContinuation :=
  ⟨deathReview,"Gefährdete Sicherung der Werkstatt",185,heir.person,.yes,.yes,.firstPossible 193⟩

theorem death_duties_follow_the_correct_person_and_are_limited_to_the_emergency :
    (deathReview.noticeOwed relation inactive).established ∧
    (deathReview.noticeSupplied relation inactive).established ∧
    (emergency.owed relation inactive).established ∧
    (emergency.fiction relation inactive emergency.act).established ∧
    refuted (emergency.fiction relation inactive "Unabhängiges Vermächtnis") ∧
    refuted ({emergency with atTime := 193}.owed relation inactive) ∧
    refuted ({emergency with death.endOfOffice.kind := .otherThanRevocation}.owed relation inactive) ∧
    refuted ({deathReview with successor.relatedChange := "Fremder Todesfall"}.noticeOwed relation inactive) :=
  by decide +kernel

private def favored : FavorableTime :=
  let ended : OfficeEnd := ⟨active.ref,accepted.person,.otherThanRevocation,⟨"Amtsende E20",171,.yes⟩,.yes⟩
  ⟨ended,accepted.person,"Eigene Auslagenabrechnung bis zur Kenntnis",185,ended.event.name,.yes,
    .firstAt 195,.absentThrough 203⟩

theorem beneficial_fiction_respects_the_protected_person_cause_and_first_knowledge :
    (favored.applies relation inactive).established ∧
    refuted ({favored with beneficiary := heir.person}.applies relation inactive) ∧
    refuted ({favored with ended.kind := .revocationOrLegallyCorrespondingBar}.applies relation inactive) ∧
    refuted ({favored with atTime := 195}.applies relation inactive) ∧
    refuted ({favored with dutyToKnow := .firstAt 181}.applies relation inactive) ∧
    opened ({favored with dutyToKnow := .unknown}.applies relation inactive) :=
  by decide +kernel

theorem opposed_same_appointment_end_and_continued_active_office_are_reported_as_disputed :
    active.ref == death.office ∧ active.ref == favored.ended.office ∧
    (active.operative []).established ∧
    opened (deathReview.noticeOwed relation active) ∧ disputed (deathReview.noticeOwed relation active) ∧
    opened (emergency.fiction relation active emergency.act) ∧ disputed (emergency.fiction relation active emergency.act) ∧
    opened (favored.applies relation active) ∧ disputed (favored.applies relation active) ∧
    (favored.applies relation {active with stillHoldsThisOfficeAtTime := .unknown}).established ∧
    disputed (favored.applies relation {active with stillHoldsThisOfficeAtTime := .disputed}) := by decide +kernel

#print axioms specific_demand_needs_facts_about_the_asset_and_does_not_end_the_office_power
#print axioms historical_release_is_sufficient_when_office_existed_then_and_asset_and_heir_match
#print axioms actual_security_covers_only_the_named_qualifying_ground_and_not_another_retainment
#print axioms delegation_assistance_and_transfer_of_claim_have_distinct_legal_conditions
#print axioms reporting_the_progress_depends_on_the_correct_request_but_necessary_news_does_not
#print axioms annual_accounting_does_not_require_completed_overall_execution
#print axioms an_annual_account_for_a_wholly_future_year_is_not_currently_demandable
#print axioms receipt_origin_and_fulfillment_are_independently_identified
#print axioms retained_asset_requires_an_independent_precisely_linked_maturity_finding
#print axioms only_lawfully_linked_personal_fund_use_and_reasonably_necessary_expenses_are_covered
#print axioms death_duties_follow_the_correct_person_and_are_limited_to_the_emergency
#print axioms beneficial_fiction_respects_the_protected_person_cause_and_first_knowledge
#print axioms opposed_same_appointment_end_and_continued_active_office_are_reported_as_disputed

end GermanLegalLean.BGB.IndependentExecutor2217to2218
