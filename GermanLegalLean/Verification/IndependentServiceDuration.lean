import GermanLegalLean.Statutes.BGB.ServiceContractDuration

namespace GermanLegalLean.BGB.IndependentServiceDuration

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef)
open ServiceContractDuration
open Std.Time

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

def date (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day, 0⟩
def stamp (atTime : Moment) : Tick := atTime.tick?.getD 0
def openFinding (g : Guard) : Bool := !g.established && !g.established false
def serviceRef : ServiceRef := ⟨"S-97", "Ari", "Ines", "Übersetzungsdienst"⟩
def civil : Review := ⟨⟨serviceRef,date 2029 9 30,.occurred (date 2023 11 14),.yes,.yes,.yes⟩,.otherService .yes⟩
def employment : Review := {civil with kind := .employment .yes}
def fixed : FixedEnd := ⟨serviceRef,.agreedTime,.yes,date 2029 4 16⟩
def byPurpose : FixedEnd := {fixed with basis := .natureOrPurpose}

def notice (issued received : Moment) (byProvider : Bool := true) : Notice :=
  let sender := if byProvider then serviceRef.provider else serviceRef.recipient
  let recipient := if byProvider then serviceRef.recipient else serviceRef.provider
  let id := "K-72"
  { ref := serviceRef, id, sender, recipient, issued := .occurred issued,
    access := some (.assessed ⟨id,recipient,⟨stamp issued,stamp received,.yes,.yes⟩,.yes⟩),
    form := .termination, actuallyExpressesThisTerminationOrAgreement := .yes }

theorem duration_from_either_source_blocks_the_indefinite_route :
    (fixed.ordinaryExpiry civil).established = true ∧
      (byPurpose.ordinaryExpiry civil).established = true ∧
      (fixed.ordinaryExpiry {civil with agreement.asOf := date 2029 4 15}).established false = true ∧
      ((notice (date 2029 2 1) (date 2029 2 1)).ordinaryAvailability civil
        (.indefinite .yes .yes .yes)).established = true ∧
      ((notice (date 2029 2 1) (date 2029 2 1) false).ordinaryAvailability civil
        (.indefinite .yes .yes .yes)).established = true ∧
      ((notice (date 2029 2 1) (date 2029 2 1)).ordinaryAvailability civil (.defined byPurpose)).established false = true ∧
      openFinding ((notice (date 2029 2 1) (date 2029 2 1)).ordinaryAvailability civil
        (.indefinite .yes .unknown .yes)) = true := by decide

def exactEmployment : FixedEmploymentExpiry := ⟨fixed,date 2029 4 16,.yes,.yes⟩
def purposeEmployment : FixedEmploymentExpiry := ⟨byPurpose,date 2029 4 30,.yes,.yes⟩

theorem restricted_to_employment_and_independently_verified_effectiveness :
    (fixed.ordinaryExpiry employment).established false = true ∧
      ((Duration.defined fixed).fixedEmploymentRegime employment).established = true ∧
      ((Duration.defined byPurpose).fixedEmploymentRegime employment).established = true ∧
      ((Duration.defined fixed).fixedEmploymentRegime civil).established false = true ∧
      ((Duration.indefinite .yes .yes .yes).fixedEmploymentRegime employment).established false = true ∧
      (exactEmployment.occurred employment).established = true ∧
      (purposeEmployment.occurred employment).established = true ∧
      (({exactEmployment with validFixedTermUnderApplicableLaw := .no}).occurred employment).established false = true := by decide

theorem calendar_fixed_employment_cannot_use_a_conflicting_later_legal_end :
    (({exactEmployment with firstAfterLegalEnd := date 2029 4 30}).occurred employment).established = false := by decide

def life : FiveYearReview := ⟨serviceRef,date 2023 12 1,.dayStart,.yes,.forLifetime "Nele" .yes,.yes,.yes⟩
def boundary : Moment := date 2028 12 1
def onBoundary : Notice := notice boundary boundary
def sixMonths : Moment := date 2029 6 2

theorem the_service_provider_and_both_exact_calendar_boundaries_matter :
    (life.afterFiveYears civil onBoundary boundary).established = true ∧
      (life.afterFiveYears civil (notice (date 2028 11 30) (date 2028 11 30)) (date 2028 11 30)).established false = true ∧
      (life.afterFiveYears civil (notice boundary boundary false) boundary).established false = true ∧
      (life.permitsEnd civil onBoundary boundary (date 2029 6 1)).established false = true ∧
      (life.permitsEnd civil onBoundary boundary sixMonths).established = true ∧
      (({life with commitment := .fixedEnd boundary .yes}).afterFiveYears civil onBoundary boundary).established false = true ∧
      (({life with commitment := .fixedEnd (date 2030 1 1) .yes}).afterFiveYears civil onBoundary boundary).established = true ∧
      openFinding (({life with relationshipContinuesAtReceipt := .unknown}).afterFiveYears civil onBoundary boundary) = true ∧
      (({life with relationshipContinuesAtReceipt := .no}).afterFiveYears civil onBoundary boundary).established false = true := by decide

theorem a_notice_at_or_after_the_contracts_fixed_exclusive_end_cannot_terminate_it :
    let alreadyEnded := {life with commitment := .fixedEnd (date 2029 2 1) .yes}
    let received := date 2029 2 2
    (alreadyEnded.afterFiveYears civil (notice received received) received).established false = true ∧
      (alreadyEnded.permitsEnd civil (notice received received) received (date 2029 8 3)).established false = true ∧
      (alreadyEnded.afterFiveYears civil (notice (date 2029 2 1) (date 2029 2 1))
        (date 2029 2 1)).established false = true := by decide

def continuation : ContinuationFacts :=
  ⟨serviceRef,date 2029 4 16,.yes,.occurred (date 2029 4 17),.yes,serviceRef.recipient,
    .occurred (date 2029 4 17),.yes,.yes⟩
def objection : ContinuationProtest :=
  ⟨serviceRef,serviceRef.recipient,serviceRef.provider,.occurred (date 2029 4 18),date 2029 4 16,.yes,.yes⟩

theorem continued_service_requires_actual_work_and_knowledge_at_that_work :
    (continuation.indefinitelyContinues civil (.noneAfterFullReview .yes)).established = true ∧
      (({continuation with continuedAt := .occurred (date 2029 4 15)}).indefinitelyContinues civil
        (.noneAfterFullReview .yes)).established false = true ∧
      (({continuation with knewAt := .occurred (date 2029 4 18)}).indefinitelyContinues civil
        (.noneAfterFullReview .yes)).established false = true ∧
      (({continuation with otherParty := "Nicht Dienstberechtigter"}).indefinitelyContinues civil
        (.noneAfterFullReview .yes)).established false = true ∧
      openFinding (({continuation with knewAt := .unknown}).indefinitelyContinues civil
        (.noneAfterFullReview .yes)) = true := by decide

theorem only_a_prompt_and_aligned_objection_blocks_continuation :
    (continuation.indefinitelyContinues civil (.recorded objection .yes)).established false = true ∧
      (continuation.indefinitelyContinues civil
        (.recorded {objection with legallyPromptAndEffective := .no} .yes)).established = true ∧
      openFinding (continuation.indefinitelyContinues civil
        (.recorded {objection with legallyPromptAndEffective := .no} .unknown)) = true ∧
      openFinding (continuation.indefinitelyContinues civil
        (.recorded {objection with recipient := "Andere Person"} .yes)) = true := by decide

open DigitalProductScope (UnitRef)

def absentFile : PerformanceBreach.Record α := ⟨none,.yes⟩
def record (value : α) : PerformanceBreach.Record α := ⟨some value,.yes⟩
def digitalRef : ServiceRef := ⟨"D-544","Archiva","Banu","Fotodienst"⟩
def agreed := date 2029 5 1
def evaluated := date 2029 7 5
def digitalReview : Review :=
  ⟨⟨digitalRef,evaluated,.occurred agreed,.yes,.yes,.yes⟩,.otherService .yes⟩
def digitalUnit : UnitRef := ⟨digitalRef.agreement,digitalRef.service,"Bereitstellung der Fotothek",none⟩
def digitalContext : DigitalProductScope.Context := {
  contract := {
    id := digitalRef.agreement, customer := digitalRef.recipient, business := digitalRef.provider,
    atTime := stamp agreed, concluded := .yes, otherwiseEffective := .yes,
    customerStatus := .given .yes, businessStatus := .given .yes, normApplicable := .yes }
  asOf := stamp evaluated
  product := {
    id := digitalRef.service
    kind := .service {enablesStorage := .yes}
    objectOfPromisedSupplyByTrader := .yes
    developedToConsumersSpecifications := .no
    carrier := .noPhysicalCarrier }
  price := .monetary
  data := ⟨.no,.no,.no,.no⟩
  transition := .contractFrom2022
  linked := .independent
  bundle := ⟨.no,[],.yes⟩
  exceptions := {
    telecommunications := .notTelecom, treatmentUnder630a := .no, gambling := {gamblingService := .no},
    financialService := .no, software := {provisionOfSoftware := .no},
    publicEvent := {toThePublic := .no}, informationWithinReferencedIwg := .no } }

def neverSupplied : DigitalProductScope.Facts := {
  context := digitalContext
  duty := {
    ref := digitalUnit
    specificallyOwed := .yes
    timing := .agreed ⟨(date 2029 5 3).tick?,.yes,.yes⟩}
  delivery := ⟨[],some (stamp evaluated),.yes⟩
  nonSupply := {refusal := record ⟨⟨"Betreiber lehnt die Auslieferung ab",stamp (date 2029 5 4),.yes⟩,digitalUnit,.yes⟩}
  limitation := ⟨.no,.no,.no⟩ }

def digitalEnding (route : DigitalGround) : DigitalEndingReview := ⟨digitalRef,route,.yes,.yes⟩

theorem digital_non_provision_requires_the_same_service_consumer_and_transaction_time :
    ((digitalEnding (.nonProvision neverSupplied)).right digitalReview).established = true ∧
      openFinding ((digitalEnding (.nonProvision neverSupplied)).right
        {digitalReview with agreement.concluded := .occurred (date 2029 4 30)}) = true ∧
      ((digitalEnding (.nonProvision {neverSupplied with
        context.contract.customer := "Anderer Kunde"})).right digitalReview).established false = true ∧
      ((digitalEnding (.nonProvision {neverSupplied with
        context.product.kind := .content ⟨.yes,.yes⟩})).right digitalReview).established false = true := by decide

def available : DigitalProductScope.Delivery := {
  event := ⟨"Fotothek erstmals nutzbar",stamp (date 2029 5 3),.yes⟩, ref := digitalUnit, attributedToTrader := .yes,
  recipient := .directlyTo digitalRef.recipient, provided := .accessibleService .yes, quantity := .complete }
def quality : DigitalProductConformity.Facts := {
  context := digitalContext, duty := {ref := digitalUnit, specificallyOwed := .yes},
  mode := .atPoint (.digital available .yes) }
def defect : DigitalProductDefectRemedies.Facts := {
  ctx := ⟨quality,⟨digitalUnit,"Bilder fehlen beim Export",.product⟩⟩
  defect := {
    checkedEvent := ⟨⟨"Mangelfeststellung",stamp (date 2029 6 6),.yes⟩,digitalUnit,"Bilder fehlen beim Export",.yes⟩,
    basis := .separatelyEstablished .yes, stillLegallyRelevant := .yes, updateLiability := .assessedForThisDefect .no }
  limitation := {
    periods := {
      twoYearLimit := some ⟨digitalUnit,stamp (date 2029 5 3),stamp (date 2031 5 3),.twoYears,.yes⟩
      firstShowing := absentFile
      generalLimitationLawAssessed := .yes }
    invocationInquiryComplete := .yes
    hypotheticalExceptionDefinitelyInapplicable := .yes }
  grounds := {severity := ⟨.yes,.no⟩}
  priorReductionPrecludesTermination := .no }

theorem serious_digital_defect_and_bar_on_triviality_are_imported :
    ((digitalEnding (.defect defect)).right digitalReview).established = true ∧
      ((digitalEnding (.defect {defect with grounds.severity := ⟨.no,.yes⟩})).right
        digitalReview).established false = true ∧
      (({(digitalEnding (.defect defect)) with relevantExtentCovered := .no}).right digitalReview).established false = true := by decide

def modified := date 2029 6 12
def correction : DigitalProductChanges.Amendment := {
  id := "Umstellung Fotothek auf Version 8", unit := digitalUnit,
  event := ⟨"Umstellung erfolgt",stamp modified,.yes⟩, byTrader := digitalRef.provider,
  originalVersion := "Fotothek 7", changedVersion := "Fotothek 8", unilaterallyChangesThisSupply := .yes,
  beyondContinuingConformity := .yes, causesAdditionalConsumerCost := .no,
  limitsAccess := .no, limitsUsability := .yes, onlyMinorImpact := .no }
def newNotice : DigitalProductChanges.Disclosure := {
  receipt := ⟨"Vorabhinweis zur Umstellung",stamp (date 2029 6 7),.yes⟩,
  unit := digitalUnit, change := correction.id, sender := digitalRef.provider, recipient := digitalRef.recipient,
  rightRecipientReceived := .yes, clearAndUnderstandable := .yes, correctlyDescribesFeatures := .yes,
  statesThatChangesEffectiveDate := .yes, explainsTerminationRight := .yes, explainsRetentionOption := .yes,
  medium := {
    declarationOnMedium := .yes
    personallyAddressed := .yes
    sufficientlyAccessibleRetention := .yes
    unchangedReproduction := .yes }
  reasonableAdvanceTime := .yes, firstLegallySuitableDisclosureEstablished := .yes }
def changes : DigitalProductChanges.ChangeFacts := {
  quality := {quality with mode := .continuous ⟨stamp (date 2029 5 3),stamp (date 2029 12 1)⟩ .yes}
  change := correction
  telecomPackages := absentFile
  disclosure := record newNotice
  originalRemains := absentFile
  independentEnding := absentFile
  deadline := some ⟨digitalUnit,correction.id,⟨.modification,correction.event.name,stamp modified⟩,
    stamp (date 2029 7 12) + 86399,.yes⟩ }
def retained : DigitalProductChanges.RetainedVersion :=
  ⟨digitalUnit,correction.id,correction.originalVersion,stamp evaluated,.yes,.yes,.yes⟩
def afterPeriod : DigitalProductChanges.ChangeFacts :=
  {changes with quality.context.asOf := stamp (date 2029 7 13)}

theorem digital_change_uses_later_modification_and_observes_both_statutory_bars :
    ((digitalEnding (.change changes)).right digitalReview).established = true ∧
      ((digitalEnding (.change {changes with originalRemains := record retained})).right digitalReview).established false = true ∧
      ((digitalEnding (.change {changes with change.onlyMinorImpact := .yes})).right digitalReview).established false = true ∧
      ((digitalEnding (.change afterPeriod)).right {digitalReview with agreement.asOf := date 2029 7 13}).established false = true := by decide


end GermanLegalLean.BGB.IndependentServiceDuration
