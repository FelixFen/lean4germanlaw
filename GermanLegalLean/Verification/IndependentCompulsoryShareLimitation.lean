import GermanLegalLean.Statutes.BGB.CompulsoryShareLimitation

namespace GermanLegalLean.Verification.IndependentCompulsoryShareLimitation

open GermanLegalLean.BGB

open Std.Time
open Std.Internal (mkRat)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open CompulsoryShareBasics (EligibleClaimant LiableHeir ExclusionByDisposition estateKey)
open CompulsoryShareBasics.Examples (living)
open CompulsoryShareAssessment (EstateInventory ValuedPosition)
open CompulsoryShareGiftSupplement (EstateAssessment Gift Ledger Position)
open CompulsoryShareTestamentaryBurden (Account Appraisal)
open CompulsoryShareElections (HeirElection Legatee BurdenedAppointment BurdenKnowledge)
open GiftAgreementAndForm (GiftRef)
open CompulsoryShareLimitation

set_option maxRecDepth 28500
set_option maxHeartbeats 88000000

def day (year : Year.Offset) (month : Month.Ordinal) (number : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month number, 0⟩

def opened : Moment := day 2026 5 11
def asOf : Moment := day 2026 9 16
def transferred : Moment := day 2026 2 11

def context : IntestateSuccession.Context :=
  ⟨"Estate L33", "Independently dated limitation case", "Nora", "Nora estate",
   opened.tick?.getD 0, asOf.tick?.getD 0, .yes, .yes, .no⟩

def holder : EligibleClaimant := ⟨context, living "Eli", .descendant 1 .yes, .no, .no, .no⟩
def liable : LiableHeir := ⟨estateKey context, "Greta", .yes⟩

def facts : EstateAssessment :=
  let asset : ValuedPosition :=
    ⟨estateKey context, "Estate deposits", context.fallAt, "EUR",
      1000, .yes, .appraised .yes⟩
  let inv : EstateInventory := ⟨holder, "EUR", [⟨asset, .otherwiseEstablished .no⟩], [], .yes⟩
  ⟨holder, inv, .reviewed ⟨holder.key, mkRat 1 2, .yes⟩, opened, asOf⟩

def donated : Position :=
  let ref : GiftRef := ⟨"Gift deed I7", context.decedent, "Milo", "Parcel G76"⟩
  let gift : Gift :=
    ⟨⟨ref, asOf, .yes⟩, ⟨ref, .occurred transferred, .yes, .yes, .yes, .no⟩,
     .agreed ⟨ref, .occurred transferred, .yes⟩, .direct .yes, .ordinary .yes,
     ⟨ref, "Actual delivery T21", .occurred transferred, .yes, .yes⟩, .ordinary .yes⟩
  let basis := "Same legal valuation basis"
  ⟨gift, .nonConsumable .yes, basis,
   some ⟨ref, transferred, "EUR", basis, 600, .yes⟩,
   some ⟨ref, opened, "EUR", basis, 600, .yes⟩⟩

def ledger : Ledger := ⟨facts, [donated], .yes⟩
def account : Account := ⟨holder.key.estate, "Common calculation J85", context.asOf, "EUR"⟩
def debtId := "Missing 2329 amount X25"
def remedyId := "Specific demanded surrender R7"
def appraise (item person : String) (value : Std.Internal.Rat) : Appraisal :=
  ⟨account, item, person, value, .yes⟩

def remedy : CompulsoryShareDoneeRecovery.Review :=
  ⟨⟨.giftLedger ledger, debtId, account,
    .otherReasons (appraise debtId holder.beneficiary.id 0) .yes, .yes⟩,
   donated, ⟨donated.gift.ref, remedyId, .giftInKind .yes,
     appraise remedyId donated.gift.ref.donee 150, .yes⟩, [], .yes⟩

def recovery : Claim := .recovery remedy

def will : ExclusionByDisposition :=
  ⟨holder.key, "Actual testament T511", "Deprivation of heirship clause P71", .yes⟩

def probateDeath : Occurrence := ⟨"Nora death record T36", context.fallAt, .yes⟩

def money : CompulsoryShareClaimSuccession.Claim :=
  ⟨holder, liable, ⟨"Ordinary share claim E12", "§ 2303 · Actual testament T511 · Deprivation of heirship clause P71",
    liable.person, holder.beneficiary.id⟩, probateDeath, .excluded will⟩

def ordinary : Claim := .compulsory money opened

def calendar (tested : Claim) (birth : Limitation.Finding Limitation.Start := .unknown) : CalendarReview :=
  ⟨tested, tested.identity, {Limitation.Claim.synthetic tested.id with otherStart := birth, inheritanceCause := .yes}⟩

def direct : CalendarReview := calendar recovery

def actualAnnual : CalendarReview :=
  {calendar ordinary .absent with base.knowledge := .known (day 2026 6 1).day}

def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def row (f : List (Branch String)) (id : String) : Option (Branch String) :=
  f.find? (fun branch => branch.id == id)

def supported (f : List (Branch String)) (id : String) : Bool :=
  (row f id).any (·.supported)

theorem known_donee_recovery_starts_at_death_while_ordinary_claim_uses_the_regular_end_of_year :
    recovery.specialStart.established && direct.start == .known (.event opened.day) &&
    direct.regularLastDayBeforeAdjustments == .known (day 2029 5 11).day &&
    ({direct with base.knowledge := .known (day 2027 9 8).day}.regularLastDayBeforeAdjustments)
      == .known (day 2029 5 11).day &&
    ordinary.specialStart.established false &&
    actualAnnual.start == .known (.atDayStart (day 2027 1 1).day) &&
    actualAnnual.regularLastDayBeforeAdjustments == .known (day 2029 12 31).day := by decide +kernel

theorem contrary_or_foreign_special_calendar_has_no_positive_start :
    let inconsistent := {direct with base.otherStart := .known (.event (day 2026 5 12).day)}
    let unrelated := {direct with calendarFor := ordinary.identity}
    let undisclosed := {actualAnnual with base.knowledge := .unknown}
    disputed inconsistent.consistent && inconsistent.start == .disputed &&
    unrelated.start == .unknown && undisclosed.start == .unknown := by decide +kernel

theorem future_knowledge_cannot_support_an_ordinary_limitation_end_yet :
    let future := {actualAnnual with base.knowledge := .known (day 2031 1 3).day}
    context.asOf < (day 2031 1 3).tick?.getD 0 &&
    !future.start.value?.isSome &&
    !future.regularLastDayBeforeAdjustments.value?.isSome &&
    !supported future.findings "2332-unadjusted-last-day-of-regular-limitation" := by decide +kernel

theorem a_calendar_omission_record_conflicts_with_a_successful_surrender_claim :
    let conflicting := {direct with base.content := .known .omission}
    recovery.scope.established && disputed conflicting.consistent &&
    !conflicting.start.value?.isSome &&
    !supported conflicting.findings "2332-start-of-limitation-at-this-inheritance-opening" &&
    !supported conflicting.findings "2332-unadjusted-last-day-of-regular-limitation" :=
  by decide +kernel

theorem the_source_list_follows_the_actual_calendar_path :
    let annual := row actualAnnual.findings "2332-unadjusted-last-day-of-regular-limitation"
    let event := row direct.findings "2332-unadjusted-last-day-of-regular-limitation"
    annual.any (fun b => b.supported && b.sources.contains Deadlines.dayStartSource &&
      b.sources.contains Limitation.annualSource && !(b.sources.contains Deadlines.eventSource)) &&
    event.any (fun b => b.supported && b.sources.contains Deadlines.eventSource &&
      b.sources.contains startSource && !(b.sources.contains Deadlines.dayStartSource)) :=
  by decide +kernel

def spanDays (n : Nat) : Tick := n * 86400
def offset (n : Nat) : Tick := context.fallAt + spanDays n

def appointment : BurdenedAppointment :=
  ⟨holder.key, will.instrument, "Burdened call clause J31", "Legally distinct call G18",
    "Exact remedial share B9", "Execution term E19", .namesExecutor, .yes⟩

def hearingContext : InheritanceAcceptance.Context :=
  ⟨context.id, "Exact separate probate file M13", context.decedent,
   context.estate, holder.beneficiary.id, context.fallAt, context.asOf, .yes, .yes⟩

def callGround : InheritanceAcceptance.Ground := {
  id := appointment.callingGround
  kind := .testament
  directlyCalled := .yes
  knewDevolution := .at (offset 1)
  knewBasis := .at (offset 2)
  courtNotificationOfThisDisposition := .at (offset 3)
  decedentLastDomicileOnlyAbroad := .no
  heirAbroadAtStart := .no
  stayAssessedAt := some (offset 3)
  deadline := {
    appliesFrom := some (offset 3)
    period := some .sixWeeks
    firstAfterRegularEnd := some (offset 46)
    regularBoundaryEstablished := .yes
    forceMajeureProtection := .no
    incapacityProtection := .no
  }
}

def actualDisclaimer : InheritanceAcceptance.ActionEvent := {
  id := "Specific probate renunciation W9"
  estate := context.estate
  heir := holder.beneficiary.id
  kind := .disclaim
  declaredAt := offset 6
  time := offset 7
  scope := .specified [appointment.callingGround]
  happened := .yes
  actor := .heir
  actorAuthorized := .yes
  conditioned := .no
  fixedToTime := .no
  toProbateCourt := .yes
  form := .probateRecord
  courtRecordUnderBeurkG := .yes
}

def knowledge : BurdenKnowledge :=
  ⟨holder.key, appointment.callingGround, appointment.instrument, appointment.burdenClause,
   appointment.affectedExtent, ⟨"Actual knowledge V5", offset 3, .yes⟩, .yes⟩

def election : HeirElection :=
  ⟨holder, appointment, ⟨hearingContext, [callGround], .yes, .no, [actualDisclaimer], .yes⟩,
   knowledge, actualDisclaimer.id⟩

def electiveRight : CompulsoryShareClaimSuccession.Claim := {
  money with
   identity.id := "Money after actual disclaimer Q18",
   identity.legalOrigin := "§ 2306 · Actual testament T511 · Burdened call clause J31",
   basis := .afterHeirDisclaimer election
}

def afterElection : Claim := .compulsory electiveRight opened

def delayFor (c : Claim) : ElectionDelay := ⟨c.identity, .inheritance election, .yes⟩

theorem identified_real_disclaimer_does_not_toll_either_form_of_claim :
    electiveRight.arises.established &&
    ((delayFor afterElection).applies afterElection shareSource).established &&
    ((delayFor recovery).applies recovery doneeSource).established &&
    ((delayFor ordinary).applies ordinary shareSource).established false &&
    ((delayFor recovery).applies afterElection shareSource).established false := by decide +kernel

theorem different_heir_appointment_cannot_support_the_compulsory_delay_conclusion :
    let wrongDelay := {delayFor afterElection with
      election := .inheritance {election with appointment.affectedExtent := "Different estate-share scope"}}
    (wrongDelay.applies afterElection shareSource).established false := by decide +kernel


def testament : TestamentaryDesignations.Will :=
  ⟨⟨context.id, "Deed granting a distinct legacy", context.asOf, .yes⟩, will.instrument, context.decedent,
   .at (context.fallAt - spanDays 7)⟩

def legacy : TestamentaryLegacyAllocation.Legacy :=
  ⟨⟨⟨testament, "Separately disposed Legacy R61", context.estate, context.fallAt, .yes, .yes, .unknown, .unknown⟩,
    "Specific workshop outbuilding", "Whole designated legacy", .yes⟩, .yes⟩

def electiveGift : TestamentaryLegacyElection.ElectiveGift :=
  ⟨legacy, holder.beneficiary.id, .yes⟩

def legatee : Legatee := ⟨holder, electiveGift, .ordinary will⟩

def exactBearer : TestamentaryLegacyAllocation.Burden.Facts :=
  let t := offset 12
  let dated := {legacy with scope.gift.will.review.asOf := t}
  ⟨dated, liable.person, ⟨legacy.scope.key, liable.person, .heir, t, .yes⟩,
    .noOtherInstruction ⟨legacy.scope.key, "Same testament has no different payer", .yes⟩⟩

def legacyRefusal : TestamentaryLegacyElection.Declaration := {
  key := electiveGift.key
  id := "Actual legacy renunciation E61"
  actor := electiveGift.original
  to := liable.person
  choice := .renunciation
  extent := .whole
  authority := .original .yes
  uttered := .at (offset 11)
  received := .at (offset 12)
  legalReceiptOfThisDeclaration := .yes
  condition := .no
  term := .no
  otherLegallyRelevantRequirements := .yes
  bearerAtReceipt := some exactBearer
}

def legacyElection : CompulsoryShareElections.ElectionFile := {
  actualRenunciation := some ⟨electiveGift, legacyRefusal,
      some ⟨electiveGift.key, legacyRefusal.id, offset 12, [], .yes⟩, none, none⟩
}

def legacyBased : CompulsoryShareClaimSuccession.Claim := {
  money with
   identity.id := "Compulsory share after exactly R61 legacy",
   identity.legalOrigin := "§ 2307 · " ++ legatee.grant.legacy.scope.subject,
   basis := .afterLegacyDisclaimer legatee legacyElection (facts.quota)
}

def afterLegacy : Claim := .compulsory legacyBased opened

def legacyDelay (c : Claim) : ElectionDelay := ⟨c.identity, .legacy legatee, .yes⟩

theorem the_distinct_legacy_path_carries_only_the_bound_anti_tolling_conclusion :
    legacyBased.arises.established &&
    ((legacyDelay afterLegacy).applies afterLegacy shareSource).established &&
    ((legacyDelay recovery).applies recovery doneeSource).established &&
    ((legacyDelay afterLegacy).applies ordinary shareSource).established false :=
  by decide +kernel

theorem the_special_start_remains_determinable_without_contemporaneous_knowledge :
    let futureKnowledge := {direct with base.knowledge := .known (day 2031 1 3).day}
    futureKnowledge.start == .known (.event opened.day) &&
    futureKnowledge.regularLastDayBeforeAdjustments == .known (day 2029 5 11).day :=
  by decide +kernel

#print axioms known_donee_recovery_starts_at_death_while_ordinary_claim_uses_the_regular_end_of_year
#print axioms contrary_or_foreign_special_calendar_has_no_positive_start
#print axioms future_knowledge_cannot_support_an_ordinary_limitation_end_yet
#print axioms a_calendar_omission_record_conflicts_with_a_successful_surrender_claim
#print axioms the_source_list_follows_the_actual_calendar_path
#print axioms identified_real_disclaimer_does_not_toll_either_form_of_claim
#print axioms different_heir_appointment_cannot_support_the_compulsory_delay_conclusion


#print axioms the_distinct_legacy_path_carries_only_the_bound_anti_tolling_conclusion
#print axioms the_special_start_remains_determinable_without_contemporaneous_knowledge


theorem projected_later_knowledge_does_not_erase_present_independently_qualifying_negligence :
    let timeline := {actualAnnual with
      base.knowledge := .known (day 2031 1 3).day,
      base.negligentIgnorance := .known (day 2026 6 1).day}
    timeline.start == .known (.atDayStart (day 2027 1 1).day) &&
    timeline.regularLastDayBeforeAdjustments == .known (day 2029 12 31).day := by decide +kernel

#print axioms projected_later_knowledge_does_not_erase_present_independently_qualifying_negligence

end GermanLegalLean.Verification.IndependentCompulsoryShareLimitation
