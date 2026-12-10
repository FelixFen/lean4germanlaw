import GermanLegalLean.Statutes.BGB.AdultCareTreasuryRecovery

namespace GermanLegalLean.BGB.AdultCareTreasuryRecovery

open AdultCareAppointment
open AdultCareRemuneration (Category Classification PaymentReview)
open AdultCareTermination (CareReview)
open AdultCareJudicialOversight (OfficeKey)
open KinshipAndParentage (Event)
open Std.Time

theorem measured_ceiling_is_bounded_by_estate_and_transferred_debt
    (v : EstateValuation) (s : Succession) (ceiling estate debt : Nat)
    (determined : v.capCents s = some ceiling)
    (estateValue : v.valueCents.value? = some estate)
    (claimValue : s.paid.transferredCents = some debt) :
    ceiling ≤ estate ∧ ceiling ≤ debt := by
  unfold EstateValuation.capCents at determined
  by_cases established : (v.measured s).established = true
  · simp [established, estateValue, claimValue] at determined
    rw [← determined]
    exact ⟨Nat.min_le_left estate debt,Nat.min_le_right estate debt⟩
  · have refuted : (v.measured s).established = false := Bool.eq_false_iff.mpr established
    simp [refuted] at determined

namespace Examples

set_option maxRecDepth 8192

private def reference : CaseRef := ⟨"XVII 580","Mara Winter",510⟩
private def court := "Betreuungsgericht Nordstadt"
private def holder := "Julian Weber"
private def treasuryName := "Landesjustizkasse Nordstadt"
private def care : CareReview := ⟨reference,court,"Betreuung O18",.yes⟩

private def event (key actor recipient subject : String) (when : Tick) : CaseEvent :=
  ⟨reference.docket,reference.person,key,actor,recipient,subject,Event.known when,.yes⟩

private def office : Scope.Facts :=
  let atOffice := {reference with asOf := 71}
  let identity := "Bestellung A18"
  let order : CourtOrder := {
    context := atOffice
    court
    reference := identity
    holder
    issued := event "Erlass A18" court "Gerichtsakte" identity 12
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (event "Bekanntgabe A18" court holder identity 17) }
  ⟨order,[⟨.ordinary "Vermögenssorge",.yes,.no⟩],.yes,
    .ordinary ⟨{atOffice with asOf := 12},court,identity,order.issued.eventId,some 48,.yes⟩,.yes⟩

private def review (category : Category := .volunteer) : PaymentReview :=
  let classification : Classification :=
    ⟨care.key,OfficeKey.of office,71,category,.yes⟩
  ⟨care,office,"Sicherung der Vermögenswerte W6",.documented classification .yes⟩

private def claim (kind : ExpenseKind := .actualExpenses) : ExpenseClaim :=
  let payment := review .volunteer
  ⟨payment,⟨payment.key,kind.label ++ " W6",kind⟩,110,.atAssessment,.found 80000,.yes⟩

private def demand (kind : ExpenseKind := .actualExpenses) : TreasuryDemand :=
  let expense := claim kind
  ⟨expense,⟨expense.key,expense.checkedAt,.yes,.found 0,.totalAvailable 0⟩,
    ⟨treasuryName,expense.key,.yes⟩⟩

private def expenseDemand := demand .actualExpenses

private def partDemand : TreasuryDemand :=
  {expenseDemand with assets := {expenseDemand.assets with lumpSumCents := .found 19500, further := .totalAvailable 19500}}

private def installmentsDemand : TreasuryDemand :=
  {expenseDemand with assets :=
    {expenseDemand.assets with lumpSumCents := .found 19500, further := .byInstallments 80000 .yes}}

private def ampleDemand : TreasuryDemand :=
  {expenseDemand with assets :=
    {expenseDemand.assets with lumpSumCents := .found 81000, further := .totalAvailable 81000}}

private def futureOpen : TreasuryDemand :=
  {expenseDemand with assets :=
    {expenseDemand.assets with lumpSumCents := .found 19500, further := .unknown}}

private def badAssets : TreasuryDemand :=
  {expenseDemand with assets :=
    {expenseDemand.assets with lumpSumCents := .found 19500, further := .totalAvailable 0}}

private def disputedPayment : TreasuryDemand :=
  {expenseDemand with claim := {expenseDemand.claim with establishedUnderClaimBasis := .disputed}}

private def declinedClaim : TreasuryDemand :=
  {expenseDemand with claim := {expenseDemand.claim with establishedUnderClaimBasis := .no}}

private def sgbNotChecked : TreasuryDemand :=
  {expenseDemand with assets := {expenseDemand.assets with evaluatedUnderSgbXii90 := .unknown}}

private def anotherPosition : TreasuryDemand :=
  {expenseDemand with assets := {expenseDemand.assets with claim := (claim .advance).key}}

private def professional : TreasuryDemand :=
  {expenseDemand with claim := {expenseDemand.claim with review := review .independentProfessional}}

private def payout : Payout :=
  let original := claim .actualExpenses
  let paidEvent := event "Sollstellung P7" treasuryName holder original.key.name 140
  ⟨{original with checkedAt := 140, snapshot := .immediatelyBefore paidEvent.eventId, outstandingCents := .found 2500000},
    ⟨treasuryName,original.key,.yes⟩,paidEvent,.found 2100000,.found 1700000,.yes⟩

private def overallocated : Payout :=
  {payout with satisfiedFromPaymentCents := .found 2100001}

private def excessiveOriginalBalance : Payout :=
  {payout with balance := {payout.balance with outstandingCents := .found 1699999}}

private def unpredictablePayment : Payout :=
  {payout with event := {payout.event with event := {payout.event.event with occurred := .unknown}}}

private def preexistingBalanceOpen : Payout :=
  {payout with balance := {payout.balance with checkedAt := 130}}

private def wrongPayee : Payout :=
  {payout with event := {payout.event with recipient := "Silvia Zander"}}

private def date (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip year month day

private def succession : Succession :=
  ⟨payout,"Nachlass Mara Winter",event "Sterbefall W8" reference.person "Standesamt" "Nachlass Mara Winter" 230,
    ⟨date 2026 5 2,.yes⟩,"Mila Winter",.yes⟩

private def afterDeath : Succession :=
  {succession with death := {succession.death with event := Event.known 137}}

private def noHeirProof : Succession :=
  {succession with heirIsThisResidentsSuccessor := .unknown}

private def overlappingEventId : Succession :=
  {succession with death := {succession.death with eventId := succession.paid.event.eventId}}

private def ordinaryProtection : EstateProtection :=
  ⟨⟨succession.key,.found 1800000,.yes⟩,.found 112600,.yes,.other,.no,.no,.found 0,.yes⟩

private def carerProtection : EstateProtection :=
  {ordinaryProtection with relationship := .relative, householdUntilDeathNonTransient := .yes, caredUntilDeath := .yes}

private def noSharedHome : EstateProtection := {carerProtection with householdUntilDeathNonTransient := .no}

private def carerUnknown : EstateProtection := {carerProtection with caredUntilDeath := .unknown}

private def additionalHardship : EstateProtection := {carerProtection with hardshipBeyondThresholdsCents := .found 200000}

private def hardshipDoubleCounting : EstateProtection := {additionalHardship with hardshipBeyondThresholdsCents := .found 270000}

private def entirelyCovered : EstateProtection :=
  let smallValuation := {ordinaryProtection.valuation with valueCents := .found 300000}
  {ordinaryProtection with
    valuation := smallValuation
    relationship := .unknown
    hardshipExtentLegallyDetermined := .unknown}

private def recourseReference : RecourseRef := ⟨succession.key,payout.event.eventId,1700000⟩

private def afterOrdinary : ExpiryReview :=
  ⟨recourseReference,480,⟨date 2029 5 3,.yes⟩,.ordinary .yes⟩

private def withinOrdinary : ExpiryReview :=
  {afterOrdinary with assessedDate := ⟨date 2029 5 2,.yes⟩}

private def sameTickDifferentDay : ExpiryReview := {afterOrdinary with assessedAt := 230}

private def sameTickAndDay : ExpiryReview :=
  {sameTickDifferentDay with assessedDate := succession.deathDate}

private def adjustmentUnknown : ExpiryReview :=
  {afterOrdinary with history := .unknown}

private def adjusted : ExpiryReview :=
  {afterOrdinary with history := .adjusted (date 2029 7 2) .yes}

private def afterAdjusted : ExpiryReview :=
  {adjusted with assessedAt := 499,assessedDate := ⟨date 2029 7 3,.yes⟩}

private def implausibleAdjusted : ExpiryReview :=
  {afterOrdinary with history := .adjusted (date 2029 4 1) .yes}

private def otherPayment : Succession :=
  let alternate := {payout.event with eventId := "Teilzahlung P8"}
  let balance := {payout.balance with snapshot := .immediatelyBefore alternate.eventId}
  {succession with paid := {payout with event := alternate, balance := balance}}

private def otherExtent : Succession :=
  {succession with paid := {payout with satisfiedFromPaymentCents := .found 1600000}}

private def ordinaryFromLeap : Succession :=
  {succession with deathDate := ⟨date 2024 2 29,.yes⟩}

private def opened (g : Guard) : Bool := !g.established && !g.established false
private def refuted (g : Guard) : Bool := g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem all_three_expense_positions_can_be_claimed_but_establishment_is_required :
    (demand .advance).amountCents = some 80000 ∧
    expenseDemand.amountCents = some 80000 ∧
    (demand .flatAllowance).amountCents = some 80000 ∧
    refuted declinedClaim.owed ∧
    refuted professional.owed ∧
    opened disputedPayment.owed ∧ disputed disputedPayment.owed := by decide

theorem partial_and_installment_routes_each_allow_the_claim_and_full_funding_rules_it_out :
    (expenseDemand.assets.noneAvailable expenseDemand.claim).established ∧
    (partDemand.assets.partAvailable partDemand.claim).established ∧
    refuted (partDemand.assets.noneAvailable partDemand.claim) ∧
    refuted (partDemand.assets.onlyByInstallments partDemand.claim) ∧
    partDemand.amountCents = some 80000 ∧
    (installmentsDemand.assets.onlyByInstallments installmentsDemand.claim).established ∧
    installmentsDemand.amountCents = some 80000 ∧
    refuted ampleDemand.owed ∧ refuted (ampleDemand.assets.shortfall ampleDemand.claim) := by decide

theorem uncertainty_about_later_funding_is_distinct_from_unreviewed_or_conflicting_asset_records :
    futureOpen.owed.established ∧
    refuted (futureOpen.assets.noneAvailable futureOpen.claim) ∧
    opened (futureOpen.assets.partAvailable futureOpen.claim) ∧
    opened (futureOpen.assets.onlyByInstallments futureOpen.claim) ∧
    (sgbNotChecked.assets.requirement sgbNotChecked.claim).established ∧
    opened sgbNotChecked.owed ∧ opened anotherPosition.owed ∧
    opened badAssets.owed ∧ disputed badAssets.owed := by decide

theorem subrogation_is_partial_and_requires_demonstrated_matching_payment_and_prior_debt :
    payout.transferredCents = some 1700000 ∧ payout.remainingWithOriginalCreditor = some 800000 ∧
    expenseDemand.owed.established ∧
    opened unpredictablePayment.transfer ∧ unpredictablePayment.transferredCents = none ∧
    opened preexistingBalanceOpen.transfer ∧
    refuted wrongPayee.transfer ∧
    opened overallocated.transfer ∧ disputed overallocated.transfer ∧
    opened excessiveOriginalBalance.transfer ∧ disputed excessiveOriginalBalance.transfer := by decide

theorem heir_cap_does_not_require_resident_asset_review_or_an_order_between_payment_and_death :
    (succession.recourseAgainstHeir estateId).established ∧ succession.heirAssetsExcluded.established ∧
    ordinaryProtection.valuation.capCents succession = some 1700000 ∧
    (afterDeath.recourseAgainstHeir estateId).established ∧ afterDeath.start = some 140 ∧
    opened (noHeirProof.recourseAgainstHeir estateId) ∧
    entirelyCovered.valuation.capCents succession = some 300000 := by decide

theorem statutory_protections_combine_without_double_counting :
    ordinaryProtection.ordinaryCap succession = some 1462200 ∧
    carerProtection.carerCap succession = some 266000 ∧
    carerProtection.combinedCap succession = some 266000 ∧
    additionalHardship.combinedCap succession = some 66000 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem disputed_hardship_and_open_care_do_not_eliminate_independent_protection :
    (opened (hardshipDoubleCounting.hardshipReady succession) ∧ disputed (hardshipDoubleCounting.hardshipReady succession)) ∧
    (noSharedHome.carerCap succession = none ∧ noSharedHome.combinedCap succession = some 1462200) ∧
    (carerUnknown.ordinaryCap succession = some 1462200 ∧ carerUnknown.combinedCap succession = none) ∧
    entirelyCovered.combinedCap succession = some 0 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem the_period_is_measured_from_death_and_adjustments_are_separate :
    succession.ordinaryEnd = some (date 2029 5 2) ∧
    ordinaryFromLeap.ordinaryEnd = some (date 2027 2 28) ∧
    refuted (withinOrdinary.elapsed succession) ∧
    (afterOrdinary.elapsed succession).established ∧
    opened (adjustmentUnknown.elapsed succession) ∧
    refuted (adjusted.elapsed succession) ∧ (afterAdjusted.elapsed succession).established ∧
    opened (implausibleAdjusted.elapsed succession) ∧ disputed (implausibleAdjusted.elapsed succession) := by decide

theorem an_expiry_review_for_another_payment_or_amount_cannot_resolve_this_recourse :
    otherPayment.paid.transferredCents = some 1700000 ∧
    otherExtent.paid.transferredCents = some 1600000 ∧
    (otherPayment.key == succession.key) ∧ (otherExtent.key == succession.key) ∧
    opened (afterOrdinary.elapsed otherPayment) ∧ (afterOrdinary.lastDay otherPayment = none) ∧
    opened (adjusted.elapsed otherExtent) ∧ (adjusted.lastDay otherExtent = none) := by decide +kernel

theorem event_identity_and_calendar_dates_must_be_consistent :
    let cap := overlappingEventId.recourseAgainstHeir estateId
    let expired := sameTickDifferentDay.elapsed succession
    opened cap ∧ disputed cap ∧ opened expired ∧ disputed expired ∧ refuted (sameTickAndDay.elapsed succession) := by decide

private def demandRow (id description : String) (d : TreasuryDemand) : PackageCase :=
  ⟨"BETREUUNGSREGRESS-" ++ id,description,d.findings,some d.claim.context.asOf,[],[]⟩

private def payoutRow (id description : String) (p : Payout) : PackageCase :=
  ⟨"BETREUUNGSREGRESS-" ++ id,description,p.findings,some p.balance.context.asOf,[],[]⟩

private def heirRow (id description : String) (s : Succession := succession)
    (p : EstateProtection := ordinaryProtection) (e : ExpiryReview := withinOrdinary) : PackageCase :=
  ⟨"BETREUUNGSREGRESS-" ++ id,description,s.findings p e,some s.paid.balance.context.asOf,[],[]⟩

def cases : List PackageCase := [
  demandRow "ADVANCE" "Ein noch offener Vorschuss ist rechtlich festgestellt. Die betreute Person kann ihn aus einzusetzendem Vermögen nicht aufbringen." (demand .advance),
  demandRow "EXPENSE" "Der konkret geschuldete Ersatz notwendiger Aufwendungen ist beziffert. Es kann kein Vermögen für diese Position eingesetzt werden." expenseDemand,
  demandRow "ALLOWANCE" "Die konkreten Voraussetzungen der Aufwandspauschale sind geprüft. Das einzusetzende Vermögen genügt dafür nicht." (demand .flatAllowance),
  demandRow "PARTIAL" "Aus dem einzusetzenden Vermögen sind von insgesamt 800 Euro nur 195 Euro aufbringbar." partDemand,
  demandRow "INSTALLMENTS" "Die Akte bestätigt die Möglichkeit vollständiger Zahlung in Raten. Aus einzusetzendem Vermögen sind höchstens 195 Euro in einem Betrag aufbringbar." installmentsDemand,
  demandRow "SUFFICIENT" "Das rechtlich einzusetzende Vermögen deckt die offene Forderung jetzt vollständig." ampleDemand,
  demandRow "LATER-FUNDING-OPEN" "Eine vollständige Einmalzahlung ist ausgeschlossen. Der spätere weitere Vermögenseinsatz ist offen." futureOpen,
  demandRow "SOCIAL-ASSET-REVIEW-OPEN" "Eine gesetzliche Prüfung von Verwertbarkeit und Schonvermögen fehlt für diese Vermögensaufstellung." sgbNotChecked,
  demandRow "WRONG-ASSET-POSITION" "Die Vermögensprüfung betrifft den Vorschuss statt des geprüften Aufwendungsersatzes." anotherPosition,
  demandRow "ASSET-AMOUNTS-CONTRADICT" "Der sofort aufbringbare Betrag übersteigt den laut derselben Akte insgesamt aufbringbaren Betrag." badAssets,
  demandRow "CLAIM-BASIS-DISPUTED" "Die Belege zur zugrunde liegenden offenen Forderung widersprechen sich." disputedPayment,
  demandRow "NO-OUTSTANDING-CLAIM" "Die Sachprüfung schließt eine offene Ausgangsforderung aus." declinedClaim,
  demandRow "PROFESSIONAL-APPOINTMENT" "Die betroffene Person ist in dieser Betreuung beruflich tätig. Das BGB-Regime für ehrenamtliche Aufwendungen greift hier nicht." professional,
  payoutRow "PARTLY-SATISFIED" "Von der Zahlung über 21.000 Euro sind 17.000 Euro dem offenen Anspruch über 25.000 Euro zugeordnet." payout,
  payoutRow "PAYMENT-OCCURRENCE-OPEN" "Die bloß erfasste Zahlungsbuchung belegt die Zahlung noch nicht." unpredictablePayment,
  payoutRow "WRONG-PAYEE" "Die Staatskasse hat an eine andere Person gezahlt." wrongPayee,
  payoutRow "STALE-BALANCE" "Die Akte enthält eine frühere Forderungsaufstellung. Der unmittelbar vor der Zahlung offene Betrag bleibt offen." preexistingBalanceOpen,
  payoutRow "CREDIT-EXCEEDS-PAYMENT" "Der angeblich befriedigte Betrag liegt über der vom selben Vorgang belegten Zahlung." overallocated,
  payoutRow "CREDIT-EXCEEDS-CLAIM" "Der angeblich befriedigte Betrag liegt über der eigenen offenen Forderung zum Zahlungszeitpunkt." excessiveOriginalBalance,
  heirRow "FIRST-DAY-BEFORE-EXPIRY" "Der Tod ist drei Jahre her. Geprüft wird noch am kalendarisch letzten Tag und ohne zusätzliche Änderung der Frist.",
  heirRow "AFTER-ORDINARY-END" "Der Prüfzeitpunkt liegt nach der ordentlichen Dreijahresfrist. Ihre Beeinflussung ist rechtlich ausgeschlossen." succession ordinaryProtection afterOrdinary,
  heirRow "ADJUSTMENT-UNKNOWN" "Bisher ist offen, ob ein relevanter Hemmungs- oder Neubeginnstatbestand vorliegt." succession ordinaryProtection adjustmentUnknown,
  heirRow "ADJUSTED-END" "Der rechtlich geprüfte Fristverlauf ergibt ein späteres Ende. Am Prüfdatum läuft die Frist noch." succession ordinaryProtection adjusted,
  heirRow "AFTER-ADJUSTED-END" "Die rechtlich ermittelte spätere Frist ist abgelaufen." succession ordinaryProtection afterAdjusted,
  heirRow "ADJUSTMENT-BACKWARDS" "Der angebotene Änderungsbefund liegt vor dem ordentlichen Ablauf. Die Fristbelege widersprechen sich." succession ordinaryProtection implausibleAdjusted,
  heirRow "CLOCK-AND-CALENDAR-CONTRADICT" "Prüfung und Tod teilen eine Zeitmarke. Das Prüfdatum ist dennoch mehrere Jahre später angegeben." succession ordinaryProtection sameTickDifferentDay,
  heirRow "DEATH-SHARES-PAYMENT-ID" "Zahlung und Todesfall wurden unter derselben Kennung mit getrennten Rollen und Zeitpunkten eingetragen." overlappingEventId,
  heirRow "DEADLINE-FOR-ANOTHER-PAYMENT" "Die Fristprüfung ist für eine andere Teilzahlung zu derselben Ausgangsforderung erstellt." otherPayment ordinaryProtection afterOrdinary,
  heirRow "DEADLINE-FOR-ANOTHER-AMOUNT" "Die verlängerte Frist ist rechtlich für einen anderen übergegangenen Teilbetrag geprüft." otherExtent ordinaryProtection adjusted,
  heirRow "PAYMENT-AFTER-DEATH" "Die Staatskasse erfüllt die ausstehende Forderung erst nach dem Tod. Die Haftungsgrenze richtet sich weiter nach dem Wert beim Erbfall." afterDeath,
  heirRow "HEIRSHIP-OPEN" "Die Erbenstellung der betrachteten Person ist noch ungeklärt." noHeirProof,
  heirRow "CAREGIVER-ALLOWANCE" "Der verwandte Erbe hat bis zum Tod im selben Haushalt gelebt und die Person gepflegt." succession carerProtection,
  heirRow "NO-HOME-REQUIREMENT" "Die häusliche Gemeinschaft bestand nicht bis zum Tod. Der allgemeine Freibetrag ist rechtlich bestimmt." succession noSharedHome,
  heirRow "CARE-UNTIL-DEATH-OPEN" "Es ist nicht geklärt, ob bis zum Tod gepflegt wurde. Der allgemeine Freibetrag liefert weiterhin eine Obergrenze." succession carerUnknown,
  heirRow "ADDITIONAL-HARDSHIP" "Die Sachprüfung erkennt über den Freibetrag hinaus einen genau bezifferten besonderen Härtefall an." succession additionalHardship,
  heirRow "HARDSHIP-DOUBLE-COUNTING" "Die vorgegebene Summe zum zusätzlichen Härteschutz übersteigt den nach den Freibeträgen verbleibenden Nachlass." succession hardshipDoubleCounting,
  heirRow "ESTATE-BELOW-BASE" "Der Wert des Nachlasses liegt unter dem dreifachen maßgeblichen Grundbetrag. Weitere Freibeträge sind hierfür unerheblich." succession entirelyCovered
]

end Examples

def package : Package :=
  ⟨"adult-care-treasury-recovery","Mittellosigkeit, Staatskasse und Rückgriff nach §§ 1879–1881 BGB",Examples.cases⟩

end GermanLegalLean.BGB.AdultCareTreasuryRecovery
