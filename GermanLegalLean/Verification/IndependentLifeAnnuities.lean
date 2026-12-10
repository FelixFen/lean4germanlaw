import GermanLegalLean.Statutes.BGB.AnnuityInterpretation

namespace GermanLegalLean.Verification.IndependentLifeAnnuities

open GermanLegalLean GermanLegalLean.BGB
open AnnuityPeriods AnnuityInterpretation
open Obligations (Datum)
open PerformanceBreach (Occurrence)

set_option maxRecDepth 18000
set_option maxHeartbeats 130000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def creditor := "Dorothea Meier"
private def debtor := "Rudi Klar"
private def life := "Nadja Lenz"
private def claim : AnnuityKey := ⟨"Feststehende Leistungsrente R10",debtor,creditor⟩
private def agreement := event "Verbindlicher Vertrag über die begründete Leistungsrente R10" 37
private def key : ReviewKey := ⟨claim,agreement.name,agreement,125⟩
private def construed (label : String) : ClauseReview := ⟨claim,key.entitlementBasis,label,key.asOf,.yes⟩
private def sum : AmountTerm := ⟨construed "Zahlendrehung und genaue Betragseinheit des einzelnen Rentenfalls",⟨1200000,"EUR"⟩,
  .yes,.doubtAfterInterpretation .yes⟩
private def rent : Review := ⟨key,.independentlyDetermined "Belegter eigenständiger Rechtsgrund der feststehenden Leibrente" .yes,
  construed "Konkret ausgelegte Dauerregel des Rentenvertrags",.doubtAfterInterpretation .yes,sum⟩
private def quarter : Period := ⟨claim,"Kalendarisch beurteiltes Dreimonatsintervall Q2",72,101,.money "EUR" .yes,.unknown⟩
private def full : PeriodReview := ⟨quarter,.establishedDeath creditor (event "Der tatsächliche Tod der Gläubigerin erfolgte nach Quartalsbeginn" 88) .unknown,
  .creditorEvidence,some ⟨claim,quarter.interval,72,101,.yes⟩,.unknown⟩

private def exactMoney (expected : Nat) (d : Datum Nat) : Bool := match d with
  | .found value => value == expected
  | _ => false

private def unknownMoney (d : Datum Nat) : Bool := match d with
  | .unknown => true
  | _ => false

private def disputedMoney (d : Datum Nat) : Bool := match d with
  | .disputed => true
  | _ => false

theorem remaining_interpretive_doubt_uses_the_creditors_life_and_the_stated_annual_amount :
    (rent.defaultCreditorLife).established ∧
    (rent.withMeasuringLife (fun person => .check "Genau die rentenberechtigte Person" (person == creditor))).established ∧
    (rent.withMeasuringLife (fun person => .check "Der Schuldner wurde als Bezugsmaßstab behauptet" (person == debtor))).established false ∧
    (rent.defaultAnnualAmount).established ∧
    (rent.annualAmount == some ⟨1200000,"EUR"⟩) ∧
    ({rent with amount.reading := .expresslyDetermined (.other "Quartal") .yes}.defaultAnnualAmount).established false ∧
    unresolved ({rent with durationClause.interpretationOfThisExactRentTerm := .unknown}.defaultCreditorLife) ∧
    unresolved ({rent with basis := .unknown}.defaultAnnualAmount) := by decide +kernel

theorem quarter_arithmetic_and_the_independently_measured_life_are_bound_to_this_payment_period :
    (full.fullAmount rent).established ∧
    exactMoney 300000 (full.moneyDue rent) ∧
    ({full with creditorLife := .establishedDeath creditor (event "Tod vor Quartalsbeginn" 70) .unknown}.fullAmount rent).established false ∧
    unresolved (full.fullAmount {rent with duration := .specifiedLife life .yes}) ∧
    (PeriodReview.fullAmount {full with measuringLife := .assessed life quarter.interval 72 .yes}
      {rent with duration := .specifiedLife life .yes}).established ∧
    (PeriodReview.fullAmount {full with measuringLife := .assessed life quarter.interval 72 .no}
      {rent with duration := .specifiedLife life .yes}).established false ∧
    unknownMoney (full.moneyDue {rent with amount.stated.units := 12001}) := by decide +kernel

private def uneven : Review := {rent with amount.stated.units := 12001}

theorem the_uniform_quarter_reconciles_its_amount_and_independent_period_amounts_still_remain_available :
    disputedMoney ({full with period.totalMoneyForThePeriod := .found 900000}.moneyDue uneven) ∧
    unknownMoney (full.moneyDue uneven) ∧
    unknownMoney ({full with period.totalMoneyForThePeriod := .found 3000}.moneyDue uneven) ∧
    unknownMoney ({full with period.totalMoneyForThePeriod := .found 3001}.moneyDue uneven) ∧
    exactMoney 3001 ({full with allocation := none, period.totalMoneyForThePeriod := .found 3001}.moneyDue uneven) ∧
    disputedMoney ({full with period.kind := .money "USD" .yes}.moneyDue rent) := by decide +kernel

private def specific : AnnuityPromiseForm.PromiseKey := ⟨claim,agreement.name,"Genau die Erklärung zum Rentenversprechen R10",
  "Unabhängiger Rentenausschnitt der Privatvereinbarung"⟩
private def ordinary : AnnuityPromiseForm.Promise := ⟨specific,event "Abgabe genau des Rentenversprechens" 33,agreement,125,
  .yes,.yes,.unknown,.yes⟩
private def signed : Form.DeclarationFacts := {actualElectronicDocument := .yes,addedName := .yes,ownQualifiedSignature := .yes}
private def instrument : AnnuityPromiseForm.Instrument := ⟨specific,"Konkret zugeordnete Rentenurkunde R10",37,.yes,
  .qualifiedElectronic signed⟩
private def ordinaryForm : AnnuityPromiseForm.Review := ⟨ordinary,.statutoryWriting .yes,⟨specific,37,.no⟩,instrument,.yes⟩
private def familyForm : AnnuityPromiseForm.Review := {ordinaryForm with maintenance.servesFamilyMaintenanceInThisPart := .yes}
private def signedPaper : Form.DeclarationFacts := {actualDocument := .yes,handwrittenNameSignature := .yes,certifiedPaperMark := .no}

theorem the_same_electronic_signature_is_available_only_outside_the_established_family_maintenance_part :
    (ordinaryForm.formedInDueForm).established ∧
    (familyForm.electronicExclusion).established ∧
    (familyForm.formedInDueForm).established false ∧
    (familyForm.defectAtConclusion).established ∧
    unresolved ({ordinaryForm with maintenance.servesFamilyMaintenanceInThisPart := .unknown}.formedInDueForm) ∧
    unresolved ({ordinaryForm with maintenance.promise.part := "Materiell anderer Rententeil"}.formedInDueForm) ∧
    (AnnuityPromiseForm.Review.formedInDueForm
      {ordinaryForm with instrument.method := .qualifiedElectronic {signed with ownQualifiedSignature := .no}}).established false ∧
    ({familyForm with instrument.method := .paper signedPaper}.formedInDueForm).established := by decide +kernel

private def separatedNotary (offer acceptance : Tick) : Form.Facts := {
  declarations := .bilateral {} {}
  jointNotarialRecording := .no
  recordedOffer := .yes
  offerRecordedAt := some offer
  recordedAcceptance := .yes
  acceptanceRecordedAt := some acceptance
  judicialSettlement := .no}

private def notarizedReview (offer acceptance : Tick) : AnnuityPromiseForm.Review :=
  {ordinaryForm with instrument.method := .notarized (separatedNotary offer acceptance)}

private def requiredNotary : AnnuityPromiseForm.Review := {familyForm with
  governing := .higher specific (.preDivorceSupport1585c "Konkret rechtlich geprüfte Scheidungsakte F9" .yes .yes)}

private def independentlyCourtRecorded : Form.Facts := {separatedNotary 81 88 with
  judicialSettlement := .yes
  declarationsInProtocol := .yes
  protocolMeetsZPO := .yes}

theorem split_notarial_acts_must_precede_or_match_completion_and_a_timely_court_record_remains_available :
    ((notarizedReview 33 36).formedInDueForm).established ∧
    ((notarizedReview 33 37).formedInDueForm).established ∧
    ((notarizedReview 81 88).formedInDueForm).established false ∧
    ((notarizedReview 81 88).defectAtConclusion).established ∧
    (requiredNotary.specialStandard).established ∧
    (requiredNotary.formedInDueForm).established false ∧
    ({requiredNotary with instrument.method := .notarized (separatedNotary 33 36)}.formedInDueForm).established ∧
    ({requiredNotary with instrument.method := .notarized (separatedNotary 81 88)}.formedInDueForm).established false ∧
    ({requiredNotary with instrument.method := .notarized independentlyCourtRecorded}.formedInDueForm).established := by decide +kernel

#print axioms remaining_interpretive_doubt_uses_the_creditors_life_and_the_stated_annual_amount
#print axioms quarter_arithmetic_and_the_independently_measured_life_are_bound_to_this_payment_period
#print axioms the_uniform_quarter_reconciles_its_amount_and_independent_period_amounts_still_remain_available
#print axioms the_same_electronic_signature_is_available_only_outside_the_established_family_maintenance_part
#print axioms split_notarial_acts_must_precede_or_match_completion_and_a_timely_court_record_remains_available

end GermanLegalLean.Verification.IndependentLifeAnnuities
