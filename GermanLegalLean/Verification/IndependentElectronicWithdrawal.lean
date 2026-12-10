import GermanLegalLean.Statutes.BGB.ElectronicWithdrawal

namespace GermanLegalLean.Verification.IndependentElectronicWithdrawal

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.ConsumerContractScope (Contract Communication SalesHistory)
open GermanLegalLean.BGB.ConsumerWithdrawalBasics (Deadline DeliveryDispatch Notice RightBasis)
open GermanLegalLean.BGB.ElectronicWithdrawal
open GermanLegalLean.BGB.PerformanceBreach (Occurrence)
open Std.Time

private def on (day : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2038 6 day,second⟩
private def tick (day : Day.Ordinal) (second : Fin 86400 := 0) : Tick := (on day second).tick?.getD 0
private def event (name : String) (day : Day.Ordinal) (second : Fin 86400 := 0) : Occurrence :=
  ⟨name,tick day second,.yes⟩
private def buyer := "Svenja Kolb"
private def shop := "Buchwerkstatt Künzler GmbH"
private def transaction := "Fernkauf Reiseskizzen 57"
private def original := event "Bestellung von Reiseskizzen" 3 40000
private def contract : ConsumerContractScope.Contract :=
  ⟨transaction,buyer,shop,tick 4 1200,.yes,.yes,.given .yes,.given .yes,.yes⟩
private def withdrawal : ConsumerWithdrawalBasics.Context := ⟨contract,tick 28,original,.yes⟩
private def formed : ConsumerContractScope.Communication :=
  ⟨event "Vertrag online bestätigt" 4 1200,.business,.digitalServiceDDG,.yes⟩
private def sales : SalesHistory := {
  faceAtConclusion := ⟨none,.yes⟩
  distanceAtConclusion := ⟨some formed,.yes⟩
  negotiations := [⟨event "Auskünfte per E-Mail" 2,.business,.email,.yes⟩]
  negotiationsExhaustive := .yes
  organisedDistanceSalesOrService := .yes }
private def baseRight : RightBasis := .separatelyAssessed ⟨transaction,buyer,shop,"§ 312g BGB",tick 28,.yes⟩
private def screen : ContractInterface := ⟨"Konto im Webshop 57",transaction,buyer,shop,.yes⟩
private def context : ElectronicWithdrawal.Context := ⟨withdrawal,sales,.underSection355 baseRight,screen,.yes⟩
private def cutoff : Deadline := ⟨transaction,.fourteenDays (.conclusion (on 4 1200) .yes) (.ordinaryEnd .yes) .yes⟩
private def window : Window := ⟨cutoff,.found (tick 4 1200),.yes⟩
private def findings : Inspection := {
  contract := transaction
  interfaceId := screen.id
  observed := event "Funktion der Website im Zeitlauf geprüft" 18 85250
  canDeclareUsingWithdrawalFunction := .yes
  firstButton := ⟨.yes,.equivalent .yes⟩
  continuouslyAvailableForTheWholeObservedPeriod := .yes
  prominent := .yes
  accessibleWithoutDifficulty := .yes
  canSendToBusiness := .yes
  readilyProvidesOrConfirmsName := .yes
  readilyProvidesOrConfirmsContractOrPart := .yes
  readilyProvidesOrConfirmsReplyMedium := .yes
  confirmationButton := ⟨.yes,.exact⟩
  canTransmitDeclarationAndDetailsUsingConfirmation := .yes }

private def noticeId := "Widerrufsformular 57-A"
private def made := event noticeId 18 85000
private def activation := event "Bestätigung auf der Website ausgelöst" 18 85030
private def sent := event "Bestätigtes Formular übertragen" 18 85120
private def got := event "Bestätigtes Formular auf dem Server angenommen" 19 80
private def use : Use :=
  ⟨transaction,buyer,shop,screen.id,noticeId,⟨.found buyer,.part transaction "Set Skizzenhefte" .yes,
    .found "konto@beispiel.example",.yes⟩,event "Die vorausgefüllten Daten bestätigt" 18 84990,
    ⟨some activation,.yes⟩,.yes,.yes⟩
private def notice : Notice := ⟨transaction,original.name,made,buyer,shop,.yes,.no,none,
  some ⟨noticeId,buyer,shop,sent⟩⟩
private def entry : Entry := ⟨transaction,noticeId,screen.id,shop,got,.yes⟩
private def ack : Acknowledgement :=
  ⟨transaction,noticeId,shop,buyer,event "Eingangsbestätigung gesandt" 19 400,.yes,
    {declarationOnMedium := .yes,personallyAddressed := .yes,sufficientlyAccessibleRetention := .yes,
      unchangedReproduction := .yes},.yes,.yes,.found got.atTime,⟨some entry,.yes⟩,.found "konto@beispiel.example"⟩
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 28000
set_option maxHeartbeats 45000000

theorem the_statically_bound_webshop_window_and_each_label_are_independent_conditions :
    let wrongInterface := {context with interface.concludedOverThisInterface := .no}
    let onlySnapshot := {findings with continuouslyAvailableForTheWholeObservedPeriod := .unknown}
    let ambiguousLabel := {findings with firstButton.wording := .equivalent .unknown}
    let after := {findings with observed := event "Kontrolle nach Frist" 19}
    context.scope.established ∧ wrongInterface.scope.established false ∧
    (findings.withdrawalLabel context).established ∧ opened (ambiguousLabel.withdrawalLabel context) ∧
    (findings.confirmationLabel use context).established ∧
    (onlySnapshot.prominentlyPlaced context window).established ∧
    opened (onlySnapshot.continuouslyAvailable context window) ∧
    (after.easilyAccessible context window).established false :=
  by decide +kernel

theorem a_separately_bound_insurance_right_does_not_cover_an_unrelated_policy_or_unproved_basis :
    let legal : InsuranceConnection := ⟨transaction,buyer,shop,tick 28,.yes⟩
    let c := {context with right := .insurance legal}
    let foreign := {c with right := .insurance {legal with contract := "Andere Police 55"}}
    let uncertain := {c with right := .insurance {legal with section8VVGApplies := .unknown}}
    c.scope.established ∧ (findings.enablesWithdrawal c).established ∧
    opened foreign.scope ∧ opened uncertain.scope :=
  by decide +kernel

theorem qualified_button_dispatch_establishes_the_fiction_while_actual_receipt_and_ack_remain_separate :
    let realDelivery := LeaseNoticeEvidence.Access.assessed ⟨noticeId,shop,
      ⟨made.atTime,got.atTime,.yes,.yes⟩,.yes⟩
    let laterAccess := {notice with delivery := some realDelivery}
    let late := {notice with dispatch := some ⟨noticeId,buyer,shop,event "Verzögerte Übermittlung" 19 300⟩}
    let wrongPart := {use with details.target := .part "Drittvertrag 58" "Skizzenhefte" .yes}
    let merelyClicked := {use with transmittedUsingThisConfirmation := .no}
    (use.deemedTimelyReceipt context window notice).established ∧
    (notice.received withdrawal).2 = none ∧
    (use.deemedTimelyReceipt context window laterAccess).established ∧
    (laterAccess.received withdrawal).2 = some got.atTime ∧
    (use.deemedTimelyReceipt context window late).established false ∧
    (wrongPart.deemedTimelyReceipt context window notice).established false ∧
    (merelyClicked.deemedTimelyReceipt context window notice).established false :=
  by decide +kernel

theorem the_acknowledgement_of_the_known_entry_is_different_from_its_trigger_and_timestamp :
    let incomplete := {ack with actualEntry := ⟨none,.unknown⟩}
    let wrongTimestamp := {ack with entryDateAndTime := .found sent.atTime}
    let missingRetention := {ack with facts.unchangedReproduction := .no}
    (use.activationRecorded context).established ∧
    (ack.content use context notice).established ∧
    opened (incomplete.content use context notice) ∧
    (wrongTimestamp.content use context notice).established false ∧
    (missingRetention.delivered use context).established false :=
  by decide +kernel

theorem an_attested_technical_entry_before_a_later_proved_dispatch_keeps_the_acknowledgement_disputed :
    let supposed := {entry with observed := event "Technischer Eingang vor dem Versand" 18 85080}
    let early := { ack with
      sent := event "Bestätigung vor dem Versand der Erklärung" 18 85090
      entryDateAndTime := .found supposed.observed.atTime
      actualEntry := ⟨some supposed,.yes⟩ }
    supposed.observed.atTime < sent.atTime ∧ early.sent.atTime < sent.atTime ∧
    (use.deemedTimelyReceipt context window notice).established ∧
    opened (early.content use context notice) ∧ disputed (early.content use context notice) :=
  by decide +kernel

theorem window_features_under_conflicting_dated_starts_remain_disputed :
    let inconsistent := {window with starts := .found (tick 3)}
    let premature := {findings with observed := event "Prüfung vor Vertragsschluss" 3 8500}
    (window.running context premature.observed.atTime).established false ∧
    opened (inconsistent.running context premature.observed.atTime) ∧
    disputed (inconsistent.running context premature.observed.atTime) ∧
    disputed (premature.continuouslyAvailable context inconsistent) ∧
    disputed (use.deemedTimelyReceipt context inconsistent notice) :=
  by decide +kernel

theorem agreed_confirmation_medium_is_independent_of_the_access_fiction :
    let foreign := {ack with usedReplyMedium := .found "Anderer Portalkanal"}
    let pending := {ack with usedReplyMedium := .unknown}
    (ack.delivered use context).established ∧
    (foreign.delivered use context).established false ∧ opened (pending.delivered use context) ∧
    (use.deemedTimelyReceipt context window notice).established :=
  by decide +kernel

#print axioms the_statically_bound_webshop_window_and_each_label_are_independent_conditions
#print axioms a_separately_bound_insurance_right_does_not_cover_an_unrelated_policy_or_unproved_basis
#print axioms qualified_button_dispatch_establishes_the_fiction_while_actual_receipt_and_ack_remain_separate
#print axioms the_acknowledgement_of_the_known_entry_is_different_from_its_trigger_and_timestamp
#print axioms an_attested_technical_entry_before_a_later_proved_dispatch_keeps_the_acknowledgement_disputed
#print axioms window_features_under_conflicting_dated_starts_remain_disputed

#print axioms agreed_confirmation_medium_is_independent_of_the_access_fiction

end GermanLegalLean.Verification.IndependentElectronicWithdrawal
