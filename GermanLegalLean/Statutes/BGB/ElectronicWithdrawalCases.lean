import GermanLegalLean.Statutes.BGB.ElectronicWithdrawal

namespace GermanLegalLean.BGB.ElectronicWithdrawalCases

open ElectronicWithdrawal
open ConsumerWithdrawalBasics (Deadline DeliveryDispatch Notice RightBasis)
open ConsumerContractScope (Contract SalesHistory)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open Std.Time

set_option maxRecDepth 16000
set_option maxHeartbeats 35000000

def moment (day : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  { WorkContracts.Examples.day 2034 9 day with second }
def tick (day : Day.Ordinal) (second : Fin 86400 := 0) : Tick :=
  ((moment day second).tick?).getD 0
def event (title : String) (day : Day.Ordinal) (second : Fin 86400 := 0) : Occurrence :=
  ⟨title,tick day second,.yes⟩

def buyer := "K. Enz"
def business := "Sprachwerkstatt A3"
def contract : Contract :=
  ⟨"Online-Coaching CH45",buyer,business,tick 4 3600,.yes,.yes,.given .yes,.given .yes,.yes⟩
def withdrawal : ConsumerWithdrawalBasics.Context :=
  ⟨contract,tick 25,event "Online-Antrag CH45" 3,.yes⟩
def closing : ConsumerContractScope.Communication :=
  ⟨event "Online-Vertragsschluss CH45" 4 3600,.business,.digitalServiceDDG,.yes⟩
def negotiations : SalesHistory := {
  faceAtConclusion := ⟨none,.yes⟩,distanceAtConclusion := ⟨some closing,.yes⟩,
  negotiations := [⟨event "Fragen per E-Mail" 2,.business,.email,.yes⟩],
  negotiationsExhaustive := .yes,organisedDistanceSalesOrService := .yes }
def right : RightBasis := .separatelyAssessed ⟨contract.id,buyer,business,"§ 312g Abs. 1 BGB",withdrawal.asOf,.yes⟩
def surface : ContractInterface := ⟨"Online-Kundenbereich CH",contract.id,buyer,business,.yes⟩
def context : ElectronicWithdrawal.Context := ⟨withdrawal,negotiations,.underSection355 right,surface,.yes⟩
def deadline : Deadline := ⟨contract.id,.fourteenDays (.conclusion (moment 4 3600) .yes) (.ordinaryEnd .yes) .yes⟩
def window : Window := ⟨deadline,.found (tick 4 3600),.yes⟩
def formCheck : Inspection := {
  contract := contract.id,interfaceId := surface.id,observed := event "Funktion am letzten Tag geprüft" 18 85000,
  canDeclareUsingWithdrawalFunction := .yes,firstButton := ⟨.yes,.exact⟩,
  continuouslyAvailableForTheWholeObservedPeriod := .yes,prominent := .yes,accessibleWithoutDifficulty := .yes,
  canSendToBusiness := .yes,readilyProvidesOrConfirmsName := .yes,
  readilyProvidesOrConfirmsContractOrPart := .yes,readilyProvidesOrConfirmsReplyMedium := .yes,
  confirmationButton := ⟨.yes,.equivalent .yes⟩,canTransmitDeclarationAndDetailsUsingConfirmation := .yes }
def useDetails : Details := ⟨.found buyer,.contract contract.id,.found "antwort@kundenpost.example",.yes⟩
def activation := event "Bestätigung ausgelöst" 18 86300
def sent := event "Widerruf über Bestätigungsfunktion versandt" 18 86320
def noticeName := "Widerruf CH45"
def activeUse : Use :=
  ⟨contract.id,buyer,business,surface.id,noticeName,useDetails,event "Angaben in der Funktion bestätigt" 18 84000,
    ⟨some activation,.yes⟩,.yes,.yes⟩
def ordinaryNotice : Notice :=
  ⟨contract.id,withdrawal.originalDeclaration.name,event noticeName 18 86300,buyer,business,.yes,.no,none,
    some ⟨noticeName,buyer,business,sent⟩⟩
def realEntry : Entry := ⟨contract.id,noticeName,surface.id,business,event "Server protokolliert Eingang" 19 100,.yes⟩
def medium : Form.DeclarationFacts := {
  declarationOnMedium := .yes, personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes,
  unchangedReproduction := .yes }
def acknowledgement : Acknowledgement :=
  ⟨contract.id,noticeName,business,buyer,event "Eingangsbestätigung an Verbraucher gesandt" 19 300,
    .yes,medium,.yes,.yes,.found (tick 19 100),⟨some realEntry,.yes⟩,.found "antwort@kundenpost.example"⟩
def scopeAlternative : ElectronicWithdrawal.Context := {context with interface.concludedOverThisInterface := .no}
def notActive : Use := {activeUse with activation := ⟨none,.yes⟩}
def partialUse : Use := {activeUse with details.target := .part contract.id "Online-Partnergespräch" .yes}
def unusableACK : Acknowledgement := {acknowledgement with facts.unchangedReproduction := .no}
def ordinaryReceiptName : DeliveryDispatch := ⟨noticeName,buyer,business,event "Absendung per gewöhnlicher E-Mail" 18 86320⟩
def afterDeadline : Notice := {ordinaryNotice with dispatch := some {ordinaryReceiptName with sent := event "Versand im Verzug" 19}}
def disputedActivation : Use := {activeUse with activation := ⟨some {activation with name := sent.name},.yes⟩}
def foreignTarget : Use := {activeUse with details.target := .part "Fremder Online-Vertrag" "Online-Partnergespräch" .yes}
def openG (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
def conflictingWindow : Window := {window with starts := .found (tick 3)}
def earlierEntry : Entry := {realEntry with observed := event "Technischer Eingang vor Versand" 18 86310}
def conflictingEntry : Acknowledgement := {acknowledgement with
  sent := event "Bestätigung vor Versand" 18 86315
  entryDateAndTime := .found earlierEntry.observed.atTime
  actualEntry := ⟨some earlierEntry,.yes⟩}

def insuranceEnvironment : ElectronicWithdrawal.Context :=
  let policy : Contract := {contract with id := "Online-Versicherung UV91", business := "Alpen-Sachversicherung"}
  ⟨{withdrawal with contract := policy,originalDeclaration.name := "Versicherungsantrag UV91"},negotiations,
    .insurance ⟨policy.id,policy.customer,policy.business,withdrawal.asOf,.yes⟩,
    ⟨"Kundenbereich Versicherung",policy.id,policy.customer,policy.business,.yes⟩,.yes⟩
def matchingPolicyInspection : Inspection :=
  {formCheck with contract := insuranceEnvironment.withdrawal.contract.id,interfaceId := insuranceEnvironment.interface.id}
def foreignInsurance : Right := .insurance ⟨"Fremde Police",buyer,"Alpen-Sachversicherung",withdrawal.asOf,.yes⟩

theorem statutory_interface_trigger_is_distinct_from_the_features_of_each_button :
    context.scope.established ∧ scopeAlternative.scope.established false ∧
    insuranceEnvironment.scope.established ∧
    (matchingPolicyInspection.enablesWithdrawal insuranceEnvironment).established ∧
    openG ({insuranceEnvironment with right := foreignInsurance}.scope) ∧
    (formCheck.enablesWithdrawal context).established ∧
    (formCheck.withdrawalLabel context).established ∧
    ({formCheck with firstButton.wording := .different}.withdrawalLabel context).established false ∧
    (formCheck.enablesConfirmation activeUse context).established ∧
    (formCheck.confirmationLabel activeUse context).established ∧
    openG ({formCheck with confirmationButton.wording := .equivalent .unknown}.confirmationLabel activeUse context) := by decide +kernel

theorem placement_availability_and_access_are_distinct_checks_while_the_period_runs :
    (formCheck.continuouslyAvailable context window).established ∧
    (formCheck.prominentlyPlaced context window).established ∧
    (formCheck.easilyAccessible context window).established ∧
    ({formCheck with continuouslyAvailableForTheWholeObservedPeriod := .no}.continuouslyAvailable context window).established false ∧
    ({formCheck with prominent := .no}.prominentlyPlaced context window).established false ∧
    ({formCheck with accessibleWithoutDifficulty := .no}.easilyAccessible context window).established false ∧
    ({formCheck with observed := event "Kontrolle nach Frist" 19}.continuouslyAvailable context window).established false := by decide +kernel

theorem the_function_accepts_each_field_and_identifies_the_right_contract_or_part :
    (formCheck.sendsToBusiness context).established ∧
    (formCheck.allowsName context).established ∧
    (formCheck.allowsTarget context).established ∧
    (formCheck.allowsReplyContact context).established ∧
    (partialUse.provided context).established ∧
    (foreignTarget.provided context).established false ∧
    ({activeUse with details.consumerName := .found "Fremde Person"}.provided context).established false ∧
    openG ({activeUse with details.replyMedium := .unknown}.provided context) ∧
    ({formCheck with observed := event "Kontrolle vor Dateneingabe" 18 83000}.enablesConfirmation activeUse context).established false := by decide +kernel

theorem receipt_fiction_depends_on_actual_timely_use_and_not_an_acknowledgement :
    (activeUse.deemedTimelyReceipt context window ordinaryNotice).established ∧
    ordinaryNotice.delivery.isNone ∧
    (activeUse.deemedTimelyReceipt context window afterDeadline).established false ∧
    (notActive.deemedTimelyReceipt context window ordinaryNotice).established false ∧
    ({activeUse with transmittedUsingThisConfirmation := .no}.deemedTimelyReceipt context window ordinaryNotice).established false ∧
    openG (activeUse.deemedTimelyReceipt context window {ordinaryNotice with dispatch := none}) ∧
    disputed (disputedActivation.deemedTimelyReceipt context window ordinaryNotice) := by decide +kernel

theorem positive_confirmation_obligation_and_technical_entry_are_not_deemed_receipt :
    (activeUse.activationRecorded context).established ∧
    (acknowledgement.delivered activeUse context).established ∧
    (acknowledgement.content activeUse context ordinaryNotice).established ∧
    (unusableACK.delivered activeUse context).established false ∧
    ({acknowledgement with withoutUndueDelay := .no}.delivered activeUse context).established false ∧
    ({acknowledgement with entryDateAndTime := .found (tick 19 101)}.content activeUse context ordinaryNotice).established false ∧
    openG ({acknowledgement with actualEntry := {}}.content activeUse context ordinaryNotice) ∧
    (acknowledgement.delivered notActive context).established false := by decide +kernel

theorem time_and_destination_of_confirmation_remain_bound_to_the_same_attempt :
    disputed (conflictingWindow.running context (tick 3 400)) ∧
    (activeUse.deemedTimelyReceipt context window ordinaryNotice).established ∧
    disputed (activeUse.deemedTimelyReceipt context conflictingWindow ordinaryNotice) ∧
    disputed (conflictingEntry.content activeUse context ordinaryNotice) ∧
    (acknowledgement.usedChosenContact activeUse).established ∧
    ({acknowledgement with usedReplyMedium := .found "anderer-kanal@example.com"}.delivered activeUse context).established false ∧
    openG ({acknowledgement with usedReplyMedium := .unknown}.delivered activeUse context) :=
  by decide +kernel

private def report (id description : String) (c : ElectronicWithdrawal.Context := context) (inspection : Inspection := formCheck)
    (u : Use := activeUse) (n : Notice := ordinaryNotice) (a : Acknowledgement := acknowledgement)
    (w : Window := window) : PackageCase :=
  let finding (findingId source outcome : String) (g : Guard) : Branch String :=
    ⟨findingId,[source],c.withdrawal.contract.id,outcome,g,none⟩
  ⟨"356a-" ++ id,description,[
    finding "electronic-function-owed" functionSource "Die gesetzliche Widerrufsfunktion ist auf der benutzten Abschlussoberfläche geschuldet."
      c.scope,
    finding "function-enables-withdrawal" functionSource "Auf der geprüften Oberfläche lässt sich eine Widerrufserklärung abgeben."
      (inspection.enablesWithdrawal c),
    finding "function-legible-clear-label" labelSource "Der erste Schritt ist gut lesbar und als „Vertrag widerrufen“ oder eindeutig gleichbedeutend beschriftet."
      (inspection.withdrawalLabel c),
    finding "always-available-in-observed-period" availabilitySource "Die erfasste Akte trägt die bisher durchgehende Verfügbarkeit im Fristlauf."
      (inspection.continuouslyAvailable c w),
    finding "prominent-within-period" prominenceSource "Die Funktion ist im beurteilten Zeitpunkt des Fristlaufs hervorgehoben platziert."
      (inspection.prominentlyPlaced c w),
    finding "easy-access-within-period" accessSource "Die Funktion ist im beurteilten Zeitpunkt des Fristlaufs leicht zugänglich."
      (inspection.easilyAccessible c w),
    finding "can-send-to-business" transmitSource "Die Funktion ermöglicht die Übermittlung an den Unternehmer."
      (inspection.sendsToBusiness c),
    finding "can-provide-name" nameSource "Die Funktion lässt die Eingabe oder Bestätigung des Namens ohne Weiteres zu."
      (inspection.allowsName c),
    finding "can-identify-whole-or-part" targetSource "Die Funktion lässt die Angabe oder Bestätigung des ganzen Vertrags oder des betroffenen Teils zu."
      (inspection.allowsTarget c),
    finding "can-provide-contact-for-confirmation" replySource "Die Funktion lässt die Angabe oder Bestätigung des passenden elektronischen Kommunikationsmittels zu."
      (inspection.allowsReplyContact c),
    finding "confirmation-stage-owed" confirmationSource "Nach Eingabe oder Bestätigung der Pflichtangaben ist der zweite Schritt geschuldet."
      (u.provided c),
    finding "confirmation-transmits-declaration-and-data" confirmationSource "Der zweite Schritt kann Erklärung und Angaben an den Unternehmer übermitteln."
      (inspection.enablesConfirmation u c),
    finding "confirmation-legible-clear-label" confirmationLabelSource "Der zweite Schritt ist gut lesbar und als „Widerruf bestätigen“ oder eindeutig gleichbedeutend beschriftet."
      (inspection.confirmationLabel u c),
    finding "prompt-durable-acknowledgement-owed" acknowledgementSource "Die tatsächlich bestätigte Auslösung erzeugt die Pflicht zur unverzüglichen Eingangsbestätigung auf einem dauerhaften Datenträger."
      (u.activationRecorded c),
    finding "compliant-time-and-medium-for-acknowledgement" acknowledgementSource "Die konkret übermittelte Eingangsbestätigung erfüllt Zeit und Datenträger."
      (a.delivered u c),
    finding "acknowledgement-uses-selected-contact" replySource "Die tatsächliche Bestätigung benutzt das elektronisch ausgewählte Antwortmittel."
      (.all [u.activationRecorded c,a.usedChosenContact u]),
    finding "acknowledgement-content-and-timestamp" acknowledgementContentSource "Die Bestätigung nennt Inhalt, Datum und Uhrzeit des tatsächlichen technischen Eingangs."
      (a.content u c n),
    finding "statutory-receipt-within-period" fictionSource "Die konkrete Absendung über die Bestätigungsfunktion zählt für diese Frage als Zugang innerhalb der Widerrufsfrist."
      (u.deemedTimelyReceipt c w n)],some c.withdrawal.asOf,[],[]⟩

def package : Package := ⟨"electronic-withdrawal","Elektronische Widerrufsfunktion nach § 356a BGB",[
  report "TIMELY-TECHNICAL-ENTRY-NEXT-DAY"
    "Bei vollständig erfasstem Online-Abschluss löst die Verbraucherin rechtzeitig aus. Ein Serverprotokoll zeigt den späteren tatsächlichen Eingang.",
  report "NO-ONLINE-CONCLUSION" "Der Vertrag wurde belegtermaßen nicht über die geprüfte Oberfläche abgeschlossen." scopeAlternative,
  report "STATUTORY-VERSION-OPEN" "Die zeitliche Anwendbarkeit der gepinnten Fassung auf den konkret abgeschlossenen Vertrag ist offen."
    {context with currentStatuteAppliesToThisContract := .unknown},
  report "INSURANCE-APPLICATION" "Der Versicherungsvertrag wurde im organisierten Fernabsatz über eine Online-Oberfläche abgeschlossen. Die einschlägige Verweisung aus § 8 Abs. 1 Satz 3 VVG ist geprüft vorgegeben."
    insuranceEnvironment matchingPolicyInspection,
  report "WRONG-WITHDRAWAL-LABEL" "Die Oberfläche ermöglicht den Versand, die erste Beschriftung ist jedoch nicht eindeutig gleichbedeutend."
    context {formCheck with firstButton.wording := .different},
  report "GAPS-IN-LAYOUT" "Ein Ausfall während der Frist ist bekannt. Der Link steht unauffällig und ist schwierig erreichbar."
    context {formCheck with continuouslyAvailableForTheWholeObservedPeriod := .no, prominent := .no, accessibleWithoutDifficulty := .no},
  report "PART-OF-THE-CONTRACT" "Die Betroffene bezeichnet den zu widerrufenden Vertragsteil und bestätigt das eigene Postfach."
    context formCheck partialUse,
  report "UNRELATED-CONTRACT-PART" "Der bezeichnete Teil gehört zu einem anderen Vertrag."
    context formCheck foreignTarget,
  report "INPUTS-DO-NOT-ALLOW-SIMPLE-CONFIRMATION"
    "Die Funktion erschwert die Namensangabe, erfasst keinen Vertragsteil und lässt kein verwendbares elektronisches Antwortmittel angeben."
    context {formCheck with
      canSendToBusiness := .no
      readilyProvidesOrConfirmsName := .no
      readilyProvidesOrConfirmsContractOrPart := .no
      readilyProvidesOrConfirmsReplyMedium := .no}
    {activeUse with details.replyMedium := .unknown},
  report "SECOND-BUTTON-MISSING" "Nach Bereitstellung der Angaben ist der zweite Schritt als Übermittlungsweg nachweislich fehlend."
    context {formCheck with canTransmitDeclarationAndDetailsUsingConfirmation := .no, confirmationButton.wording := .different} notActive,
  report "ACTIVATED-BUT-DISPATCH-UNPROVEN" "Die Bestätigungsfunktion wurde aktiviert. Ein Absendungsbeleg fehlt."
    context formCheck activeUse {ordinaryNotice with dispatch := none},
  report "LATE-DISPATCH" "Die aufgezeichnete Absendung erfolgt erst nach Ablauf der Frist."
    context formCheck activeUse afterDeadline,
  report "CONFIRMATION-NOT-DURABLE" "Die Webseite zeigt eine Bestätigung, die keine unveränderte Wiedergabe erlaubt."
    context formCheck activeUse ordinaryNotice unusableACK,
  report "WRONG-TIMESTAMP" "In der Bestätigung erscheint eine andere Uhrzeit als beim erfassten Eingang."
    context formCheck activeUse ordinaryNotice {acknowledgement with entryDateAndTime := .found (tick 19 101)},
  report "DISPUTED-ACTIVATION-TIME" "Dieselbe Ereigniskennung benennt Betätigung und Absendung mit verschiedenen Zeiten."
    context formCheck disputedActivation,
  report "DISPUTED-FRISTBEGINN" "Ein separater Fristbeginn liegt nach den Falldaten vor dem gewöhnlichen Fristbeginn und vor dem Vertragsschluss."
    context {formCheck with observed := event "Kontrolle des behaupteten Fristlaufs vor Vertragsschluss" 3 400}
    activeUse ordinaryNotice acknowledgement conflictingWindow,
  report "DISPUTED-ENTRY-BEFORE-DISPATCH" "Die Akte nennt einen Empfang und seine Bestätigung vor dem belegten Versand derselben Erklärung."
    context formCheck activeUse ordinaryNotice conflictingEntry,
  report "ACKNOWLEDGEMENT-WRONG-CHANNEL" "Die Bestätigung wurde auf einem anderen Weg als dem ausdrücklich bestätigten elektronischen Weg versandt."
    context formCheck activeUse ordinaryNotice {acknowledgement with usedReplyMedium := .found "zweites-postfach@example.com"}
]⟩

end GermanLegalLean.BGB.ElectronicWithdrawalCases
