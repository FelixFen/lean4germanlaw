import GermanLegalLean.Statutes.BGB.PackageTravelTermination
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases

namespace GermanLegalLean.BGB.PackageTravelTerminationCases

open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick event rider openIssue)
open PackageTravelUnilateralChangesCases (expedition booking delivery)
open PackageTravelDefectsCases (hotelDue)
open PackageTravelCureCases (problem ordinaryRequest fixedPeriod replacements cannotOffer)
open PackageTravelTermination

def atExit := hotelDue + 2160
def terminates : Termination := ⟨problem,.expired ordinaryRequest fixedPeriod,
  ⟨rider.id,problem.id,tick atExit,.yes⟩,
  ⟨delivery "Kündigung der Pauschalreise K5" expedition.traveller rider.organiser (atExit - 60) atExit,.unknown⟩,
  .yes,.yes,.unknown⟩
def endByNotice : Closeout := .terminated terminates
def endBySubstitute : Closeout := .replacementWithoutTermination (.impossibleOffer cannotOffer) replacements
def tooEarly : Termination := {terminates with
  unresolved.observedAt := tick (hotelDue + 670)
  communication := ⟨delivery "Zu frühe Kündigung K6" expedition.traveller rider.organiser
    (hotelDue + 650) (hotelDue + 670),.unknown⟩}
def instantWithoutDeadline : Termination := {tooEarly with deadlineProcedure := .immediate (.found ordinaryRequest) .yes}
def madeBeforeButDeliveredAfterDeadline : Termination := {terminates with
  communication := ⟨delivery "Kündigung vor Fristende abgesandt" expedition.traveller rider.organiser
    (hotelDue + 650) atExit,.unknown⟩}
def needsClosingRoom : FinishingMeasure :=
  ⟨rider.id,endByNotice.reference,"Notwendige Unterkunft bis zur Abwicklung",.yes⟩
def completedService : PricePortion := ⟨rider.id,endByNotice.reference,"Reisepreisanteil des erfolgten Transfers",
  .found 9000,.found 9000,.yes,.yes,.alreadyRendered (event "Hinweg durchgeführt" (hotelDue - 60)) .yes⟩
def finishingService : PricePortion := {completedService with
  id := "Anteil für noch erforderliche Abschlussunterkunft"
  allocatedPriceCents := .found 10000
  originallyPaidCents := .found 10000
  disposition := .neededForFinishing needsClosingRoom}
def droppedService : PricePortion := {completedService with
  id := "Gebuchte und entfallene Leistung"
  allocatedPriceCents := .found 15000
  originallyPaidCents := .found 12000
  disposition := .discontinued .yes}
def excessivePortion : PricePortion := {droppedService with
  allocatedPriceCents := .found 70000
  originallyPaidCents := .found 66000}
def disputedFinishingService : PricePortion := {finishingService with
  disposition := .neededForFinishing {needsClosingRoom with necessaryToBringTheTripToAnEnd := .unknown}}
def replacementAbwicklung : PricePortion := {droppedService with closeout := endBySubstitute.reference}
def returnMeasure : FinishingMeasure :=
  ⟨rider.id,endByNotice.reference,"Notwendige Rückbeförderung",.yes⟩
def arrangements : ReturnArrangements := ⟨returnMeasure,expedition.traveller,.yes,
  .found (event "Veranstalter hat den Rückweg veranlasst" (atExit + 45)),.yes,.yes,.found "Bahn in gleichwertiger Klasse"⟩
def addedFare : AdditionalReturnCost := ⟨rider.id,endByNotice.reference,returnMeasure.id,
  "Mehrpreis für notwendigen Rücktransport",.found 3500,.yes⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 46000000

theorem substantial_impairment_requires_an_expired_cure_period_or_a_proved_no_period_route :
    (terminates.operative booking expedition).established ∧
    (tooEarly.operative booking expedition).established false ∧
    (instantWithoutDeadline.operative booking expedition).established ∧
    openIssue (madeBeforeButDeliveredAfterDeadline.operative booking expedition) ∧
    ({madeBeforeButDeliveredAfterDeadline with prematureIssueEffectiveOnLaterReceipt := .yes}.operative
      booking expedition).established ∧
    ({terminates with substantialImpairmentOfThePackage := .no}.operative booking expedition).established false ∧
    ({terminates with unresolved.notCuredByTheOrganiserThroughThatTime := .no}.operative booking expedition).established false ∧
    openIssue ({terminates with substantialImpairmentOfThePackage := .unknown}.operative booking expedition) := by decide

theorem price_is_retained_for_performed_and_necessary_completion_and_repaid_only_for_the_allocated_discontinued_part :
    (completedService.remainsOwed endByNotice booking expedition).established ∧
    (finishingService.remainsOwed endByNotice booking expedition).established ∧
    (finishingService.reductionAndDamageRightsPreserved endByNotice booking expedition).established ∧
    (finishingService.priceLost endByNotice booking expedition).established false ∧
    openIssue (disputedFinishingService.priceLost endByNotice booking expedition) ∧
    (droppedService.remainsOwed endByNotice booking expedition).established false ∧
    (droppedService.priceLost endByNotice booking expedition).established ∧
    droppedService.refundCents endByNotice booking expedition = some 12000 ∧
    ({droppedService with originallyPaidCents := .found 0}.refundOwed endByNotice booking expedition).established false ∧
    openIssue ({droppedService with originallyPaidCents := .unknown}.refundOwed endByNotice booking expedition) := by decide

theorem replacement_failure_uses_closeout_consequences_without_a_fabricated_termination :
    (endBySubstitute.effective booking expedition).established ∧
    replacementAbwicklung.refundCents endBySubstitute booking expedition = some 12000 ∧
    (droppedService.refundOwed endBySubstitute booking expedition).established false := by decide

theorem priced_discontinued_share_cannot_exceed_recorded_total_and_loss_can_exist_without_price_amount :
    booking.priceValue = some 58000 ∧
    (excessivePortion.refundOwed endByNotice booking expedition).gaps.any (·.evidence == .disputed) ∧
    excessivePortion.refundCents endByNotice booking expedition = none ∧
    ({droppedService with allocatedPriceCents := .unknown}.priceLost endByNotice booking expedition).established ∧
    openIssue ({droppedService with allocatedPriceCents := .unknown}.refundOwed endByNotice booking expedition) := by decide

theorem ending_the_trip_requires_separate_closeout_transport_timing_quality_and_additional_costs :
    (needsClosingRoom.owed endByNotice booking expedition).established ∧
    (arrangements.owed endByNotice booking expedition).established ∧
    (arrangements.prompt endByNotice booking expedition).established ∧
    (arrangements.equivalent endByNotice booking expedition).established ∧
    openIssue ({arrangements with arranged := .unknown}.equivalent endByNotice booking expedition) ∧
    openIssue ({arrangements with identifiedMeansForThisArrangement := .unknown}.equivalent endByNotice booking expedition) ∧
    ({arrangements with arrangedWithoutUndueDelay := .no}.equivalent endByNotice booking expedition).established ∧
    ({arrangements with arrangedWithoutUndueDelay := .no}.prompt endByNotice booking expedition).established false ∧
    ({arrangements with meansEquivalentToWhatWasAgreed := .no}.equivalent endByNotice booking expedition).established false ∧
    ({arrangements with transportOfThisPersonIncludedInTheContract := .no}.owed endByNotice booking expedition).established false ∧
    (addedFare.organiserBears arrangements endByNotice booking expedition).established ∧
    ({addedFare with incurredDueToTheNecessaryReturnOfThisTraveller := .no}.organiserBears
      arrangements endByNotice booking expedition).established false := by decide

private def terminationCase (id description : String) (z : Termination) : PackageCase :=
  caseFor expedition id description [
    finding expedition "traveller-terminated-because-of-substantial-defect" [rightSource,periodSource,noPeriodSource]
      "Nach angemessener Frist oder anerkannter Ausnahme hat die Reisende wegen des erheblichen Mangels wirksam gekündigt."
      (z.operative booking expedition)]

private def settlementCase (id description : String) (p : PricePortion) (c : Closeout) : PackageCase :=
  caseFor expedition id description [
    finding expedition "agreed-price-remains-for-this-portion" [retainedSource]
      "Der Preisanteil für die bereits erbrachte oder zur Beendigung erforderliche Leistung bleibt bestehen."
      (p.remainsOwed c booking expedition),
    finding expedition "reduction-and-damage-rights-remain-separate" [reservedSource]
      "Rechte auf Minderung, Schadensersatz oder Ersatz vergeblicher Aufwendungen bleiben insoweit unberührt."
      (p.reductionAndDamageRightsPreserved c booking expedition),
    finding expedition "price-lost-for-discontinued-service" [lostSource]
      "Der Preisanspruch entfällt für die nicht mehr zu erbringende Leistung." (p.priceLost c booking expedition),
    finding expedition "repaid-extent-of-discontinued-service-payment" [refundSource]
      ((p.refundCents c booking expedition).elim "Belegte Vorauszahlung für die entfallene Leistung ist zu erstatten."
        (fun cents => s!"Für die entfallene Leistung sind {cents} Cent zu erstatten."))
      (p.refundOwed c booking expedition)]

private def returnCase (id description : String) (r : ReturnArrangements) (extra : AdditionalReturnCost := addedFare) :
    PackageCase := caseFor expedition id description [
  finding expedition "necessary-closeout-measure-owed" [measuresSource]
    "Der Veranstalter schuldet infolge der Beendigung eine notwendige Abschlussmaßnahme."
    (needsClosingRoom.owed endByNotice booking expedition),
  finding expedition "organiser-owes-and-promptly-arranges-return" [returnSource]
    "Die erforderliche Rückbeförderung wird rechtlich unverzüglich veranlasst." (r.prompt endByNotice booking expedition),
  finding expedition "return-transport-equivalent" [equivalentSource]
    "Für die Rückbeförderung wird ein gleichwertiges Beförderungsmittel eingesetzt." (r.equivalent endByNotice booking expedition),
  finding expedition "additional-return-fare-borne-by-organiser" [additionalSource]
    "Der Veranstalter trägt die konkret durch die Rückbeförderung verursachten Mehrkosten."
    (extra.organiserBears r endByNotice booking expedition)]

def cases : List PackageCase := [
  terminationCase "651l-ERHEBLICHER-MANGEL-FRIST-ABGELAUFEN" "Der erheblich beeinträchtigte Reisevertrag wird nach Ablauf der angemessenen Abhilfefrist gekündigt." terminates,
  terminationCase "651l-KUENDIGUNG-VOR-FRISTENDE" "Der Mangel ist erheblich. Die ohne Ausnahmetatbestand verlangte Abhilfefrist ist noch nicht abgelaufen." tooEarly,
  terminationCase "651l-SOFORTIGE-ABHILFE-KEINE-FRIST" "Konkrete sofortige Abhilfe war erforderlich. Das Abhilfeverlangen ging dem Veranstalter schon zu." instantWithoutDeadline,
  terminationCase "651l-ABGABE-VOR-FRIST-ZUGANG-DANACH" "Die Kündigung wird vor Fristablauf abgegeben und geht danach zu. Die Behandlung der früher abgegebenen Erklärung bleibt offen."
    madeBeforeButDeliveredAfterDeadline,
  terminationCase "651l-ERHEBLICHE-BEEINTRAECHTIGUNG-OFFEN" "Die Akte belegt einen Reisemangel. Seine Auswirkung auf die gesamte Pauschalreise bleibt offen."
    {terminates with substantialImpairmentOfThePackage := .unknown},
  settlementCase "651l-ERBRACHTE-LEISTUNG-PREIS-BLEIBT" "Der der bereits erbrachten Leistung zugeordnete vereinbarte Preisanteil bleibt erhalten." completedService endByNotice,
  settlementCase "651l-ABSCHLUSSLEISTUNG-PREIS-BLEIBT" "Eine zur Beendigung noch erforderliche Leistung bleibt Bestandteil des vereinbarten Reisepreises." finishingService endByNotice,
  settlementCase "651l-ENTFALLENE-LEISTUNG-ANTEILIG-ERSTATTEN" "Die Leistung entfällt. Der Reisende hat 120 Euro auf diese Position gezahlt." droppedService endByNotice,
  settlementCase "651l-WIDERSPRUCH-PREISANTEIL-GESAMTPREIS" "Bei 580 Euro Gesamtpreis ist ein berechneter Anteil von 700 Euro widersprüchlich. Der bezifferte Erstattungsbefund bleibt offen." excessivePortion endByNotice,
  settlementCase "651l-ERSATZ-UNMOEGLICH-OHNE-KUENDIGUNG" "Abwicklungsfolgen werden durch die nach § 651k bestätigte fehlende Ersatzmöglichkeit ausgelöst."
    replacementAbwicklung endBySubstitute,
  returnCase "651l-RUECKBEFOERDERUNG-UND-MEHRKOSTEN" "Nach dem Vertragsende wird unverzüglich eine gleichwertige Rückbeförderung organisiert. Sie verursacht konkrete Mehrkosten." arrangements,
  returnCase "651l-RUECKBEFOERDERUNG-NICHT-UNVERZUEGLICH" "Die Rückbeförderung war erforderlich und gleichwertig. Rechtliche Unverzüglichkeit ist widerlegt."
    {arrangements with arrangedWithoutUndueDelay := .no},
  returnCase "651l-KEINE-RUECKBEFOERDERUNG-BELEGT" "Die Pflicht steht fest. Eine konkrete Rückbeförderung mit dem als gleichwertig bezeichneten Mittel ist noch nicht belegt."
    {arrangements with arranged := .unknown},
  returnCase "651l-KEINE-VERTRAGLICHE-BEFOERDERUNG" "Eine allgemeine Abschlussmaßnahme bleibt notwendig. Ursprünglich war keine Beförderung der Person geschuldet."
    {arrangements with transportOfThisPersonIncludedInTheContract := .no}]

def package : Package := ⟨"package-travel-termination","Kündigung wegen Reisemangels nach § 651l BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelTerminationCases
