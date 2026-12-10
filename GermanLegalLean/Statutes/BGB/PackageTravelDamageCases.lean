import GermanLegalLean.Statutes.BGB.PackageTravelDamages
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases

namespace GermanLegalLean.BGB.PackageTravelDamageCases

open PackageTravelDefectNotification
open PackageTravelDamages (Grounds ThirdPartyFault ExtraordinaryCause Loss VacationTime Claim PaymentProof AnticipatoryEffect)
open PackageTravelContractCases (tick event rider standard limits openIssue)
open PackageTravelUnilateralChangesCases (expedition booking delivery day)
open PackageTravelDefectsCases (hotelDue absentTransport)
open PackageTravelCureCases (problem)

private def defect := DefectRef.ofCase booking problem
private def afterArrival (delay : Nat) : Tick := tick (hotelDue + delay)
private def observed (label : String) (delay : Nat) := event label (hotelDue + delay)
private def inaccessibleDay : AffectedPart := ⟨defect,"Unterkunftsteil während des ersten Abends",afterArrival 1800,afterArrival 7200⟩
private def otherPart : AffectedPart := {inaccessibleDay with
  component := "Unterkunftsteil am nächsten Abend"
  firstAffectedAt := afterArrival (day + 1800)
  lastAffectedAt := afterArrival (day + 7200) }
private def window : ReportingWindow := ⟨defect,observed "Kenntnis des fehlenden Zugangs" 60,.yes,.found (afterArrival 600),.yes⟩

private def notify (nm recipient : String) (issued received : Nat) (vicarious : Evidence := .unknown) : ReportedDefect :=
  ⟨defect,⟨delivery nm expedition.traveller recipient (hotelDue + issued) (hotelDue + received),vicarious⟩,.yes,.unknown⟩

private def early := notify "Mängelanzeige M3/1" rider.organiser 180 220
private def throughBroker := notify "Mängelanzeige M3/2" "Befugte Vermittlungsstelle" 190 230 .yes
private def late := notify "Mängelanzeige M3/3" rider.organiser 790 850
private def empty : NoticeHistory := ⟨defect,[],.found expedition.asOf,.yes⟩
private def timely : NoticeHistory := {empty with reported := [early]}
private def noCompleteFile := {empty with exhaustiveForCompetingTimelyNotices := .unknown}
private def cause : CureCausation := ⟨inaccessibleDay,.yes,.yes,.yes⟩
private def fault : Exclusion := ⟨window,empty,.yes,cause⟩
private def properlyReported : Exclusion := {fault with history := timely,culpablyFailedToNotifyInTime := .no}
private def impossibleCure : Exclusion :=
  {fault with history := noCompleteFile,prevention := ⟨inaccessibleDay,.no,.no,.yes⟩}
private def partlyPrevented : Exclusion := {fault with prevention.assessmentCoversAllOfThisSeparatePart := .no}
private def mixedPeriod : AffectedPart := {inaccessibleDay with
  component := "Abschnitt über den Anzeigeanlass hinweg"
  firstAffectedAt := afterArrival 30}
private def beforeReportingDuty : AffectedPart := {mixedPeriod with
  component := "Abschnitt vor dem Anzeigeanlass"
  lastAffectedAt := afterArrival 59}
private def twoReceipts := {empty with reported := [early,notify early.notice.act.issued.name rider.organiser 180 240]}

private def noExceptions : Grounds := ⟨defect,.no,[],.yes,[],.yes⟩
private def normal : PackageTravelDamages.Case := ⟨booking,expedition,problem,noExceptions,.found properlyReported,.unknown⟩
private def renounced := {normal with failureToNotify := .found fault}
private def historicalBooking (atTime : Tick) : PackageTravelChangeEvidence.Booking :=
  ⟨.ordinary {rider with concluded.atTime := atTime} standard limits,{}⟩
private def preceding : AvoidanceGrounds.Moment := ⟨date("2018-06-30"),0⟩
private def effective : AvoidanceGrounds.Moment := ⟨date("2018-07-01"),0⟩
private def oldBooking := historicalBooking (preceding.tick?.getD 0)
private def firstDayBooking := historicalBooking (effective.tick?.getD 0)

private def outsideActor : ThirdPartyFault :=
  ⟨defect,"Unbeteiligter Dritter A40",observed "Ereignis des Dritten" 0,.no,.no,.yes,.no,.yes⟩
private def underPrecautions : ExtraordinaryCause :=
  ⟨defect,⟨booking.contractId,booking.organiser,observed "Außergewöhnlicher Umstand U3" 0,.yes,.yes⟩,.yes⟩
private def fromThird (a : ThirdPartyFault) : PackageTravelDamages.Case :=
  {normal with grounds.thirdParties := [a]}
private def suddenly := {normal with grounds.extraordinaryEvents := [underPrecautions]}

private def cost : Loss :=
  ⟨inaccessibleDay,observed "Zusätzliche zugängliche Leistung gekauft" 1900,.yes,.yes,.yes,.found 13500,.yes⟩
private def vacation : VacationTime :=
  ⟨inaccessibleDay,.no,.yes,.yes,.yes,.found 20000,.yes,"Entschädigung für Urlaubszeit U33"⟩
private def payment : PaymentProof :=
  ⟨inaccessibleDay,observed "Beginn unverzüglicher Ersatzpflicht" 2100,.yes,
    .found (afterArrival (day + 2100)),.yes,.found (some (observed "Ersatzleistung erhalten" 3500)),.yes,.ordinaryLoss,cost.injury.name⟩
private def vacationPayment : PaymentProof := {payment with claimKind := .vacationTime,claimId := vacation.claimId}
private def otherLossSamePeriod : Loss := {cost with
  injury := observed "Gesonderte Taxikosten im selben Zeitraum" 1940
  determinedAmount := .found 1600}
private def laterOccurrence := {underPrecautions with
  circumstance.circumstance := observed outsideActor.incident.name 60}
private def inconsistentSource := {normal with
  grounds.thirdParties := [outsideActor]
  grounds.extraordinaryEvents := [laterOccurrence]}

private def missedCoach := {problem with assessment := absentTransport}
private def missedCoachRef := DefectRef.ofCase booking missedCoach
private def beforeScheduledService : AffectedPart :=
  ⟨missedCoachRef,"Vorgezogener Kosten- oder Urlaubsteil für den Bus",tick (hotelDue - 600),tick (hotelDue - 60)⟩
private def earlyCost : Loss := {cost with
  part := beforeScheduledService
  injury := event "Kosten vor der Fälligkeit des Busses" (hotelDue - 400)}
private def earlyVacation := {vacation with part := beforeScheduledService}
private def earlyNoticeFile : Exclusion := {fault with
  window.defect := missedCoachRef
  history.defect := missedCoachRef
  prevention.part := beforeScheduledService
  culpablyFailedToNotifyInTime := .no}
private def withLateDefect : PackageTravelDamages.Case := {normal with
  defect := missedCoach
  grounds.defect := missedCoachRef
  failureToNotify := .found earlyNoticeFile
  anticipatedDefect := .found none}
private def definiteAdvanceCancellation : AnticipatoryEffect :=
  ⟨beforeScheduledService,event "Unwiderruflich erklärte Absage des Busses" (hotelDue - 1000),
    "Fallweise unterstellte rechtliche Vorwirkung im Rahmen von § 651n BGB",.yes⟩
private def withAdvanceEffect : PackageTravelDamages.Case :=
  {withLateDefect with anticipatedDefect := .found (some definiteAdvanceCancellation)}
private def beforeAgreement : AffectedPart :=
  {beforeScheduledService with firstAffectedAt := tick 50,lastAffectedAt := tick 120}
private def wronglyAnticipated : AnticipatoryEffect := {definiteAdvanceCancellation with
  part := beforeAgreement
  definitiveEvent := event "Ausfall vor Reiseabschluss" 30}
private def withPreContractEvent : PackageTravelDamages.Case :=
  {withLateDefect with anticipatedDefect := .found (some wronglyAnticipated)}
private def preContractCost : Loss := {earlyCost with
  part := beforeAgreement
  injury := event "Als Reisemangelfolge geltend gemachte Kosten vor dem Vertrag" 60}
private def lateThirdParty := fromThird {outsideActor with incident := observed "Spätes Drittereignis" 3000}
private def lateCircumstances := {normal with grounds.extraordinaryEvents :=
  [{underPrecautions with circumstance.circumstance := observed "Später unbeherrschbarer Umstand" 3000}]}
private def subsequentLoss : Loss := {cost with
  part := otherPart
  injury := observed "Zusatzkosten erst am nächsten Abend" (day + 1900)}

set_option maxRecDepth 18000
set_option maxHeartbeats 40000000

theorem reporting_is_due_and_actual_receipt_by_organiser_or_authorised_mediator_can_be_prompt :
    (window.duty problem booking expedition).established ∧
    (early.prompt window problem booking expedition).established ∧
    (throughBroker.prompt window problem booking expedition).established ∧
    (late.prompt window problem booking expedition).established false ∧
    openIssue ({throughBroker with notice.receiptByMediatorEstablishedUnder651vFour := .unknown}.prompt
      window problem booking expedition) ∧
    openIssue ({window with deadlineLegallyReflectsWithoutUndueDelay := .unknown}.withDeadline
      problem booking expedition (fun _ => .top)) ∧
    (window.duty problem oldBooking expedition).established false ∧
    (window.duty problem firstDayBooking expedition).established :=
  by decide +kernel

theorem causal_culpable_omission_excludes_each_named_right_only_for_its_affected_part :
    (fault.excludesReduction inaccessibleDay problem booking expedition).established ∧
    (fault.excludesDamages inaccessibleDay problem booking expedition).established ∧
    openIssue (fault.excludesDamages otherPart problem booking expedition) ∧
    ({fault with culpablyFailedToNotifyInTime := .no}.excludesDamages inaccessibleDay problem booking expedition).established false ∧
    (properlyReported.excludesReduction inaccessibleDay problem booking expedition).established false ∧
    (impossibleCure.excludesDamages inaccessibleDay problem booking expedition).established false ∧
    openIssue (partlyPrevented.excludesDamages inaccessibleDay problem booking expedition) ∧
    openIssue ({fault with prevention.part := mixedPeriod}.excludesDamages mixedPeriod problem booking expedition) ∧
    ({fault with prevention.part := beforeReportingDuty}.excludesDamages beforeReportingDuty problem booking expedition).established false ∧
    openIssue ({fault with history := noCompleteFile}.excludesDamages inaccessibleDay problem booking expedition) ∧
    ((twoReceipts.promptNotice window problem booking expedition).gaps.any (·.evidence == .disputed)) :=
  by decide +kernel

theorem proven_causal_loss_may_be_compensated_and_notice_bar_does_not_follow_from_missing_files :
    (cost.owed normal).established ∧
    (cost.amount normal).2 = some 13500 ∧
    (cost.withoutPrejudice normal).established ∧
    (cost.owed renounced).established false ∧
    openIssue (cost.owed {normal with failureToNotify := .found {fault with history := noCompleteFile}}) ∧
    (cost.owed {normal with failureToNotify := .found impossibleCure}).established ∧
    ({cost with damageLegallyCausedByThisDefect := .no}.owed normal).established false ∧
    ({cost with determinedAmount := .unknown}.owed normal).established ∧
    ({cost with determinedAmount := .unknown}.amount normal).2 = none :=
  by decide +kernel

theorem exclusions_distinguish_traveller_fault_independent_third_party_and_unavoidable_events :
    (cost.owed {normal with grounds.travellerFaultInTheStatutorySense := .yes}).established false ∧
    (outsideActor.excludes problem booking expedition).established ∧
    (cost.owed (fromThird outsideActor)).established false ∧
    (cost.owed (fromThird {outsideActor with foreseeableToThisOrganiser := .yes,avoidableByThisOrganiser := .no})).established false ∧
    (cost.owed (fromThird {outsideActor with foreseeableToThisOrganiser := .yes,avoidableByThisOrganiser := .yes})).established ∧
    (cost.owed (fromThird {outsideActor with actorIsSupplier := .yes})).established ∧
    (cost.owed (fromThird {outsideActor with actorOtherwiseParticipatesInThePackageServices := .yes})).established ∧
    (underPrecautions.excludes problem booking expedition).established ∧
    (cost.owed suddenly).established false ∧
    (cost.owed {suddenly with grounds.extraordinaryEvents :=
      [{underPrecautions with circumstance.effectsUnavoidableEvenWithAllReasonablePrecautions := .no}]}).established ∧
    (cost.owed {normal with booking := oldBooking}).established false ∧
    (cost.owed {normal with booking := firstDayBooking}).established ∧
    (cost.owed inconsistentSource).gaps.any (·.evidence == .disputed) ∧
    openIssue (cost.owed {normal with grounds.thirdPartyFileExhaustive := .unknown}) :=
  by decide +kernel

theorem wasted_time_requires_frustration_or_significant_impairment_and_causal_loss_of_time :
    (vacation.amount normal).2 = some 20000 ∧
    ({vacation with packageFrustrated := .yes,packageSignificantlyImpaired := .unknown}.owed normal).established ∧
    ({vacation with packageSignificantlyImpaired := .no}.owed normal).established false ∧
    ({vacation with vacationTimeWastedDueToTheFrustrationOrImpairment := .no}.owed normal).established false ∧
    (vacation.owed renounced).established false ∧
    (vacation.owed suddenly).established false ∧
    openIssue ({vacation with packageSignificantlyImpaired := .unknown}.owed normal) ∧
    ({vacation with assessedEquitableAmount := .unknown}.owed normal).established :=
  by decide +kernel

theorem timely_payment_evaluates_the_assessed_cutoff_after_the_compensation_obligation :
    (Claim.promptlyOwed normal (.loss cost)).established ∧
    (payment.timely (.loss cost) normal).established ∧
    (otherLossSamePeriod.owed normal).established ∧
    openIssue (payment.timely (.loss otherLossSamePeriod) normal) ∧
    openIssue (payment.timely (.vacation vacation) normal) ∧
    (vacationPayment.timely (.vacation vacation) normal).established ∧
    (payment.timely (.loss cost) renounced).established false ∧
    ({payment with receipt := .found (some (observed "Verspätete Leistung" (2 * day)))}.timely
      (.loss cost) normal).established false ∧
    ({payment with receipt := .found none}.timely (.loss cost) normal).established false ∧
    openIssue ({payment with receipt := .unknown}.timely (.loss cost) normal) ∧
    openIssue ({payment with assessmentOfEndAppliesToThisPayment := .unknown}.timely (.loss cost) normal) :=
  by decide +kernel

theorem causal_timing_needs_a_defect_before_loss_or_a_bound_anticipatory_effect :
    (missedCoach.established booking {expedition with asOf := earlyCost.injury.atTime}).established false ∧
    (earlyCost.owed withLateDefect).established false ∧
    (earlyVacation.owed withLateDefect).established false ∧
    openIssue (earlyCost.owed {withLateDefect with anticipatedDefect := .unknown}) ∧
    (earlyCost.owed withAdvanceEffect).established ∧
    (earlyVacation.owed withAdvanceEffect).established ∧
    (preContractCost.owed withPreContractEvent).established false ∧
    (cost.owed lateThirdParty).established ∧
    (subsequentLoss.owed lateThirdParty).established false ∧
    (cost.owed lateCircumstances).established ∧
    (subsequentLoss.owed lateCircumstances).established false := by decide +kernel

private def finding (p : AffectedPart) (id source effect : String) (g : Guard) (amount : Option Nat := none) :
    Branch String :=
  ⟨id,[source],p.defect.contract ++ " / " ++ p.component,
    effect ++ (amount.map (fun a => s!" Bezifferter Betrag {a} Cent.")).getD "",g,none⟩

private def reportCase (id description : String) (p : AffectedPart) (x : Exclusion) : PackageCase :=
  ⟨"651o-" ++ id,description,[
    finding p "duty-to-report" reportSource "Für den konkreten Reisemangel muss bei dem belegten Anlass unverzüglich Anzeige erstattet werden."
      (x.window.duty problem booking expedition),
    finding p "prompt-notice-observed" reportSource "Eine qualifizierte Anzeige ist innerhalb der einzelfallbezogen bestimmten Grenze zugegangen."
      (x.history.promptNotice x.window problem booking expedition),
    finding p "culpable-omission-prevents-cure" omittedSource "Mangels schuldhaft unterlassener Anzeige konnte der Veranstalter nicht für den bezeichneten Teil Abhilfe schaffen."
      (x.ground p problem booking expedition),
    finding p "reduction-excluded-for-part" reductionSource "Die Minderungsrechte fallen für den konkret betroffenen Teil weg."
      (x.excludesReduction p problem booking expedition),
    finding p "damages-excluded-for-part" damagesSource "Schadensersatz nach § 651n ist für den konkret betroffenen Teil ausgeschlossen."
      (x.excludesDamages p problem booking expedition)
  ],some expedition.asOf,[],[]⟩

private def lossCase (id description : String) (l : Loss) (c : PackageTravelDamages.Case) (p : PaymentProof) :
    PackageCase :=
  let ref := l.part
  let a := Claim.loss l
  let (valuation,amount) := l.amount c
  ⟨"651n-" ++ id,description,[
    finding ref "traveller-caused-defect" PackageTravelDamages.travellerSource "Der Reisende hat den Mangel im gesetzlichen Sinne verschuldet."
      (c.grounds.traveller c.defect c.booking c.trip),
    finding ref "independent-third-party-caused-defect" PackageTravelDamages.thirdPartySource "Eine unbeteiligte dritte Person hat den Mangel verschuldet. Für den Veranstalter war er nicht vorhersehbar oder nicht vermeidbar."
      (c.grounds.thirdParty c.defect c.booking c.trip l.injury.atTime),
    finding ref "extraordinary-event-caused-defect" PackageTravelDamages.circumstancesSource "Unvermeidbare außergewöhnliche Umstände haben den konkreten Mangel verursacht."
      (c.grounds.extraordinary c.defect c.booking c.trip l.injury.atTime),
    finding ref "damage-right-available-alongside-other-remedies" PackageTravelDamages.damagesSource "Minderung und Kündigung sind als solche keine Ausschlussgründe."
      (l.withoutPrejudice c),
    finding ref "damage-compensable" PackageTravelDamages.damagesSource "Ersatz des konkret verursachten Schadens kann von dem Veranstalter verlangt werden."
      (l.owed c),
    finding ref "compensable-amount-determined" PackageTravelDamages.damagesSource "Die Höhe des konkret ersatzfähigen Schadens ist rechtlich bestimmt."
      valuation amount,
    finding ref "damages-due-without-undue-delay" PackageTravelDamages.paymentSource "Der Veranstalter hat den geschuldeten Ersatz unverzüglich zu leisten."
      (a.promptlyOwed c),
    finding ref "performance-timely" PackageTravelDamages.paymentSource "Die geschuldete Ersatzleistung ist innerhalb der belegten rechtlich maßgeblichen Zeit zugegangen."
      (p.timely a c)
  ],some c.trip.asOf,[],[]⟩

private def vacationCase (id description : String) (v : VacationTime) (c : PackageTravelDamages.Case) : PackageCase :=
  let (qualified,cents) := v.amount c
  ⟨"651n-" ++ id,description,[
    finding v.part "wasted-vacation-time-compensation" PackageTravelDamages.vacationSource "Der Reisende kann für die nutzlos aufgewendete Urlaubszeit angemessene Geldentschädigung verlangen."
      (v.owed c),
    finding v.part "assessed-equitable-compensation" PackageTravelDamages.vacationSource "Die Höhe der angemessenen Entschädigung ist für diesen Urlaubsteil rechtlich bewertet."
      qualified cents],some c.trip.asOf,[],[]⟩

private def vacationPaymentCase (id description : String) (record : PaymentProof) : PackageCase :=
  let exhibit := vacationCase id description vacation normal
  {exhibit with findings := exhibit.findings ++ [
    finding vacation.part "vacation-payment-timely" PackageTravelDamages.paymentSource
      "Die Urlaubszeitentschädigung ist als eigene Anspruchsposition nachweislich rechtzeitig geleistet."
      (record.timely (.vacation vacation) normal)]}

def package : Package := ⟨"package-travel-damages-and-notification",
  "Schadensersatz, nutzlose Urlaubszeit und Mängelanzeige nach §§ 651n–651o BGB",[
    reportCase "TIMELY" "Die Reisende meldet den fehlenden Zugang rechtzeitig dem Veranstalter. § 651o schließt die Rechte nicht aus."
      inaccessibleDay properlyReported,
    reportCase "MEDIATOR" "Die rechtzeitige Anzeige geht an den dafür gesetzlich bevollmächtigten Reisevermittler."
      inaccessibleDay {properlyReported with history.reported := [throughBroker]},
    reportCase "MEDIATOR-ROLE-OPEN" "Ob die empfangende Stelle für Mängelanzeigen bevollmächtigt ist, bleibt offen."
      inaccessibleDay {fault with history.reported := [{throughBroker with notice.receiptByMediatorEstablishedUnder651vFour := .unknown}]},
    reportCase "NO-NOTICE" "Die Anzeige wurde schuldhaft unterlassen. Gerade dadurch konnte der Veranstalter den konkret bezeichneten Unterkunftsteil nicht beheben."
      inaccessibleDay fault,
    reportCase "UNRELATED-PART" "Die Feststellungen zur versäumten Abhilfe betreffen den ersten Abend. Für den anderen belegten Abschnitt bleiben die Voraussetzungen offen."
      otherPart fault,
    reportCase "PREVENTION-COVERS-ONLY-PART" "Die beurteilte Abhilfemöglichkeit erfasst nur einen Abschnitt der geltend gemachten Position. Ihre rechtliche Aufteilung bleibt offen."
      inaccessibleDay partlyPrevented,
    reportCase "PERIOD-SPANS-REPORTING-TRIGGER" "Der angegebene Anspruchsteil umfasst Zeiten vor und nach dem festgestellten Beginn der Anzeigepflicht."
      mixedPeriod {fault with prevention.part := mixedPeriod},
    reportCase "LATE" "Die dokumentierte Anzeige geht erst nach der für diese Reise konkret geprüften Zeitgrenze zu."
      inaccessibleDay {fault with history.reported := [late]},
    reportCase "TIMELINESS-OPEN" "Eine rechtlich bestimmte Grenze der unverzüglichen Unterrichtung bleibt in der Fallakte offen."
      inaccessibleDay {fault with window.deadlineLegallyReflectsWithoutUndueDelay := .unknown},
    reportCase "NO-FAULT" "Das konkrete Unterlassen ist dem Reisenden nach ausdrücklicher Prüfung nicht als Verschulden zurechenbar."
      inaccessibleDay {fault with culpablyFailedToNotifyInTime := .no},
    reportCase "CURE-IMPOSSIBLE-WITHOUT-NOTICE" "Auch bei rechtzeitiger Meldung hätte der Veranstalter für den betrachteten Abschnitt keine Möglichkeit zur Abhilfe gehabt."
      inaccessibleDay impossibleCure,
    reportCase "INCOMPLETE-NOTICE-RECORD" "Das Fehlen einer rechtzeitig zugegangenen Meldung ist nach der unvollständigen Akte offen."
      inaccessibleDay {fault with history := noCompleteFile},
    reportCase "CONFLICTING-RECEIPT-DATES" "Zwei positive Zugangsbelege für dieselbe Anzeige bei demselben Empfänger geben verschiedene Zeiten an."
      inaccessibleDay {fault with history := twoReceipts},
    lossCase "EXTRA-COSTS" "Für die fehlende geschuldete barrierefreie Unterkunft ist die Reisende nachweislich mit 135 Euro ersatzfähigen Zusatzkosten belastet. Sie hat den Mangel wirksam angezeigt."
      cost normal payment,
    lossCase "TRAVELLER-FAULT" "Der fehlende Zugang wurde im gesetzlichen Sinne von der Reisenden selbst verschuldet."
      cost {normal with grounds.travellerFaultInTheStatutorySense := .yes} payment,
    lossCase "INDEPENDENT-THIRD-PARTY" "Ein nicht an den Leistungen beteiligter Dritter verschuldet den Mangel. Für den Veranstalter war er nicht vorhersehbar."
      cost (fromThird outsideActor) payment,
    lossCase "FORESEEABLE-BUT-UNAVOIDABLE" "Der vom unbeteiligten Dritten verschuldete Mangel war für den Veranstalter vorhersehbar, ließ sich für ihn aber nachweislich nicht vermeiden."
      cost (fromThird {outsideActor with foreseeableToThisOrganiser := .yes,avoidableByThisOrganiser := .no}) payment,
    lossCase "AVOIDABLE-AND-FORESEEABLE" "Der vom unbeteiligten Dritten verschuldete Mangel war vorhersehbar und vermeidbar."
      cost (fromThird {outsideActor with foreseeableToThisOrganiser := .yes,avoidableByThisOrganiser := .yes}) payment,
    lossCase "SUPPLIER-FAULT" "Der vermeintliche unabhängige Dritte war der nachgewiesene Vertragspartner für die Unterkunft."
      cost (fromThird {outsideActor with actorIsSupplier := .yes}) payment,
    lossCase "PARTICIPATING-THIRD-PARTY" "Der Verursacher war kein unmittelbarer eigener Lieferant, wirkte aber an dieser vertraglichen Reiseleistung mit."
      cost (fromThird {outsideActor with actorOtherwiseParticipatesInThePackageServices := .yes}) payment,
    lossCase "EXTRAORDINARY-CAUSE" "Ein konkret verursachendes Ereignis liegt außerhalb der Kontrolle des Veranstalters. Seine Folgen waren trotz zumutbarer Vorkehrungen unvermeidbar."
      cost suddenly payment,
    lossCase "AVOIDABLE-CIRCUMSTANCE" "Die Folgen des benannten Ereignisses hätten sich mit zumutbaren Vorkehrungen vermeiden lassen."
      cost {suddenly with grounds.extraordinaryEvents :=
        [{underPrecautions with circumstance.effectsUnavoidableEvenWithAllReasonablePrecautions := .no}]} payment,
    lossCase "OLD-BOOKING" "Der Reisevertrag wurde am 30. Juni 2018 geschlossen. Die Vorschriften dieses Pakets gelten für den bezeichneten Vertrag zeitlich nicht."
      cost {normal with booking := oldBooking} payment,
    lossCase "FIRST-DAY-BOOKING" "Der Vertrag wurde am Stichtag des 1. Juli 2018 geschlossen. Bei sonst gleichen Fallannahmen ist die heutige Vorschrift anwendbar."
      cost {normal with booking := firstDayBooking} payment,
    lossCase "CAUSE-DATES-DISPUTED" "Für Drittereignis und die behauptete außergewöhnliche Ursache wird dieselbe Ereigniskennung mit verschiedenen Zeiten verwendet."
      cost inconsistentSource payment,
    lossCase "NO-CAUSATION" "Der Reisemangel ist festgestellt. Die Zusatzkosten sind nicht dadurch verursacht."
      {cost with damageLegallyCausedByThisDefect := .no} normal payment,
    lossCase "LOSS-BEFORE-PERFORMANCE-DUE" "Die Kosten entstanden vor Fälligkeit der geschuldeten Busleistung. Eine frühere rechtlich erhebliche Vereitelung ist ausgeschlossen."
      earlyCost withLateDefect payment,
    lossCase "LOSS-WITH-LEGALLY-ASSESSED-ADVANCE-EFFECT" "Die Fallakte setzt eine gesondert rechtlich bestätigte Wirkung der endgültigen Absage des Busses vor Fälligkeit voraus."
      earlyCost withAdvanceEffect payment,
    lossCase "LOSS-BEFORE-CONTRACT-CONCLUSION" "Ausfall und geltend gemachte Kosten liegen vor Abschluss des angeblich betroffenen Reisevertrags."
      preContractCost withPreContractEvent payment,
    lossCase "THIRD-PARTY-ONLY-LATER" "Das verursachende Drittereignis liegt zeitlich nach der betrachteten Schadensposition."
      cost lateThirdParty payment,
    lossCase "THIRD-PARTY-BEFORE-LATER-LOSS" "Bei der Kostenposition am nächsten Abend hat das zwischenzeitliche Drittereignis bereits stattgefunden."
      subsequentLoss lateThirdParty payment,
    lossCase "AMOUNT-STILL-OPEN" "Grund und Ursächlichkeit des Schadens sind belegt. Der konkrete Betrag ist noch nicht festgestellt."
      {cost with determinedAmount := .unknown} normal payment,
    lossCase "NOTICE-BAR" "Die schuldhafte unterlassene Anzeige verhinderte die Abhilfe für denselben Schadensausschnitt."
      cost renounced payment,
    lossCase "NOTICE-NOT-DECISIVE" "Eine Abhilfe zugunsten des geprüften Anspruchsteils war nachweislich auch mit rechtzeitiger Anzeige nicht möglich."
      cost {normal with failureToNotify := .found impossibleCure} payment,
    lossCase "LATE-PAYMENT" "Der Veranstalter hat nach Ablauf der für den Fall belegten Grenze zur unverzüglichen Leistung gezahlt."
      cost normal {payment with receipt := .found (some (observed "Verspätete Leistung" (2 * day)))},
    lossCase "PAYMENT-UNKNOWN" "Der konkrete Ersatz ist geschuldet. Ob er rechtzeitig geleistet wurde, bleibt offen."
      cost normal {payment with receipt := .unknown},
    lossCase "PAYMENT-BELONGS-TO-OTHER-LOSS" "Zusätzliche Taxikosten betreffen denselben Reiseabschnitt. Der vorhandene Beleg weist nur eine Zahlung auf die eigenständigen Unterkunftskosten nach."
      otherLossSamePeriod normal payment,
    vacationCase "WASTED-VACATION" "Die Reise ist erheblich beeinträchtigt und die nutzlos verbrachte Urlaubszeit für den bezeichneten Abschnitt festgestellt."
      vacation normal,
    vacationCase "FRUSTRATED-TRAVEL" "Die Reise ist vereitelt. Eine gesonderte Einordnung als erheblich beeinträchtigt bleibt offen."
      {vacation with packageFrustrated := .yes,packageSignificantlyImpaired := .unknown} normal,
    vacationCase "VACATION-PART-BEFORE-MISSED-SERVICE" "Die geltend gemachte Urlaubszeit liegt vor Fälligkeit der ausgebliebenen Busleistung. Eine rechtliche Vorwirkung ist ausgeschlossen."
      earlyVacation withLateDefect,
    vacationPaymentCase "VACATION-PAYMENT-IS-EARMARKED" "Die tatsächliche Zahlung ist genau der Urlaubszeitentschädigung zugerechnet."
      vacationPayment,
    vacationPaymentCase "ORDINARY-LOSS-PAYMENT-DOES-NOT-MATCH-VACATION" "Der Zahlungsbeleg betrifft gewöhnliche Zusatzkosten aus demselben Reiseabschnitt. Ob die Entschädigung für Urlaubszeit rechtzeitig gezahlt wurde, bleibt offen."
      payment,
    vacationCase "MINOR-IMPAIRMENT" "Die Reise ist nicht vereitelt und nach rechtlicher Feststellung auch nicht erheblich beeinträchtigt."
      {vacation with packageSignificantlyImpaired := .no} normal,
    vacationCase "IMPAIRMENT-OPEN" "Ob die Beeinträchtigung erheblich ist, steht noch aus."
      {vacation with packageSignificantlyImpaired := .unknown} normal
  ]⟩

end GermanLegalLean.BGB.PackageTravelDamageCases
