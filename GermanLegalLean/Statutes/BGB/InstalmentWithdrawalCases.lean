import GermanLegalLean.Statutes.BGB.InstalmentWithdrawalConsequences
import GermanLegalLean.Statutes.BGB.InstalmentWithdrawalWebsite

namespace GermanLegalLean.BGB.InstalmentWithdrawalCases

open Std.Time
open AvoidanceGrounds (Moment)
open ConsumerWithdrawalBasics (Notice)
open DistanceWithdrawalPeriod (WebsiteUse WebsiteConfirmation)
open InstalmentDeliveryContracts (DeliveryCase)
open InstalmentWithdrawalPeriods
open InstalmentWithdrawalConsequences
open InstalmentWithdrawalWebsite (OnlineReview)
open PerformanceBreach (Occurrence)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)

private def date (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩

private def december := date 2026 12
private def tick (stamp : Moment) : Tick := stamp.tick?.getD 0
private def stamped (label : String) (stamp : Moment) : DatedOccurrence := ⟨⟨label,tick stamp,.yes⟩,stamp,.yes⟩
private def knownThrough := date 2028 1 4
private def normal : DeliveryCase := {InstalmentDeliveryContracts.Examples.together with
  asOf := knownThrough,transaction.asOf := tick knownThrough}

private def ref := normal.ref
private def text : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
  personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }

private def advice (instant : Moment) : Instruction :=
  ⟨ref,ref.lender,ref.borrower,"Belehrung R10",stamped "Belehrung R10 empfangen" instant,.yes,text,
    ⟨.yes,.yes,.yes,.yes,.yes,.yes⟩,.yes⟩

private def clock : Clock := ⟨normal,.received (advice (december 8)),.calendarEnd .yes,.calendarEnd .yes,.unknown⟩
private def promisedOnly : Clock := {clock with history := .confirmedNone ref knownThrough .yes}
private def confirmationAt := december 12
private def bareTick := date 2027 12 17
private def sent (stamp : Moment) : DatedOccurrence := stamped "Widerruf R10 abgesandt" stamp

private def withdrawn : Returning :=
  ⟨normal,⟨ref,ref.lender,ref.borrower,.occurred confirmationAt,.yes⟩⟩

private def receivedItem : ReturnedItem :=
  ⟨ref,"Band 1",(stamped "Band 1 geliefert" (december 5)).occurrence,.yes⟩

private def postage : ReturnCosts := ⟨receivedItem,"Rückporto zu Band 1",.yes,.no⟩

private def loss : Depreciation :=
  ⟨receivedItem,(stamped "Band 1 am Rücken entleimt" (december 9)).occurrence,
    .yes,.yes,.yes,.yes,some (advice (december 8)),.yes⟩

private def context : ConsumerWithdrawalBasics.Context :=
  ⟨normal.transaction.contract,tick knownThrough,⟨"Vertragserklärung zu R10",tick normal.concluded,.yes⟩,.yes⟩

private def send := (sent (december 10)).occurrence
private def statement : Notice := {
  contract := ref.loan, sourceDeclaration := context.originalDeclaration.name, made := send,
  consumer := ref.borrower,business := ref.lender,clearlyWithdrawsThisDeclaration := .yes,gaveReasons := .no,
  dispatch := some ⟨send.name,ref.borrower,ref.lender,send⟩,
  delivery := some (.assessed ⟨send.name,ref.lender,⟨send.atTime,tick (december 11),.yes,.yes⟩,.yes⟩)}

private def online : OnlineReview :=
  ⟨context,⟨ref.loan,ref.lender,"Anbieterseite R10",(stamped "Anbieterseite freigeschaltet" (december 4)).occurrence,
    .yes,.yes,.legalSample .yes⟩⟩

private def use : WebsiteUse := ⟨"Anbieterseite R10",send.name,.yes⟩

private def confirmation : WebsiteConfirmation :=
  ⟨send.name,ref.borrower,ref.lender,(stamped "Eingangsbestätigung R10" confirmationAt).occurrence,text,.yes,.yes⟩

private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 10000
set_option maxHeartbeats 22000000

theorem actual_compliant_instruction_controls_the_start_for_this_contract :
    (clock.ordinaryStart.2.bind Moment.tick?) = (december 8).tick? ∧
    clock.ordinaryLimit.2 = some (december 22).day ∧
    (({clock with history := .received (advice (december 1))}.ordinaryStart).2.bind Moment.tick?) = normal.concluded.tick? ∧
    promisedOnly.ordinaryStart.1.established false ∧
    openIssue ({clock with history := .received {(advice (december 8)) with content.timelyDispatchSuffices := .no}}.ordinaryStart).1 ∧
    openIssue ({clock with history := .received {(advice (december 8)) with recipient := "Andere Verbraucherin"}}.ordinaryStart).1 :=
  by decide

theorem maximum_period_depends_on_formation_even_without_instruction :
    promisedOnly.absoluteLimit.2 = some bareTick.day ∧
    (promisedOnly.timelyDispatch (sent bareTick)).established ∧
    (promisedOnly.timelyDispatch (sent (date 2027 12 18))).established false ∧
    (clock.timelyDispatch (sent (december 22))).established ∧
    (clock.timelyDispatch (sent (december 23))).established false ∧
    openIssue ({clock with history := .unknown}.timelyDispatch (sent (date 2027 3 15))) ∧
    ({clock with history := .received (advice (date 2027 12 21))}.ordinaryStart).1.established false := by decide

theorem the_optional_website_requires_use_before_the_confirmation_duty :
    (online.voluntaryOffer clock).established ∧
    (online.confirmationOwed clock use statement).established ∧
    (online.confirmationComplies clock use statement confirmation).established ∧
    (online.confirmationOwed clock {use with sentThroughThatForm := .no} statement).established false ∧
    openIssue (online.confirmationComplies clock use statement {confirmation with sentWithoutUndueDelay := .unknown}) ∧
    ({online with offer.business := "Anderes Geschäft"}.voluntaryOffer clock).established false := by decide

theorem restitution_scope_and_direct_return_costs_use_different_conditions :
    (withdrawn.section357Correspondence .offeredCollection).established ∧
    (withdrawn.section357Correspondence .returnCosts).established false ∧
    (postage.consumerBears withdrawn).established ∧
    ({postage with businessAgreedToPayForThisReturn := .yes}.businessBears withdrawn).established ∧
    ({postage with businessAgreedToPayForThisReturn := .yes}.consumerBears withdrawn).established false ∧
    openIssue ({postage with businessAgreedToPayForThisReturn := .unknown}.consumerBears withdrawn) ∧
    ({postage with directlyCausedBySendingThisItemBack := .no}.consumerBears withdrawn).established false := by decide

theorem only_linked_unnecessary_handling_and_the_correct_instruction_support_value_loss :
    (loss.compensationOwed withdrawn).established ∧
    ({loss with exceedsInspectionOfGoods := .no}.compensationOwed withdrawn).established false ∧
    ({loss with instruction := some {(advice (december 8)) with content.correctNameAndLegalPostalAddress := .no}}.compensationOwed withdrawn).established false ∧
    openIssue ({loss with instruction := none}.compensationOwed withdrawn) ∧
    openIssue ({loss with timingOfInstructionSufficesForCompensation := .unknown}.compensationOwed withdrawn) := by decide

private def casePrefix := "instalment-withdrawal-"

private def finding (subject id source explains : String) (g : Guard) (atTime : Option Tick := none) : Branch String :=
  ⟨casePrefix ++ id,[source],subject,explains,g,if g.established then atTime else none⟩

private def clockCase (id explains : String) (c : Clock) (when : Moment) : PackageCase :=
  let subject := c.delivery.subject
  let (ready,start) := c.ordinaryStart
  let (checked,last) := c.absoluteLimit
  ⟨casePrefix ++ id,explains,[
    finding subject "period-begins" advisorySource
      (start.elim "Der Beginn der regulären Widerrufsfrist setzt den Erhalt der ordnungsgemäßen Belehrung voraus."
        (fun time => s!"Die reguläre Widerrufsfrist knüpft an den {Deadlines.dateText time.day} an.")) ready (start.bind Moment.tick?),
    finding subject "maximum-period" expirySource
      (last.elim "Das äußerste Ende der Widerrufsmöglichkeit ist aus dem konkret belegten Vertragsschluss zu bestimmen."
        (fun day => s!"Die äußerste Fristgrenze endet mit dem {Deadlines.dateText day}.")) checked,
    finding subject "timely-actual-dispatch" expirySource
      "Die bezeichnete Absendung liegt innerhalb der auf diesen Vertrag anwendbaren Widerrufsfrist."
      (c.timelyDispatch (sent when)) when.tick?],some c.delivery.transaction.asOf,[],[]⟩

private def webCase (id explains : String) (r : OnlineReview) (attempt : WebsiteUse) (answer : WebsiteConfirmation) : PackageCase :=
  let subject := clock.delivery.subject
  ⟨casePrefix ++ id,explains,[
    finding subject "offer-web-form" websiteSource "Die freiwillige Webfunktion eröffnet eine zugeordnete Möglichkeit zur eindeutigen Übermittlung."
      (r.voluntaryOffer clock),
    finding subject "confirmation-owed" websiteSource "Die Benutzung der freiwilligen Webfunktion verpflichtet den Unternehmer zur Bestätigung."
      (r.confirmationOwed clock attempt statement),
    finding subject "confirmation-complies" websiteSource "Der konkret belegte Zugang wurde unverzüglich auf einem dauerhaften Datenträger bestätigt."
      (r.confirmationComplies clock attempt statement answer)],some r.withdrawal.asOf,[],[]⟩

private def returnCase (id explains : String) (file : Returning := withdrawn) (freight : ReturnCosts := postage)
    (damage : Depreciation := loss) : PackageCase :=
  let subject := file.delivery.subject
  ⟨casePrefix ++ id,explains,[
    finding subject "applies-corresponding-rules" transferSource "Auf die Rückgewähr empfangener Leistungen sind § 357 Abs. 1 bis 4 und 6 entsprechend anzuwenden."
      (.all ([Section357.restitutionTime,.outboundDeliveryCosts,.repaymentMethod,.rightToWithhold,.offeredCollection].map
        file.section357Correspondence)),
    finding subject "includes-general-return-cost-rule" transferSource "Die Rücksendekostenpflicht nach § 357 Abs. 5 ist im Verweis erfasst."
      (file.section357Correspondence .returnCosts),
    finding subject "consumer-postage" returnCostsSource "Der Verbraucher trägt die unmittelbaren Rücksendekosten der bezeichneten Sache."
      (freight.consumerBears file),
    finding subject "trader-postage" returnCostsSource "Der Unternehmer hat sich zur Tragung der unmittelbaren Rücksendekosten der bezeichneten Sache bereit erklärt."
      (freight.businessBears file),
    finding subject "value-loss" valueSource "Die bezeichnete Wertminderung ist nach dem zugehörigen Umgang und der Belehrung über den Widerruf zu ersetzen."
      (damage.compensationOwed file)],some file.delivery.transaction.asOf,[],[]⟩

def package : Package := ⟨"instalment-withdrawal","Frist und Folgen des Widerrufs beim vor Ort geschlossenen Ratenlieferungsvertrag",[
  clockCase "belated-notice" "Der vor Ort geschlossene Ratenlieferungsvertrag ist wirksam. Die ordnungsgemäße Belehrung wurde erstmals am 8. Dezember empfangen."
    clock (december 22),
  clockCase "past-regular-end" "Der Verbraucher hat die erste ordnungsgemäße Belehrung am 8. Dezember empfangen. Die Absendung erfolgt am 23. Dezember, nach Ende der regulären Frist."
    clock (december 23),
  clockCase "notice-before-contract" "Dieselbe ordnungsgemäße Belehrung wurde bereits vor dem Vertragsschluss am 3. Dezember empfangen."
    {clock with history := .received (advice (december 1))} (december 17),
  clockCase "improper-notice" "Die bezeichnete Belehrung enthält keine Angabe zur rechtzeitigen Absendung. Eine abschließende Akte weiterer Belehrungen fehlt."
    {clock with history := .received {(advice (december 8)) with content.timelyDispatchSuffices := .no}} (december 25),
  clockCase "at-maximum" "Eine vollständige Akte bestätigt das Fehlen ordnungsgemäßer Unterrichtung. Die Absendung erfolgt am letzten Tag der äußersten Frist."
    promisedOnly bareTick,
  clockCase "past-maximum" "Auch bei fehlender Belehrung erfolgt die Absendung erst nach der aus dem Vertragsschluss bestimmten äußersten Frist."
    promisedOnly (date 2027 12 18),
  clockCase "late-correction" "Erstmals wird mehrere Tage nach dem äußersten Fristablauf ordnungsgemäß belehrt."
    {clock with history := .received (advice (date 2027 12 21))} (date 2027 12 26),
  clockCase "history-open" "Über sämtliche Belehrungsvorgänge liegt keine verlässliche Akte vor. Die Absendung wird mehrere Monate nach Vertragsschluss geprüft."
    {clock with history := .unknown} (date 2027 3 15),
  webCase "optional-form-used" "Der Vertrag wurde im Laden geschlossen. Die Verbraucherin nutzt ein freiwillig angebotenes Muster auf der Website und erhält die zugeordnete Bestätigung auf einem dauerhaften Datenträger."
    online use confirmation,
  webCase "optional-form-unused" "Die Website bietet den Weg an. Für diesen Widerruf hat die Verbraucherin ihn nachweislich nicht genutzt."
    online {use with sentThroughThatForm := .no} confirmation,
  webCase "confirmation-delay-open" "Die Verbraucherin nutzt das angebotene Formular. Ob der Unternehmer die erfolgte Bestätigung unverzüglich übermittelt hat, ist ungeklärt."
    online use {confirmation with sentWithoutUndueDelay := .unknown},
  returnCase "ordinary-restitution" "Der wirksame Widerruf wurde für den Vertrag geprüft. Die Anbieterin hat die Übernahme des Rückportos ausgeschlossen. Der Verbraucher hat den Buchrücken für eine gewöhnliche Prüfung unnötig beschädigt und war zuvor ordnungsgemäß belehrt worden.",
  returnCase "trader-agreement" "Der Unternehmer hat den Rückversand dieses erhaltenen Buchs auf eigene Rechnung ausdrücklich zugesagt."
    withdrawn {postage with businessAgreedToPayForThisReturn := .yes},
  returnCase "return-costs-open" "Die unmittelbaren Portokosten stehen fest. Ob der Unternehmer zugesagt hat, sie zu übernehmen, ist offen."
    withdrawn {postage with businessAgreedToPayForThisReturn := .unknown},
  returnCase "necessary-inspection" "Die untersuchte Behandlung war zur üblichen Prüfung nötig."
    withdrawn postage {loss with exceedsInspectionOfGoods := .no},
  returnCase "unproven-instruction" "Eine der Sache zurechenbare Beschädigung ist belegt. Die einschlägige rechtzeitige Belehrung ist noch offen."
    withdrawn postage {loss with instruction := none},
  returnCase "no-withdrawal" "Die Akte widerlegt die behauptete wirksame Ausübung des Widerrufs für diesen Ratenlieferungsvertrag."
    {withdrawn with withdrawal.completedUnderSection355ForThisContract := .no}
]⟩

end GermanLegalLean.BGB.InstalmentWithdrawalCases
