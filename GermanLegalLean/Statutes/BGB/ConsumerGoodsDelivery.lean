import GermanLegalLean.Statutes.BGB.ConsumerContractDuties
import GermanLegalLean.Statutes.BGB.PurchaseCureAndDeadlines

namespace GermanLegalLean.BGB.ConsumerGoodsDelivery

open PurchaseObligationsAndLegalDefects (Sale)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence StatutoryScope WarrantyContext)
open PurchaseCureAndDeadlines (Matter Notice Kind Expense InstallationExpense defectWindow)
open PerformanceBreach (Occurrence)

abbrev goodsSource := "bgb.474.1.1.consumer-goods-sale-definition"
abbrev mixedSource := "bgb.474.1.2.sale-alongside-service"
abbrev supplementarySource := "bgb.474.2.1.consumer-sales-rules-supplement"
abbrev auctionExceptionSource := "bgb.474.2.2.used-goods-at-informed-public-auction"
abbrev promptSource := "bgb.475.1.1.claim-to-prompt-delivery-and-other-performance"
abbrev thirtyDaysSource := "bgb.475.1.2.delivery-within-thirty-days"
abbrev immediateSource := "bgb.475.1.3.parties-may-perform-immediately"
abbrev knowledgeSource := "bgb.475.3.2.442-inapplicable"
abbrev agreedLiabilitySource := "bgb.475.3.2.445-inapplicable"
abbrev beforeCureSource := "bgb.475.4.1.information-before-cure"
abbrev informChoiceSource := "bgb.475.4.1.1.information-on-choice"
abbrev informExtensionSource := "bgb.475.4.1.2.information-on-one-off-repair-extension"
abbrev advanceSource := "bgb.475.5.1.advance-for-cure-expenses"
abbrev cureReasonableTimeSource := "bgb.475.6.1.cure-within-reasonable-time-from-notice"
abbrev cureNoInconvenienceSource := "bgb.475.6.1.cure-without-substantial-inconvenience"
abbrev interimReplacementSource := "bgb.475.6.2.free-interim-replacement-during-repair"
abbrev interimRefurbishedSource := "bgb.475.6.3.refurbished-interim-replacement"
abbrev returnCostSource := "bgb.475.7.1.trader-bears-return-costs"
abbrev returnProofSource := "bgb.475.7.2.proof-of-return-shipment-equivalent"

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String := ⟨"consumer-goods-" ++ id, sources, subject, outcome, guard, atTime⟩

structure AuctionProof where
  saleId : String
  item : String
  usedAtSale : Evidence := .unknown
  auction : ConsumerContractDuties.Auction := {}
  notice : Option Occurrence := none
  clearAndComprehensive : Evidence := .unknown
  easilyAvailableForThisAuction : Evidence := .unknown
  deriving Repr

inductive AuctionStatus where
  | nonAuction | examined (proof : AuctionProof) | unknown | disputed
  deriving Repr

structure Facts where
  sale : Sale
  roles : ConsumerContractScope.Contract
  movableThing : Evidence := .unknown
  soldUnderEnforcementOrOtherJudicialMeasures : Evidence := .unknown
  traderService : String := ""
  traderProvidesServiceAlongsideSale : Evidence := .unknown
  auction : AuctionStatus := .unknown
  deriving Repr

def Facts.classification (f : Facts) : Guard :=
  let contract : ConsumerContractScope.Facts := { asOf := f.sale.asOf, contract := f.roles }
  .all [f.sale.scope goodsSource, contract.base, contract.closed, contract.roles,
    .check "Kaufgrundlage und Rollenbefund betreffen denselben Vertrag, Käufer, Verkäufer und Vertragsschluss"
      (f.sale.id == f.roles.id && f.sale.buyer == f.roles.customer && f.sale.seller == f.roles.business &&
        f.sale.conclusion.atTime == f.roles.atTime),
    .fact "Kaufgegenstand ist eine bewegliche Sache" f.movableThing [goodsSource, "bgb.241a.1.1.unordered"],
    .deny (.fact "Sache wird aufgrund von Zwangsvollstreckungsmaßnahmen oder anderen gerichtlichen Maßnahmen verkauft"
      f.soldUnderEnforcementOrOtherJudicialMeasures [goodsSource, "bgb.241a.1.1.unordered"])]

def Facts.auctionException (f : Facts) : Guard := match f.auction with
  | .nonAuction => .bottom
  | .examined p => if p.saleId != f.sale.id || p.item != f.sale.thing then
      .fact "Versteigerungsbefund für genau diese Sache und diesen Kauf fehlt" .unknown [auctionExceptionSource]
    else .all [
      .fact "Versteigerte Ware ist gebraucht" p.usedAtSale [auctionExceptionSource], p.auction.exception,
      .fact "Die Angaben über den Ausschluss der Vorschriften dieses Untertitels sind klar und umfassend"
        p.clearAndComprehensive [auctionExceptionSource],
      .fact "Diese Angaben sind dem Verbraucher für genau den Versteigerungskauf leicht verfügbar gemacht worden"
        p.easilyAvailableForThisAuction [auctionExceptionSource],
      match p.notice with
      | some e => e.observed f.sale.conclusion.atTime "Information ist bis zum Versteigerungskauf verfügbar" [auctionExceptionSource]
      | none => .fact "Tatsächliche Verfügbarkeit der Angaben zum maßgeblichen Zeitpunkt" .unknown [auctionExceptionSource]]
  | .unknown => .fact "Mögliche Ausnahme für gebrauchte Waren in öffentlicher Versteigerung" .unknown [auctionExceptionSource]
  | .disputed => .fact "Versteigerungsbefund widerspricht anderen Belegen" .disputed [auctionExceptionSource]

def Facts.supplementary (f : Facts) : Guard := .all [f.classification, .deny f.auctionException]

def classificationRules (f : Facts) : List (Branch String) := [
  branch "classification" [goodsSource] f.sale.subject "Der bezeichnete Kauf ist ein Verbrauchsgüterkauf." f.classification,
  branch "mixed-sale-and-service-classification" [mixedSource] f.sale.subject
    "Die zusätzliche Leistung des Unternehmers ändert die Einordnung des bezeichneten Kaufs als Verbrauchsgüterkauf nicht."
    (.all [f.classification, .check "Zusätzliche Dienstleistung ist bezeichnet" !f.traderService.isEmpty,
      .fact "Unternehmer schuldet genau diese Dienstleistung neben dem Kauf im selben Vertrag"
        f.traderProvidesServiceAlongsideSale [mixedSource]]),
  branch "supplementary-consumer-sales-rules-apply" [supplementarySource] f.sale.subject
    "Die ergänzenden Vorschriften dieses Untertitels erfassen den bezeichneten Verbrauchsgüterkauf." f.supplementary,
  branch "used-public-auction-supplementary-rules-displaced" [auctionExceptionSource] f.sale.subject
    "Die Sonderregeln dieses Untertitels werden für diese gebrauchte Ware wegen der belegten Versteigerungs- und Informationsbedingungen verdrängt."
    (.all [f.classification, f.auctionException])]

def Facts.consumerStatusFor (f : Facts) (target : StatutoryScope) : Evidence :=
  let applicable := f.supplementary
  let prior := target.consumerGoodsRulesApply
  if !PurchaseDefectRemediesAndLimitation.sameSale f.sale target.sale || prior == .disputed then .disputed
  else if applicable.established then if prior == .no then .disputed else .yes
  else if applicable.established false then if prior == .yes then .disputed else .no
  else if applicable.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

def Facts.toStatutoryScope (f : Facts) (target : StatutoryScope) : StatutoryScope :=
  { target with consumerGoodsRulesApply := f.consumerStatusFor target }

structure DeliveryTiming where
  context : Facts
  agreementDeterminesPerformanceTime : Evidence := .unknown
  circumstancesDeterminePerformanceTime : Evidence := .unknown
  conclusion : Option DatedOccurrence := none
  goodsDeliveryAndTimingRulesApplyToThisComponent : Evidence := .unknown
  /-- Die gesetzlich relevante Anwendung von § 193 wird über den Zweck des Fristentatbestands eingegeben. -/
  purpose : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

def DeliveryTiming.noDeterminedTime (f : DeliveryTiming) : Guard := .all [f.context.supplementary,
  .fact "§ 475 Abs. 1 erfasst diesen Warenleistungsbestandteil im zeitlich zutreffenden Regime"
    f.goodsDeliveryAndTimingRulesApplyToThisComponent [promptSource],
  .deny (.fact "Zeit der §-433-Leistungen ist vertraglich bestimmt" f.agreementDeterminesPerformanceTime [promptSource]),
  .deny (.fact "Zeit der §-433-Leistungen ergibt sich aus den Umständen" f.circumstancesDeterminePerformanceTime [promptSource])]

def DeliveryTiming.boughtAtCalendarDate (f : DeliveryTiming) : Guard := match f.conclusion with
  | some e => .all [e.scope f.context.sale.asOf "Vertragsschluss als Fristbeginn" thirtyDaysSource,
      .check "Kalenderbeleg betrifft gerade den nachgewiesenen Vertragsschluss"
        (e.occurrence.name == f.context.sale.conclusion.name && e.occurrence.atTime == f.context.sale.conclusion.atTime)]
  | none => .fact "Kalenderdatum des maßgeblichen Vertragsschlusses" .unknown [thirtyDaysSource]

def DeliveryTiming.lastDeliveryDay (f : DeliveryTiming) : Option Deadlines.Date := do
  if !(Guard.all [f.noDeterminedTime, f.boughtAtCalendarDate]).established then none
  else
    let e ← f.conclusion
    (Deadlines.evaluate .statute (.period e.calendar.day .event (.days 30) f.purpose) f.holidays).lastDay?

def deliveryTimingRules (f : DeliveryTiming) : List (Branch String) := [
  branch "prompt-performance-demand" [promptSource] f.context.sale.subject
    "Der Gläubiger kann die Leistungen nach § 433 zur unverzüglichen Bewirkung verlangen." f.noDeterminedTime,
  branch "absolute-delivery-period" [thirtyDaysSource] f.context.sale.subject
    "Der Unternehmer muss die Ware spätestens 30 Tage nach Vertragsschluss übergeben." f.noDeterminedTime,
  branch "absolute-delivery-day" [thirtyDaysSource] f.context.sale.subject
    s!"Rechtlich bestimmter letzter Tag für die Warenübergabe: {(f.lastDeliveryDay.map Deadlines.dateText).getD "offen"}."
    (.all [f.noDeterminedTime, f.boughtAtCalendarDate,
      .fact "Tagesfrist einschließlich etwaiger Werktagsprüfung erfolgreich bestimmt"
        (if f.lastDeliveryDay.isSome then .yes else .unknown) [thirtyDaysSource, Deadlines.workingSource]]),
  branch "parties-may-perform-immediately" [immediateSource] f.context.sale.subject
    "Die Vertragsparteien dürfen in dieser Lage ihre Leistungen schon sofort bewirken." f.noDeterminedTime]

def inapplicableDefences (f : Facts) : List (Branch String) := [
  branch "buyer-knowledge-exclusion-is-inapplicable" [knowledgeSource] f.sale.subject
    "§ 442 BGB ist im bezeichneten Verbrauchsgüterkauf im Umfang des Untertitels ausgeschlossen." f.supplementary,
  branch "public-auction-liability-limitation-is-inapplicable" [agreedLiabilitySource] f.sale.subject
    "§ 445 BGB ist im bezeichneten Verbrauchsgüterkauf im Umfang des Untertitels ausgeschlossen." f.supplementary]

structure CureItem where
  context : Facts
  warranty : WarrantyContext
  deriving Repr

def CureItem.scope (f : CureItem) (source : String) : Guard := .all [
  f.context.supplementary,
  .fact "Mangel- und Verbraucherprüfung stimmen für denselben Kaufgegenstand und Zeitpunkt überein"
    (f.context.consumerStatusFor f.warranty.defect.statutory) [supplementarySource],
  f.warranty.scope source]

structure CureStep where
  matter : Matter
  id : String
  kind : Kind
  seller : String
  begins : Occurrence
  qualifiesAsCureOfThisDefect : Evidence := .unknown
  deriving Repr

def CureStep.scope (s : CureStep) (w : WarrantyContext) (source : String) : Guard := .all [s.matter.scope w,
  .check "Unternehmer und konkret bezeichnete Nacherfüllung gehören zu diesem Kauf"
    (!s.id.isEmpty && s.seller == w.defect.statutory.sale.seller),
  .check "Beginn der Nacherfüllung ist bezeichnet und folgt auf den maßgeblichen Mangelbezugspunkt"
    (!s.begins.name.isEmpty && w.defect.reference ≤ s.begins.atTime),
  .fact "Der bezeichnete Vorgang ist Nacherfüllung des Unternehmers für diesen Mangel" s.qualifiesAsCureOfThisDefect [source]]

structure CureInformation where
  matter : Matter
  cureId : String
  sender : String
  consumer : String
  conveyed : Occurrence
  choiceCommunicated : Evidence := .unknown
  oneOffTwelveMonthsOnRepairCommunicated : Evidence := .unknown
  legallySufficientInformation : Evidence := .unknown
  deriving Repr

def obligationToInformRules (f : CureItem) (s : CureStep) (information : Option CureInformation) : List (Branch String) :=
  let gate := Guard.all [f.scope beforeCureSource, s.scope f.warranty beforeCureSource]
  let notice (src : String) (content : CureInformation → Evidence) : Guard := match information with
    | none => .fact "Konkrete vor der Durchführung erteilte Information" .unknown [src]
    | some a => .all [a.matter.scope f.warranty,
        .check "Information zu dieser Nacherfüllung durch den Unternehmer an diesen Verbraucher"
          (a.cureId == s.id && a.sender == s.seller && a.consumer == f.context.sale.buyer),
        defectWindow f.warranty.defect a.conveyed "Information ist rechtlich maßgeblich übermittelt" src,
        .fact "Information ist vor der Durchführung übermittelt"
          (if a.conveyed.atTime < s.begins.atTime then .yes else if a.conveyed.atTime == s.begins.atTime then .unknown else .no) [src],
        .fact "Information ist im geprüften Umfang rechtlich ausreichend" a.legallySufficientInformation [src],
        .fact "Geprüfter Informationsinhalt ist tatsächlich enthalten" (content a) [src]]
  [branch "must-inform-before-cure" [beforeCureSource] f.context.sale.subject
    "Der Unternehmer hat den Verbraucher vor dieser Nacherfüllung rechtlich ausreichend zu informieren." gate,
   branch "must-inform-about-choice" [informChoiceSource] f.context.sale.subject
    "Vor der Durchführung ist über das Wahlrecht nach § 439 Abs. 1 zu informieren." gate,
   branch "must-inform-about-repair-extension" [informExtensionSource] f.context.sale.subject
    "Vor der Durchführung ist über die einmalige Verlängerung der ursprünglichen Mängelverjährungsfrist um zwölf Monate bei Nachbesserung zu informieren." gate,
   branch "choice-information-given-in-time" [informChoiceSource] f.context.sale.subject
    "Die zugeordnete Information über das Wahlrecht wurde rechtzeitig übermittelt."
    (.all [gate, notice informChoiceSource (·.choiceCommunicated)]) (information.map (·.conveyed.atTime)),
   branch "repair-extension-information-given-in-time" [informExtensionSource] f.context.sale.subject
    "Die zugeordnete Information über die Verlängerung bei Nachbesserung wurde rechtzeitig übermittelt."
    (.all [gate, notice informExtensionSource (·.oneOffTwelveMonthsOnRepairCommunicated)]) (information.map (·.conveyed.atTime))]

inductive AdvanceBasis where
  | necessaryCureExpense (cost : Expense) | removalOrInstalling (cost : InstallationExpense)
  deriving Repr

def AdvanceBasis.expense : AdvanceBasis → Expense
  | .necessaryCureExpense cost => cost | .removalOrInstalling cost => cost.expense

def advanceRules (f : CureItem) (basis : AdvanceBasis) (incurredOrExpectedByConsumer : Evidence) : List (Branch String) :=
  let expense := basis.expense
  let qualified := match basis with
    | .necessaryCureExpense cost => PurchaseCureAndDeadlines.expenseUnder439Para2 f.warranty cost
    | .removalOrInstalling cost => cost.scope f.warranty
  let gate := Guard.all [f.scope advanceSource, qualified,
    .fact "Erforderlicher Aufwand entsteht dem Verbraucher bei dieser Nacherfüllung" incurredOrExpectedByConsumer [advanceSource]]
  [branch "advance-for-necessary-consumer-expenses" [advanceSource] f.context.sale.subject
    "Der Verbraucher kann Vorschuss für den bezeichneten, vom Unternehmer zu tragenden Aufwand verlangen." gate,
   branch "ascertained-consumer-expense-advance" [advanceSource] (f.context.sale.subject ++ ", " ++ expense.label)
    "Der nachgewiesene Vorschuss umfasst die rechtlich bestimmte Höhe der Aufwendung."
    (.all [gate, expense.amountScope advanceSource])]

structure CureCompletion where
  matter : Matter
  seller : String
  event : DatedOccurrence
  legallyCompletedForThisDefect : Evidence := .unknown
  deriving Repr

structure CureTiming where
  notice : Notice
  actualCompletion : Option CureCompletion := none
  timelyGivenTheActualNotice : Evidence := .unknown
  noSubstantialInconvenience : Evidence := .unknown
  natureOfThisGoodsConsidered : Evidence := .unknown
  purposeForThisConsumerConsidered : Evidence := .unknown
  deriving Repr

def cureTimingRules (f : CureItem) (t : CureTiming) : List (Branch String) :=
  let gate := Guard.all [f.scope cureReasonableTimeSource, t.notice.scope f.warranty cureReasonableTimeSource]
  let source := cureNoInconvenienceSource
  [branch "must-cure-within-reasonable-time-from-notice" [cureReasonableTimeSource] f.context.sale.subject
    "Die Nacherfüllung muss innerhalb der angemessenen Frist ab der zugeordneten Mangelunterrichtung abgeschlossen sein."
    gate (some t.notice.received.atTime),
   branch "must-cure-without-substantial-inconvenience" [source] f.context.sale.subject
    "Die Nacherfüllung muss unter Berücksichtigung der konkreten Warenart und des Verwendungszwecks ohne erhebliche Unannehmlichkeiten erfolgen."
    (f.scope source),
   branch "cure-completion-meets-consumer-requirements" [cureReasonableTimeSource, source] f.context.sale.subject
    "Der tatsächliche Abschluss wahrt die angemessene Dauer und die Anforderung zumutbarer Durchführung."
    (.all [gate,
      match t.actualCompletion with
      | some e => .all [e.matter.scope f.warranty,
          .check "Abschluss ist dem zugeordneten Unternehmer zuzurechnen" (e.seller == f.context.sale.seller),
          e.event.scope f.context.sale.asOf "Tatsächlich abgeschlossene Nacherfüllung" cureReasonableTimeSource,
          .fact "Der konkrete Abschluss bewirkt rechtlich die Nacherfüllung dieses Mangels"
            e.legallyCompletedForThisDefect [cureReasonableTimeSource],
          .check "Abschluss liegt ab der Mangelunterrichtung" (t.notice.received.atTime ≤ e.event.occurrence.atTime)]
      | none => .fact "Tatsächlich abgeschlossene Nacherfüllung" .unknown [cureReasonableTimeSource],
      .fact "Abschluss liegt innerhalb der angemessenen Frist seit Unterrichtung" t.timelyGivenTheActualNotice [cureReasonableTimeSource],
      .fact "Warenart wurde bei der Prüfung der Durchführung berücksichtigt" t.natureOfThisGoodsConsidered [source],
      .fact "Verwendungszweck für diesen Verbraucher wurde berücksichtigt" t.purposeForThisConsumerConsidered [source],
      .fact "Vorgang erfolgte ohne erhebliche Unannehmlichkeiten" t.noSubstantialInconvenience [source]])
    (t.actualCompletion.map (·.event.occurrence.atTime))]

structure InterimSupply where
  matter : Matter
  cureId : String
  otherItem : String
  supply : Occurrence
  entirelyFree : Evidence := .unknown
  providedForPeriodOfRepair : Evidence := .unknown
  isRefurbished : Evidence := .unknown
  deriving Repr

def interimRules (f : CureItem) (s : CureStep) (p : InterimSupply) : List (Branch String) :=
  let src := interimReplacementSource
  let permits := Guard.all [f.scope src, s.scope f.warranty src, p.matter.scope f.warranty,
    .check "Kostenlose Ersatzware ist gerade dieser Nachbesserung zugeordnet"
      (p.cureId == s.id && s.kind == .repair && !p.otherItem.isEmpty && p.otherItem != p.matter.thing),
    defectWindow f.warranty.defect p.supply "Vorübergehendes Bereitstellen der Ersatzware" src,
    .fact "Ersatzware ist dem Verbraucher unentgeltlich überlassen" p.entirelyFree [src],
    .fact "Überlassung erfolgt für die konkret bezeichnete Dauer der Nachbesserung" p.providedForPeriodOfRepair [src]]
  [branch "free-replacement-during-repair" [src] f.context.sale.subject
    "Der Unternehmer kann die bezeichnete Ersatzware unentgeltlich für die Dauer der Nachbesserung bereitstellen."
    permits (some p.supply.atTime),
   branch "temporary-replacement-can-be-refurbished" [interimRefurbishedSource] f.context.sale.subject
    "Die vorübergehend unentgeltlich bereitgestellte Ersatzware darf überholt sein."
    (.all [permits, .fact "Die konkrete vorübergehende Ersatzware ist überholt" p.isRefurbished [interimRefurbishedSource]])
    (some p.supply.atTime)]

inductive Unwinding where
  | withdrawal | damagesInLieuOfWholePerformance | other | unknown | disputed
  deriving Repr

structure ReturnProof where
  matter : Matter
  available : Occurrence
  provedBy : String
  legallyProvesDispatchOfThisItem : Evidence := .unknown
  deriving Repr

structure ReturnFacts where
  matter : Matter
  mode : Unwinding
  trigger : Occurrence
  actuallyEffectiveForThisDefect : Evidence := .unknown
  deliveredBackProof : Option ReturnProof := none
  deriving Repr

def returnRules (f : CureItem) (r : ReturnFacts) : List (Branch String) :=
  let gate := Guard.all [f.scope returnCostSource, r.matter.scope f.warranty,
    .fact "Rechtsgrund ist Rücktritt oder Schadensersatz statt der ganzen Leistung wegen des konkreten Mangels"
      (match r.mode with
      | .withdrawal | .damagesInLieuOfWholePerformance => .yes
      | .other => .no | .unknown => .unknown | .disputed => .disputed) [returnCostSource],
    defectWindow f.warranty.defect r.trigger "Zugeordneter Beginn der Rückabwicklung" returnCostSource,
    .fact "Wirkung des konkret einschlägigen Rückabwicklungsgrundes ist rechtlich festgestellt"
      r.actuallyEffectiveForThisDefect [returnCostSource]]
  [branch "trader-pays-goods-return-cost" [returnCostSource] f.context.sale.subject
    "Für die Rückabwicklung nach § 346 trägt der Unternehmer die Kosten der Rückgabe dieser Ware."
    gate (some r.trigger.atTime),
   branch "dispatch-proof-equivalent-to-return-for-348" [returnProofSource] f.context.sale.subject
    "Für die Zug-um-Zug-Prüfung nach § 348 wird der Verbrauchernachweis über die Rücksendung der Rückgewähr gleichgestellt."
    (.all [gate,
      match r.deliveredBackProof with
      | some p => .all [p.matter.scope f.warranty,
          .check "Nachweis ist genau dem kaufenden Verbraucher zugeordnet" (p.provedBy == f.context.sale.buyer),
          p.available.observed f.context.sale.asOf "Nachweis der Rücksendung" [returnProofSource],
          .fact "Verbraucher hat Rücksendung genau dieser Ware für die konkrete Rückabwicklung rechtlich nachgewiesen"
            p.legallyProvesDispatchOfThisItem [returnProofSource]]
      | none => .fact "Verbrauchernachweis über die Rücksendung der bezeichneten Ware" .unknown [returnProofSource]])
    (r.deliveredBackProof.map (fun p => max p.available.atTime r.trigger.atTime))]

def dated (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) (name : String) : DatedOccurrence :=
  let date : AvoidanceGrounds.Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month day, 0⟩
  ⟨⟨name, date.tick?.getD 0, .yes⟩, date, .yes⟩

def examplePurchase := dated 10 1 "Kaufvertrag R geschlossen"

def exampleSale : Sale := ⟨"Vertrag R", "Unternehmer V", "Verbraucherin K", "Warenstück R-2",
  examplePurchase.occurrence, (dated 12 1 "Bewertung").occurrence.atTime, .yes, .no⟩

def context : Facts := {
  sale := exampleSale, roles := ⟨exampleSale.id, exampleSale.buyer, exampleSale.seller, examplePurchase.occurrence.atTime,
    .yes, .yes, .given .yes, .given .yes, .yes⟩,
  movableThing := .yes, soldUnderEnforcementOrOtherJudicialMeasures := .no, traderService := "Montage der Ware",
  traderProvidesServiceAlongsideSale := .yes, auction := .nonAuction }

def exampleAuction : AuctionProof := {
  saleId := exampleSale.id, item := exampleSale.thing, usedAtSale := .yes,
  auction := ⟨.yes,.yes,.no,.yes,.yes,.yes,.yes,.yes⟩, notice := some (dated 9 29 "Hinweise zur Versteigerung").occurrence,
  clearAndComprehensive := .yes, easilyAvailableForThisAuction := .yes }

def timing : DeliveryTiming := {
  context, agreementDeterminesPerformanceTime := .no, circumstancesDeterminePerformanceTime := .no,
  conclusion := some examplePurchase, goodsDeliveryAndTimingRulesApplyToThisComponent := .yes, purpose := .other }

def workedTiming : DeliveryTiming := { timing with
  purpose := .performance (some "Erfüllungsort R"),
  holidays := [⟨(dated 11 2 "Werktag").calendar.day, "Erfüllungsort R", .no⟩] }

def warranty : WarrantyContext :=
  let t := (dated 10 2 "Gefahrübergang").occurrence.atTime
  let defect := "Motor setzt aus"
  ⟨⟨⟨exampleSale, some examplePurchase, .unknown, .yes⟩, defect, .material, t,
    .external ⟨exampleSale.id, exampleSale.thing, defect, t, .material, .yes⟩⟩, .yes⟩

def item : CureItem := ⟨context,warranty⟩
def matchMatter : Matter := Matter.from warranty.defect
def step : CureStep := ⟨matchMatter,"Geregelte Nacherfüllung P",.repair,exampleSale.seller,(dated 10 12 "Beginn Nachbesserung").occurrence,.yes⟩

def informed : CureInformation := ⟨matchMatter,step.id,exampleSale.seller,exampleSale.buyer,
  (dated 10 11 "Wahlrecht und Verjährungswirkung erläutert").occurrence,.yes,.yes,.yes⟩

def expense : Expense := ⟨"Notwendiger Transport",matchMatter,.transport,some 8640,"Cent",.yes,.yes⟩

def fittingExpense : InstallationExpense := ⟨⟨matchMatter,exampleSale.buyer,"Anlage A",.attached,
  (dated 10 3 "Ware an Anlage angebracht").occurrence,.yes,
  .firstAppeared (dated 10 4 "Mangel offenbar").occurrence .yes⟩,
  { expense with kind := .removal, id := "Notwendiges Entfernen aus Anlage A" },.yes⟩

def cureTiming : CureTiming := {
  notice := ⟨matchMatter, exampleSale.buyer, exampleSale.seller, (dated 10 5 "Mangelunterrichtung").occurrence, .yes⟩,
  actualCompletion := some ⟨matchMatter, exampleSale.seller, dated 10 15 "Nacherfüllung abgeschlossen", .yes⟩,
  timelyGivenTheActualNotice := .yes, noSubstantialInconvenience := .yes,
  natureOfThisGoodsConsidered := .yes, purposeForThisConsumerConsidered := .yes }

def interim : InterimSupply := ⟨matchMatter,step.id,"Ersatzgerät Z",(dated 10 12 "Ersatzgerät übergeben").occurrence,.yes,.yes,.yes⟩

def buyerProof : ReturnProof := ⟨matchMatter,(dated 10 27 "Zugeordneter Versandbeleg").occurrence,exampleSale.buyer,.yes⟩

def returnByWithdrawal : ReturnFacts := ⟨matchMatter,.withdrawal,(dated 10 23 "Rücktritt wirksam geworden").occurrence,.yes,some buyerProof⟩

def has (findings : List (Branch String)) (id : String) (test : Branch String → Bool := Branch.supported) : Bool :=
  findings.any fun b => b.id == "consumer-goods-" ++ id && test b

def leftOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

theorem usedPublicAuctionDisplacesOnlyTheSupplementaryRules :
    has (classificationRules context) "mixed-sale-and-service-classification" ∧
    has (inapplicableDefences context) "buyer-knowledge-exclusion-is-inapplicable" ∧
    has (inapplicableDefences context) "public-auction-liability-limitation-is-inapplicable" ∧
    has (classificationRules { context with auction := .examined exampleAuction }) "classification" ∧
    has (classificationRules { context with auction := .examined exampleAuction }) "used-public-auction-supplementary-rules-displaced" ∧
    has (classificationRules { context with auction := .examined exampleAuction }) "supplementary-consumer-sales-rules-apply"
      (·.guard.established false) ∧
    has (inapplicableDefences { context with auction := .examined exampleAuction }) "public-auction-liability-limitation-is-inapplicable"
      (·.guard.established false) ∧
    has (classificationRules { context with auction := .examined { exampleAuction with clearAndComprehensive := .no } })
      "supplementary-consumer-sales-rules-apply" ∧
    has (classificationRules { context with auction := .examined { exampleAuction with saleId := "Unbeteiligter Kauf" } })
      "supplementary-consumer-sales-rules-apply" leftOpen ∧
    has (classificationRules { context with soldUnderEnforcementOrOtherJudicialMeasures := .yes }) "classification"
      (·.guard.established false) ∧
    (context.toStatutoryScope { warranty.defect.statutory with consumerGoodsRulesApply := .no }).consumerGoodsRulesApply = .disputed := by decide

set_option maxHeartbeats 2600000 in
theorem defaultDeliveryRulesKeepAgreedTimingAndCalendarSeparate :
    has (deliveryTimingRules timing) "prompt-performance-demand" ∧
    has (deliveryTimingRules timing) "parties-may-perform-immediately" ∧
    timing.lastDeliveryDay = some (dated 10 31 "Dreißigster Tag").calendar.day ∧
    workedTiming.lastDeliveryDay = some (dated 11 2 "Nächster Werktag").calendar.day ∧
    (DeliveryTiming.lastDeliveryDay { workedTiming with holidays := [] }).isNone ∧
    has (deliveryTimingRules { timing with agreementDeterminesPerformanceTime := .yes }) "absolute-delivery-period"
      (·.guard.established false) ∧
    has (deliveryTimingRules { timing with conclusion := none }) "absolute-delivery-period" ∧
    has (deliveryTimingRules { timing with conclusion := none }) "absolute-delivery-day" leftOpen ∧
    (DeliveryTiming.lastDeliveryDay { timing with conclusion := some (dated 10 2 "Fremder Vertrag") }).isNone := by decide

set_option maxHeartbeats 3000000 in
theorem informationContentsAndTheirActualCommunicationAreSeparate :
    has (obligationToInformRules item step none) "must-inform-about-choice" ∧
    has (obligationToInformRules item step none) "must-inform-about-repair-extension" ∧
    has (obligationToInformRules item step (some informed)) "choice-information-given-in-time" ∧
    has (obligationToInformRules item step (some informed)) "repair-extension-information-given-in-time" ∧
    has (obligationToInformRules item step (some { informed with oneOffTwelveMonthsOnRepairCommunicated := .no }))
      "repair-extension-information-given-in-time" (·.guard.established false) ∧
    has (obligationToInformRules item step (some { informed with conveyed := step.begins }))
      "choice-information-given-in-time" leftOpen ∧
    has (obligationToInformRules item step (some { informed with cureId := "Fremde Nacherfüllung" }))
      "choice-information-given-in-time" (·.guard.established false) := by decide

set_option maxHeartbeats 3400000 in
theorem costAdvanceRepairPerformanceAndTemporarySubstitutionAreDistinct :
    has (advanceRules item (.necessaryCureExpense expense) .yes) "ascertained-consumer-expense-advance" ∧
    has (advanceRules item (.removalOrInstalling fittingExpense) .yes) "ascertained-consumer-expense-advance" ∧
    has (advanceRules item (.necessaryCureExpense { expense with quantifiedAmount := none }) .yes)
      "advance-for-necessary-consumer-expenses" ∧
    has (advanceRules item (.necessaryCureExpense { expense with quantifiedAmount := none }) .yes)
      "ascertained-consumer-expense-advance" leftOpen ∧
    has (cureTimingRules item cureTiming) "cure-completion-meets-consumer-requirements" ∧
    has (cureTimingRules item { cureTiming with noSubstantialInconvenience := .no })
      "cure-completion-meets-consumer-requirements" (·.guard.established false) ∧
    has (interimRules item step interim) "temporary-replacement-can-be-refurbished" ∧
    has (interimRules item { step with kind := .replacement } interim) "temporary-replacement-can-be-refurbished"
      (·.guard.established false) ∧
    has (interimRules item step { interim with entirelyFree := .no }) "free-replacement-during-repair"
      (·.guard.established false) := by decide

set_option maxHeartbeats 3000000 in
theorem returnCostsAndShipmentProofRequireTheMatchingUnwinding :
    has (returnRules item returnByWithdrawal) "trader-pays-goods-return-cost" ∧
    has (returnRules item returnByWithdrawal) "dispatch-proof-equivalent-to-return-for-348" ∧
    has (returnRules item { returnByWithdrawal with mode := .damagesInLieuOfWholePerformance }) "trader-pays-goods-return-cost" ∧
    has (returnRules item { returnByWithdrawal with mode := .other }) "trader-pays-goods-return-cost"
      (·.guard.established false) ∧
    has (returnRules item { returnByWithdrawal with deliveredBackProof := none }) "trader-pays-goods-return-cost" ∧
    has (returnRules item { returnByWithdrawal with deliveredBackProof := none }) "dispatch-proof-equivalent-to-return-for-348" leftOpen ∧
    has (returnRules item { returnByWithdrawal with deliveredBackProof := some { buyerProof with provedBy := "Unbeteiligte Person" } })
      "dispatch-proof-equivalent-to-return-for-348" (·.guard.established false) := by decide

private def sample (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"consumer-goods-" ++ id, description, findings, some exampleSale.asOf, [], []⟩

def cases : List PackageCase := [
  sample "consumer-role" "Die Unternehmerin verkauft eine bewegliche Ware an einen Verbraucher und übernimmt zusätzlich die Montage."
    (classificationRules context ++ inapplicableDefences context),
  sample "enforcement" "Die bezeichnete bewegliche Sache wird in der Zwangsvollstreckung verkauft."
    (classificationRules { context with soldUnderEnforcementOrOtherJudicialMeasures := .yes }),
  sample "auction-informed" "Bei der öffentlichen Versteigerung gebrauchter Ware stehen die klaren und umfassenden Angaben rechtzeitig leicht zur Verfügung."
    (classificationRules { context with auction := .examined exampleAuction } ++ inapplicableDefences { context with auction := .examined exampleAuction }),
  sample "auction-not-informed" "Dieselbe gebrauchte Ware wird öffentlich versteigert. Die Angaben zum ausgeschlossenen Untertitel fehlen ausdrücklich."
    (classificationRules { context with auction := .examined { exampleAuction with clearAndComprehensive := .no } }),
  sample "auction-online-only" "Eine Präsenzteilnahme steht in diesem Versteigerungsverfahren ausdrücklich nicht offen."
    (classificationRules { context with auction := .examined { exampleAuction with
      auction := { exampleAuction.auction with physicalParticipationOpenToConsumers := .no } } }),
  sample "foreign-auction" "Das belegte Auktionsverfahren betrifft einen anderen Kauf."
    (classificationRules { context with auction := .examined { exampleAuction with saleId := "Unbeteiligter Kauf" } }),
  sample "delivery-default" "Die Leistungszeit ist weder bestimmt noch aus den Umständen zu entnehmen. Der kalendarische Endpunkt steht fest."
    (deliveryTimingRules timing),
  sample "delivery-adjusted" "Der Dreißigtagespunkt fällt auf einen Sonnabend. Im angegebenen rechtlichen Fristzweig ist der erste nachfolgende Werktag belegt."
    (deliveryTimingRules workedTiming),
  sample "delivery-holiday-open" "Ohne Beleg für den nächsten möglichen Werktag bleibt das genaue Fristende offen."
    (deliveryTimingRules { workedTiming with holidays := [] }),
  sample "delivery-time-determined" "Die Vertragsparteien haben die Leistungszeit bestimmt."
    (deliveryTimingRules { timing with agreementDeterminesPerformanceTime := .yes }),
  sample "delivery-time-open" "Die Vertragszeit ist offen. Die Umstände liefern selbst keine Leistungszeit."
    (deliveryTimingRules { timing with agreementDeterminesPerformanceTime := .unknown }),
  sample "cure-information-complete" "Beide vorgeschriebenen Hinweise erreichen den Verbraucher vor der bezeichneten Nacherfüllung."
    (obligationToInformRules item step (some informed)),
  sample "cure-information-incomplete" "Die Information enthält das Wahlrecht. Der Hinweis auf die einmalige Verlängerung der Verjährung fehlt."
    (obligationToInformRules item step (some { informed with oneOffTwelveMonthsOnRepairCommunicated := .no })),
  sample "cure-information-chronology-open" "Information und Beginn der Durchführung liegen an derselben Zeitmarke. Die Reihenfolge ist offen."
    (obligationToInformRules item step (some { informed with conveyed := step.begins })),
  sample "cure-advance" "Der Nacherfüllungstransport ist erforderlich. Der von der Verbraucherin zu tragende Aufwand ist rechtlich beziffert."
    (advanceRules item (.necessaryCureExpense expense) .yes),
  sample "cure-advance-removal" "Die erforderlichen Kosten für das Entfernen der angebrachten Ware betreffen die gesetzlich erfasste Nacherfüllung."
    (advanceRules item (.removalOrInstalling fittingExpense) .yes),
  sample "cure-advance-open-amount" "Für denselben notwendigen Aufwand bleibt der genaue Betrag offen."
    (advanceRules item (.necessaryCureExpense { expense with quantifiedAmount := none }) .yes),
  sample "cure-advance-unnecessary" "Der Transport verursacht Kosten. Er ist für die konkrete Nacherfüllung entbehrlich."
    (advanceRules item (.necessaryCureExpense { expense with neededForCure := .no }) .yes),
  sample "cure-timing" "Die zugeordnete Nacherfüllung ist seit Mangelunterrichtung fristgerecht und ohne erhebliche Unannehmlichkeiten abgeschlossen."
    (cureTimingRules item cureTiming),
  sample "cure-timing-inconvenient" "Der rechtzeitige Abschluss verursacht erhebliche Unannehmlichkeiten für den Verbraucher."
    (cureTimingRules item { cureTiming with noSubstantialInconvenience := .no }),
  sample "interim-refurbished" "Der Unternehmer überlässt für die Nachbesserungszeit unentgeltlich ein überholtes Ersatzgerät."
    (interimRules item step interim),
  sample "interim-charge" "Der Unternehmer verlangt für die vorübergehende Nutzung eine Gebühr."
    (interimRules item step { interim with entirelyFree := .no }),
  sample "replacement-not-interim" "Die Lieferung soll die gekaufte Ware dauerhaft ersetzen."
    (interimRules item { step with kind := .replacement } interim),
  sample "return-proved" "Der Rücktritt ist wirksam. Die Verbraucherin legt einen zugeordneten Rücksendebeleg vor."
    (returnRules item returnByWithdrawal),
  sample "return-no-proof" "Der Rücktritt ist wirksam. Der Nachweis der Rücksendung bleibt offen."
    (returnRules item { returnByWithdrawal with deliveredBackProof := none }),
  sample "return-damages" "Der bezeichnete Sachmangel trägt wirksam Schadensersatz statt der ganzen Leistung."
    (returnRules item { returnByWithdrawal with mode := .damagesInLieuOfWholePerformance }),
  sample "return-other-basis" "Die Rückabwicklung beruht auf einer eigenständigen Grundlage außerhalb der beiden geregelten Zweige."
    (returnRules item { returnByWithdrawal with mode := .other })]

def package : Package := ⟨"consumer-goods-delivery", "Einordnung, Leistungszeit und Nacherfüllung im Verbrauchsgüterkauf (§§ 474–475 BGB)", cases⟩

end GermanLegalLean.BGB.ConsumerGoodsDelivery
