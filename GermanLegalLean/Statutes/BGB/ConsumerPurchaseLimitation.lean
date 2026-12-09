import GermanLegalLean.Statutes.BGB.ConsumerGoodsDelivery

namespace GermanLegalLean.BGB.ConsumerPurchaseLimitation

open PurchaseCureAndDeadlines (Matter Kind)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open PerformanceBreach (Record)

abbrev ongoingSource := "bgb.475e.1.1.ongoing-digital-element-minimum"
abbrev updateSource := "bgb.475e.2.1.update-obligation-minimum"
abbrev discoverySource := "bgb.475e.3.1.first-manifestation-minimum"
abbrev returnSource := "bgb.475e.4.1.cure-or-guarantee-return-minimum"
abbrev repairSource := "bgb.475e.5.1.once-only-extension-of-original-limitation"

structure Context where
  item : ConsumerGoodsDelivery.CureItem
  claim : String
  assertedRightWithinThisDefectLimitation : Evidence := .unknown
  periodPurpose : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

def Context.asOf (f : Context) : Tick := f.item.context.sale.asOf

def Context.scope (f : Context) (source : String) : Guard := .all [f.item.scope source,
  .check "Rechtsanspruch wegen des konkret bezeichneten Mangels ist bestimmt" !f.claim.isEmpty,
  .fact "Gerade dieser Anspruch und Mangel sind der geprüften gesetzlichen Verjährung zugeordnet"
    f.assertedRightWithinThisDefectLimitation [source]]

structure ClaimAnchor where
  matter : Matter
  claim : String
  day : Deadlines.Date
  legallyDeterminedForThisClaim : Evidence := .unknown
  deriving Repr

def ClaimAnchor.scope (a : ClaimAnchor) (f : Context) (source label : String) : Guard := .all [
  a.matter.scope f.item.warranty,
  .check "Fristauslösender Sachverhalt ist genau diesem Anspruch zugeordnet" (a.claim == f.claim),
  .fact label a.legallyDeterminedForThisClaim [source]]

structure AgreedDuration where
  ending : ClaimAnchor
  continuedProvisionUnder475c : Evidence := .unknown
  deficiencyInThoseDigitalElements : Evidence := .unknown
  deriving Repr

inductive UpdateDuty where
  | agreedUnder475bThree | statutoryUnder475bFour | outside | unknown | disputed
  deriving Repr

structure UpdateBreach where
  ending : ClaimAnchor
  duty : UpdateDuty
  claimBecauseOfViolationOfThisDuty : Evidence := .unknown
  deriving Repr

structure Manifestation where
  matter : Matter
  claim : String
  firstAppearance : DatedOccurrence
  firstAppearanceOfThisDefect : Evidence := .unknown
  withinApplicableLimitationBeforeThisFloor : Evidence := .unknown
  deriving Repr

inductive RelinquishmentPurpose where
  | cure | guarantee | otherwise | unknown | disputed
  deriving Repr

structure Relinquishment where
  matter : Matter
  claim : String
  consumer : String
  recipient : String
  gaveToTraderDesignatedThirdParty : Evidence := .unknown
  handover : DatedOccurrence
  purpose : RelinquishmentPurpose
  legallyForThisCureOrGuarantee : Evidence := .unknown
  deriving Repr

inductive ReturnResult where
  | repaired | replaced | otherwise | unknown | disputed
  deriving Repr

structure ReturnedGoods where
  matter : Matter
  claim : String
  consumer : String
  handover : DatedOccurrence
  result : ReturnResult
  exactlyReturnedFromThisRelinquishment : Evidence := .unknown
  deriving Repr

structure ReturnCourse where
  surrender : Relinquishment
  handedBack : Option ReturnedGoods := none
  deriving Repr

structure RepairCompletion where
  matter : Matter
  claim : String
  cure : Kind
  completed : DatedOccurrence
  repairActuallyPerformedUnder439 : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Context
  ordinaryExpiry : Option ClaimAnchor := none
  originalPeriodLastDay : Option ClaimAnchor := none
  continuous : Record AgreedDuration := {}
  updating : Record UpdateBreach := {}
  manifestation : Record Manifestation := {}
  transferredBack : Record ReturnCourse := {}
  qualifyingRepair : Record RepairCompletion := {}
  deriving Repr

structure Bound where
  id : String
  source : String
  label : String
  applies : Guard
  last : Option Deadlines.Date := none
  deriving Repr

def Bound.findings (b : Bound) (subject : String) : List (Branch String) := [
  ⟨"purchase-limitation-" ++ b.id, [b.source], subject, b.label, b.applies, none⟩,
  ⟨"purchase-limitation-" ++ b.id ++ "-date", [b.source], subject,
   s!"Letzter Tag des hier geprüften Mindest- oder Verlängerungszeitraums: {(b.last.map Deadlines.dateText).getD "offen"}.",
   .all [b.applies, .fact "Kalendergrenze im konkreten Fristzweig ist bestimmt"
     (if b.last.isSome then .yes else .unknown) [b.source]], none⟩]

private def last (f : Context) (start : Deadlines.Date) (months : Nat) : Option Deadlines.Date :=
  (Deadlines.evaluate .statute (.period start .event (.months months) f.periodPurpose) f.holidays).lastDay?

def Facts.continuousBound (f : Facts) : Bound :=
  let c := f.context
  let src := ongoingSource
  ⟨"digital-elements", src, "Die Verjährung tritt frühestens zwölf Monate nach Ende der qualifizierten Dauerbereitstellung ein.",
    .all [c.scope src, f.continuous.guard "Dieselben digitalen Elemente werden gemäß § 475c Abs. 1 Satz 1 dauerhaft bereitgestellt" [src] fun p =>
      .all [p.ending.scope c src "Ende der vereinbarten Dauerbereitstellung rechtlich bestimmt",
        .fact "Es besteht die konkrete Dauerbereitstellung nach § 475c Abs. 1 Satz 1" p.continuedProvisionUnder475c [src],
        .fact "Der geprüfte Anspruch betrifft einen Mangel dieser konkreten digitalen Elemente" p.deficiencyInThoseDigitalElements [src]]],
    f.continuous.selected.bind (fun p => last c p.ending.day 12)⟩

def Facts.updateBound (f : Facts) : Bound :=
  let c := f.context
  let src := updateSource
  ⟨"updating", src, "Der Anspruch wegen Verletzung der Aktualisierungspflicht verjährt frühestens zwölf Monate nach Ende des Aktualisierungszeitraums.",
    .all [c.scope src, f.updating.guard "Verletzung der gesetzlichen Aktualisierungspflicht für genau diesen Anspruch" [src] fun p =>
      .all [p.ending.scope c src "Ende der konkret betroffenen Aktualisierungspflicht rechtlich bestimmt",
        .fact "Aktualisierungspflicht beruht auf § 475b Absatz 3 oder 4"
          (match p.duty with
           | .agreedUnder475bThree | .statutoryUnder475bFour => .yes | .outside => .no | .unknown => .unknown | .disputed => .disputed) [src],
        .fact "Anspruch beruht auf der Verletzung genau dieser Pflicht" p.claimBecauseOfViolationOfThisDuty [src]]],
    f.updating.selected.bind (fun p => last c p.ending.day 12)⟩

def Facts.discoveryBound (f : Facts) : Bound :=
  let c := f.context
  let src := discoverySource
  ⟨"first-manifestation", src, "Die Verjährung tritt frühestens vier Monate nach der ersten rechtlich zugeordneten Manifestation ein.",
    .all [c.scope src, f.manifestation.guard "Erstes Auftreten genau dieses Mangels innerhalb der dafür maßgeblichen Verjährungsfrist" [src] fun p =>
      .all [p.matter.scope c.item.warranty, .check "Erstes Auftreten betrifft denselben Anspruch" (p.claim == c.claim),
        p.firstAppearance.scope c.asOf "Erstes Auftreten des Mangels" src,
        .check "Erstes gesetzlich relevantes Auftreten liegt frühestens beim bezeichneten Kauf"
          (c.item.context.sale.conclusion.atTime ≤ p.firstAppearance.occurrence.atTime),
        .fact "Datum des allerersten Auftretens dieses Mangels belegt" p.firstAppearanceOfThisDefect [src],
        .fact "Erstes Auftreten liegt innerhalb der für genau diesen Anspruch unabhängig von dieser Mindestfrist bestimmten Verjährungsfrist"
          p.withinApplicableLimitationBeforeThisFloor [src]]],
    f.manifestation.selected.bind (fun p => last c p.firstAppearance.calendar.day 4)⟩

def ReturnCourse.qualifies (p : ReturnCourse) (c : Context) : Guard :=
  let src := returnSource
  let sale := c.item.context.sale
  let s := p.surrender
  .all [s.matter.scope c.item.warranty,
    .check "Hingabe erfolgte durch diesen Verbraucher und betrifft genau diesen Kaufanspruch"
      (s.claim == c.claim && s.consumer == sale.buyer && !s.recipient.isEmpty && s.recipient != sale.buyer),
    .any [.check "Unternehmer erhielt die Ware" (s.recipient == sale.seller),
      .fact "Dritter erhielt sie auf Veranlassung eben dieses Unternehmers" s.gaveToTraderDesignatedThirdParty [src]],
    .fact "Ware wurde zur Nacherfüllung oder zur Erfüllung dieser Garantie übergeben"
      (match s.purpose with | .cure | .guarantee => .yes | .otherwise => .no | .unknown => .unknown | .disputed => .disputed) [src],
    s.handover.scope c.asOf "Hingabe vor dem Rückerhalt" src,
    .check "Hingabe zur Nacherfüllung oder Garantieerfüllung erfolgt frühestens beim Kauf"
      (sale.conclusion.atTime ≤ s.handover.occurrence.atTime),
    .fact "Hingabe ist genau dieser Nacherfüllung oder Garantieerfüllung zugeordnet" s.legallyForThisCureOrGuarantee [src],
    match p.handedBack with
    | none => .fact "Rückerhalt der nachgebesserten oder ersetzten Ware durch den Verbraucher" .unknown [src]
    | some r => .all [r.matter.scope c.item.warranty,
        .check "Rückerhalt betrifft denselben Anspruch und Verbraucher" (r.claim == c.claim && r.consumer == sale.buyer),
        r.handover.scope c.asOf "Tatsächliche Übergabe der nachgebesserten oder ersetzten Ware an den Verbraucher" src,
        .fact "Rückerhalt folgt auf diese Hingabe"
          (let start := s.handover.occurrence.atTime
           let returned := r.handover.occurrence.atTime
           if start < returned then .yes else if start == returned then .unknown else .no) [src],
        .fact "Erhaltene Ware ist die nachgebesserte oder ersetzte Ware aus dieser Hingabe"
          (match r.result with | .repaired | .replaced => .yes | .otherwise => .no | .unknown => .unknown | .disputed => .disputed) [src],
        .fact "Rechtlich einschlägiger Rückerhalt aus genau diesem Vorgang" r.exactlyReturnedFromThisRelinquishment [src]]]

def Facts.returnBound (f : Facts) : Bound :=
  let c := f.context
  let src := returnSource
  ⟨"repaired-or-replaced-goods-return", src, "Die Verjährung tritt frühestens zwei Monate nach Rückerhalt der nachgebesserten oder ersetzten Ware ein.",
    .all [c.scope src, f.transferredBack.guard "Hingabe und Rückerhalt derselben Nacherfüllung oder Garantieerfüllung" [src]
      (·.qualifies c)],
    f.transferredBack.selected.bind (fun p => p.handedBack.bind (fun r => last c r.handover.calendar.day 2))⟩

def Facts.repairBound (f : Facts) : Bound :=
  let c := f.context
  let src := repairSource
  ⟨"one-off-repair-extension", src, "Die geleistete Nachbesserung verlängert die ursprüngliche Verjährungsfrist einmalig um zwölf Monate.",
    .all [c.scope src, f.qualifyingRepair.guard "Ausgeführte Nacherfüllung durch Nachbesserung gemäß § 439" [src] fun p => .all [
      p.matter.scope c.item.warranty, .check "Nachbesserung gehört zum selben Anspruch und zur maßgeblichen Erfüllungsart"
        (p.claim == c.claim && p.cure == .repair),
      p.completed.scope c.asOf "Geleistete Nachbesserung" src,
      .check "Geleistete Nachbesserung folgt dem bezeichneten Kauf"
        (c.item.context.sale.conclusion.atTime ≤ p.completed.occurrence.atTime),
        .fact "Nacherfüllung durch Nachbesserung für genau diesen Anspruch tatsächlich geleistet"
          p.repairActuallyPerformedUnder439 [src]]],
    f.originalPeriodLastDay.bind (fun o =>
      if (o.scope c src "Enddatum der ursprünglichen, vor dieser einmaligen Verlängerung geltenden Verjährungsfrist").established then
        (Deadlines.evaluate .statute (.extended o.day (.months 12) c.periodPurpose) c.holidays).lastDay?
      else none)⟩

def Facts.allBounds (f : Facts) : List Bound :=
  [f.continuousBound, f.updateBound, f.discoveryBound, f.returnBound, f.repairBound]

def Facts.establishedLastDay (f : Facts) : Option Deadlines.Date := do
  let base ← f.ordinaryExpiry
  if !(Guard.all [f.context.scope discoverySource, base.scope f.context discoverySource
      "Letzter Tag aus den anderweitig anwendbaren Verjährungsregeln"]).established then none
  else
    let bounds := f.allBounds
    if !(bounds.all (fun b => b.applies.established false || (b.applies.established && b.last.isSome))) then none
    else some ((bounds.filterMap (fun b => if b.applies.established then b.last else none)).foldl
      (fun a b => if (compare a b).isLT then b else a) base.day)

def Facts.rules (f : Facts) : List (Branch String) :=
  let subject := f.context.item.context.sale.subject ++ ", Anspruch " ++ f.context.claim
  f.allBounds.flatMap (·.findings subject) ++ [
    ⟨"purchase-limitation-combined-date", [ongoingSource, updateSource, discoverySource, returnSource, repairSource], subject,
      s!"Letzter Tag aus dem belegten Zusammenwirken der gewöhnlichen Verjährung und der einschlägigen Sonderfristen: {(f.establishedLastDay.map Deadlines.dateText).getD "offen"}.",
      .all [f.context.scope discoverySource, .fact "Gewöhnliche Grenze und alle einschlägigen Sonderzweige sind ausreichend geklärt"
        (if f.establishedLastDay.isSome then .yes else .unknown) [discoverySource]], none⟩]

def calendarDay (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month day

def claimContext : Context := ⟨ConsumerGoodsDelivery.item, "Mängelanspruch R-2", .yes, .other, []⟩

def sampleAnchor (year : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : ClaimAnchor :=
  ⟨ConsumerGoodsDelivery.matchMatter, claimContext.claim, calendarDay year m d, .yes⟩

def noneRecorded : Record α := ⟨none,.yes⟩
def only (f : α) : Record α := ⟨some f,.yes⟩

def baseline : Facts := ⟨claimContext,some (sampleAnchor 2027 1 1),some (sampleAnchor 2027 1 1),
  noneRecorded,noneRecorded,noneRecorded,noneRecorded,noneRecorded⟩

def ongoing : AgreedDuration := ⟨sampleAnchor 2026 12 31,.yes,.yes⟩
def requiredUpdate : UpdateBreach := ⟨sampleAnchor 2027 3 31,.statutoryUnder475bFour,.yes⟩
def discovered : Manifestation := ⟨ConsumerGoodsDelivery.matchMatter,claimContext.claim,
  ConsumerGoodsDelivery.dated 10 31 "Mangel erschien an diesem Tag erstmalig",.yes,.yes⟩

def received : ReturnCourse := ⟨⟨ConsumerGoodsDelivery.matchMatter,claimContext.claim,
  ConsumerGoodsDelivery.exampleSale.buyer,"Serviceannahme D",.yes,
  ConsumerGoodsDelivery.dated 11 2 "Ware an vom Verkäufer beauftragten Dritten gegeben",.guarantee,.yes⟩,
  some ⟨ConsumerGoodsDelivery.matchMatter,claimContext.claim,ConsumerGoodsDelivery.exampleSale.buyer,
    ConsumerGoodsDelivery.dated 11 30 "Ersatzware an Verbraucherin zurückgegeben",.replaced,.yes⟩⟩

def finishedRepair : RepairCompletion := ⟨ConsumerGoodsDelivery.matchMatter,claimContext.claim,.repair,
  ConsumerGoodsDelivery.dated 10 14 "Nachbesserung abgeschlossen",.yes⟩

def unresolvedBound (b : Bound) : Bool := !b.applies.established && !b.applies.established false

set_option maxHeartbeats 2600000 in
theorem digitalSupplyAndUpdatePeriodsHaveDifferentBoundaries :
    (Facts.continuousBound { baseline with continuous := only ongoing }).applies.established ∧
    (Facts.continuousBound { baseline with continuous := only ongoing }).last = some (calendarDay 2027 12 31) ∧
    (Facts.updateBound { baseline with updating := only requiredUpdate }).last = some (calendarDay 2028 3 31) ∧
    (Facts.updateBound { baseline with updating := only { requiredUpdate with duty := .outside } }).applies.established false ∧
    (Facts.updateBound { baseline with updating := only { requiredUpdate with
      ending := { requiredUpdate.ending with claim := "Anderer Anspruch" } } }).applies.established false := by decide

set_option maxHeartbeats 2400000 in
theorem firstAppearanceNeedsTheSeparateLimitationWindowAndUsesCalendarMonths :
    (Facts.discoveryBound { baseline with manifestation := only discovered }).applies.established ∧
    (Facts.discoveryBound { baseline with manifestation := only discovered }).last = some (calendarDay 2027 2 28) ∧
    (Facts.discoveryBound { baseline with manifestation := only { discovered with
      withinApplicableLimitationBeforeThisFloor := .no } }).applies.established false ∧
    unresolvedBound (Facts.discoveryBound { baseline with manifestation := only { discovered with
      withinApplicableLimitationBeforeThisFloor := .unknown } }) := by decide

set_option maxHeartbeats 2600000 in
theorem twoMonthFloorUsesTheActualReturnOfGoodsAndTheSameGuaranteeProcess :
    (Facts.returnBound { baseline with transferredBack := only received }).applies.established ∧
    (Facts.returnBound { baseline with transferredBack := only received }).last = some (calendarDay 2027 1 30) ∧
    unresolvedBound (Facts.returnBound { baseline with transferredBack := only { received with handedBack := none } }) ∧
    (Facts.returnBound { baseline with transferredBack := only { received with surrender := { received.surrender with
      gaveToTraderDesignatedThirdParty := .no } } }).applies.established false ∧
    (Facts.returnBound { baseline with transferredBack := only { received with
      handedBack := received.handedBack.map (fun r => { r with consumer := "Anderer Verbraucher" }) } }).applies.established false := by decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem repairExtendsOnlyTheOriginalPeriodAndTheLatestSupportedBoundaryControls :
    (Facts.repairBound { baseline with qualifyingRepair := only finishedRepair }).last = some (calendarDay 2028 1 1) ∧
    (Facts.repairBound { baseline with qualifyingRepair := only { finishedRepair with
      completed := ConsumerGoodsDelivery.dated 10 28 "Weitere abgeschlossene Nachbesserung" } }).last =
      some (calendarDay 2028 1 1) ∧
    (Facts.repairBound { baseline with qualifyingRepair := only { finishedRepair with cure := .replacement } }).applies.established false ∧
    (Facts.repairBound { baseline with qualifyingRepair := only finishedRepair, originalPeriodLastDay := none }).applies.established ∧
    (Facts.repairBound { baseline with qualifyingRepair := only finishedRepair, originalPeriodLastDay := none }).last = none ∧
    (Facts.establishedLastDay { baseline with
      qualifyingRepair := only finishedRepair, updating := only requiredUpdate,
      continuous := only ongoing, transferredBack := only received, manifestation := only discovered }) = some (calendarDay 2028 3 31) ∧
    (Facts.establishedLastDay { baseline with qualifyingRepair := only finishedRepair, updating := {} }).isNone := by decide

private def sampleCase (id description : String) (facts : Facts) : PackageCase :=
  ⟨"consumer-limitation-" ++ id,description,facts.rules,some facts.context.asOf,[],[]⟩

def cases : List PackageCase := [
  sampleCase "ongoing" "Der Anspruch betrifft dieselben dauerhaft bereitgestellten digitalen Elemente. Die Dauerbereitstellung endet am 31. Dezember 2026."
    { baseline with continuous := only ongoing },
  sampleCase "different-digital-part" "Der bekannte Bereitstellungszeitraum betrifft einen anderen Bestandteil des Kaufs."
    { baseline with continuous := only { ongoing with deficiencyInThoseDigitalElements := .no } },
  sampleCase "update-breach" "Der bestimmte Anspruch betrifft die Verletzung der gesetzlichen Aktualisierungspflicht mit feststehendem Enddatum."
    { baseline with updating := only requiredUpdate },
  sampleCase "wrong-update" "Der Aktualisierungszeitraum gehört zu einem anderen Anspruch."
    { baseline with updating := only { requiredUpdate with ending := { requiredUpdate.ending with claim := "Anderer Anspruch" } } },
  sampleCase "first-showing" "Der Mangel zeigt sich erstmals am 31. Oktober innerhalb der einschlägigen Frist."
    { baseline with manifestation := only discovered },
  sampleCase "showing-too-late" "Das erste Auftreten des Mangels fällt außerhalb der rechtlich bestimmten Ausgangsfrist."
    { baseline with manifestation := only { discovered with withinApplicableLimitationBeforeThisFloor := .no } },
  sampleCase "return" "Der Käufer übergibt die Ware an einen vom Verkäufer beauftragten Garantiepartner. Die Ersatzware geht beim Käufer ein."
    { baseline with transferredBack := only received },
  sampleCase "return-unknown" "Eine rechtlich zugeordnete Rückgabe an den Verbraucher wurde noch nicht festgestellt."
    { baseline with transferredBack := only { received with handedBack := none } },
  sampleCase "unappointed-recipient" "Die Sache geht dem Dritten aus eigener Wahl des Verbrauchers zu. Eine Veranlassung durch den Unternehmer fehlt."
    { baseline with transferredBack := only { received with surrender := { received.surrender with gaveToTraderDesignatedThirdParty := .no } } },
  sampleCase "repair" "Der Unternehmer leistet Nachbesserung. Das Ende der ursprünglichen Frist ist belegt."
    { baseline with qualifyingRepair := only finishedRepair },
  sampleCase "replacement" "Der Unternehmer liefert eine Ersatzware. Eine Nachbesserung erfolgt ausdrücklich nicht."
    { baseline with qualifyingRepair := only { finishedRepair with cure := .replacement } },
  sampleCase "repair-original-end-open" "Die Nachbesserung trägt die gesetzliche Verlängerung. Das Datum des ursprünglichen Fristendes bleibt offen."
    { baseline with qualifyingRepair := only finishedRepair, originalPeriodLastDay := none },
  sampleCase "several-bounds" "Fünf geprüfte Tatbestände ergeben unterschiedliche kalenderbezogene Grenzen für denselben Mangelanspruch."
    { baseline with
      qualifyingRepair := only finishedRepair, updating := only requiredUpdate,
      continuous := only ongoing, transferredBack := only received, manifestation := only discovered },
  sampleCase "one-bound-unresolved" "Nachbesserung ist tatsächlich geleistet. Ob ein längerer Schutz aus der Aktualisierungspflicht folgt, bleibt offen."
    { baseline with qualifyingRepair := only finishedRepair, updating := {} }]

def package : Package := ⟨"consumer-purchase-limitation", "Besondere Verjährungsgrenzen für Mängelansprüche im Verbrauchsgüterkauf (§ 475e BGB)", cases⟩

end GermanLegalLean.BGB.ConsumerPurchaseLimitation
