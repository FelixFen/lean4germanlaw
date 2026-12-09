import GermanLegalLean.Statutes.BGB.ConsumerPurchaseLimitation
import GermanLegalLean.Statutes.BGB.ConsumerGoodsDigitalElements

namespace GermanLegalLean.BGB.ConsumerPurchaseLimitationFromDigital

open ConsumerPurchaseLimitation (Bound ClaimAnchor ongoingSource updateSource)
open ConsumerGoodsDigitalElements (RequirementBasis)
open DigitalProductConformity (Interval UpdateRef)
open DigitalProductScope (UnitRef)
open PurchaseCureAndDeadlines (Matter)

structure CalendarEnd where
  exclusiveBoundary : AvoidanceGrounds.Moment
  legalEndDay : Deadlines.Date
  correspondsToTheLegalEndOfPeriod : Evidence := .unknown
  deriving Repr

def CalendarEnd.links (date : CalendarEnd) (period : Option Interval) (source : String) : Guard := .all [
  match period with
  | none => .fact "Ende des digitalen Zeitraums ist im vorgelagerten Modul noch offen" .unknown [source]
  | some interval =>
    .check "Kalenderbeleg ist der exklusiven Grenze genau dieses geprüften Zeitraums zugeordnet"
      (date.exclusiveBoundary.tick? == some interval.endsBefore),
  .check "Der rechtliche Endtag passt zum Datum des Endereignisses oder bei Mitternacht zum unmittelbar vorangehenden Tag"
    ((compare date.legalEndDay date.exclusiveBoundary.day).isEq ||
      (date.exclusiveBoundary.second.val == 0 &&
        (compare (date.legalEndDay.addDays 1) date.exclusiveBoundary.day).isEq)),
  .fact s!"Rechtlich einschlägiger Endtag {Deadlines.dateText date.legalEndDay} ist aus genau diesem Zeitraum ermittelt"
    date.correspondsToTheLegalEndOfPeriod [source]]

structure Link where
  quality : ConsumerGoodsDigitalElements.Facts
  unit : UnitRef
  matter : Matter
  claim : String
  claimConcernsThisDigitalDuty : Evidence := .unknown
  deriving Repr

def Link.scope (l : Link) (c : ConsumerPurchaseLimitation.Context) (source : String) : Guard :=
  let original := l.quality.context.sale
  let reviewed := c.item.context.sale
  .all [l.quality.goodsScope, l.matter.scope c.item.warranty,
    .check "Periodenprüfung und Verjährungsprüfung betreffen denselben Kauf, die Parteien und das konkrete Element"
      (PurchaseDefectRemediesAndLimitation.sameSale original { reviewed with asOf := original.asOf } &&
        original.asOf ≤ reviewed.asOf && l.unit == l.quality.context.unit && l.claim == c.claim),
    .fact "Der bezeichnete Mangelanspruch betrifft gerade diesen digitalen Verpflichtungsausschnitt"
      l.claimConcernsThisDigitalDuty [source]]

private def Link.anchor (l : Link) (ending : CalendarEnd) : ClaimAnchor := ⟨l.matter,l.claim,ending.legalEndDay,.yes⟩

private def scopedBound (b : Bound) (conditions : Guard) : Bound :=
  let applies := Guard.all [conditions, b.applies]
  { b with applies, last := if applies.established then b.last else none }

def continuous (f : ConsumerPurchaseLimitation.Facts) (l : Link) (endOfSupply : CalendarEnd) : Bound :=
  let scope := Guard.all [l.scope f.context ongoingSource, l.quality.periodSupport,
    endOfSupply.links l.quality.actualPeriod ongoingSource]
  let supplied : ConsumerPurchaseLimitation.AgreedDuration := ⟨l.anchor endOfSupply,.yes,.yes⟩
  let withSupply := { f with continuous := ⟨some supplied,.yes⟩ }
  scopedBound withSupply.continuousBound scope

def Link.breachOfUpdate (l : Link) (ref : UpdateRef) (basis : RequirementBasis) (reviewedAt : Tick) : Guard :=
  let originals := l.quality.updates.filter fun r => r.ref == ref && r.basis == basis
  .all [.check "Aktualisierung gehört zum bezeichneten digitalen Element" (ref.unit == l.unit),
    match originals with
    | [] => .fact "Bezeichneter Updatepflichtbefund fehlt" .unknown [basis.source]
    | [record] =>
      let reviewedBefore := l.quality.context.now
      let establishedThen := Guard.all [record.required l.quality.context l.quality.expectedUpdates reviewedBefore,
        .deny (record.observedCompliance l.quality.context l.quality.expectedUpdates reviewedBefore)]
      if reviewedBefore == reviewedAt then establishedThen else
        .any [establishedThen, .fact "Ob die zu einem früheren Stand geprüfte Pflicht inzwischen verletzt wurde, bleibt offen"
          .unknown [basis.source]]
    | _ => .fact "Widersprechende oder doppelte Befunde zur bezeichneten Aktualisierung" .disputed [basis.source]]

def updating (f : ConsumerPurchaseLimitation.Facts) (l : Link) (ref : UpdateRef)
    (basis : RequirementBasis) (endOfUpdating : CalendarEnd) : Bound :=
  let scope := Guard.all [l.scope f.context updateSource, l.breachOfUpdate ref basis f.context.asOf,
    endOfUpdating.links (l.quality.updatePeriod ref basis) updateSource]
  let rule : ConsumerPurchaseLimitation.UpdateDuty := match basis with
    | .contractual => .agreedUnder475bThree | .objective => .statutoryUnder475bFour
  let breached := ⟨l.anchor endOfUpdating,rule,.yes⟩
  let withUpdate := { f with updating := ⟨some breached,.yes⟩ }
  scopedBound withUpdate.updateBound scope

namespace Examples

open ConsumerPurchaseLimitation (baseline claimContext calendarDay)

def date (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : AvoidanceGrounds.Moment :=
  ⟨calendarDay y m d, 0⟩

def time (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Tick :=
  (date y m d).tick?.getD 0

def sample := ConsumerGoodsDelivery.context

def productLink : DigitalProductScope.LinkedThing := {
  id := sample.sale.thing
  relation := .connected
  contractIsSaleOfGoods := .yes
  thingCanFunctionWithoutProduct := .no
  whichDigitalSupplySellerOwesIsInDoubt := .no
  thingAlsoCoveredByThisContract := .yes }

def goods : ConsumerGoodsDigitalElements.GoodsContext := {
  purchase := sample
  conclusion := some ConsumerGoodsDelivery.examplePurchase
  digital := {
    contract := sample.roles
    asOf := sample.sale.asOf
    product := {
      id := "Steuerdienst T für das Warenstück R-2"
      kind := .service { enablesProcessing := .yes }
      objectOfPromisedSupplyByTrader := .yes
      carrier := .noPhysicalCarrier }
    price := .monetary
    transition := .contractFrom2022
    linked := .linked productLink
    exceptions := {
      telecommunications := .notTelecom
      treatmentUnder630a := .no
      gambling := {gamblingService := .no}
      financialService := .no
      software := {provisionOfSoftware := .no}
      publicEvent := {toThePublic := .no}
      informationWithinReferencedIwg := .no } } }

def supplied := time 2026 10 5

def supplyEnd : CalendarEnd := ⟨date 2027 1 1,calendarDay 2026 12 31,.yes⟩
def updateEnd : CalendarEnd := ⟨date 2027 4 1,calendarDay 2027 3 31,.yes⟩
def securityUpdate : UpdateRef := ⟨goods.unit,"Sicherheitsupdate für T"⟩

def missingUpdate : ConsumerGoodsDigitalElements.UpdateRecord := {
  ref := securityUpdate
  feature := "Absicherung der Verbindung T"
  basis := .objective
  becameRelevant := ConsumerGoodsDelivery.dated 10 9 "Gesetzlich erforderliche Aktualisierung" |>.occurrence
  requiredOrAgreed := .yes
  lastProvision := ⟨some (time 2026 10 31),.yes⟩
  lastInformation := ⟨some (time 2026 11 2),.yes⟩
  releases := ⟨none,.yes⟩
  notices := ⟨none,.yes⟩
  deviation := ⟨none,.yes⟩ }

def quality : ConsumerGoodsDigitalElements.Facts := {
  context := goods
  part := .digital goods.digital.product.id
  undertaking := .bySeller .yes
  provision := .ongoingWithAgreedPeriod ⟨goods.unit,⟨supplied,time 2027 1 1⟩,.yes⟩
  expectedUpdates := some ⟨goods.unit,⟨supplied,time 2027 4 1⟩,.yes,.yes,.yes⟩
  updates := [missingUpdate] }

def linked : Link := ⟨quality,goods.unit,ConsumerGoodsDelivery.matchMatter,claimContext.claim,.yes⟩

def samePurchaseOtherElement : Link := { linked with unit := { linked.unit with product := "Ein fremdes digitales Element" } }

def incomplete : Link := { linked with quality := { quality with updates := [{ missingUpdate with releases := {}, notices := {} }] } }

def atEarlierAssessment (when : Tick) : Link :=
  let purchase := { goods.purchase with sale := { goods.purchase.sale with asOf := when } }
  let earlier := { goods with purchase, digital := { goods.digital with asOf := when } }
  { linked with quality := { quality with context := earlier } }

set_option maxHeartbeats 5900000 in
set_option maxRecDepth 8192 in
theorem samePurchaseAndDifferentStatutoryPeriodsProduceDifferentMinimumDates :
  (continuous baseline linked supplyEnd).applies.established ∧
  (continuous baseline linked supplyEnd).last = some (calendarDay 2027 12 31) ∧
  (updating baseline linked securityUpdate .objective updateEnd).applies.established ∧
  (updating baseline linked securityUpdate .objective updateEnd).last = some (calendarDay 2028 3 31) ∧
  (continuous baseline linked updateEnd).applies.established false ∧
  (updating baseline linked securityUpdate .objective supplyEnd).applies.established false := by decide

set_option maxHeartbeats 5300000 in
set_option maxRecDepth 8192 in
theorem unrelatedElementAndOpenUpdatePerformanceDoNotSupplyAConfirmedMinimum :
  (continuous baseline samePurchaseOtherElement supplyEnd).applies.established false ∧
  (updating baseline { linked with claim := "Ein anderer Anspruch" } securityUpdate .objective updateEnd).applies.established false ∧
  !(updating baseline incomplete securityUpdate .objective updateEnd).applies.established ∧
  !(updating baseline incomplete securityUpdate .objective updateEnd).applies.established false ∧
  (updating baseline incomplete securityUpdate .objective updateEnd).last.isNone := by decide

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem earlyReviewBeforeDueDateLeavesLaterUpdateBreachOpen :
  let beforeDue := updating baseline (atEarlierAssessment (time 2026 10 19)) securityUpdate .objective updateEnd
  let afterDue := updating baseline (atEarlierAssessment (time 2026 11 15)) securityUpdate .objective updateEnd
  !beforeDue.applies.established ∧ !beforeDue.applies.established false ∧ beforeDue.last.isNone ∧
  afterDue.applies.established ∧ afterDue.last = some (calendarDay 2028 3 31) := by decide

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem calendarEndDayMustMatchItsExclusiveBoundary :
  let futureDay := { updateEnd with legalEndDay := calendarDay 2031 3 31 }
  let olderDay := { supplyEnd with legalEndDay := calendarDay 2026 12 29 }
  (updating baseline linked securityUpdate .objective futureDay).applies.established false ∧
  (updating baseline linked securityUpdate .objective futureDay).last.isNone ∧
  (continuous baseline linked olderDay).applies.established false ∧
  (continuous baseline linked { supplyEnd with legalEndDay := calendarDay 2027 1 1 }).applies.established := by decide

private def demo (id description : String) (supply update : Bound) : PackageCase :=
  let subject := sample.sale.subject ++ ", Anspruch " ++ claimContext.claim
  ⟨"consumer-limitation-lean-link-" ++ id,description,supply.findings subject ++ update.findings subject,
    some claimContext.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "durations" "Die geprüfte Dauerbereitstellung endet am 31. Dezember. Der gesonderte Aktualisierungszeitraum läuft drei Monate länger, und das erforderliche Update wurde bis zum Prüfungszeitpunkt nicht bereitgestellt."
    (continuous baseline linked supplyEnd) (updating baseline linked securityUpdate .objective updateEnd),
  demo "swapped" "Die beiden vollständig ermittelten Endzeitpunkte wurden mit dem jeweils anderen Zeitbereich verbunden."
    (continuous baseline linked updateEnd) (updating baseline linked securityUpdate .objective supplyEnd),
  demo "open-availability" "Für das richtige digitale Element ist die Dauerbereitstellung belegt. Aus der Akte bleibt offen, ob das geschuldete Update rechtzeitig bereitgestellt oder angekündigt wurde."
    (continuous baseline linked supplyEnd) (updating baseline incomplete securityUpdate .objective updateEnd),
  demo "earlier-review" "Beim Stand der älteren Updateakte war die Frist noch offen. Die Akte bestimmt daher keinen späteren Verstoß."
    (continuous baseline linked supplyEnd)
    (updating baseline (atEarlierAssessment (time 2026 10 19)) securityUpdate .objective updateEnd),
  demo "wrong-calendar-day" "Die benannten rechtlichen Endtage sind zu weit von den belegten Zeitgrenzen entfernt."
    (continuous baseline linked { supplyEnd with legalEndDay := calendarDay 2026 12 29 })
    (updating baseline linked securityUpdate .objective { updateEnd with legalEndDay := calendarDay 2031 3 31 }),
  demo "unrelated" "Die Dauerprüfung betrifft ein anderes digitales Element. Die Aktualisierungsprüfung wurde einem anderen Anspruch zugeordnet."
    (continuous baseline samePurchaseOtherElement supplyEnd)
    (updating baseline { linked with claim := "Ein anderer Anspruch" } securityUpdate .objective updateEnd)]

end Examples
end GermanLegalLean.BGB.ConsumerPurchaseLimitationFromDigital
