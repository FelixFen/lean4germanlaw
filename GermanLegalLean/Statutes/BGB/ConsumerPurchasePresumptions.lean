import GermanLegalLean.Statutes.BGB.ConsumerGoodsDelivery
import GermanLegalLean.Statutes.BGB.PurchaseRiskAndCosts

namespace GermanLegalLean.BGB.ConsumerPurchasePresumptions

open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open PurchaseRiskAndCosts (RiskCase TransferTime)
open PerformanceBreach (Record)

abbrev baselineSource := "bgb.477.1.1.manifestation-within-year-presumes-defect-at-risk"
abbrev incompatibleSource := "bgb.477.1.1.incompatible-kind-of-goods-or-condition"
abbrev animalSource := "bgb.477.1.2.six-month-period-for-live-animals"
abbrev digitalScopeSource := "bgb.477.2.1.continuous-digital-elements"
abbrev duringSupplySource := "bgb.477.2.1.manifestation-during-provision"
abbrev twoYearsSource := "bgb.477.2.1.manifestation-within-two-years-from-risk"
abbrev priorSupplySource := "bgb.477.2.1.presumption-for-supply-to-date"

structure Subject where
  context : ConsumerGoodsDelivery.Facts
  issue : String
  appliesToThisComponent : Evidence := .unknown
  deriving Repr

def Subject.scope (f : Subject) (source : String) : Guard := .all [f.context.supplementary,
  .check "Die Abweichung vom geschuldeten Zustand ist konkret bezeichnet" !f.issue.isEmpty,
  .fact "§ 477 ist im geprüften Rechtsstand auf diesen Kaufbestandteil anwendbar"
    f.appliesToThisComponent [source]]

inductive RiskOrigin where
  | assessed (affirmedForThisPurchase : Evidence)
  | fromRules (rules : RiskCase)
  deriving Repr

structure RiskDate where
  sale : String
  thing : String
  occurred : DatedOccurrence
  basis : RiskOrigin
  deriving Repr

def RiskDate.scope (r : RiskDate) (f : Subject) (source : String) : Guard :=
  let sale := f.context.sale
  .all [.check "Gefahrübergang gehört zu diesem Kauf und dieser Ware" (r.sale == sale.id && r.thing == sale.thing),
    r.occurred.scope sale.asOf "Gefahrübergang rechtlich und kalendarisch bestimmt" source,
    .check "Gefahrübergang liegt frühestens beim bezeichneten Vertragsschluss" (sale.conclusion.atTime ≤ r.occurred.occurrence.atTime),
    match r.basis with
    | .assessed e => .fact "Tatsächlicher Gefahrübergang wurde für genau diesen Kauf anderweitig rechtlich festgestellt" e [source]
    | .fromRules rules => .all [
        .check "Der Übergang wird aus der übereinstimmenden Kauf- und Parteienakte zugeordnet"
          (PurchaseDefectRemediesAndLimitation.sameSale rules.sale { sale with asOf := rules.sale.asOf } &&
            rules.sale.asOf ≤ sale.asOf && rules.setting == .consumerGoodsSale),
        .fact "Kalenderbeleg betraf den aus §§ 446 und 447 gefundenen ersten Gefahrübergang"
          (match rules.transferTime with
          | .known t => if t == r.occurred.occurrence.atTime then .yes else .disputed
          | .unknown => .unknown | .disputed => .disputed | .notYet | .notApplicable => .no)
          [PurchaseRiskAndCosts.deliveryRiskSource, PurchaseRiskAndCosts.shippingRiskSource, source]]]

inductive DeviationBasis where
  | requirements434 | requirements475b | unrelated | unknown | disputed
  deriving Repr

structure Manifestation where
  sale : String
  thing : String
  issue : String
  event : DatedOccurrence
  reference : DeviationBasis
  deviatingConditionObserved : Evidence := .unknown
  deriving Repr

def Manifestation.scope (m : Manifestation) (f : Subject) (source : String) : Guard := .all [
  .check "Beobachtung betrifft genau diesen Kauf, diese Ware und diese Abweichung"
    (m.sale == f.context.sale.id && m.thing == f.context.sale.thing && m.issue == f.issue),
  m.event.scope f.context.sale.asOf "Auftreten des konkreten abweichenden Zustands" source,
  .fact "Abweichung betrifft die Anforderungen nach § 434 oder § 475b"
    (match m.reference with
    | .requirements434 | .requirements475b => .yes | .unrelated => .no | .unknown => .unknown | .disputed => .disputed) [source],
  .fact "Von genau diesen Anforderungen abweichender Zustand ist bei diesem Auftreten belegt" m.deviatingConditionObserved [source]]

private def last (day : Deadlines.Date) (span : Deadlines.Span) : Option Deadlines.Date :=
  (Deadlines.evaluate .statute (.period day .event span .other)).lastDay?

private def byCalendarBound (m : Manifestation) (r : RiskDate) (span : Deadlines.Span) (source : String) : Guard := .all [
  .check "Der festgestellte Zustand zeigt sich ab Gefahrübergang" (r.occurred.occurrence.atTime ≤ m.event.occurrence.atTime),
  match last r.occurred.calendar.day span with
  | some day => .check s!"Auftreten liegt spätestens am letzten Kalendertag {Deadlines.dateText day}"
      ((compare m.event.calendar.day day).isLE)
  | none => .fact "Der maßgebliche kalenderrechtliche Zeitraum ist bestimmt" .unknown [source]]

inductive GoodsKind where
  | liveAnimal | otherGoods | unknown | disputed
  deriving Repr

structure OrdinaryFacts where
  subject : Subject
  risk : RiskDate
  kind : GoodsKind
  manifestation : Record Manifestation := {}
  incompatibleWithNatureOfGoods : Evidence := .unknown
  incompatibleWithThisDeviatingCondition : Evidence := .unknown
  contraryProofForThisDefectAtRisk : Evidence := .unknown
  deriving Repr

def OrdinaryFacts.inPresumptionWindow (f : OrdinaryFacts) (src : String) : Guard :=
  .all [f.subject.scope src, f.risk.scope f.subject src,
    f.manifestation.guard "Beobachtete Abweichung der Ware innerhalb der gesetzlichen Frist" [src] fun event => .all [
      event.scope f.subject src,
      match f.kind with
      | .liveAnimal => byCalendarBound event f.risk (.months 6) animalSource
      | .otherGoods => byCalendarBound event f.risk (.years 1) baselineSource
      | .unknown => .any [
          byCalendarBound event f.risk (.months 6) animalSource,
          .all [byCalendarBound event f.risk (.years 1) baselineSource,
            .fact "Einordnung als lebendes Tier oder andere Ware" .unknown [src, animalSource]]]
      | .disputed => .fact "Warenart ist widersprüchlich eingegeben" .disputed [src, animalSource]]]

def OrdinaryFacts.incompatible (f : OrdinaryFacts) : Guard := .any [
  .fact "Vermutung ist mit der Art der Ware unvereinbar" f.incompatibleWithNatureOfGoods [incompatibleSource],
  .fact "Vermutung ist mit der Art des abweichenden Zustands unvereinbar"
    f.incompatibleWithThisDeviatingCondition [incompatibleSource]]

def OrdinaryFacts.presumption (f : OrdinaryFacts) : Guard := .all [f.inPresumptionWindow baselineSource, .deny f.incompatible]

def OrdinaryFacts.rules (f : OrdinaryFacts) : List (Branch String) :=
  let subject := f.subject.context.sale.subject ++ ", Abweichung " ++ f.subject.issue
  let evidence := Guard.fact "Der genaue historische Mangel ist durch zugeordneten Gegenbeweis widerlegt"
    f.contraryProofForThisDefectAtRisk [baselineSource]
  let atRisk := f.risk.occurred.occurrence.atTime
  let remains := Guard.all [f.presumption, .deny evidence]
  [⟨"goods-at-risk-presumption-arises", [baselineSource], subject,
    "Der zeitlich qualifizierte abweichende Zustand trägt die Vermutung eines Mangels dieser Ware bereits bei Gefahrübergang.",
    f.presumption, if f.presumption.established then some atRisk else none⟩,
   ⟨"live-animal-six-month-window", [animalSource], subject,
    "Bei Kauf des lebenden Tieres fällt die beobachtete Abweichung in die Sechsmonatsfrist.",
    .all [f.inPresumptionWindow animalSource,
      .check "Bezeichnete Ware ist ein lebendes Tier" (match f.kind with | .liveAnimal => true | _ => false)], none⟩,
   ⟨"nature-of-goods-or-condition-excludes-presumption", [incompatibleSource], subject,
    "Die belegte Unvereinbarkeit schließt die Vermutung für diese Ware und Abweichung aus.",
    .all [f.inPresumptionWindow baselineSource, f.incompatible], none⟩,
   ⟨"presumption-continues-after-contrary-evidence-review", [baselineSource], subject,
    "Die gesetzliche Vermutung trägt den geprüften Mangel bei Gefahrübergang nach dem aktuellen Gegenbeweisstand.",
    remains, if remains.established then some atRisk else none⟩,
   ⟨"adjusted-burden-rebutted-by-proven-contrary-evidence", [baselineSource], subject,
    "Der auf diesen Sachverhalt bezogene Gegenbeweis entkräftet die Vermutung.",
    .all [f.presumption, evidence], none⟩]

inductive SupplyEnd where
  | endedBefore (time : Tick)
  | continuesThrough (time : Tick)
  | unknown | disputed
  deriving Repr

def SupplyEnd.covers (f : SupplyEnd) (atTime : Tick) : Guard :=
  let label := "Konkrete digitale Bereitstellung erfasst den Zeitpunkt"
  match f with
  | .endedBefore t => .check label (atTime < t)
  | .continuesThrough t => if atTime ≤ t then .top else .fact label .unknown [duringSupplySource]
  | .unknown => .fact label .unknown [duringSupplySource]
  | .disputed => .fact label .disputed [duringSupplySource]

def SupplyEnd.afterStart (f : SupplyEnd) (start : Tick) : Guard := match f with
  | .endedBefore t => .check "Belegtes Ende der Bereitstellung liegt nach ihrem Beginn" (start < t)
  | .continuesThrough t => .check "Festgestellte Bereitstellung reicht mindestens bis zu ihrem Beginn" (start ≤ t)
  | _ => .top

def SupplyEnd.description : SupplyEnd → String
  | .endedBefore t => s!" vor dem Ende bei t={t}"
  | .continuesThrough t => s!" mit Fortdauer belegt bis t={t}"
  | .unknown => " mit noch offenem Ende"
  | .disputed => " mit streitigem Ende"

structure SupplyScope where
  sale : String
  thing : String
  component : String
  starts : Tick
  ending : SupplyEnd
  legallyIdentifiedStart : Evidence := .unknown
  continuousSupplyAgreed : Evidence := .unknown
  goodWithDigitalElements : Evidence := .unknown
  deriving Repr

structure SupplyHistory where
  starts : Tick
  ending : SupplyEnd
  observedAt : Tick
  deriving Repr

def SupplyHistory.includes (f : SupplyHistory) (time : Tick) : Guard := .all [
  .check "Geprüfter Zeitpunkt liegt zwischen Beginn und Auftreten des Mangels" (f.starts ≤ time && time ≤ f.observedAt),
  f.ending.afterStart f.starts,
  if time == f.starts then .top else f.ending.covers time]

structure DigitalManifestation where
  condition : Manifestation
  component : String
  expectationAppliesToThisComponent : Evidence := .unknown
  deriving Repr

structure DigitalFacts where
  subject : Subject
  supply : SupplyScope
  risk : Option RiskDate := none
  manifestation : Record DigitalManifestation := {}
  contraryProofForThisSupplyPeriod : Evidence := .unknown
  deriving Repr

def DigitalFacts.scope (f : DigitalFacts) : Guard := .all [f.subject.scope digitalScopeSource,
  .check "Dauerbereitstellung gehört zum Kauf, der Ware und dem konkret bezeichneten digitalen Element"
    (f.supply.sale == f.subject.context.sale.id && f.supply.thing == f.subject.context.sale.thing && !f.supply.component.isEmpty),
  .check "Bereitstellung beginnt ab Vertragsschluss" (f.subject.context.sale.conclusion.atTime ≤ f.supply.starts),
  f.supply.ending.afterStart f.supply.starts,
  .fact "Die vertragsgegenständlichen digitalen Elemente sind für die Warenfunktion gesetzlich zugeordnet" f.supply.goodWithDigitalElements [digitalScopeSource],
  .fact "Gerade diese dauerhafte Bereitstellung ist im Kaufvertrag vereinbart" f.supply.continuousSupplyAgreed [digitalScopeSource],
  .fact "Beginn der rechtlich maßgeblichen Bereitstellung ist bestimmt" f.supply.legallyIdentifiedStart [digitalScopeSource]]

def DigitalFacts.qualifying (f : DigitalFacts) (src : String) (extra : Manifestation → Guard) : Guard :=
  .all [f.scope, f.manifestation.guard "Zugeordneter abweichender Zustand der geschuldeten digitalen Elemente" [src] fun event => .all [
    event.condition.scope f.subject src,
    .check "Beobachtung betrifft das individuell geprüfte digitale Element" (event.component == f.supply.component),
    .fact "Abweichender Zustand betrifft genau diese vertraglich geschuldete digitale Funktion"
      event.expectationAppliesToThisComponent [src],
    .check "Eine bisherige Dauer dieser Bereitstellung ist festgestellt"
      (f.supply.starts ≤ event.condition.event.occurrence.atTime),
    extra event.condition]]

def DigitalFacts.duringSupply (f : DigitalFacts) : Guard :=
  f.qualifying duringSupplySource (fun event => f.supply.ending.covers event.event.occurrence.atTime)

def DigitalFacts.withinTwoYears (f : DigitalFacts) : Guard :=
  f.qualifying twoYearsSource fun event => match f.risk with
    | some r => .all [r.scope f.subject twoYearsSource, byCalendarBound event r (.years 2) twoYearsSource]
    | none => .fact "Gefahrübergang als möglicher Zweijahresanker" .unknown [twoYearsSource]

def DigitalFacts.presumedHistory (f : DigitalFacts) : Option SupplyHistory :=
  if (f.duringSupply.established || f.withinTwoYears.established) then
    f.manifestation.selected.map fun item => ⟨f.supply.starts, f.supply.ending, item.condition.event.occurrence.atTime⟩
  else none

def DigitalFacts.rules (f : DigitalFacts) : List (Branch String) :=
  let subject := f.subject.context.sale.subject ++ ", digitales Element " ++ f.supply.component
  let supported := Guard.any [f.duringSupply, f.withinTwoYears]
  let rebutted := Guard.fact "Gegenbeweis zur vermuteten Mangelhaftigkeit dieses bisherigen Bereitstellungszeitraums"
    f.contraryProofForThisSupplyPeriod [priorSupplySource]
  let extent := (f.presumedHistory.map fun h => s!" Bereitstellung ab t={h.starts}{h.ending.description}, höchstens bis zum Auftreten t={h.observedAt}.").getD ""
  [⟨"digital-elements-contract-for-continuous-supply", [digitalScopeSource], subject,
    "Die qualifizierte dauerhafte Bereitstellung der konkret gekauften digitalen Elemente steht fest.", f.scope, none⟩,
   ⟨"digital-deviation-shows-during-supply", [duringSupplySource], subject,
    "Abweichung der digitalen Elemente zeigt sich innerhalb der vertraglichen Dauer der Bereitstellung.", f.duringSupply, none⟩,
   ⟨"digital-deviation-shows-within-two-years-from-risk", [twoYearsSource], subject,
    "Für die digitale Abweichung ist die Zweijahresalternative ab dem Gefahrübergang belegt.", f.withinTwoYears, none⟩,
   ⟨"digital-defect-presumed-for-past-supply-only", [priorSupplySource], subject,
    "Vermutung der Mangelhaftigkeit der bezeichneten digitalen Elemente für die bisherige Dauer der Bereitstellung." ++ extent,
    supported, f.presumedHistory.map (·.starts)⟩,
   ⟨"presumption-for-past-supply-remains-effective", [priorSupplySource], subject,
    "Die Vermutung trägt die bezeichnete frühere Dauer der Bereitstellung nach der derzeitigen Gegenbeweisprüfung." ++ extent,
    .all [supported, .deny rebutted], if rebutted.established false then f.presumedHistory.map (·.starts) else none⟩,
   ⟨"presumption-for-past-supply-rebutted", [priorSupplySource], subject,
    "Der anerkannte Gegenbeweis entkräftet die Vermutung für den konkret bezeichneten Zeitraum.",
    .all [supported, rebutted], none⟩]

namespace Examples

def date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) (name : String) : DatedOccurrence :=
  let moment : AvoidanceGrounds.Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩
  ⟨⟨name, moment.tick?.getD 0, .yes⟩, moment, .yes⟩

def time (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Tick :=
  (date year month day "Kalenderdatum").occurrence.atTime

def subject : Subject := {
  context := { ConsumerGoodsDelivery.context with
    sale := { ConsumerGoodsDelivery.exampleSale with asOf := time 2028 12 3 } },
  issue := "Abweichung B",
  appliesToThisComponent := .yes }

def risk : RiskDate := ⟨subject.context.sale.id, subject.context.sale.thing,
  date 2026 10 31 "Gefahrübergang des konkreten Kaufs", .assessed .yes⟩

def manifestation (event : DatedOccurrence) (basis : DeviationBasis := .requirements434) : Manifestation :=
  ⟨subject.context.sale.id, subject.context.sale.thing, subject.issue, event, basis, .yes⟩

def selected (value : α) : Record α := ⟨some value, .yes⟩

def ordinary : OrdinaryFacts := {
  subject, risk, kind := .otherGoods,
  manifestation := selected (manifestation (date 2027 10 31 "Abweichung am letzten Tag des Jahreszeitraums")),
  incompatibleWithNatureOfGoods := .no, incompatibleWithThisDeviatingCondition := .no,
  contraryProofForThisDefectAtRisk := .no }

def lastDayForAnimal : OrdinaryFacts := {
  ordinary with
  kind := .liveAnimal
  manifestation := selected (manifestation (date 2027 4 30 "Abweichung am letzten Tag der Sechsmonatsfrist")) }

def digitalElement := "Anwendungsfunktion D der Ware R-2"

def ongoingObservation (event : DatedOccurrence) (component : String := digitalElement) : DigitalManifestation :=
  ⟨manifestation event .requirements475b, component, .yes⟩

def digital : DigitalFacts := {
  subject,
  supply := ⟨subject.context.sale.id, subject.context.sale.thing, digitalElement, time 2026 11 1,
    .endedBefore (time 2028 6 1), .yes, .yes, .yes⟩,
  risk := some risk,
  manifestation := selected (ongoingObservation (date 2028 10 31 "Abweichung nach Bereitstellungsende am Ende der Zweijahresfrist")),
  contraryProofForThisSupplyPeriod := .no }

def stillSupplied : DigitalFacts := {
  digital with
  supply := { digital.supply with ending := .continuesThrough (time 2028 11 25) }
  manifestation := selected (ongoingObservation (date 2028 11 19 "Abweichung bei fortdauernder Bereitstellung nach mehr als zwei Jahren")) }

private def effect (bs : List (Branch String)) (id : String) (supported : Bool := true) : Bool :=
  bs.any fun b => b.id == id && b.guard.established supported

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 3500000 in
theorem ordinaryAndLiveAnimalHaveDifferentCalendarBoundaries :
    ordinary.presumption.established ∧
    ({ ordinary with kind := .liveAnimal } : OrdinaryFacts).presumption.established false ∧
    lastDayForAnimal.presumption.established ∧
    ({ ordinary with manifestation := selected (manifestation
      (date 2027 11 1 "Abweichung nach dem Jahresende")) } : OrdinaryFacts).presumption.established false ∧
    unresolved ({ ordinary with kind := .unknown } : OrdinaryFacts).presumption ∧
    ({ lastDayForAnimal with kind := .unknown } : OrdinaryFacts).presumption.established := by decide

set_option maxHeartbeats 3200000 in
theorem provenIncompatibilityBlocksOnlyThePresumptionAndRebuttalHasItsOwnStatus :
    let incompatible := { ordinary with incompatibleWithThisDeviatingCondition := .yes }
    let rebutted := { ordinary with contraryProofForThisDefectAtRisk := .yes }
    effect incompatible.rules "nature-of-goods-or-condition-excludes-presumption" ∧
    incompatible.presumption.established false ∧
    rebutted.presumption.established ∧
    effect rebutted.rules "presumption-continues-after-contrary-evidence-review" false ∧
    effect rebutted.rules "adjusted-burden-rebutted-by-proven-contrary-evidence" ∧
    unresolved ({ ordinary with incompatibleWithNatureOfGoods := .unknown } : OrdinaryFacts).presumption := by decide

set_option maxHeartbeats 4000000 in
theorem digitalAlternativesProveTheSameScopedPresumptionIndependently :
    digital.duringSupply.established false ∧ digital.withinTwoYears.established ∧
    stillSupplied.duringSupply.established ∧ stillSupplied.withinTwoYears.established false ∧
    ({ stillSupplied with risk := none } : DigitalFacts).presumedHistory.isSome ∧
    ({ digital with supply := { digital.supply with ending := .unknown } } : DigitalFacts).presumedHistory.isSome ∧
    ({ digital with manifestation := selected (ongoingObservation
      (date 2028 4 1 "Fremde Funktion") "Funktion eines anderen Geräts") } : DigitalFacts).presumedHistory.isNone := by decide

set_option maxHeartbeats 4500000 in
theorem digitalPresumptionRemainsLimitedToProvenPastSupply :
    ((digital.presumedHistory.map fun h => (h.includes (time 2028 4 1)).established).getD false) ∧
    ((digital.presumedHistory.map fun h => (h.includes (time 2028 7 1)).established false).getD false) ∧
    ((stillSupplied.presumedHistory.map fun h => (h.includes (time 2028 11 20)).established false).getD false) ∧
    effect ({ digital with contraryProofForThisSupplyPeriod := .yes } : DigitalFacts).rules
      "presumption-for-past-supply-remains-effective" false ∧
    effect ({ digital with contraryProofForThisSupplyPeriod := .yes } : DigitalFacts).rules
      "presumption-for-past-supply-rebutted" := by decide

set_option maxHeartbeats 2700000 in
theorem knownStartRemainsWithinPresumedSupplyWhenTheEndIsUnresolved :
    let unchangedStart := { digital with supply := { digital.supply with ending := .unknown } }
    (unchangedStart.presumedHistory.map fun h => (h.includes h.starts).established).getD false ∧
    (unchangedStart.presumedHistory.map fun h => unresolved (h.includes (h.starts + 1))).getD false := by decide

private def ordinaryCase (id description : String) (f : OrdinaryFacts) : PackageCase :=
  ⟨"consumer-presumption-" ++ id, description, f.rules, some f.subject.context.sale.asOf, [], []⟩

private def digitalCase (id description : String) (f : DigitalFacts) : PackageCase :=
  ⟨"consumer-presumption-" ++ id, description, f.rules, some f.subject.context.sale.asOf, [], []⟩

def cases : List PackageCase := [
  ordinaryCase "ordinary-last-day" "Die festgestellte Abweichung zeigt sich bei anderer Ware am letzten Tag des Jahreszeitraums." ordinary,
  ordinaryCase "ordinary-too-late" "Bei anderer Ware erscheint die Abweichung erstmals nach Ablauf des Jahreszeitraums."
    { ordinary with manifestation := selected (manifestation (date 2027 11 1 "Abweichung nach dem Jahresende")) },
  ordinaryCase "ordinary-unrelated" "Die beobachtete Abweichung betrifft keine Anforderung nach § 434 oder § 475b."
    { ordinary with manifestation := selected (manifestation (date 2027 4 15 "Andere Abweichung") .unrelated) },
  ordinaryCase "animal-last-day" "Die qualifizierte Abweichung zeigt sich beim lebenden Tier am 30. April und damit am letzten Tag der Sechsmonatsfrist." lastDayForAnimal,
  ordinaryCase "animal-too-late" "Geprüft wird ein lebendes Tier. Die Abweichung vom 31. Oktober ist später als der Sechsmonatszeitraum."
    { ordinary with kind := .liveAnimal },
  ordinaryCase "unknown-kind-short" "Die Warenart ist offen. Der Mangel zeigt sich bereits innerhalb des kürzeren Zeitraums."
    { lastDayForAnimal with kind := .unknown },
  ordinaryCase "unknown-kind-long" "Die Warenart ist offen. Nur der längere Zeitraum erfasst die Abweichung."
    { ordinary with kind := .unknown },
  ordinaryCase "incompatible-condition" "Die Art des abweichenden Zustands schließt die Vermutung im konkreten Fall aus."
    { ordinary with incompatibleWithThisDeviatingCondition := .yes },
  ordinaryCase "incompatible-unknown" "Eine mögliche Unvereinbarkeit wegen der Warenart wurde noch nicht bewertet."
    { ordinary with incompatibleWithNatureOfGoods := .unknown },
  ordinaryCase "contrary-proof" "Die gesetzliche Vermutung wäre anwendbar. Ein für genau diesen Mangel anerkannter Gegenbeweis entkräftet sie."
    { ordinary with contraryProofForThisDefectAtRisk := .yes },
  ordinaryCase "foreign-risk" "Ein belegtes Datum des Gefahrübergangs betrifft ein anderes Warenstück."
    { ordinary with risk := { risk with thing := "Warenstück R-3" } },
  digitalCase "digital-within-two-years" "Die Abweichung erscheint nach dem Bereitstellungsende und innerhalb von zwei Jahren nach Gefahrübergang." digital,
  digitalCase "digital-during-supply" "Die qualifizierte Abweichung erscheint nach zwei Jahren bei belegter fortdauernder Bereitstellung." stillSupplied,
  digitalCase "digital-no-risk-date" "Der Gefahrübergang bleibt offen. Der unabhängige Tatbestand während der Bereitstellung greift."
    { stillSupplied with risk := none },
  digitalCase "digital-end-open" "Die Zweijahresalternative ist belegt. Das Ende der bisherigen Bereitstellung bleibt offen."
    { digital with supply := { digital.supply with ending := .unknown } },
  digitalCase "digital-different-component" "Die beobachtete Abweichung bezieht sich auf ein fremdes digitales Element."
    { digital with manifestation := selected (ongoingObservation (date 2028 4 1 "Fremdes Element") "Funktion eines anderen Geräts") },
  digitalCase "digital-no-continuous-agreement" "Die Parteien haben keine Dauerbereitstellung des Elements vereinbart."
    { digital with supply := { digital.supply with continuousSupplyAgreed := .no } },
  digitalCase "digital-contrary-proof" "Ein anerkannter Gegenbeweis erfasst diese Bereitstellung. Die Vermutung verliert insoweit ihre Wirkung."
    { digital with contraryProofForThisSupplyPeriod := .yes }]

end Examples

def package : Package := ⟨"consumer-purchase-presumptions", "Beweislastumkehr im Verbrauchsgüterkauf (§ 477 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.ConsumerPurchasePresumptions
