import GermanLegalLean.Statutes.BGB.PurchaseProductConformity
import GermanLegalLean.Statutes.BGB.FindCompletion

namespace GermanLegalLean.BGB.PurchaseDefectRemediesAndLimitation

open AvoidanceGrounds (Moment Observation)
open PerformanceBreach (Occurrence Record)
open PurchaseObligationsAndLegalDefects (Sale LegalDefectCase RightRef)

abbrev commonRemedySource := "bgb.437.1.defect-and-applicable-remedy-conditions"
abbrev cureSource := "bgb.437.1.1.cure"
abbrev withdrawalSource := "bgb.437.1.2.withdrawal"
abbrev reductionSource := "bgb.437.1.2.price-reduction"
abbrev damagesSource := "bgb.437.1.3.damages"
abbrev expenseSource := "bgb.437.1.3.wasted-expenses"
abbrev titleThirtySource := "bgb.438.1.1.1.a.third-party-title-thirty-years"
abbrev registryThirtySource := "bgb.438.1.1.1.b.registered-right-thirty-years"
abbrev buildingFiveSource := "bgb.438.1.1.2.a.building-five-years"
abbrev componentFiveSource := "bgb.438.1.1.2.b.building-goods-five-years"
abbrev residualTwoSource := "bgb.438.1.1.3.residual-two-years"
abbrev handoverSource := "bgb.438.2.1.land-possession-starts-limitation"
abbrev deliverySource := "bgb.438.2.1.delivery-starts-limitation"
abbrev fraudulentSource := "bgb.438.3.1.fraud-standard-limitation"
abbrev fiveFloorSource := "bgb.438.3.2.building-duration-floor"
abbrev limitationWithdrawalSource := "bgb.438.4.1.withdrawal-subject-to-section-218"
abbrev withholdAfterTimeSource := "bgb.438.4.2.buyer-may-withhold-price"
abbrev sellerWithdrawalSource := "bgb.438.4.3.seller-may-withdraw"
abbrev limitationReductionSource := "bgb.438.5.1.reduction-subject-to-limitation"
abbrev limitationScopeSource := "bgb.438.1.1.claim-scope"

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"purchase-defect-" ++ id, sources, subject, outcome, guard, if guard.established then t else none⟩

private def eventObserved (f : Occurrence) (time : Tick) (label source : String) : Guard :=
  .all [.check "Ereignis gehört zu einer bestimmten Fallakte" !f.name.isEmpty, f.observed time label [source]]

private def sameOccurrence (a b : Occurrence) : Bool := a.name == b.name && a.atTime == b.atTime

structure DatedOccurrence where
  occurrence : Occurrence
  calendar : Moment
  assignmentLegallyDetermined : Evidence := .unknown
  deriving Repr

def DatedOccurrence.scope (e : DatedOccurrence) (time : Tick) (label source : String) : Guard :=
  .all [eventObserved e.occurrence time label source,
    match e.calendar.tick? with
    | some t => .check "Kalenderzeitpunkt ist genau diesem Ereignis zugeordnet" (t == e.occurrence.atTime)
    | none => .fact "Kalenderzuordnung zum Ereignistick liegt im unterstützten Zeitraum" .unknown [source],
    .fact "Rechtlich einschlägiger Kalendertag ist für das konkret bezeichnete Ereignis festgestellt"
      e.assignmentLegallyDetermined [source]]

structure StatutoryScope where
  sale : Sale
  conclusion : Option DatedOccurrence
  consumerGoodsRulesApply : Evidence := .unknown
  salesWarrantiesApplyToThisComponent : Evidence := .unknown
  deriving Repr

inductive Edition where
  | before2022 | from2022BeforeRepairAct | current | unknown | disputed
  deriving BEq, DecidableEq, Repr

private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip y m d

private def strictlyEarlier (a b : Deadlines.Date) : Bool := (compare a b).isLT
private def through (a b : Deadlines.Date) : Bool := (compare a b).isLE

def StatutoryScope.edition (f : StatutoryScope) : Edition :=
  match f.conclusion with
  | none => .unknown
  | some e => match e.assignmentLegallyDetermined with
    | .disputed => .disputed
    | .yes =>
      if !(sameOccurrence f.sale.conclusion e.occurrence) || !(e.scope f.sale.asOf "Abschlussdatum" cureSource).established then
        .unknown
      else if strictlyEarlier e.calendar.day (day 2022 1 1) then .before2022
      else if strictlyEarlier e.calendar.day (day 2026 7 31) then .from2022BeforeRepairAct
      else .current
    | _ => .unknown

def StatutoryScope.current (f : StatutoryScope) (source : String) : Guard :=
  .all [f.sale.scope source,
    .fact "Geprüfte kaufrechtliche Vorschriften gelten für genau diesen Vertragsbestandteil"
      f.salesWarrantiesApplyToThisComponent [source],
    match f.edition with
    | .current => .fact "Art. 229 §§ 58, 72 EGBGB lassen die geprüfte Fassung für den rechtlich zugeordneten Vertragsschluss zu" .yes [source]
    | .before2022 => .fact "Art. 229 § 58 EGBGB führt auf die gesondert zu prüfende Fassung bis 31. Dezember 2021" .no [source]
    | .from2022BeforeRepairAct => .fact "Art. 229 § 72 EGBGB führt auf die gesondert zu prüfende Fassung bis 22. Juli 2026" .no [source]
    | .unknown => .fact "Rechtlich zugeordneter Vertragsschluss für die Fassung nach Art. 229 §§ 58, 72 EGBGB" .unknown [source]
    | .disputed => .fact "Rechtlich zugeordneter Vertragsschluss für die Fassung nach Art. 229 §§ 58, 72 EGBGB" .disputed [source]]

def StatutoryScope.setting (f : StatutoryScope) (consumer : Bool) (source : String) : Guard :=
  let applicable := Guard.fact "Für diesen konkreten Vertragsbestandteil gilt der Untertitel zum Verbrauchsgüterkauf"
    f.consumerGoodsRulesApply [source]
  if consumer then applicable else .deny applicable

inductive DefectKind where
  | material | legal | wrongDelivery
  deriving BEq, Repr

structure ExternalDefect where
  sale : String
  thing : String
  item : String
  reference : Tick
  kind : DefectKind
  legallyEstablishedUnderRelevantDefectRule : Evidence := .unknown
  deriving Repr

inductive DefectBasis where
  | factual (review : PurchaseProductConformity.Facts) (specificFinding : String)
  | legal (review : LegalDefectCase) (right : RightRef) (falseRegistry : Bool)
  | external (finding : ExternalDefect)
  | unknown | disputed
  deriving Repr

structure DefectCase where
  statutory : StatutoryScope
  defect : String
  kind : DefectKind
  reference : Tick
  basis : DefectBasis
  deriving Repr

def sameSale (a b : Sale) : Bool :=
  a.id == b.id && a.thing == b.thing && a.seller == b.seller && a.buyer == b.buyer &&
    a.asOf == b.asOf && sameOccurrence a.conclusion b.conclusion

def DefectCase.idGuard (f : DefectCase) (source : String) : Guard :=
  let sale := f.statutory.sale
  .all [f.statutory.current source,
    .check "Geprüfter Mangel ist konkret bezeichnet und sein Bezugspunkt liegt zwischen Kauf und Bewertung"
      (!f.defect.isEmpty && sale.conclusion.atTime ≤ f.reference && f.reference ≤ sale.asOf)]

private def selectedDefect (grounds : List Guard) (source : String) : Guard :=
  if grounds.isEmpty then .fact "Konkreter Mangelbefund ist in der zugeordneten Akte noch offen" .unknown [source]
  else .any grounds

def DefectCase.defectGuard (f : DefectCase) (source : String) : Guard :=
  let sale := f.statutory.sale
  let basis := match f.basis with
    | .external e => Guard.all [
      .check "Gesondert festgestellter Mangel ist diesem Kauf, dieser Sache, diesem Bezugszeitpunkt und diesem Defekt zugeordnet"
        (e.sale == sale.id && e.thing == sale.thing && e.item == f.defect && e.reference == f.reference && e.kind == f.kind),
      .fact "Konkreter Mangel ist nach der einschlägigen gesetzlichen Mangelregel rechtlich festgestellt"
        e.legallyEstablishedUnderRelevantDefectRule [source]]
    | .factual model finding => .all [
      .check "§-434-Akte betrifft denselben Kauf, denselben Gefahrübergang und den bezeichneten Befund"
        (sameSale sale model.exam.sale && model.exam.riskAt == some f.reference &&
          !finding.isEmpty && f.defect == finding && (f.kind == .material || f.kind == .wrongDelivery)),
      (match f.statutory.conclusion, model.exam.conclusionDay with
      | some purchase, some day => .check "Beide Prüfungen verwenden den gleichen rechtlich zugeordneten Vertragsschlusstag"
          (compare purchase.calendar.day day == .eq)
      | _, _ => .fact "Gleicher rechtlicher Vertragsschlusstag in beiden Prüfungen" .unknown [source]),
      (match model.exam.setting with
      | .consumerGoodsSale => f.statutory.setting true source
      | .businessToBusiness | .consumerToConsumer | .other => f.statutory.setting false source
      | .unknown => .fact "Abstimmung zum Verbrauchsgüterkauf in der Sachmängelakte" .unknown [source]
      | .disputed => .fact "Abstimmung zum Verbrauchsgüterkauf in der Sachmängelakte" .disputed [source]),
      selectedDefect (model.rules.filterMap fun b =>
        if b.subject == finding && decide
          (b.outcome = if f.kind == .wrongDelivery then PurchaseProductConformity.Effect.wrongThingEquivalent
            else PurchaseProductConformity.Effect.materialDefect) then some b.guard else none) source]
    | .legal model right falseEntry => .all [
      .check "§-435-Akte betrifft denselben Kauf und denselben maßgeblichen Zeitpunkt"
        (sameSale sale model.sale && model.reference == f.reference && f.kind == .legal &&
          right.right == f.defect),
      right.scope sale f.reference,
      selectedDefect ((PurchaseObligationsAndLegalDefects.legalDefectRules model).filterMap fun branch =>
        let named := if falseEntry then s!"{sale.subject}, Grundbucheintragung {right.right}"
          else s!"{sale.subject}, Drittrecht {right.right}"
        if branch.subject == named && decide
          (branch.outcome = if falseEntry then PurchaseObligationsAndLegalDefects.Effect.legalDefectByFalseRegistration
            else PurchaseObligationsAndLegalDefects.Effect.legalDefectByThirdPartyRight) then some branch.guard else none) source]
    | .unknown => .fact "Beleg des konkret bezeichneten Sach- oder Rechtsmangels" .unknown [source]
    | .disputed => .fact "Beleg des konkret bezeichneten Sach- oder Rechtsmangels" .disputed [source]
  .all [f.idGuard source, basis]

def DefectCase.subject (f : DefectCase) : String :=
  f.statutory.sale.subject ++ ", " ++ f.defect

structure WarrantyContext where
  defect : DefectCase
  noOtherProvisionBarsThisRoute : Evidence := .unknown
  deriving Repr

def WarrantyContext.scope (f : WarrantyContext) (source : String) : Guard := .all [
  f.defect.defectGuard source,
  .fact "Für diesen genauen Mangel und die geprüfte Rechtsfolge greift kein anderweitiger gesetzlicher oder wirksamer vertraglicher Ausschluss"
    f.noOtherProvisionBarsThisRoute (([source, commonRemedySource]).eraseDups)]

inductive Remedy where
  | cure | withdrawal | reduction | directDamages | insteadDamages | postContractImpossibility
  | initialImpediment | wastedExpenses
  deriving BEq, Repr

def Remedy.source : Remedy → String
  | .cure => cureSource | .withdrawal => withdrawalSource | .reduction => reductionSource
  | .wastedExpenses => expenseSource | _ => damagesSource

def Remedy.route : Remedy → String
  | .cure => "Nacherfüllung nach § 439"
  | .withdrawal => "Rücktritt nach §§ 440, 323 und 326 Abs. 5"
  | .reduction => "Minderung nach § 441"
  | .directDamages => "Schadensersatz nach § 280 Abs. 1 neben der Leistung"
  | .insteadDamages => "Schadensersatz statt der Leistung nach §§ 280, 281"
  | .postContractImpossibility => "Schadensersatz statt der Leistung nach §§ 280, 283"
  | .initialImpediment => "Schadensersatz statt der Leistung nach § 311a Abs. 2"
  | .wastedExpenses => "Aufwendungsersatz nach § 284"

def Remedy.key : Remedy → String
  | .cure => "cure" | .withdrawal => "withdrawal" | .reduction => "reduction" | .directDamages => "direct-damages"
  | .insteadDamages => "instead-damages" | .postContractImpossibility => "post-contract-impossibility"
  | .initialImpediment => "initial-impediment" | .wastedExpenses => "wasted-expenses"

def remedyRouteRule (f : WarrantyContext) (r : Remedy) : Branch String :=
  let source := r.source
  branch ("remedy-route-" ++ r.key) [source, commonRemedySource] f.defect.subject
    s!"§ 437 eröffnet für den bezeichneten Mangel den Prüfungsweg {r.route}. Die weiteren Voraussetzungen werden für diesen Rechtsbehelf gesondert geprüft."
    (f.scope source)

inductive WaiverPurpose where
  | withdrawalOrReduction | damagesOrExpenses
  deriving BEq, Repr

inductive WaiverAuthority where
  | ordinaryPurchase | consumerGoodsPurchase
  deriving Repr

def WaiverAuthority.label : WaiverAuthority → WaiverPurpose → String
  | .ordinaryPurchase, .withdrawalOrReduction => "§ 323 Abs. 2 oder § 440 BGB"
  | .ordinaryPurchase, .damagesOrExpenses => "§ 281 Abs. 2 oder § 440 BGB"
  | .consumerGoodsPurchase, .withdrawalOrReduction => "§ 475d Abs. 1 BGB"
  | .consumerGoodsPurchase, .damagesOrExpenses => "§ 475d Abs. 2 BGB"

def WaiverAuthority.applies (rule : WaiverAuthority) (f : DefectCase) (source : String) : Guard :=
  f.statutory.setting (match rule with | .ordinaryPurchase => false | .consumerGoodsPurchase => true) source

inductive RemedialPeriod where
  | failedAfterAppropriateDeadline (date : Occurrence) (legallyQualifies : Evidence)
  | waivedUnder (authority : WaiverAuthority) (purpose : WaiverPurpose) (legallyQualifies : Evidence)
  | derivedWaiver (authority : WaiverAuthority) (sale thing defect : String) (reference asOf : Tick)
      (purpose : WaiverPurpose) (grounds : Guard)
  | stillRunning | missing | unknown | disputed
  deriving Repr

def RemedialPeriod.scope (r : RemedialPeriod) (f : DefectCase) (source : String) (requested : WaiverPurpose)
    (reviewAt : Tick := f.statutory.sale.asOf) : Guard :=
  match r with
  | .failedAfterAppropriateDeadline e qualifies => .all [
      eventObserved e reviewAt "Erfolgloser Ablauf der maßgeblichen Nacherfüllungsfrist" source,
      .check "Erfolgloser Ablauf folgt zeitlich auf den Bezugspunkt dieses Mangels" (f.reference ≤ e.atTime),
      .fact "Bis zu diesem rechtlich festgestellten Ablauf wurde nicht wie geschuldet nacherfüllt" qualifies [source]]
  | .waivedUnder rule purpose qualifies => .all [rule.applies f source,
      .check "Die anderweitig festgestellte Fristausnahme gehört zum geprüften Rechtsbehelf" (purpose == requested),
      .fact s!"Eine dem konkreten Recht und Mangel zugeordnete Fristbefreiung nach {rule.label purpose} ist rechtlich belegt"
        qualifies [source]]
  | .derivedWaiver rule sale thing defect reference asOf purpose grounds => .all [rule.applies f source,
      .check s!"Fristausnahme nach {rule.label purpose} gehört zu Kauf, Sache, Mangel und Bewertungszeit dieser Prüfung"
        (sale == f.statutory.sale.id && thing == f.statutory.sale.thing && defect == f.defect &&
          reference == f.reference && asOf == reviewAt),
      .check "Die abgeleitete Fristausnahme gehört zu dem konkret geprüften Recht" (purpose == requested),
      grounds]
  | .stillRunning | .missing => .bottom
  | .unknown => .fact "Angemessene Nacherfüllungsfrist ist erfolglos abgelaufen oder entbehrlich" .unknown [source]
  | .disputed => .fact "Angemessene Nacherfüllungsfrist ist erfolglos abgelaufen oder entbehrlich" .disputed [source]

structure WithdrawalConditions where
  context : WarrantyContext
  performanceDue : Evidence := .unknown
  incompleteDeliveryAndNoInterestOrDefect : Evidence := .unknown
  materialBreach : Evidence := .unknown
  noExclusionUnder323Para6 : Evidence := .unknown
  cureNotRequiredUnder275 : Evidence := .unknown
  deadline : RemedialPeriod := .unknown
  deriving Repr

def WithdrawalConditions.conditions (w : WithdrawalConditions) (reduction : Bool)
    (reviewAt : Tick := w.context.defect.statutory.sale.asOf) : Guard :=
  let source := if reduction then reductionSource else withdrawalSource
  .all [w.context.scope source,
    .fact "Die konkret beeinträchtigte Leistung war fällig" w.performanceDue [source],
    .fact "Der behauptete Rücktrittsumfang ist bei Teilleistung oder Schlechtleistung rechtlich bestimmt"
      w.incompleteDeliveryAndNoInterestOrDefect [source],
    .fact "§ 323 Abs. 6 sperrt den Rücktritt in dieser konkreten Sachlage nicht" w.noExclusionUnder323Para6 [source],
    if reduction then .top else .fact "Verletzung ist beim konkret geprüften Rücktrittsumfang erheblich"
      w.materialBreach [source],
    .any [w.deadline.scope w.context.defect source .withdrawalOrReduction reviewAt,
      .fact "Nacherfüllung ist nach § 275 Abs. 1 bis 3 im geprüften Umfang rechtlich nicht geschuldet"
        w.cureNotRequiredUnder275 [source]]]

def withdrawalRouteConditionsRule (w : WithdrawalConditions) (reduction : Bool) : Branch String :=
  let source := if reduction then reductionSource else withdrawalSource
  branch (if reduction then "positive-reduction-route-conditions" else "positive-withdrawal-route-conditions") [source]
    w.context.defect.subject
    (if reduction then "Die konkret untersuchten Grundvoraussetzungen für den Minderungsweg nach § 437 Nr. 2 liegen vor. Die Erklärung und die betragsmäßigen Wirkungen sind gesondert zu prüfen."
     else "Die konkret untersuchten Grundvoraussetzungen für den Rücktrittsweg nach § 437 Nr. 2 liegen vor. Erklärung und die besondere Sperre des § 218 bleiben getrennt.")
    (w.conditions reduction)

structure DamageConditions where
  context : WarrantyContext
  dueBreach : Evidence := .unknown
  causallyResultingLoss : Evidence := .unknown
  sellerResponsible : Evidence := .unknown
  failureGroundReallyApplies : Evidence := .unknown
  lossWithinCompensationScope : Evidence := .unknown
  insteadOfPerformanceScopeAllowed : Evidence := .unknown
  initialImpediment : Evidence := .unknown
  initialImpedimentKnownOrCulpablyUnknown : Evidence := .unknown
  deadline : RemedialPeriod := .unknown
  deriving Repr

def DamageConditions.grounds (f : DamageConditions) (route : Remedy) : Guard :=
  let source := damagesSource
  .all [f.context.scope source,
    match route with
    | .initialImpediment => .all [
      .fact "Das konkrete Leistungshindernis nach § 275 bestand bereits bei Vertragsschluss" f.initialImpediment [source],
      .fact "Verkäufer kannte das anfängliche Leistungshindernis oder hat seine Unkenntnis zu vertreten"
        f.initialImpedimentKnownOrCulpablyUnknown [source],
      .fact "Der Umfang des Schadensersatzes statt der Leistung ist rechtlich eröffnet"
        f.insteadOfPerformanceScopeAllowed [source]]
    | .directDamages | .insteadDamages | .postContractImpossibility =>
      .all [.fact "Eine fällige Pflicht ist im konkret bezeichneten Umfang verletzt" f.dueBreach [source],
        .fact "Verkäufer hat die bezeichnete Pflichtverletzung zu vertreten" f.sellerResponsible [source],
        .fact "Der genau ausgewählte gesetzliche Leistungs- oder Pflichtverletzungsgrund ist festgestellt"
          f.failureGroundReallyApplies [source],
        if route == .directDamages then .top else
          .fact "Der Umfang des Schadensersatzes statt der Leistung ist rechtlich eröffnet"
            f.insteadOfPerformanceScopeAllowed [source],
        if route == .insteadDamages then f.deadline.scope f.context.defect source .damagesOrExpenses else .top]
    | _ => .bottom]

def DamageConditions.assessed (f : DamageConditions) (route : Remedy) : Guard :=
  let source := damagesSource
  .all [f.grounds route,
    .fact "Der konkret bezeichnete Schaden beruht gerade auf dem maßgeblichen Mangel oder Leistungshindernis"
      f.causallyResultingLoss [source],
    .fact "Der konkret geltend gemachte Schaden ist im geprüften Umfang rechtlich ersatzfähig"
      f.lossWithinCompensationScope [source]]

def damagesConditionsRule (f : DamageConditions) (route : Remedy) : Branch String :=
  branch ("damage-conditions-" ++ route.key) [damagesSource] f.context.defect.subject
    s!"Die konkret untersuchten Voraussetzungen für {route.route} wegen des bezeichneten Mangels sind gestützt."
    (f.assessed route)

structure WastedExpensesConditions where
  damageBasis : DamageConditions
  substituteRoute : Remedy
  reasonableExpensesInReliance : Evidence := .unknown
  purposeWouldHaveBeenAchieved : Evidence := .unknown
  deriving Repr

def wastedExpensesRule (f : WastedExpensesConditions) : Branch String :=
  let source := expenseSource
  let d := f.damageBasis
  branch "wasted-expenses-as-alternative-to-damages-instead" [source] d.context.defect.subject
    "Für die konkret bezeichneten Vertrauensaufwendungen trägt der gesetzliche Prüfungsweg nach § 284 anstelle des Schadensersatzes statt der Leistung."
    (.all [d.context.scope source,
      .check "Als Alternative wird ein Weg des Schadensersatzes statt der Leistung geprüft"
        (f.substituteRoute == .insteadDamages || f.substituteRoute == .postContractImpossibility ||
          f.substituteRoute == .initialImpediment),
      d.grounds f.substituteRoute,
      .fact "Aufwendungen wurden im Vertrauen auf den Leistungserhalt gemacht und durften billigerweise gemacht werden"
        f.reasonableExpensesInReliance [source],
      .fact "Zweck der Aufwendungen wäre ohne die betreffende Pflichtverletzung erreicht worden"
        f.purposeWouldHaveBeenAchieved [source]])

inductive LimitedClaimKind where
  | cure | damages | expenses | withdrawal | priceReduction | other | unknown | disputed
  deriving BEq, Repr

def LimitedClaimKind.within438 : LimitedClaimKind → Evidence
  | .cure | .damages | .expenses => .yes
  | .withdrawal | .priceReduction | .other => .no
  | .unknown => .unknown | .disputed => .disputed

structure ClaimRef where
  id : String
  sale : String
  defect : String
  kind : LimitedClaimKind
  legallyIdentifiedForLimitation : Evidence := .unknown
  deriving Repr

def ClaimRef.scope (r : ClaimRef) (f : DefectCase) (source : String) : Guard := .all [
  .check "Zu prüfender Anspruch ist derselben Kaufsache und demselben Mangel zugeordnet"
    (!r.id.isEmpty && r.sale == f.statutory.sale.id && r.defect == f.defect),
  .fact "Geprüft ist ein Anspruch aus § 437 Nr. 1 oder 3 im angegebenen tatsächlichen oder gesetzlichen Gegenfall"
    r.kind.within438 [source],
  .fact "Der Anspruch ist für diese konkrete Verjährungsfrage rechtlich abgegrenzt"
    r.legallyIdentifiedForLimitation [source]]

inductive LimitationClass where
  | thirdPartyRemRight (wouldPermitSurrender : Evidence)
  | otherRegisteredRight (qualifiesForThirtyYears : Evidence)
  | building (legallyBuilding : Evidence)
  | buildingComponent (commonlyUsedForBuilding causedDefectInBuilding : Evidence)
  | ordinary (outsideThirtyAndFive : Evidence)
  | unknown | disputed
  deriving Repr

def LimitationClass.years : LimitationClass → Option Nat
  | .thirdPartyRemRight _ | .otherRegisteredRight _ => some 30
  | .building _ | .buildingComponent _ _ => some 5
  | .ordinary _ => some 2
  | _ => none

def LimitationClass.source : LimitationClass → String
  | .thirdPartyRemRight _ => titleThirtySource | .otherRegisteredRight _ => registryThirtySource
  | .building _ => buildingFiveSource | .buildingComponent _ _ => componentFiveSource
  | .ordinary _ | .unknown | .disputed => residualTwoSource

def LimitationClass.scope (c : LimitationClass) (f : DefectCase) : Guard :=
  let source := c.source
  match c with
  | .thirdPartyRemRight qualifies => .all [
      .check "Der für diese Verjährungsgruppe angeführte Mangel ist ein Rechtsmangel" (f.kind == .legal),
      .fact "Mangel besteht in einem dinglichen Drittrecht mit Anspruch auf Herausgabe der Kaufsache" qualifies [source]]
  | .otherRegisteredRight qualifies => .all [
      .check "Der für diese Verjährungsgruppe angeführte Mangel ist ein Rechtsmangel" (f.kind == .legal),
      .fact "Rechtsmangel besteht in dem konkret nach § 438 Abs. 1 Nr. 1 Buchstabe b eingeordneten Grundbuchrecht"
        qualifies [source]]
  | .building qualifies =>
      .fact "Der konkrete Kauf ist rechtlich der besonderen Verjährungsgruppe bei einem Bauwerk zugeordnet"
        qualifies [source]
  | .buildingComponent usual caused => .all [
      .fact "Die konkret bezeichnete Sache ist entsprechend üblicher Verwendungsweise für ein Bauwerk verwendet worden"
        usual [source],
      .fact "Diese Verwendung der Kaufsache hat die Mangelhaftigkeit des Bauwerks verursacht"
        caused [source]]
  | .ordinary outside => .fact "Keine rechtlich einschlägige besondere Dreißig- oder Fünfjahresgruppe" outside [source]
  | .unknown => .fact "Einordnung in die Verjährungsgruppe nach § 438 Abs. 1" .unknown [source]
  | .disputed => .fact "Einordnung in die Verjährungsgruppe nach § 438 Abs. 1" .disputed [source]

inductive HandoverKind where
  | landHandover | deliveredGoods | unknown | disputed
  deriving Repr

structure LimitationStart where
  delivery : DatedOccurrence
  sale : String
  thing : String
  whatHappened : HandoverKind
  eventIsLegalStartingPoint : Evidence := .unknown
  deriving Repr

def LimitationStart.scope (s : LimitationStart) (f : DefectCase) (land : Bool) : Guard :=
  let c := f.statutory.sale
  let source := if land then handoverSource else deliverySource
  let qualification := Guard.fact "Bei dem Kaufgegenstand handelt es sich um ein Grundstück" c.asLand [source]
  .all [s.delivery.scope c.asOf (if land then "Übergabe des Grundstücks" else "Ablieferung der Sache") source,
    .check "Fristauslösendes Ereignis betrifft denselben Kauf, die Kaufsache und das Vertragsdatum"
      (s.sale == c.id && s.thing == c.thing && c.conclusion.atTime ≤ s.delivery.occurrence.atTime),
    if land then qualification else .deny qualification,
    .fact "Das Ereignis ist für diesen Kauf die rechtlich fristauslösende Übergabe oder Ablieferung"
      s.eventIsLegalStartingPoint [source],
    .fact "Gesetzlich erforderlicher Ereignistyp ist belegt" (match s.whatHappened with
      | .landHandover => if land then .yes else .no
      | .deliveredGoods => if land then .no else .yes
      | .unknown => .unknown | .disputed => .disputed) [source]]

inductive DamageCap where
  | personalInjury (causingEvent : DatedOccurrence) (qualifies : Evidence)
  | otherDamage (causingEvent : DatedOccurrence) (qualifies : Evidence)
  | nonDamage (qualifies : Evidence)
  | unknown | disputed
  deriving Repr

structure RegularClock where
  claim : String
  creation : DatedOccurrence
  knowledgeOrCulpableIgnorance : DatedOccurrence
  knowledgeOfFactsAndDebtor : Evidence := .unknown
  cap : DamageCap
  deriving Repr

private def afterYears (d : Deadlines.Date) (years : Nat) : Option Deadlines.Date :=
  (Deadlines.evaluate .statute (.period d .event (.years years) .other)).firstAfter?

private def earlierOf (a b : Deadlines.Date) : Deadlines.Date := if through a b then a else b
private def laterOf (a b : Deadlines.Date) : Deadlines.Date := if through a b then b else a

def RegularClock.maxDurationEnd (f : RegularClock) : Option Deadlines.Date :=
  match f.cap with
  | .personalInjury effect _ => afterYears effect.calendar.day 30
  | .otherDamage effect _ => do
      let sinceClaim ← afterYears f.creation.calendar.day 10
      let sinceEffect ← afterYears effect.calendar.day 30
      pure (earlierOf sinceClaim sinceEffect)
  | .nonDamage _ => afterYears f.creation.calendar.day 10
  | _ => none

def RegularClock.specificGuard (f : RegularClock) (c : DefectCase) (r : ClaimRef) : Guard :=
  let source := fraudulentSource
  let time := c.statutory.sale.asOf
  let creatingEvent (e : DatedOccurrence) := Guard.all [
    e.scope time "Anspruchsauslösendes Schadensereignis" source,
    .check "Schadensereignis liegt spätestens bei Entstehung des zugeordneten Anspruchs"
      (e.occurrence.atTime ≤ f.creation.occurrence.atTime)]
  .all [f.creation.scope time "Entstehung des zugeordneten Anspruchs" source,
    f.knowledgeOrCulpableIgnorance.scope time "Kenntnis oder grob fahrlässige Unkenntnis" source,
    .check "Anspruchsentstehung und Kenntnis betreffen genau diesen Anspruch" (f.claim == r.id),
    .fact "Kenntnis oder grob fahrlässige Unkenntnis bezieht sich auf anspruchsbegründende Umstände und Schuldner"
      f.knowledgeOfFactsAndDebtor [source],
    match f.cap with
    | .personalInjury e qualifies => .all [creatingEvent e,
          .check "Geprüft wird ein Schadensersatzanspruch" (r.kind == .damages),
          .fact "Anspruch fällt als Personenschaden unter § 199 Abs. 2" qualifies [source]]
    | .otherDamage e qualifies => .all [creatingEvent e,
          .check "Geprüft wird ein Schadensersatzanspruch" (r.kind == .damages),
          .fact "Anspruch fällt als sonstiger Schadensersatz unter § 199 Abs. 3" qualifies [source]]
    | .nonDamage qualifies => .all [
          .check "Geprüft wird Nacherfüllung oder Aufwendungsersatz" (r.kind == .cure || r.kind == .expenses),
          .fact "Im konkret geprüften Fall gilt die unabhängig von der Kenntnis laufende Grenze des § 199 Abs. 4"
            qualifies [source]]
    | .unknown => .fact "Einschlägige kenntnisunabhängige Höchstfrist des § 199" .unknown [source]
    | .disputed => .fact "Einschlägige kenntnisunabhängige Höchstfrist des § 199" .disputed [source]]

def RegularClock.firstExpired (f : RegularClock) : Option Deadlines.Date := do
  let relevantYear := (laterOf f.creation.calendar.day f.knowledgeOrCulpableIgnorance.calendar.day).year
  let endOfStartYear := day relevantYear 12 31
  let firstThree ← afterYears endOfStartYear 3
  let firstMaximum ← f.maxDurationEnd
  pure (earlierOf firstThree firstMaximum)

inductive ConsumerRepairClock where
  | noQualifyingRepair (verifiedAbsence : Evidence)
  | completedRepair (claim : String) (repair : DatedOccurrence) (initialBoundary : Deadlines.Date)
      (extendedBoundary : Deadlines.Date) (appliesAndDatesEstablished : Evidence)
  | unknown | disputed
  deriving Repr

inductive FinalTimeAdjustments where
  | originalBoundaryApplies (legallyNoFurtherAdjustment : Evidence)
  | assessed (claim : String) (original : Deadlines.Date) (updated : Deadlines.Date)
      (otherAdjustmentLegallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure LimitationCase where
  defect : DefectCase
  claim : ClaimRef
  periodClass : LimitationClass
  start : Option LimitationStart
  fraudulentlyConcealed : Evidence := .unknown
  regularClock : Option RegularClock := none
  consumerRepair : ConsumerRepairClock := .unknown
  adjustments : FinalTimeAdjustments := .unknown
  assessment : Moment
  deriving Repr

def LimitationCase.scope (f : LimitationCase) (source : String) : Guard :=
  let sale := f.defect.statutory.sale
  .all [f.defect.defectGuard source, f.claim.scope f.defect source, f.periodClass.scope f.defect,
    match f.assessment.tick? with
    | some t => .check "Verjährungsprüfung nutzt genau den Bewertungszeitpunkt dieser Fallakte" (t == sale.asOf)
    | none => .fact "Bewertungszeit im unterstützten kalendergebundenen Zeitbereich" .unknown [source]]

def LimitationCase.startGuard (f : LimitationCase) (land : Bool) : Guard :=
  let source := if land then handoverSource else deliverySource
  match f.start with
  | some start => start.scope f.defect land
  | none => .fact "Rechtlich einschlägige Übergabe oder Ablieferung ist konkret datiert" .unknown [source]

def LimitationCase.startKnown (f : LimitationCase) : Guard :=
  .any [f.startGuard true, f.startGuard false]

def LimitationCase.specialEnd (f : LimitationCase) : Option Deadlines.Date := do
  let timer ← f.start
  let years ← f.periodClass.years
  afterYears timer.delivery.calendar.day years

def LimitationCase.fraudQualifies (f : LimitationCase) : Guard :=
  let source := fraudulentSource
  match f.periodClass.years with
  | some 30 => .bottom
  | some _ => .fact "Verkäufer hat gerade den geprüften Mangel arglistig verschwiegen" f.fraudulentlyConcealed [source]
  | none => .fact "Verjährungsgruppe ist für die Arglistabweichung eingeordnet" .unknown [source]

def LimitationCase.fraudRoute (f : LimitationCase) : Guard :=
  let source := fraudulentSource
  .all [f.fraudQualifies,
    match f.regularClock with
    | some clock => clock.specificGuard f.defect f.claim
    | none => .fact "Zeitlicher Beginn und Höchstfrist der regelmäßigen Verjährung" .unknown [source],
    if f.periodClass.years == some 5 then f.startKnown else .top]

def LimitationCase.originalEnd (f : LimitationCase) : Option Deadlines.Date :=
  if f.periodClass.years == some 30 then f.specialEnd
  else match f.fraudulentlyConcealed with
    | .no => f.specialEnd
    | .yes => do
      let bound ← f.regularClock.bind (·.firstExpired)
      if f.periodClass.years == some 5 then
        let minEnd ← f.specialEnd
        pure (laterOf bound minEnd)
      else some bound
    | _ => none

def LimitationCase.baseClock (f : LimitationCase) : Guard :=
  if f.periodClass.years == some 30 then f.startKnown
  else .any [f.fraudRoute, .all [f.startKnown, .deny (.fact "Arglistiges Verschweigen des konkret geprüften Mangels"
    f.fraudulentlyConcealed [fraudulentSource])]]

def LimitationCase.qualifiedRepair (f : LimitationCase) (deadline : Deadlines.Date) : Guard :=
  let source := limitationScopeSource
  match f.consumerRepair with
  | .noQualifyingRepair e => .fact "Eine für § 475e Abs. 5 einschlägige geleistete Nachbesserung ist ausgeschlossen"
      e [source]
  | .completedRepair claim whenRepaired base extended e => .all [
      .check "Einmalige Verlängerung gehört zu demselben Mängelanspruch und seiner ursprünglichen Frist"
        (claim == f.claim.id && compare base deadline == .eq),
      whenRepaired.scope f.defect.statutory.sale.asOf "Tatsächlich abgeschlossene Nachbesserung" source,
      .check "Geleistete Nachbesserung folgt zeitlich auf den maßgeblichen Mangelbefund"
        (f.defect.reference ≤ whenRepaired.occurrence.atTime),
      .fact "Die Nachbesserung und die rechtlich auf zwölf Monate bezogene einmalige Verlängerung nach § 475e Abs. 5 sind festgestellt"
        e [source],
      .check "Verlängerte Frist endet nach der ursprünglichen Frist" (strictlyEarlier base extended)]
  | .unknown => .fact "Tatsächlich geleistete Nachbesserung und gegebenenfalls einmalige Verlängerung nach § 475e Abs. 5"
      .unknown [source]
  | .disputed => .fact "Tatsächlich geleistete Nachbesserung ist streitig" .disputed [source]

def LimitationCase.afterRepair (f : LimitationCase) (initial : Deadlines.Date) : Option Deadlines.Date :=
  match f.defect.statutory.consumerGoodsRulesApply, f.consumerRepair with
  | .no, _ | .yes, .noQualifyingRepair _ => some initial
  | .yes, .completedRepair _ _ _ extended _ => some extended
  | _, _ => none

def LimitationCase.externalClockChanges (f : LimitationCase) (base : Deadlines.Date) : Guard :=
  let source := limitationScopeSource
  match f.adjustments with
  | .originalBoundaryApplies legal =>
    .fact "Keine weitere Friständerung durch insbesondere Hemmung, Neubeginn, Vereinbarung oder § 475e Abs. 1 bis 4"
      legal [source]
  | .assessed claim original _ legal => .all [
      .check "Beurteilung der Friständerung betrifft denselben Anspruch und die zutreffende Ausgangsgrenze"
        (claim == f.claim.id && compare original base == .eq),
      .fact "Sämtliche weiteren Friständerungen und der zusammengeführte Ablauf sind rechtlich festgestellt"
        legal [source]]
  | .unknown => .fact "Weitere mögliche Verlängerungen, Hemmung, Neubeginn oder wirksame Verkürzung"
      .unknown [source]
  | .disputed => .fact "Weitere mögliche Friständerungen sind streitig" .disputed [source]

def LimitationCase.clockGuard (f : LimitationCase) : Guard :=
  let source := limitationScopeSource
  .all [f.scope source, f.baseClock,
    match f.originalEnd, f.defect.statutory.consumerGoodsRulesApply with
    | some initial, .yes => f.qualifiedRepair initial
    | some _, .no => .top
    | _, .disputed => .fact "Verbrauchsgüterkaufregeln sind für den konkreten Zeitbezug streitig" .disputed [source]
    | _, _ => .fact "Ursprüngliche Frist oder Verbrauchsgüterkaufbezug ist offen" .unknown [source],
    match f.originalEnd.bind f.afterRepair with
    | some due => f.externalClockChanges due
    | none => .fact "Zu prüfende Grundfrist unter Berücksichtigung der konkreten Nachbesserung" .unknown [source]]

def LimitationCase.finalBoundary (f : LimitationCase) : Option Deadlines.Date :=
  if f.clockGuard.established then do
    let original ← f.originalEnd.bind f.afterRepair
    match f.adjustments with
    | .originalBoundaryApplies _ => some original
    | .assessed _ _ updated _ => some updated
    | _ => none
  else none

def limitationClassRule (f : LimitationCase) : Branch String :=
  let source := f.periodClass.source
  let period := match f.periodClass.years with | some years => s!"{years} Jahren" | none => "noch zu bestimmender Dauer"
  branch "statutory-special-limitation-group" [source, limitationScopeSource] f.claim.id
    s!"Die Anspruchs- und Mangelgruppe fällt grundsätzlich unter die Frist von {period} nach § 438 Abs. 1."
    (f.scope source)

def statutoryStartRule (f : LimitationCase) (land : Bool) : Branch String :=
  let source := if land then handoverSource else deliverySource
  branch (if land then "land-handover-starts-limitation" else "delivery-starts-limitation") [source] f.claim.id
    (if land then "Für die Sonderfrist beginnt die Verjährung mit der konkret zugeordneten Grundstücksübergabe."
     else "Für die Sonderfrist beginnt die Verjährung mit der konkret zugeordneten Ablieferung.")
    (.all [f.scope source, f.startGuard land,
      if f.periodClass.years == some 30 then .top else .deny (.fact "Arglist verändert die konkrete Sonderfrist"
        f.fraudulentlyConcealed [fraudulentSource])])
    (f.start.map (·.delivery.occurrence.atTime))

def fraudulentConcealmentClockRule (f : LimitationCase) : Branch String :=
  let source := fraudulentSource
  branch "fraud-shifts-the-calculation-to-the-regular-period" [source] f.claim.id
    "Wegen arglistigen Verschweigens gelten für die geprüfte Fünf- oder Zweijahresgruppe die Regeln der regelmäßigen Verjährung."
    (.all [f.scope source, f.fraudQualifies])

def buildingMinimumRule (f : LimitationCase) : Branch String :=
  let source := fiveFloorSource
  branch "building-minimum-despite-fraud" [source] f.claim.id
    "Die Verjährung der konkret geprüften bauwerksbezogenen Ansprüche tritt trotz Arglist nicht vor Ablauf der Fünfjahresfrist ein."
    (.all [f.scope source, f.fraudQualifies, f.startKnown,
      .check "Anspruch ist der Fünfjahresgruppe zugeordnet" (f.periodClass.years == some 5)])

def appliesRepairExtensionRule (f : LimitationCase) : Branch String :=
  let source := limitationScopeSource
  branch "consumer-repair-extends-original-limit-once" [source] f.claim.id
    "Die gesetzliche ursprüngliche Frist für genau diesen Mängelanspruch verlängert sich durch die geleistete Nachbesserung nach der zugeordneten Fassung des § 475e Abs. 5 einmalig um zwölf Monate."
    (.all [f.scope source, f.baseClock, f.defect.statutory.setting true source,
      match f.consumerRepair, f.originalEnd with
      | .completedRepair _ _ _ _ _, some base => f.qualifiedRepair base
      | .noQualifyingRepair _, _ => .bottom
      | _, _ => .fact "Konkrete Nachbesserung und Zuordnung zur ursprünglichen gesetzlichen Frist" .unknown [source]])

def limitationResultRule (f : LimitationCase) (expired : Bool) : Branch String :=
  let source := limitationScopeSource
  let evaluated := f.finalBoundary
  let timeTest := match evaluated with
    | some limit => Guard.check (s!"Rechtlich bestimmte Ablaufgrenze {Deadlines.dateText limit} ist erreicht")
        (through limit f.assessment.day)
    | none => Guard.fact "Genau zugeordnete endgültige Ablaufgrenze" .unknown [source]
  branch (if expired then "limitation-period-has-elapsed" else "limitation-period-has-not-elapsed")
    [source, f.periodClass.source] f.claim.id
    (if expired then "Die rechtlich ermittelte Verjährungsfrist ist zum Bewertungszeitpunkt abgelaufen."
     else "Die rechtlich ermittelte Verjährungsfrist läuft zum Bewertungszeitpunkt noch.")
    (.all [f.clockGuard, if expired then timeTest else .deny timeTest])

inductive BuyerActionKind where
  | withdrawal | reduction | outside | unknown | disputed
  deriving BEq, Repr

structure BuyerAction where
  id : String
  sale : String
  defect : String
  buyer : String
  sellerAsRecipient : String
  declaration : DatedOccurrence
  kind : BuyerActionKind
  declarationLegallyEffectiveAsAnAct : Evidence := .unknown
  deriving Repr

def BuyerAction.scope (a : BuyerAction) (f : DefectCase) (reduction : Bool) : Guard :=
  let source := if reduction then limitationReductionSource else limitationWithdrawalSource
  let sale := f.statutory.sale
  let tested := if reduction then BuyerActionKind.reduction else .withdrawal
  .all [a.declaration.scope sale.asOf "Rechtlich erhebliche Erklärung des Käufers gegenüber dem Verkäufer" source,
    .check "Erklärung betrifft denselben Kauf, den bezeichneten Mangel und die konkreten Vertragsparteien"
      (!a.id.isEmpty && a.sale == sale.id && a.defect == f.defect && a.buyer == sale.buyer &&
        a.sellerAsRecipient == sale.seller && f.reference ≤ a.declaration.occurrence.atTime),
    .fact "Gegenstand des geprüften Erklärungsakts ist gerade dieses Gestaltungsrecht" (match a.kind with
      | .unknown => .unknown | .disputed => .disputed | known => if known == tested then .yes else .no) [source],
    .fact "Erklärung ist als tatsächlich abgegebener und zugegangener Erklärungsakt rechtlich zugeordnet"
      a.declarationLegallyEffectiveAsAnAct [source]]

structure ExternalPerformanceClock where
  claim : String
  sale : String
  thing : String
  defect : String
  firstExpired : Deadlines.Date
  legallyEstablished : Evidence := .unknown
  deriving Repr

inductive PerformanceClock where
  | subsequentPerformance (limitation : LimitationCase)
  | initialPerformance (limitation : ExternalPerformanceClock)
  | unknown | disputed
  deriving Repr

def PerformanceClock.identity : PerformanceClock → Option String
  | .subsequentPerformance f => some f.claim.id
  | .initialPerformance f => some f.claim
  | _ => none

def PerformanceClock.date : PerformanceClock → Option Deadlines.Date
  | .subsequentPerformance f => f.finalBoundary
  | .initialPerformance f => some f.firstExpired
  | _ => none

def PerformanceClock.scope (p : PerformanceClock) (f : DefectCase) (source : String) : Guard :=
  let sale := f.statutory.sale
  .all [f.defectGuard source,
    match p with
    | .subsequentPerformance l => .all [
        .check "Verjährungsprüfung betrifft den genau zugeordneten Nacherfüllungsanspruch"
          (sameSale l.defect.statutory.sale sale && l.defect.defect == f.defect && l.defect.kind == f.kind &&
            l.defect.reference == f.reference && l.claim.kind == .cure),
        l.clockGuard]
    | .initialPerformance l => .all [
        .check "Gesondert beurteilte Verjährung betrifft den ursprünglichen Leistungsanspruch dieses Kaufs"
          (!l.claim.isEmpty && l.sale == sale.id && l.thing == sale.thing && l.defect == f.defect),
        .fact "Ablauf des konkreten ursprünglichen Leistungsanspruchs ist rechtlich ermittelt" l.legallyEstablished [source]]
    | .unknown => .fact "Einschlägiger Leistungs- oder Nacherfüllungsanspruch und seine Verjährungsfrist" .unknown [source]
    | .disputed => .fact "Verjährung des einschlägigen Leistungs- oder Nacherfüllungsanspruchs" .disputed [source]]

inductive StatusOfPerformanceClaim where
  | actual (examinedAsExisting : Evidence)
  | hypothetical275 (sellerNeedNotPerform : Evidence)
  | hypothetical439 (selectedCureRightfullyRefused : Evidence)
  | hypothetical635 (sellerNeedNotPerform : Evidence)
  | unknown | disputed
  deriving Repr

def StatusOfPerformanceClaim.scope (s : StatusOfPerformanceClaim) (source : String) : Guard :=
  match s with
  | .actual legal => .fact "Einschlägiger Leistungs- oder Nacherfüllungsanspruch wird tatsächlich geprüft" legal [source]
  | .hypothetical275 legal => .fact "Schuldner braucht nach § 275 Abs. 1 bis 3 nicht zu leisten. Geprüft ist die hypothetische Frist" legal [source]
  | .hypothetical439 legal => .fact "Gerechtfertigte Verweigerung nach § 439 Abs. 4. Geprüft ist die dazugehörige hypothetische Frist" legal [source]
  | .hypothetical635 legal => .fact "Einschlägiges Leistungsverweigerungsrecht nach § 635 Abs. 3 ist für den konkreten Fall rechtlich zugeordnet" legal [source]
  | .unknown => .fact "Tatsächlicher oder hypothetischer Bezug nach § 218 Abs. 1" .unknown [source]
  | .disputed => .fact "Tatsächlicher oder hypothetischer Bezug nach § 218 Abs. 1" .disputed [source]

structure LimitationInvocation where
  person : String
  sale : String
  claim : String
  action : String
  invoked : Occurrence
  effectiveInvocation : Evidence := .unknown
  deriving Repr

structure BuyerLimitationEffect where
  defect : DefectCase
  declaration : BuyerAction
  clock : PerformanceClock
  claimStatus : StatusOfPerformanceClaim
  sellerInvocation : Record LimitationInvocation := {}
  retentionOfTitleException : Evidence := .unknown
  deriving Repr

def BuyerLimitationEffect.invocation (f : BuyerLimitationEffect) (source : String) : Guard :=
  let sale := f.defect.statutory.sale
  f.sellerInvocation.guard "Rechtlich einschlägiges Berufen auf den konkret geprüften Ablauf" [source] fun a => .all [
    eventObserved a.invoked sale.asOf "Berufen des Verkäufers auf die Verjährung" source,
    .check "Einrede des Verkäufers betrifft diesen Vertrag, diese Käufererklärung und den zugeordneten Anspruch"
      (a.person == sale.seller && a.sale == sale.id && some a.claim == f.clock.identity && a.action == f.declaration.id),
    .fact "Verkäufer hat sich für die konkrete Prüfung rechtlich wirksam auf die Verjährung berufen"
      a.effectiveInvocation [source]]

def BuyerLimitationEffect.barred (f : BuyerLimitationEffect) (reduction : Bool) : Guard :=
  let source := if reduction then limitationReductionSource else limitationWithdrawalSource
  .all [f.declaration.scope f.defect reduction,
    f.clock.scope f.defect source, f.claimStatus.scope source, f.invocation source,
    match f.clock.date with
    | some due => .check "Frist ist beim konkret angegebenen Gestaltungsakt bereits abgelaufen"
        (through due f.declaration.declaration.calendar.day)
    | none => .fact "Maßgeblicher tatsächlicher oder hypothetischer Fristablauf" .unknown [source],
    .deny (.fact "In der konkreten Konstellation ist der Eigentumsvorbehalt nach § 216 Abs. 2 Satz 2 einschlägig"
      f.retentionOfTitleException [source])]

def buyerExerciseBarredRule (f : BuyerLimitationEffect) (reduction : Bool) : Branch String :=
  let source := if reduction then limitationReductionSource else limitationWithdrawalSource
  branch (if reduction then "price-reduction-barred-by-limitation-plea" else "withdrawal-barred-by-limitation-plea")
    [source] f.defect.subject
    (if reduction then "Die konkret ausgeübte Minderung ist entsprechend § 218 wegen der rechtlich erhobenen Verjährungseinrede unwirksam."
     else "Der konkret erklärte Rücktritt ist nach § 218 wegen der rechtlich erhobenen Verjährungseinrede unwirksam.")
    (f.barred reduction) (some f.declaration.declaration.occurrence.atTime)

structure Withholding where
  limitation : BuyerLimitationEffect
  otherConditions : WithdrawalConditions
  amountMinorUnits : Nat
  currencyUnit : String
  otherConditionsAtRelevantAct : Evidence := .unknown
  withinCounterfactualPriceEffect : Evidence := .unknown
  deriving Repr

def Withholding.scope (f : Withholding) (reduction : Bool) : Guard :=
  let source := if reduction then limitationReductionSource else withholdAfterTimeSource
  let defect := f.limitation.defect
  let other := f.otherConditions.context.defect
  let reviewAt := f.limitation.declaration.declaration.occurrence.atTime
  .all [f.limitation.barred reduction, f.otherConditions.conditions reduction reviewAt,
    .check "Übrige Gestaltungsbedingungen und preisbezogener Umfang betreffen diesen Kauf und genau diesen Mangel"
      (sameSale defect.statutory.sale other.statutory.sale && other.defect == defect.defect &&
        other.kind == defect.kind && other.reference == defect.reference && !f.currencyUnit.isEmpty && f.amountMinorUnits > 0),
    .fact "Die übrigen Voraussetzungen wären für den Zeitpunkt des geprüften Gestaltungsakts erfüllt"
      f.otherConditionsAtRelevantAct [source],
    .fact "Der bezeichnete Teil liegt innerhalb des Umfangs, in dem der Käufer ohne die Sperre zur Zahlungsverweigerung berechtigt wäre"
      f.withinCounterfactualPriceEffect [source]]

def priceWithholdingRule (f : Withholding) (reduction : Bool) : Branch String :=
  let source := if reduction then limitationReductionSource else withholdAfterTimeSource
  branch (if reduction then "may-withhold-price-after-barred-reduction" else "may-withhold-price-after-barred-withdrawal")
    [source] f.limitation.defect.subject
    s!"Der Käufer kann die Zahlung dieses Teils des Kaufpreises von {f.amountMinorUnits} {f.currencyUnit} im konkret nachgewiesenen Umfang verweigern."
    (f.scope reduction)

structure ActualPriceWithholding where
  acted : Occurrence
  sale : String
  buyer : String
  seller : String
  buyerAction : String
  amountMinorUnits : Nat
  currencyUnit : String
  exercisedUnderThisRight : Evidence := .unknown
  deriving Repr

def sellerWithdrawalAfterPriceRefusalRule (f : Withholding) (actual : ActualPriceWithholding)
    (sameOrLaterInvocationLegalLink : Evidence := .unknown) : Branch String :=
  let source := sellerWithdrawalSource
  let sale := f.limitation.defect.statutory.sale
  let invocation := f.limitation.sellerInvocation.selected.map (·.invoked.atTime)
  let timely := match invocation with
    | some t => if t < actual.acted.atTime then .check "Die maßgebliche Verkäuferberufung lag vor Ausübung vor" true
      else .fact "Zeitgleiche oder spätere Verkäuferberufung erfasst die konkrete Zahlungsverweigerung nach gesondert beurteilter zeitlicher Wirkung"
        sameOrLaterInvocationLegalLink [source]
    | none => .fact "Zeitliche Zuordnung von Verkäuferberufung und Zahlungsverweigerung" .unknown [source]
  branch "seller-may-withdraw-after-exercised-price-refusal" [source] f.limitation.defect.subject
    "Der Verkäufer kann vom Vertrag zurücktreten, nachdem der Käufer das konkret bezeichnete Verweigerungsrecht ausgeübt hat."
    (.all [f.scope false, timely, eventObserved actual.acted sale.asOf "Ausübung des Zahlungsverweigerungsrechts" source,
      .check "Tatsächliche Verweigerung betrifft diesen Käufer, Verkäufer, Kauf und den zuvor gesperrten Rücktritt"
        (actual.sale == sale.id && actual.buyer == sale.buyer && actual.seller == sale.seller &&
          actual.buyerAction == f.limitation.declaration.id &&
          f.limitation.declaration.declaration.occurrence.atTime ≤ actual.acted.atTime),
      .check "Tatsächlich verweigerter Teil liegt im gesetzlich begrenzten Umfang"
        (actual.amountMinorUnits > 0 && actual.amountMinorUnits ≤ f.amountMinorUnits && actual.currencyUnit == f.currencyUnit),
      .fact "Käufer hat von gerade diesem Recht nach § 438 Abs. 4 Satz 2 Gebrauch gemacht"
        actual.exercisedUnderThisRight [source]]) (invocation.map (max actual.acted.atTime))

private def midnight (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨day y m d, 0⟩
private def calendarEvent (id : String) (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) :
    DatedOccurrence :=
  let t := midnight y m d
  ⟨⟨id, t.tick?.getD 0, .yes⟩, t, .yes⟩
private def openResult (b : Branch String) : Bool := !b.supported && !(b.guard.established false)
private def closed (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }

private def evaluation := midnight 2030 1 1
private def bought := calendarEvent "Vertragsschluss Kauf K" 2026 8 1
private def atRisk := calendarEvent "Gefahrübergang Sache S" 2026 8 6
private def delivered := calendarEvent "Ablieferung S" 2026 8 10
private def identifiedSale (land : Bool) : Sale :=
  ⟨"Kauf K", "V", "B", "Kaufsache S", bought.occurrence, evaluation.tick?.getD 0, .yes,
    if land then .yes else .no⟩
private def currentStatutes (land : Bool) : StatutoryScope := ⟨identifiedSale land, some bought, .no, .yes⟩

private def assessedDefect (legal : Bool) (land : Bool) : DefectCase :=
  let s := currentStatutes land
  let kind := if legal then DefectKind.legal else .material
  ⟨s, "Mangel M", kind, atRisk.occurrence.atTime,
    .external ⟨s.sale.id, s.sale.thing, "Mangel M", atRisk.occurrence.atTime, kind, .yes⟩⟩
private def defect := assessedDefect false false
private def w : WarrantyContext := ⟨defect, .yes⟩

private def actualRight : RightRef := ⟨defect.statutory.sale.id, defect.statutory.sale.thing,
  "Herausgabe begründendes Drittrecht", atRisk.occurrence.atTime⟩
private def legalReview : LegalDefectCase := {
  sale := defect.statutory.sale
  reference := atRisk.occurrence.atTime
  referenceLegallyEstablished := .yes
  thirdPartyRights := ⟨[⟨actualRight, "Dritter D", .yes, .yes, .no⟩], .yes⟩
  registry := ⟨[], .yes⟩
}
private def sourcedLegal : DefectCase := { defect with
  kind := .legal
  defect := actualRight.right
  basis := .legal legalReview actualRight false }
private def positionReading : PurchaseProductConformity.AtRisk :=
  ⟨defect.statutory.sale.id, defect.statutory.sale.thing, defect.reference⟩
private def physicalFacts : PurchaseProductConformity.Facts := {
  exam := {
    sale := defect.statutory.sale
    riskAt := some defect.reference
    riskTransferEstablished := .yes
    pinnedWarrantiesApply := .yes
    setting := .businessToBusiness
    conclusionDay := some bought.calendar.day
    assignedToThisContractConclusion := .yes
  }
  subjective := [⟨"fehlende vereinbarte Ausführung", .agreedKind, positionReading, .yes, .no⟩]
  ordinary := ⟨"übliche Verwendung", .ordinaryUse, positionReading, .yes, .yes⟩
  assembly := { reading := positionReading, requiredAtReference := .no }
  subjectiveReviewComplete := .yes
  objectiveReviewComplete := .yes
  deviationReviewComplete := .yes
  deliveryReviewComplete := .yes
}
private def physicalFinding := s!"{defect.statutory.sale.subject}, {PurchaseProductConformity.Requirement.agreedKind.description} (fehlende vereinbarte Ausführung)"
private def sourcedPhysical : DefectCase := { defect with defect := physicalFinding, basis := .factual physicalFacts physicalFinding }

private def actTimeline (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : DefectCase :=
  let new := calendarEvent "Vergleichbarer Vertragsschluss auf anderer Kalendergrenze" y m d
  { defect with statutory := { defect.statutory with
    sale := { defect.statutory.sale with conclusion := new.occurrence }
    conclusion := some new } }

private def deadline : RemedialPeriod :=
  .failedAfterAppropriateDeadline (calendarEvent "Frist ist erfolglos abgelaufen" 2026 10 5).occurrence .yes
private def withdrawal : WithdrawalConditions := ⟨w, .yes, .yes, .yes, .yes, .no, deadline⟩
private def damages : DamageConditions := ⟨w, .yes, .yes, .yes, .yes, .yes, .yes, .no, .no, deadline⟩
private def initialDamages : DamageConditions := { damages with
  initialImpediment := .yes
  initialImpedimentKnownOrCulpablyUnknown := .yes }
private def expenses : WastedExpensesConditions := ⟨damages, .insteadDamages, .yes, .yes⟩

private def startFor (f : DefectCase) (land : Bool) : LimitationStart :=
  ⟨delivered, f.statutory.sale.id, f.statutory.sale.thing,
    if land then .landHandover else .deliveredGoods, .yes⟩
private def claimFor (f : DefectCase) : ClaimRef := ⟨"Nacherfüllungsanspruch N", f.statutory.sale.id, f.defect, .cure, .yes⟩
private def normal : LimitationCase := ⟨defect, claimFor defect, .ordinary .yes, some (startFor defect false), .no,
  none, .unknown, .originalBoundaryApplies .yes, evaluation⟩
private def buildingDefect := assessedDefect false true
private def regular : RegularClock := ⟨normal.claim.id, calendarEvent "Anspruch entstanden" 2026 8 12,
  calendarEvent "Kenntnis von Anspruchsgrund und Schuldner" 2026 10 1, .yes, .nonDamage .yes⟩
private def fraudNormal : LimitationCase := { normal with fraudulentlyConcealed := .yes, regularClock := some regular }
private def fraudBuilding : LimitationCase := { normal with
  defect := buildingDefect, claim := claimFor buildingDefect, periodClass := .building .yes,
  start := some (startFor buildingDefect true), fraudulentlyConcealed := .yes, regularClock := some regular }
private def legalThirty : LimitationCase := { normal with
  defect := sourcedLegal, claim := claimFor sourcedLegal, periodClass := .thirdPartyRemRight .yes, fraudulentlyConcealed := .yes }
private def consumer : DefectCase := { defect with statutory := { defect.statutory with consumerGoodsRulesApply := .yes } }
private def noConsumerRepair : LimitationCase := { normal with defect := consumer, consumerRepair := .noQualifyingRepair .yes }
private def repaired : LimitationCase := { noConsumerRepair with
  consumerRepair := .completedRepair normal.claim.id (calendarEvent "Tatsächlich geleistete Nachbesserung" 2028 2 5)
    (day 2028 8 11) (day 2029 8 11) .yes }

private def rescinds : BuyerAction := ⟨"Erklärung des B", defect.statutory.sale.id, defect.defect, "B", "V",
  calendarEvent "Rücktritt geht V zu" 2029 1 3, .withdrawal, .yes⟩
private def earlyRescission : BuyerAction := { rescinds with
  declaration := calendarEvent "Rücktritt vor Ablauf" 2028 8 10 }
private def invokes : LimitationInvocation := ⟨"V", defect.statutory.sale.id, normal.claim.id, rescinds.id,
  (calendarEvent "V beruft sich auf Verjährung" 2029 1 12).occurrence, .yes⟩
private def effect : BuyerLimitationEffect := ⟨defect, rescinds, .subsequentPerformance normal, .actual .yes, closed invokes, .no⟩
private def mitigation : BuyerLimitationEffect := { effect with declaration := { rescinds with kind := .reduction } }
private def withhold : Withholding := ⟨effect, withdrawal, 2000, "Cent", .yes, .yes⟩
private def laterDeadline : RemedialPeriod :=
  .failedAfterAppropriateDeadline (calendarEvent "Ende erst nach dem erklärten Rücktritt" 2029 1 4).occurrence .yes
private def withholdingDespiteLaterDeadline : Withholding := { withhold with
  otherConditions := { withdrawal with deadline := laterDeadline } }
private def withheld : ActualPriceWithholding := ⟨(calendarEvent "B verweigert konkret die Zahlung" 2029 2 1).occurrence,
  defect.statutory.sale.id, "B", "V", rescinds.id, 1800, "Cent", .yes⟩
private def invokesLater := (calendarEvent "V erhebt Verjährungseinrede nach Zahlungsverweigerung" 2029 2 10).occurrence
private def withheldBeforePlea : Withholding := { withhold with
  limitation := { effect with sellerInvocation := closed { invokes with invoked := invokesLater } } }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem governingDateDefectAndRemedyGates :
    (actTimeline 2021 12 31).statutory.edition = .before2022 ∧
    (actTimeline 2022 1 1).statutory.edition = .from2022BeforeRepairAct ∧
    (actTimeline 2026 7 30).statutory.edition = .from2022BeforeRepairAct ∧
    (actTimeline 2026 7 31).statutory.edition = .current ∧
    (remedyRouteRule w .cure).supported = true ∧
    (remedyRouteRule { w with defect := sourcedPhysical } .cure).supported = true ∧
    (remedyRouteRule { w with defect := sourcedLegal } .withdrawal).supported = true ∧
    (remedyRouteRule { w with defect := { sourcedLegal with reference := atRisk.occurrence.atTime + 1 } } .cure).guard.established false = true ∧
    (remedyRouteRule { w with defect := { defect with statutory := { defect.statutory with
      salesWarrantiesApplyToThisComponent := .no } } } .cure).guard.established false = true ∧
    openResult (remedyRouteRule { w with defect := { defect with basis := .unknown } } .cure) = true ∧
    (withdrawalRouteConditionsRule withdrawal false).supported = true ∧
    (withdrawalRouteConditionsRule { withdrawal with materialBreach := .no } false).guard.established false = true ∧
    (withdrawalRouteConditionsRule { withdrawal with materialBreach := .no } true).supported = true ∧
    openResult (withdrawalRouteConditionsRule { withdrawal with deadline := .unknown } false) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem damagesAndExpenseAlternatives :
    (damagesConditionsRule damages .directDamages).supported = true ∧
    (damagesConditionsRule damages .insteadDamages).supported = true ∧
    (damagesConditionsRule { damages with sellerResponsible := .no } .insteadDamages).guard.established false = true ∧
    (damagesConditionsRule initialDamages .initialImpediment).supported = true ∧
    (damagesConditionsRule { initialDamages with initialImpedimentKnownOrCulpablyUnknown := .no }
      .initialImpediment).guard.established false = true ∧
    (damagesConditionsRule { damages with deadline := .missing } .postContractImpossibility).supported = true ∧
    (wastedExpensesRule expenses).supported = true ∧
    (wastedExpensesRule { expenses with purposeWouldHaveBeenAchieved := .no }).guard.established false = true ∧
    (wastedExpensesRule { expenses with substituteRoute := .directDamages }).guard.established false = true := by decide

private def limitIs (f : LimitationCase) (expected : Deadlines.Date) : Bool :=
  match f.finalBoundary with | some observed => compare observed expected == .eq | none => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem statutoryPeriodsAndFraudCases :
    (statutoryStartRule normal false).eventAt = some delivered.occurrence.atTime ∧
    (statutoryStartRule normal true).guard.established false = true ∧
    limitIs normal (day 2028 8 11) = true ∧
    (limitationResultRule normal true).supported = true ∧
    limitIs legalThirty (day 2056 8 11) = true ∧
    (fraudulentConcealmentClockRule legalThirty).guard.established false = true ∧
    (limitationResultRule legalThirty false).supported = true ∧
    (fraudulentConcealmentClockRule fraudNormal).supported = true ∧
    limitIs fraudNormal (day 2030 1 1) = true ∧
    (buildingMinimumRule fraudBuilding).supported = true ∧
    (buildingMinimumRule { fraudBuilding with regularClock := none }).supported = true ∧
    openResult (limitationResultRule { fraudBuilding with regularClock := none } true) = true ∧
    limitIs fraudBuilding (day 2031 8 11) = true ∧
    (limitationResultRule fraudBuilding false).supported = true ∧
    (limitationClassRule { normal with periodClass := .buildingComponent .yes .no }).guard.established false = true ∧
    openResult (limitationClassRule { legalThirty with periodClass := .otherRegisteredRight .unknown }) = true ∧
    (appliesRepairExtensionRule repaired).supported = true ∧
    limitIs repaired (day 2029 8 11) = true ∧
    openResult (limitationResultRule { normal with adjustments := .unknown } true) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem limitationDoesNotReplaceActualExerciseCases :
    (buyerExerciseBarredRule effect false).supported = true ∧
    (buyerExerciseBarredRule { effect with sellerInvocation := absent } false).guard.established false = true ∧
    (buyerExerciseBarredRule { effect with declaration := earlyRescission } false).guard.established false = true ∧
    (buyerExerciseBarredRule { effect with claimStatus := .hypothetical439 .yes } false).supported = true ∧
    (buyerExerciseBarredRule { effect with retentionOfTitleException := .yes } false).guard.established false = true ∧
    (buyerExerciseBarredRule mitigation true).supported = true ∧
    (priceWithholdingRule withhold false).supported = true ∧
    (priceWithholdingRule withholdingDespiteLaterDeadline false).guard.established false = true ∧
    (priceWithholdingRule { withhold with limitation := mitigation } true).supported = true ∧
    (sellerWithdrawalAfterPriceRefusalRule withhold withheld).eventAt = some withheld.acted.atTime ∧
    openResult (sellerWithdrawalAfterPriceRefusalRule withheldBeforePlea withheld) = true ∧
    (sellerWithdrawalAfterPriceRefusalRule withheldBeforePlea withheld .no).guard.established false = true ∧
    (sellerWithdrawalAfterPriceRefusalRule withheldBeforePlea withheld .yes).eventAt = some invokesLater.atTime ∧
    (sellerWithdrawalAfterPriceRefusalRule { withhold with limitation := mitigation } withheld).guard.established false = true ∧
    (sellerWithdrawalAfterPriceRefusalRule withhold { withheld with amountMinorUnits := 2001 }).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"KR-" ++ id, description, findings, evaluation.tick?, [], issues⟩

private def remedyExamples : List PackageCase := [
  demo "GELTENDER-NORMENSTAND" "Der wirksame Kaufvertrag wurde am 1. August 2026 geschlossen. Der Mangel ist der konkret bezeichneten Kaufsache zugeordnet."
    [remedyRouteRule w .cure, remedyRouteRule w .withdrawal, remedyRouteRule w .reduction,
      remedyRouteRule w .directDamages, remedyRouteRule w .wastedExpenses],
  demo "VOR-KAUFRECHTSREFORM-2022" "Dieser Vertragsabschluss am 31. Dezember 2021 liegt im zeitlichen Anwendungsbereich der älteren Fassung."
    [remedyRouteRule { w with defect := actTimeline 2021 12 31 } .cure],
  demo "VOR-REPARATURRECHTSREFORM-2026" "Dieser Vertragsabschluss am 30. Juli 2026 liegt für diesen Regelblock in der vorangehenden Fassung."
    [remedyRouteRule { w with defect := actTimeline 2026 7 30 } .cure],
  demo "ERSTER-TAG-DER-GEPRUEFTEN-FASSUNG" "Der Vertragsschluss wird rechtlich dem 31. Juli 2026 zugeordnet."
    [remedyRouteRule { w with defect := actTimeline 2026 7 31 } .cure],
  demo "SACHMANGEL-AUS-434" "Die vereinbarte Art der Sache wurde bei Gefahrübergang für denselben Kauf nachweislich nicht eingehalten. Der Prüfweg knüpft an den konkreten Befund aus § 434 an."
    [remedyRouteRule { w with defect := sourcedPhysical } .cure],
  demo "RECHTSMANGEL-AUS-435" "Der Dritte kann aufgrund des genau bezeichneten, vom Käufer nicht übernommenen Rechts die Kaufsache herausverlangen."
    [remedyRouteRule { w with defect := sourcedLegal } .withdrawal],
  demo "MANGEL-ZEITLICH-NICHT-ZUGEORDNET" "Der festgestellte Rechtsmangel gehört zu einem anderen Bezugszeitpunkt als dem in der Rechtsfolgenfrage geprüften."
    [remedyRouteRule { w with defect := { sourcedLegal with reference := atRisk.occurrence.atTime + 1 } } .cure],
  demo "BESTANDTEIL-AUSSERHALB-KAUFMANGELRECHT" "Ausschließlich der vertraglich zugeordnete digitale Bestandteil ist betroffen. Die Fallakte ordnet ihm das besondere Digitalprodukterecht zu."
    [remedyRouteRule { w with defect := { defect with statutory := { defect.statutory with
      salesWarrantiesApplyToThisComponent := .no } } } .cure]
    ["Die besonderen Rechtsbehelfe für diesen digitalen Bestandteil werden separat ermittelt."],
  demo "MANGELBELEG-OFFEN" "Der Vertrag ist belegt; ob der konkrete Mangel für diesen Bezugspunkt festgestellt werden kann, bleibt offen."
    [remedyRouteRule { w with defect := { defect with basis := .unknown } } .cure],
  demo "RUECKTRITTSWEG" "Der erhebliche Mangel und der Ablauf der angemessenen Frist sind für den konkreten Umfang belegt."
    [withdrawalRouteConditionsRule withdrawal false],
  demo "MINDERUNG-BEI-UNERHEBLICHKEIT" "Die mangelhafte Leistung ist unerheblich. Bei im Übrigen gleicher Situation wird Minderung und Rücktritt getrennt geprüft."
    [withdrawalRouteConditionsRule { withdrawal with materialBreach := .no } false,
      withdrawalRouteConditionsRule { withdrawal with materialBreach := .no } true],
  demo "RUECKTRITT-FRIST-OFFEN" "Es ist nicht bekannt, ob eine rechtlich einschlägige Frist erfolglos abgelaufen oder entbehrlich ist."
    [withdrawalRouteConditionsRule { withdrawal with deadline := .unknown } false],
  demo "RUECKTRITT-NACHERFUELLUNG-UNMOEGLICH" "Der Verkäufer muss die genau betroffene Nacherfüllung nach § 275 nicht leisten. Eine Frist wurde ausdrücklich nicht gesetzt."
    [withdrawalRouteConditionsRule { withdrawal with deadline := .missing, cureNotRequiredUnder275 := .yes } false],
  demo "SCHADENSERSATZ-STATT-LEISTUNG" "Die fällige Leistung ist mangelhaft. Die Frist ist erfolglos verstrichen und der in diesem Umfang kausale Schaden und die Verantwortlichkeit sind belegt."
    [damagesConditionsRule damages .insteadDamages],
  demo "SCHADENSERSATZ-NICHT-ZU-VERTRETEN" "Die konkrete Pflichtverletzung hat der Verkäufer ausdrücklich nicht zu vertreten."
    [damagesConditionsRule { damages with sellerResponsible := .no } .insteadDamages],
  demo "SCHADENSERSATZ-ANFAENGLICHES-HINDERNIS" "Bei Vertragsschluss bestand das konkrete Leistungshindernis. Verkäufer kannte es oder hatte seine Unkenntnis zu vertreten."
    [damagesConditionsRule initialDamages .initialImpediment],
  demo "SCHADENSERSATZ-UNMOEGLICH-KEINE-FRIST" "Nach dem genau zugeordneten Leistungshindernis nach § 275 geht es um Schadensersatz nach § 283. Eine Frist wurde nicht gesetzt."
    [damagesConditionsRule { damages with deadline := .missing } .postContractImpossibility],
  demo "VERGEBLICHE-AUFWENDUNGEN" "Die bezeichneten Aufwendungen wurden im berechtigten Vertrauen auf Leistungserhalt gemacht. Ohne die Pflichtverletzung wäre der Zweck erreicht worden."
    [wastedExpensesRule expenses],
  demo "AUFWENDUNGSZWECK-ANDERWEITIG-UNERREICHBAR" "Der Aufwendungszweck wäre auch ohne die konkrete Pflichtverletzung nicht erreicht worden."
    [wastedExpensesRule { expenses with purposeWouldHaveBeenAchieved := .no }]]

private def clockExamples : List PackageCase := [
  demo "ZWEI-JAHRE-AB-ABLIEFERUNG" "Für den geprüften Nacherfüllungsanspruch gilt der Zweijahreszweig. Ablieferung ist am 10. August 2026, der separate Gefahrübergang am 6. August, die Bewertung am 1. Januar 2030."
    [limitationClassRule normal, statutoryStartRule normal false, limitationResultRule normal true],
  demo "RECHTSMANGEL-DREISSIG-JAHRE" "Die konkret bezeichnete Kaufsache kann aufgrund des zugeordneten dinglichen Rechts eines Dritten herausverlangt werden. Über den Rechtsmangel wurde arglistig getäuscht."
    [limitationClassRule legalThirty, fraudulentConcealmentClockRule legalThirty, limitationResultRule legalThirty false],
  demo "GRUNDBUCHRECHT-DREISSIG-JAHRE" "Ein Rechtsmangel besteht in einem im Grundbuch eingetragenen sonstigen Recht. Seine Einordnung unter § 438 Abs. 1 Nr. 1 Buchstabe b ist für diesen Fall belegt."
    [limitationClassRule { legalThirty with periodClass := .otherRegisteredRight .yes }],
  demo "GRUNDBUCHRECHT-EINORDNUNG-OFFEN" "Der konkrete Rechtsmangelbefund besteht. Ob er rechtlich in die Gruppe des § 438 Abs. 1 Nr. 1 Buchstabe b fällt, ist ausdrücklich offen."
    [limitationClassRule { legalThirty with periodClass := .otherRegisteredRight .unknown }],
  demo "BAUWERK-UEBERGABE-UND-ARGLIST" "Bei dem Grundstückskauf ist das konkret bezeichnete Bauwerk betroffen. Wegen Arglist gilt die regelmäßige Frist. Die kürzere Regelberechnung erreicht nicht die maßgebliche Fünfjahresuntergrenze."
    [limitationClassRule fraudBuilding, fraudulentConcealmentClockRule fraudBuilding, buildingMinimumRule fraudBuilding,
      limitationResultRule fraudBuilding false],
  demo "BAUWERK-UEBERGABE-OHNE-ARGLIST" "Arglist ist im Bauwerkskauf ausdrücklich ausgeschlossen. Fristbeginn ist die festgestellte Grundstücksübergabe."
    [statutoryStartRule { fraudBuilding with fraudulentlyConcealed := .no } true],
  demo "BAUWERK-FUENF-JAHRE-KENNTNIS-OFFEN" "Arglist und Übergabe des zugeordneten Bauwerks sind belegt. Kenntnis und damit der genaue gesetzliche Endzeitpunkt bleiben offen."
    [fraudulentConcealmentClockRule { fraudBuilding with regularClock := none },
      buildingMinimumRule { fraudBuilding with regularClock := none },
      limitationResultRule { fraudBuilding with regularClock := none } true],
  demo "BAUWERKSSACHE-KAUSAL" "Die nach ihrer üblichen Verwendung verbaute Sache verursacht nachweislich den konkret behaupteten Bauwerksmangel."
    [limitationClassRule { normal with periodClass := .buildingComponent .yes .yes }],
  demo "BAUWERKSSACHE-NICHT-KAUSAL" "Die üblich verwendete und verbaute Sache verursacht den betroffenen Bauwerksmangel ausdrücklich nicht."
    [limitationClassRule { normal with periodClass := .buildingComponent .yes .no }],
  demo "ARGLIST-REGELFRIST" "Im Zweijahresbereich steht arglistiges Verschweigen fest. Anspruch entsteht und Kenntnis wird im Jahr 2026 erlangt."
    [fraudulentConcealmentClockRule fraudNormal, limitationResultRule fraudNormal true],
  demo "VERBRAUCHER-REPARATUR-2026" "Im geltenden Verbrauchsgüterkauf ist eine Nachbesserung für genau diesen Mängelanspruch vollständig geleistet. Die juristisch bestätigte einmalige Verlängerung führt auf den 11. August 2029 als erste Ablaufzeitmarke."
    [appliesRepairExtensionRule repaired, limitationResultRule repaired true],
  demo "HEMMUNG-ODER-NEUBEGINN-OFFEN" "Die normale Frist lässt sich berechnen. Ob ein Ereignis den maßgeblichen Fristablauf verändert hat, ist für dieselbe Forderung noch offen."
    [limitationResultRule { normal with adjustments := .unknown } true]]

private def effectExamples : List PackageCase := [
  demo "RUECKTRITT-NACH-ABLAUF-MIT-EINREDE" "Nach Ablauf der Nacherfüllungsverjährung erklärt der Käufer den Rücktritt. Verkäufer erhebt für diese Erklärung die gesetzlich erhebliche Verjährungseinrede."
    [buyerExerciseBarredRule effect false],
  demo "RUECKTRITT-NACH-ABLAUF-OHNE-EINREDE" "Die Erklärung erfolgt nach Fristablauf. In der vollständigen Fallakte fehlt ein rechtliches Berufen des Verkäufers auf die Verjährung."
    [buyerExerciseBarredRule { effect with sellerInvocation := absent } false],
  demo "RUECKTRITT-VOR-ABLAUF" "Der Rücktritt ist am 10. August 2028 erklärt, als die einschlägige Verjährungsfrist noch nicht abgelaufen ist."
    [buyerExerciseBarredRule { effect with declaration := earlyRescission } false],
  demo "RUECKTRITT-HYPOTHETISCHE-FRIST" "Die konkret gewählte Nacherfüllung ist nach § 439 Abs. 4 rechtmäßig verweigert. Die zugehörige hypothetische Frist war beim Rücktritt bereits abgelaufen."
    [buyerExerciseBarredRule { effect with claimStatus := .hypothetical439 .yes } false],
  demo "RUECKTRITT-EIGENTUMSVORBEHALT" "Der Eigentumsvorbehalt nach § 216 Abs. 2 Satz 2 ist in der betrachteten Konstellation rechtlich einschlägig."
    [buyerExerciseBarredRule { effect with retentionOfTitleException := .yes } false],
  demo "RUECKTRITT-ZAHLUNG-TEILWEISE-VERWEIGERN" "Die Einrede macht den Rücktritt unwirksam. Die sonstigen Rücktrittsvoraussetzungen würden hinsichtlich des konkret bezeichneten Teils von 2000 Cent dessen Zahlung entfallen lassen."
    [buyerExerciseBarredRule effect false, priceWithholdingRule withhold false],
  demo "ZAHLUNGSVERWEIGERUNG-NACHERFUELLUNGSFRIST-NOCH-OFFEN" "Bei Erklärung des Rücktritts war die im Fall ausschließlich einschlägige Nacherfüllungsfrist noch nicht abgelaufen. Bis zur Bewertung ist das separate Fristende inzwischen erreicht."
    [priceWithholdingRule withholdingDespiteLaterDeadline false],
  demo "VERKAEUFER-RUECKTRITT-NACH-AUSUEBUNG" "B übt das gesetzliche Verweigerungsrecht gegenüber V tatsächlich hinsichtlich 1800 Cent des konkret berechtigten Teils aus."
    [sellerWithdrawalAfterPriceRefusalRule withhold withheld],
  demo "VERKAEUFER-RUECKTRITT-UEBERHOEHT" "B verweigert den über den hier zulässigen Teil hinausgehenden geprüften Betrag. Geprüft ist nur dieser beanspruchte Gesamtumfang."
    [sellerWithdrawalAfterPriceRefusalRule withhold { withheld with amountMinorUnits := 2001 }],
  demo "ZAHLUNGSVERWEIGERUNG-VOR-EINREDE" "Der Käufer hat den Teilbetrag vor der maßgeblichen Einrede verweigert. Ob die spätere Einrede gerade diese frühere Verweigerung im Rechtssinn erfasst, bleibt offen."
    [sellerWithdrawalAfterPriceRefusalRule withheldBeforePlea withheld],
  demo "FRUEHERE-VERWEIGERUNG-ZEITWIRKUNG-BELEGT" "Für diesen fallbezogenen Zeitkontrast ist ausdrücklich vorgegeben, dass die spätere Einrede die frühere Zahlungsverweigerung rechtlich erfasst. Bewertet wird die früheste belegte Ausübungsreife nach der Einrede."
    [sellerWithdrawalAfterPriceRefusalRule withheldBeforePlea withheld .yes],
  demo "MINDERUNG-ZEITSPERRE-UND-ZAHLUNG" "Der Käufer erklärt statt des Rücktritts die Minderung. Verkäufer erhebt die konkret einschlägige Einrede, der Betrag der hypothetischen Minderung ist vorgegeben."
    [buyerExerciseBarredRule mitigation true, priceWithholdingRule { withhold with limitation := mitigation } true,
      sellerWithdrawalAfterPriceRefusalRule { withhold with limitation := mitigation } withheld]]

def package : Package := {
  id := "purchase-defect-remedies-and-limitation"
  title := "Kaufmängelrechte und Verjährung (§§ 437–438 BGB)"
  cases := remedyExamples ++ clockExamples ++ effectExamples
}

end GermanLegalLean.BGB.PurchaseDefectRemediesAndLimitation
