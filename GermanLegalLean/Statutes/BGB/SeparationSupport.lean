import GermanLegalLean.Statutes.BGB.FamilySupport

namespace GermanLegalLean.BGB.SeparationSupport

open FamilySupport
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open PerformanceAndSubstitution (throughCreditor)

abbrev ordinarySupportSource := "bgb.1361.1.1.appropriate-support-while-living-apart"
abbrev injuryCostsSource := "bgb.1361.1.1.injury-expense-presumption"
abbrev pensionInsuranceSource := "bgb.1361.1.2.old-age-insurance-after-pendency"
abbrev capacityInsuranceSource := "bgb.1361.1.2.insurance-for-reduced-earning-capacity-after-pendency"
abbrev ownIncomeSource := "bgb.1361.2.1.employment-reasonably-expected-for-spouse-without-work"
abbrev hardshipSource := "bgb.1361.3.1.corresponding-harshness-under-1579-items-two-to-eight"
abbrev cashRentSource := "bgb.1361.4.1.continuing-support-in-money"
abbrev monthlyAdvanceSource := "bgb.1361.4.2.monthly-payment-in-advance"
abbrev deathMonthSource := "bgb.1361.4.3.full-monthly-payment-in-month-of-death"
abbrev linkedFamilyPastSource := "bgb.1361.4.4.corresponding-1360a-3-family-support-references"
abbrev linkedCostsSource := "bgb.1361.4.4.corresponding-1360a-4-costs-advance"
abbrev linkedExcessSource := "bgb.1361.4.4.corresponding-1360b-excess-contribution"
abbrev disclosureSource := "bgb.1361.4.4.corresponding-1605-information"

structure SupportClaim where
  marriage : Key
  request : String
  entitled : String
  obligated : String
  atTime : Tick
  extent : String
  appropriateInLightOfLifeEmploymentAndAssets : Evidence := .unknown
  deriving Repr

def SupportClaim.separation (a : SupportClaim) (c : Couple) (source : String) : Guard := .all [
  c.between a.entitled a.obligated source,
  .check "Unterhaltsfrage betrifft diese Ehegatten, den Stichtag und den bestimmten Gegenstand"
    (a.marriage == c.marriage && a.atTime == c.atTime && !a.request.isEmpty && !a.extent.isEmpty),
  fact source "Die Ehegatten leben bei der konkreten Unterhaltsfrage rechtlich getrennt" c.liveApart]

def SupportClaim.baseline (a : SupportClaim) (c : Couple) : Guard := .all [
  a.separation c ordinarySupportSource,
  fact ordinarySupportSource "Der Unterhalt ist nach Lebensverhältnissen, Erwerb und Vermögen beider Ehegatten im geprüften Umfang angemessen"
    a.appropriateInLightOfLifeEmploymentAndAssets]

def SupportClaim.baselineRule (a : SupportClaim) (c : Couple) : Branch String :=
  emit "baseline-separation-support-claim" a.request
    "Die Lebensverhältnisse sowie Erwerbs- und Vermögensverhältnisse tragen den geprüften Umfang des Trennungsunterhalts dem Grunde nach."
    [ordinarySupportSource] (a.baseline c) (some a.atTime)

structure InjuryExpense where
  marriage : Key
  request : String
  person : String
  position : String
  claimedSocialBenefitCents : Option Nat := none
  expenseFromBodilyOrHealthInjury : Evidence := .unknown
  socialBenefitUsedForThisExpense : Evidence := .unknown
  deriving Repr

def InjuryExpense.presumption (x : InjuryExpense) (a : SupportClaim) (c : Couple) : Guard :=
  let source := injuryCostsSource
  .all [a.separation c source,
    .check "Schadensbedingt geltend gemachter Aufwand betrifft dieselbe unterhaltsberechtigte Person und ihren Anspruch"
      (x.marriage == a.marriage && x.request == a.request && x.person == a.entitled && !x.position.isEmpty),
    fact source "Der konkret bezeichnete Aufwand entsteht infolge eines Körper- oder Gesundheitsschadens" x.expenseFromBodilyOrHealthInjury,
    fact source "Für diesen Aufwand werden rechtlich zugeordnete Sozialleistungen beansprucht" x.socialBenefitUsedForThisExpense]

def InjuryExpense.minimumCents (x : InjuryExpense) (a : SupportClaim) (c : Couple) : Option Nat :=
  if (x.presumption a c).established then x.claimedSocialBenefitCents else none

def InjuryExpense.rule (x : InjuryExpense) (a : SupportClaim) (c : Couple) : Branch String :=
  let amount := match x.minimumCents a c with
    | some cents => s!"Die vermutete Untergrenze beträgt {cents} Cent."
    | none => "Die gesetzliche Vermutung bindet die Untergrenze an die Höhe der einschlägigen Sozialleistungen."
  emit "injury-related-support-cost-is-presumed-at-least-social-benefit" x.position amount
    [injuryCostsSource] (x.presumption a c) (some a.atTime)

structure DivorceProceeding where
  marriage : Key
  docket : String
  partiesOfThisMarriage : Evidence := .unknown
  becamePending : Event
  stillPendingAtReview : Evidence := .unknown
  deriving Repr

inductive InsuranceKind where
  | oldAge | reducedEarningCapacity
  deriving Repr

def InsuranceKind.source : InsuranceKind → String
  | .oldAge => pensionInsuranceSource
  | .reducedEarningCapacity => capacityInsuranceSource

structure InsuranceExpense where
  marriage : Key
  request : String
  policy : String
  kind : InsuranceKind
  forTheEntitledSpouse : String
  expenseAt : Tick
  legallyAppropriateCost : Evidence := .unknown
  deriving Repr

def InsuranceExpense.included (x : InsuranceExpense) (a : SupportClaim) (c : Couple) (d : DivorceProceeding) : Guard :=
  let source := x.kind.source
  .all [a.separation c source,
    .check "Scheidungsverfahren und Versicherungskosten gehören zu genau dieser Ehe und dem geprüften Trennungsunterhalt"
      (d.marriage == a.marriage && x.marriage == a.marriage && x.request == a.request && x.expenseAt == a.atTime &&
        x.forTheEntitledSpouse == a.entitled && !x.policy.isEmpty && !d.docket.isEmpty),
    fact source "Das Scheidungsverfahren wird zwischen den beiden hier getrennt lebenden Ehegatten geführt" d.partiesOfThisMarriage,
    d.becamePending.byCutoff source "Rechtshängigkeit ist spätestens am maßgeblichen Kostenzeitpunkt eingetreten" x.expenseAt,
    fact source "Das bezeichnete Scheidungsverfahren ist beim geprüften Versicherungsbedarf rechtshängig" d.stillPendingAtReview,
    fact source "Die Kosten dieser Versicherung sind für die unterhaltsberechtigte Person angemessen" x.legallyAppropriateCost]

def InsuranceExpense.rule (x : InsuranceExpense) (a : SupportClaim) (c : Couple) (d : DivorceProceeding) : Branch String :=
  let (id,description) := match x.kind with
    | .oldAge => ("adequate-old-age-insurance-included-from-divorce-pendency","für den Fall des Alters")
    | .reducedEarningCapacity => ("adequate-reduced-earning-capacity-insurance-included-from-divorce-pendency","für den Fall der verminderten Erwerbsfähigkeit")
  emit id x.policy s!"Ab Rechtshängigkeit gehören die geprüften angemessenen Versicherungskosten {description} zum Trennungsunterhalt."
    [x.kind.source] (x.included a c d) (some x.expenseAt)

structure EmploymentReview where
  marriage : Key
  request : String
  person : String
  atTime : Tick
  spouseNotEmployed : Evidence := .unknown
  priorWorkAndMarriageDurationConsidered : Evidence := .unknown
  personalCircumstancesSupportExpectation : Evidence := .unknown
  spousesEconomicCircumstancesSupportExpectation : Evidence := .unknown
  deriving Repr

def EmploymentReview.mayReferToOwnEarnings (e : EmploymentReview) (a : SupportClaim) (c : Couple) : Guard :=
  let source := ownIncomeSource
  .all [a.separation c source,
    .check "Erwerbsbeurteilung betrifft genau den unterhaltsbegehrenden Ehegatten am geprüften Zeitpunkt"
      (e.marriage == a.marriage && e.request == a.request && e.person == a.entitled && e.atTime == a.atTime),
    fact source "Der unterhaltsbegehrende Ehegatte ist nicht erwerbstätig" e.spouseNotEmployed,
    fact source "Frühere Erwerbstätigkeit und Dauer dieser Ehe wurden in der persönlichen Würdigung berücksichtigt"
      e.priorWorkAndMarriageDurationConsidered,
    fact source "Nach den persönlichen Verhältnissen dieses Ehegatten kann die konkret erörterte Erwerbsarbeit erwartet werden"
      e.personalCircumstancesSupportExpectation,
    fact source "Auch nach den wirtschaftlichen Verhältnissen beider Ehegatten kann diese Erwerbsarbeit erwartet werden"
      e.spousesEconomicCircumstancesSupportExpectation]

def EmploymentReview.rule (e : EmploymentReview) (a : SupportClaim) (c : Couple) : Branch String :=
  emit "nonworking-spouse-may-be-referred-to-own-earnings" e.person
    "Der nicht erwerbstätige Ehegatte darf unter den geprüften persönlichen und wirtschaftlichen Umständen auf Eigenerwerb verwiesen werden."
    [ownIncomeSource] (e.mayReferToOwnEarnings a c) (some e.atTime)

inductive HardshipGround where
  | shortMarriage | lastingPartnership | seriousDeliberateCrime | deliberatelyCausedNeed
  | disregardOfAssets | longGrossBreachOfFamilySupport | clearlySeriousMisconduct | equivalentlySeriousOther
  | unknown | disputed
  deriving Repr

def HardshipGround.inStatutoryRange : HardshipGround → Guard
  | .shortMarriage => .bottom
  | .lastingPartnership | .seriousDeliberateCrime | .deliberatelyCausedNeed
  | .disregardOfAssets | .longGrossBreachOfFamilySupport | .clearlySeriousMisconduct | .equivalentlySeriousOther => .top
  | .unknown => gap hardshipSource "Zuordnung zu § 1579 Nummer 2 bis 8 ist aufgeklärt"
  | .disputed => fact hardshipSource "Zuordnung zu § 1579 Nummer 2 bis 8 ist streitig" .disputed

inductive HardshipEffect where
  | refuse | reduce | limitDuration
  deriving Repr

structure HardshipReview where
  marriage : Key
  request : String
  atTime : Tick
  consideredExtent : String
  ground : HardshipGround
  groundLegallyEstablished : Evidence := .unknown
  grossUnfairnessWhileProtectingRelevantChildInterests : Evidence := .unknown
  effect : HardshipEffect
  effectAppropriateForExtent : Evidence := .unknown
  deriving Repr

def HardshipReview.reason (h : HardshipReview) (a : SupportClaim) (c : Couple) : Guard := .all [
  a.baseline c,
  .check "Beschränkungsfrage betrifft denselben Trennungsunterhalt und seinen bezeichneten Umfang"
    (h.marriage == a.marriage && h.request == a.request && h.atTime == a.atTime && !h.consideredExtent.isEmpty),
  h.ground.inStatutoryRange,
  fact hardshipSource "Der konkret bezeichnete Anschlussgrund nach § 1579 Nr. 2 bis 8 ist festgestellt"
    h.groundLegallyEstablished,
  fact hardshipSource "Grobe Unbilligkeit liegt auch unter Beachtung der Belange betroffener gemeinschaftlicher Kinder vor"
    h.grossUnfairnessWhileProtectingRelevantChildInterests]

def HardshipReview.rule (h : HardshipReview) (a : SupportClaim) (c : Couple) : Branch String :=
  let (id,label) := match h.effect with
    | .refuse => ("gross-unfairness-bars-support-in-the-affected-scope","Der Anspruch wird unter den geprüften Voraussetzungen im bezeichneten Umfang versagt.")
    | .reduce => ("gross-unfairness-reduces-support-in-the-affected-scope","Der Anspruch wird unter den geprüften Voraussetzungen im bezeichneten Umfang herabgesetzt.")
    | .limitDuration => ("gross-unfairness-limits-duration-in-the-affected-scope","Die Dauer des Anspruchs wird unter den geprüften Voraussetzungen begrenzt.")
  emit id a.request label [hardshipSource]
    (.all [h.reason a c,fact hardshipSource "Die konkrete Rechtsfolge entspricht dem festgestellten Umfang der groben Unbilligkeit"
      h.effectAppropriateForExtent]) (some h.atTime)

structure SupportMonth where
  marriage : Key
  request : String
  label : String
  begins : Tick
  nextBegins : Tick
  fullAmountCents : Option Nat := none
  legallyIdentifiedCalendarMonth : Evidence := .unknown
  currentlyOwedOngoingSupport : Evidence := .unknown
  entitlementBeganAt : Option Tick := none
  legallyRelevantSeparationBeganAt : Option Tick := none
  legalStartOfThisEntitlementEstablished : Evidence := .unknown
  settlement : Settlement := .unknown
  deriving Repr

def SupportMonth.bound (m : SupportMonth) (a : SupportClaim) (c : Couple) (source : String) : Guard := .all [
  a.baseline c,
  .check "Laufender Unterhalt betrifft denselben Anspruch und einen zum maßgeblichen Zeitpunkt einschlägigen Monat"
    (m.marriage == a.marriage && m.request == a.request && !m.label.isEmpty && m.begins ≤ a.atTime &&
      a.atTime < m.nextBegins),
  fact source "Der erste Tag dieses und des Folgemonats sind rechtlich diesem Kalenderzeitraum zugeordnet"
    m.legallyIdentifiedCalendarMonth,
  fact source "Die Trennungsunterhaltsleistung ist in diesem Umfang als laufender Unterhalt geschuldet"
    m.currentlyOwedOngoingSupport,
  match m.fullAmountCents with
  | some 0 => .all [
    (if m.currentlyOwedOngoingSupport == .yes then fact source "Belegter Nullbetrag widerspricht der behaupteten positiven Rentenschuld" .disputed else .top),
    .bottom]
  | _ => .top]

def SupportMonth.firstPaymentDate (m : SupportMonth) : Option Tick :=
  m.entitlementBeganAt.map (max m.begins)

def SupportMonth.paymentDateApplies (m : SupportMonth) (a : SupportClaim) : Guard :=
  let source := monthlyAdvanceSource
  .all [fact source "Der Entstehungszeitpunkt ist für genau diesen Trennungsunterhaltsanspruch rechtlich festgestellt"
    m.legalStartOfThisEntitlementEstablished,
    match m.entitlementBeganAt,m.legallyRelevantSeparationBeganAt with
    | some start,some separation =>
      .check "Anspruchsentstehung liegt seit der rechtlich zugeordneten Trennung und bis zum maßgeblichen Zeitpunkt"
        (separation ≤ start && start ≤ a.atTime)
    | _,_ => gap source "Trennungsbeginn, Anspruchsentstehung und der Monat sind zeitlich verknüpft"]

def SupportMonth.settled (m : SupportMonth) (a : SupportClaim) (c : Couple) (source : String) : Guard :=
  let examined := m.settlement.directPerformance (a.request ++ " · " ++ m.label) a.obligated a.entitled c source
  match m.settlement,m.entitlementBeganAt with
  | .direct f _,some start =>
    if examined.established && f.performance.actual.atTime < start && m.legalStartOfThisEntitlementEstablished == .yes then
      fact source "Der behauptete Erfüllungsvorgang liegt vor dem belegten Entstehungszeitpunkt des Anspruchs" .disputed
    else examined
  | _,_ => examined

def SupportMonth.rules (m : SupportMonth) (a : SupportClaim) (c : Couple) : List (Branch String) :=
  [emit "ongoing-separation-support-is-a-money-annuity" m.label
    "Die gesetzliche Leistungsform des laufenden Trennungsunterhalts ist eine Geldrente."
    [cashRentSource] (m.bound a c cashRentSource) (some a.atTime),
   emit "separation-support-annuity-is-paid-monthly-in-advance" m.label
    "Die noch geschuldete Geldrente für den zugeordneten Monat ist im Voraus ab rechtlicher Entstehung des Anspruchs zu zahlen."
    [monthlyAdvanceSource] (.all [m.bound a c monthlyAdvanceSource,m.paymentDateApplies a,
      .deny (m.settled a c monthlyAdvanceSource)]) m.firstPaymentDate]

def SupportMonth.dischargeRule (m : SupportMonth) (a : SupportClaim) (c : Couple) : Branch String :=
  emit "separation-support-amount-extinguished-by-performance" m.label
    "Für den bezeichneten Kalendermonat ist der Trennungsunterhalt durch die entsprechend bewirkte vollständige Leistung erloschen."
    [monthlyAdvanceSource,throughCreditor]
    (.all [m.bound a c monthlyAdvanceSource,m.settled a c monthlyAdvanceSource]) m.settlement.eventAt

structure DeathDuringMonth where
  marriage : Key
  request : String
  deceased : String
  month : String
  death : Event
  underlyingSupportOwedForThatMonth : Evidence := .unknown
  deriving Repr

def DeathDuringMonth.fullAmountOwed (f : DeathDuringMonth) (m : SupportMonth) (a : SupportClaim) (c : Couple) : Guard :=
  let source := deathMonthSource
  .all [m.bound a c source,
    .check "Der Todesfall betrifft den Berechtigten des konkret geprüften Monatsunterhalts"
      (f.marriage == a.marriage && f.request == a.request && f.deceased == a.entitled && f.month == m.label),
    f.death.byCutoff source "Der konkret unterhaltsberechtigte Ehegatte ist bis zur Bewertung gestorben" c.asOf,
    fact source "Die Verpflichtung zum Monatsunterhalt bestand bei Eintritt des Todesfalls in dem geprüften Monat"
      f.underlyingSupportOwedForThatMonth,
    .deny (m.settled a {c with atTime := c.asOf} source),
    match f.death.time with
    | some time => .all [
      .check "Der Todesfall liegt im bezeichneten Monat und frühestens am Stichtag der als bestehend geprüften Ehe"
        (m.begins ≤ time && time < m.nextBegins && c.atTime ≤ time),
      (if time < c.atTime && f.death.occurred == .yes && c.marriageExistsAtThisTime == .yes then
        fact source "Der belegte Tod widerspricht dem behaupteten Fortbestand der Ehe am späteren Stichtag" .disputed
      else .top)]
    | none => gap source "Todeszeitpunkt ist der konkreten Monatsgrenze zugeordnet"]

def DeathDuringMonth.rule (f : DeathDuringMonth) (m : SupportMonth) (a : SupportClaim) (c : Couple) : Branch String :=
  let label := match m.fullAmountCents with
    | some amount => s!"Trotz des Todes des Berechtigten in diesem Monat ist der gesamte Monatsbetrag von {amount} Cent geschuldet."
    | none => "Trotz des Todes des Berechtigten in diesem Monat ist der gesamte Monatsbetrag geschuldet."
  emit "full-monthly-support-still-owed-after-entitled-spouses-death" m.label label
    [deathMonthSource] (f.fullAmountOwed m a c) f.death.time

def SupportClaim.referenceRules (a : SupportClaim) (c : Couple) : List (Branch String) :=
  let links := [
    ("apply-family-support-reference-rules-correspondingly",linkedFamilyPastSource,
      "Die Verweisungen des § 1360a Absatz 3 auf §§ 1613 bis 1615 gelten für diesen Trennungsunterhalt entsprechend."),
    ("apply-procedural-costs-advance-correspondingly",linkedCostsSource,
      "§ 1360a Absatz 4 über Kosten eines persönlichen Rechtsstreits oder Strafverteidigungskosten gilt entsprechend."),
    ("apply-presumption-of-no-recourse-correspondingly",linkedExcessSource,
      "§ 1360b über die widerlegliche Absichtsvermutung bei einer Trennungsunterhalts-Zuvielleistung gilt entsprechend."),
    ("apply-duty-to-disclose-earnings-and-assets-correspondingly",disclosureSource,
      "§ 1605 über Einkommen, Vermögen und Belege gilt für den Trennungsunterhalt entsprechend.")]
  links.map fun (id,source,outcome) =>
    emit id a.request outcome [source] (a.separation c source) (some a.atTime)

def correspondingCostAdvance (x : CostsAdvance) (a : SupportClaim) (c : Couple) : Branch String :=
  emit "cost-advance-in-a-separation-support-case" x.proceeding
    "Im geprüften Trennungsunterhaltsverhältnis folgt die Kostenvorschusspflicht aus der entsprechenden Anwendung von § 1360a Absatz 4."
    [linkedCostsSource,x.kind.source]
    (.all [a.separation c linkedCostsSource,x.merits c,
      .check "Das entsprechende Kostenbegehren ist genau dem bezeichneten Trennungsunterhaltsverhältnis zugeordnet"
        (x.seeker == a.entitled && x.otherSpouse == a.obligated),
      .deny (x.settlement.directPerformance x.costsExtent x.otherSpouse x.seeker c linkedCostsSource)]) (some a.atTime)

def correspondingCostDischarge (x : CostsAdvance) (a : SupportClaim) (c : Couple) : Branch String :=
  emit "separation-support-cost-advance-extinguished-by-performance" x.proceeding
    "Der nach § 1360a Absatz 4 zugeordnete Kostenvorschuss ist durch die bewirkte vollständige Leistung erloschen."
    [linkedCostsSource,x.kind.source,throughCreditor]
    (.all [a.separation c linkedCostsSource,x.merits c,
      .check "Der erfüllte Vorschuss gehört genau zu diesem Trennungsunterhaltsverhältnis"
        (x.seeker == a.entitled && x.otherSpouse == a.obligated),
      x.settlement.directPerformance x.costsExtent x.otherSpouse x.seeker c linkedCostsSource]) x.settlement.eventAt

end GermanLegalLean.BGB.SeparationSupport
