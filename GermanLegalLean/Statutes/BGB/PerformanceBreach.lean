import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.PerformanceBreach

abbrev breachSource := "bgb.280.1.1.causal-damage"
abbrev exculpationSource := "bgb.280.1.2.exculpation"
abbrev delayDamageSource := "bgb.280.2.1.additional-default"
abbrev lieuDamageSource := "bgb.280.3.1.additional-in-lieu"
abbrev cureSource := "bgb.281.1.1.unsuccessful-period"
abbrev partialSource := "bgb.281.1.2.no-interest-in-part"
abbrev defectSource := "bgb.281.1.3.insignificant-defect"
abbrev cureRefusalSource := "bgb.281.2.1.final-refusal"
abbrev cureSpecialSource := "bgb.281.2.1.special-circumstances"
abbrev warningSource := "bgb.281.3.1.warning-instead"
abbrev exclusionSource := "bgb.281.4.1.performance-excluded"
abbrev reimbursementSource := "bgb.281.5.1.restitution-interface"
abbrev protectiveSource := "bgb.282.1.protective-duty"
abbrev impedimentSource := "bgb.283.1.relief-from-performance"
abbrev correspondingSource := "bgb.283.2.corresponding-application"
abbrev expenditureSource := "bgb.284.1.reliance-expenditure"
abbrev purposeSource := "bgb.284.1.purpose-exception"
abbrev substituteItemSource := "bgb.285.1.1.surrender-substitute"
abbrev substituteClaimSource := "bgb.285.1.1.assign-substitute-claim"
abbrev deductionSource := "bgb.285.2.1.deduction"
abbrev reminderSource := "bgb.286.1.1.reminder"
abbrev suitSource := "bgb.286.1.2.performance-action"
abbrev paymentOrderSource := "bgb.286.1.2.order-for-payment"
abbrev calendarSource := "bgb.286.2.1.calendar-date"
abbrev calendarEventSource := "bgb.286.2.2.calendar-after-event"
abbrev defaultRefusalSource := "bgb.286.2.3.final-refusal"
abbrev defaultSpecialSource := "bgb.286.2.4.special-reasons"
abbrev invoiceSource := "bgb.286.3.1.thirty-days"
abbrev consumerHintSource := "bgb.286.3.1.consumer-warning"
abbrev uncertainSource := "bgb.286.3.2.uncertain-receipt"
abbrev defaultFaultSource := "bgb.286.4.1.no-default-while-excused"
abbrev agreementSource := "bgb.286.5.1.deviation-and-271a"

structure Occurrence where
  name : String
  atTime : Tick
  established : Evidence := .unknown
  deriving Repr

def Occurrence.observed (event : Occurrence) (asOf : Tick) (label : String)
    (sources : List String) : Guard := .all [
  .check s!"{label} {event.name} t={event.atTime} bis zum Bezugspunkt" (event.atTime ≤ asOf),
  .fact s!"{label} {event.name} festgestellt" event.established sources]

structure Record (α : Type) where
  selected : Option α := none
  closed : Evidence := .unknown
  deriving Repr

def Record.guard (record : Record α) (label : String) (sources : List String)
    (qualifies : α → Guard) : Guard :=
  let other := Guard.fact (label ++ " in weiterer maßgeblicher Feststellung")
    (absentEvidence record.closed) sources
  match record.selected with
  | none => other
  | some event => .any [qualifies event, other]

structure LastAllowed where
  last : Option Tick := none
  legallyDetermined : Evidence := .unknown
  deriving Repr

def LastAllowed.passed (time : LastAllowed) (start asOf : Tick) (label : String)
    (sources : List String) : Guard := .all [
  .fact (label ++ " rechtlich bestimmt") time.legallyDetermined sources,
  match time.last with
  | none => .fact (label ++ " als letzte zulässige Zeitmarke") .unknown sources
  | some last => .check s!"{label} t={last} ab Auslöser t={start} und vor t={asOf}"
      (start ≤ last && last < asOf)]

structure Due where
  fromTime : Option Tick := none
  legallyDetermined : Evidence := .unknown
  /-- Durchsetzbarkeit aus der Schuldgrundlage vor der im selben Fall
      getrennt ausgewerteten Wirkung eines Ersatzverlangens nach § 281 Abs. 4. -/
  enforceable : Evidence := .unknown
  deriving Repr

def Due.apply (due : Due) (label : String) (test : Tick → Guard) : Guard := .all [
  .fact "Fälligkeit für diese bestimmte Leistung rechtlich festgestellt" due.legallyDetermined,
  .fact "Leistungsanspruch am maßgeblichen Zeitpunkt durchsetzbar" due.enforceable,
  match due.fromTime with
  | none => .fact (label ++ ": maßgeblicher Fälligkeitszeitpunkt") .unknown
  | some first => test first]

def Due.byTime (due : Due) (asOf : Tick) : Guard :=
  due.apply "Fälligkeit" (fun first => .check s!"Fälligkeit t={first} bis t={asOf}" (first ≤ asOf))

inductive PerformanceState where
  | omitted | part | defective | partialAndDefective | fulfilled | unknown | disputed
  deriving BEq, Repr

def PerformanceState.test (state : PerformanceState) (predicate : PerformanceState → Bool) : Evidence :=
  match state with
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => if predicate state then .yes else .no

structure Performance where
  fromTime : Tick
  state : PerformanceState := .unknown
  creditorHasInterestInPart : Evidence := .unknown
  insignificantDefect : Evidence := .unknown
  receivedPartialOrDefectivePerformance : Evidence := .unknown
  outstandingForDefault : Evidence := .unknown
  deriving Repr

def Performance.observed (performance : Performance) (asOf : Tick) : Guard :=
  .check s!"Leistungsstand seit t={performance.fromTime} zum Bezugspunkt t={asOf}"
    (performance.fromTime ≤ asOf)

def Performance.missing (performance : Performance) (asOf : Tick) : Guard := .all [
  performance.observed asOf,
  .fact "Geschuldete Leistung im maßgeblichen Umfang rechtlich noch nicht bewirkt"
    performance.outstandingForDefault]

def Performance.nonconforming (performance : Performance) (asOf : Tick) : Guard := .all [
  performance.observed asOf,
  .fact "Fällige Leistung bleibt aus oder ist nicht wie geschuldet erbracht"
    (performance.state.test (· != .fulfilled)) [cureSource]]

def Performance.partialBar (performance : Performance) : Guard := .all [
  .fact "Teilleistung bewirkt" (performance.state.test fun
    | .part | .partialAndDefective => true | _ => false) [partialSource],
  .fact "Der Gläubiger hat Interesse an der Teilleistung" performance.creditorHasInterestInPart
    [partialSource]]

def Performance.defectBar (performance : Performance) : Guard := .all [
  .fact "Schlechtleistung statt lediglich quantitativem Leistungsausfall" (performance.state.test fun
    | .defective | .partialAndDefective => true | _ => false) [defectSource],
  .fact "Die Pflichtverletzung ist unerheblich" performance.insignificantDefect [defectSource]]

inductive Extent where
  | affected | whole
  deriving BEq, Repr

def Extent.label : Extent → String
  | .affected => "im betroffenen Umfang"
  | .whole => "statt der ganzen Leistung"

def Performance.permitsExtent (performance : Performance) (extent : Extent) (asOf : Tick) : Guard :=
  match extent with
  | .affected => .top
  | .whole => .all [performance.observed asOf, .deny performance.partialBar, .deny performance.defectBar]

inductive LossKind where
  | alongside | delay | inLieu | unknown | disputed
  deriving BEq, Repr

def LossKind.matches (actual expected : LossKind) : Evidence :=
  match actual with
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => if actual == expected then .yes else .no

structure Loss where
  kind : LossKind := .unknown
  observedAt : Option Tick := none
  harm : Evidence := .unknown
  causedByBreach : Evidence := .unknown
  delayCausation : Evidence := .unknown
  amount : Option Nat := none
  amountDetermined : Evidence := .unknown
  deriving Repr

def Loss.occurs (loss : Loss) (time : Tick) : Guard := .all [
  match loss.observedAt with
  | none => .fact "Zeitpunkt des kausalen Schadens" .unknown [breachSource]
  | some damageAt => .check s!"Schadenseintritt t={damageAt} bis t={time}" (damageAt ≤ time),
  .fact "Ersatzfähiger Schaden im bezeichneten Umfang" loss.harm [breachSource],
  .fact "Die Pflichtverletzung verursachte gerade diesen Schaden" loss.causedByBreach [breachSource]]

def Loss.category (loss : Loss) (kind : LossKind) (label source : String) : Guard :=
  .fact ("Schadenskategorie " ++ label) (loss.kind.matches kind) [source]

structure CurePeriod where
  setting : Occurrence
  appropriateness : Evidence := .unknown
  addressedForPerformanceOrCure : Evidence := .unknown
  expiry : LastAllowed := {}
  unsuccessful : Evidence := .unknown
  deriving Repr

structure CureOptions where
  period : Record CurePeriod := {}
  warning : Record Occurrence := {}
  unsuitableByNature : Evidence := .unknown
  finalRefusal : Record Occurrence := {}
  extraordinaryBalance : Record Occurrence := {}
  deriving Repr

inductive ImpedimentKind where
  | impossibleForDebtor | impossibleForAll | disproportionateEffort | personalHardship
  | unknown | disputed
  deriving Repr

structure Impediment where
  underlyingSince : Tick
  event : Occurrence
  regime : ImpedimentKind
  requirements : Evidence := .unknown
  refusalExercised : Evidence := .unknown
  deriving Repr

def Impediment.occurred (impediment : Impediment) (time : Tick) (sources : List String) : Guard :=
  let qualification := match impediment.regime with
    | .impossibleForDebtor => .fact "Leistung für den Schuldner unmöglich (§ 275 Abs. 1)"
        impediment.requirements sources
    | .impossibleForAll => .fact "Leistung für jedermann unmöglich (§ 275 Abs. 1)"
        impediment.requirements sources
    | .disproportionateEffort => .all [
        .fact "Voraussetzungen des Leistungsverweigerungsrechts aus § 275 Abs. 2"
          impediment.requirements sources,
        .fact "Leistungsverweigerungsrecht wirksam ausgeübt" impediment.refusalExercised sources]
    | .personalHardship => .all [
        .fact "Voraussetzungen des Leistungsverweigerungsrechts aus § 275 Abs. 3"
          impediment.requirements sources,
        .fact "Leistungsverweigerungsrecht wirksam ausgeübt" impediment.refusalExercised sources]
    | .unknown => .fact "Einordnung der Befreiung nach § 275 Abs. 1 bis 3" .unknown sources
    | .disputed => .fact "Einordnung der Befreiung nach § 275 Abs. 1 bis 3" .disputed sources
  .all [impediment.event.observed time "Befreiung von der Leistungspflicht" sources,
    .check "Befreiungsumstand bei oder vor Wirksamwerden der Leistungsbefreiung eingetreten"
      (impediment.underlyingSince ≤ impediment.event.atTime), qualification]

inductive Trigger where
  | reminder | suit | paymentOrder | calendar | afterEvent | refusal | special
  | invoice | uncertainInvoice | divergentAgreement
  deriving BEq, Repr

def Trigger.source : Trigger → String
  | .reminder => reminderSource
  | .suit => suitSource
  | .paymentOrder => paymentOrderSource
  | .calendar => calendarSource
  | .afterEvent => calendarEventSource
  | .refusal => defaultRefusalSource
  | .special => defaultSpecialSource
  | .invoice => invoiceSource
  | .uncertainInvoice => uncertainSource
  | .divergentAgreement => agreementSource

def Trigger.id : Trigger → String
  | .reminder => "reminder" | .suit => "performance-action" | .paymentOrder => "payment-order"
  | .calendar => "calendar" | .afterEvent => "calendar-after-event" | .refusal => "refusal"
  | .special => "special-reasons" | .invoice => "invoice-thirty-days"
  | .uncertainInvoice => "uncertain-invoice-thirty-days" | .divergentAgreement => "agreement"

def Trigger.label : Trigger → String
  | .reminder => "Mahnung nach Fälligkeit (§ 286 Abs. 1 Satz 1)"
  | .suit => "Erhebung der Klage auf Leistung (§ 286 Abs. 1 Satz 2)"
  | .paymentOrder => "Zustellung des Mahnbescheids (§ 286 Abs. 1 Satz 2)"
  | .calendar => "kalendermäßig bestimmte Leistungszeit (§ 286 Abs. 2 Nr. 1)"
  | .afterEvent => "kalendermäßig berechenbare angemessene Frist nach Ereignis (§ 286 Abs. 2 Nr. 2)"
  | .refusal => "ernsthafte und endgültige Leistungsverweigerung (§ 286 Abs. 2 Nr. 3)"
  | .special => "besondere Gründe nach Interessenabwägung (§ 286 Abs. 2 Nr. 4)"
  | .invoice => "Ablauf der 30-Tage-Frist nach Fälligkeit und Rechnungszugang (§ 286 Abs. 3 Satz 1)"
  | .uncertainInvoice => "Ablauf der 30-Tage-Frist nach Fälligkeit und Gegenleistung (§ 286 Abs. 3 Satz 2)"
  | .divergentAgreement => "wirksame abweichende Vereinbarung (§ 286 Abs. 5)"

structure CalendarFromEvent where
  event : Occurrence
  lastAllowed : LastAllowed := {}
  periodAdequate : Evidence := .unknown
  calendarComputable : Evidence := .unknown
  deriving Repr

structure Invoice where
  receipt : Occurrence
  qualifies : Evidence := .unknown
  consumerWarning : Evidence := .unknown
  lastAllowed : LastAllowed := {}
  deriving Repr

structure UncertainInvoice where
  uncertainAccessTime : Evidence := .unknown
  counterperformance : Occurrence
  lastAllowed : LastAllowed := {}
  deriving Repr

structure Deviation where
  agreement : Occurrence
  displaced : List Trigger
  scopeEstablished : Evidence := .unknown
  validUnder271a : Evidence := .unknown
  otherwiseValid : Evidence := .unknown
  setsOwnTrigger : Evidence := .unknown
  lastAllowed : LastAllowed := {}
  deriving Repr

def Deviation.provided (deviation : Deviation) (time : Tick) : Guard := .all [
  deviation.agreement.observed time "Abweichende Vereinbarung" [agreementSource],
  .fact "Vereinbarung und sachliche Zuordnung ihrer Abweichungen für diese Schuld festgestellt"
    deviation.scopeEstablished [agreementSource],
  .check "Abweichung betrifft mindestens einen gesetzlichen Verzugsweg nach § 286 Abs. 1 bis 3"
    (!deviation.displaced.isEmpty && !deviation.displaced.contains .divergentAgreement)]

def Deviation.valid (deviation : Deviation) (time : Tick) : Guard := .all [
  deviation.provided time,
  .fact "Entsprechende Prüfung des § 271a Abs. 1 bis 5 ergibt Wirksamkeit der Abweichung"
    deviation.validUnder271a [agreementSource],
  .fact "Sonstige Voraussetzungen der Wirksamkeit dieser Vereinbarung gegeben"
    deviation.otherwiseValid [agreementSource]]

structure DefaultFacts where
  attributableNonperformance : Evidence := .unknown
  remuneration : Evidence := .unknown
  consumer : Evidence := .unknown
  reminder : Record Occurrence := {}
  suit : Record Occurrence := {}
  paymentOrder : Record Occurrence := {}
  calendarDue : Record LastAllowed := {}
  eventDue : Record CalendarFromEvent := {}
  specialReasons : Record Occurrence := {}
  invoice : Record Invoice := {}
  uncertainInvoice : Record UncertainInvoice := {}
  deviation : Record Deviation := {}
  deriving Repr

structure Expense where
  item : String
  made : Evidence := .unknown
  relyingOnPerformance : Evidence := .unknown
  reasonablyIncurred : Evidence := .unknown
  wouldAchievePurposeWithoutBreach : Evidence := .unknown
  deriving Repr

inductive SubstituteKind where
  | receivedItem | obtainedClaim
  deriving Repr

structure Substitute where
  item : String
  kind : SubstituteKind
  received : Occurrence
  forOwedObject : Evidence := .unknown
  fromSameImpediment : Evidence := .unknown
  exercise : Record Occurrence := {}
  assessedValue : Option Nat := none
  valueDetermined : Evidence := .unknown
  deriving Repr

inductive CompensationPath where
  | cure | protective | impediment
  deriving BEq, Repr

def CompensationPath.source : CompensationPath → String
  | .cure => cureSource | .protective => protectiveSource | .impediment => impedimentSource

def CompensationPath.id : CompensationPath → String
  | .cure => "281" | .protective => "282" | .impediment => "283"

structure Demand where
  occurrence : Occurrence
  extent : Extent
  forThisPerformanceInLieu : Evidence := .unknown
  deriving Repr

structure Facts where
  asOf : Tick
  obligation : String
  creditor : String
  debtor : String
  aroseAt : Tick
  textApplicable : Evidence := .unknown
  ordinaryRegime : Evidence := .unknown
  obligationExists : Evidence := .unknown
  dutyExists : Evidence := .unknown
  breach : Evidence := .unknown
  breachAt : Option Tick := none
  attributableBreach : Evidence := .unknown
  due : Due := {}
  performance : Performance
  loss : Loss := {}
  extent : Extent := .whole
  cure : CureOptions := {}
  protectiveDuty : Evidence := .unknown
  performanceIntolerable : Evidence := .unknown
  impediment : Record Impediment := {}
  delay : DefaultFacts := {}
  expense : Option Expense := none
  substitute : Option Substitute := none
  demand : Option Demand := none
  deriving Repr

inductive CureRoute where
  | elapsedPeriod | finalRefusal | extraordinary | warning
  deriving BEq, Repr

def CureRoute.source : CureRoute → String
  | .elapsedPeriod => cureSource | .finalRefusal => cureRefusalSource
  | .extraordinary => cureSpecialSource | .warning => warningSource

def CureRoute.id : CureRoute → String
  | .elapsedPeriod => "period" | .finalRefusal => "refusal" | .extraordinary => "circumstances"
  | .warning => "warning"

def CureRoute.label : CureRoute → String
  | .elapsedPeriod => "erfolglose angemessene Frist" | .finalRefusal => "endgültige Leistungsverweigerung"
  | .extraordinary => "besondere Umstände mit Interessenabwägung" | .warning => "Abmahnung anstelle einer Frist"

inductive Effect where
  | alongside | delayDamage | debtorExculpated | delayExcused
  | cureSatisfied (route : CureRoute) | wholeBlockedByInterest | wholeBlockedByInsignificance
  | inLieu (path : CompensationPath) (extent : Extent) | principalExcluded (extent : Extent)
  | restitutionInterface (path : CompensationPath) | expensesAlternative (path : CompensationPath)
  | expensePurposeFails | surrender | assignment | deduction | adjustedAmount (value : Nat)
  | amountToAssess
  | defaultBy (trigger : Trigger) | deviationReview
  deriving BEq, Repr

def Effect.render : Effect → String
  | .alongside => "Ersatz des kausalen Schadens neben der Leistung nach § 280 Abs. 1"
  | .delayDamage => "Ersatz des kausalen Verzögerungsschadens nach § 280 Abs. 1 und 2 in Verbindung mit § 286"
  | .debtorExculpated => "Das fehlende Vertretenmüssen schließt Schadensersatz nach § 280 Abs. 1 aus"
  | .delayExcused => "Verzug ist wegen nicht zu vertretender Ursache des Leistungsausfalls im betrachteten Zeitraum ausgeschlossen (§ 286 Abs. 4)"
  | .cureSatisfied route => s!"Voraussetzung der Fristsetzung oder ihres Ersatzes nach § 281 erfüllt durch {route.label}"
  | .wholeBlockedByInterest => "Das Interesse an der Teilleistung sperrt Schadensersatz statt der ganzen Leistung"
  | .wholeBlockedByInsignificance => "Die unerhebliche Schlechtleistung sperrt Schadensersatz statt der ganzen Leistung"
  | .inLieu path extent => s!"Schadensersatz {extent.label} nach § 280 Abs. 1 und 3 in Verbindung mit § {path.id}"
  | .principalExcluded extent => s!"Leistungsanspruch im Umfang des berechtigten Schadensersatzverlangens ({extent.label}) ausgeschlossen (§ 281 Abs. 4)"
  | .restitutionInterface path => s!"Rückforderung des Geleisteten nach §§ 346–348 ist eröffnet (§ {path.id} in Verbindung mit § 281 Abs. 5)"
  | .expensesAlternative path => s!"Ersatz der bezeichneten Aufwendungen als Alternative nach § 284 zu Schadensersatz nach § {path.id}"
  | .expensePurposeFails => "Aufwendungsersatz nach § 284 scheitert an dem auch ohne Pflichtverletzung verfehlten Zweck"
  | .surrender => "Gläubiger kann Herausgabe des erlangten Ersatzes verlangen (§ 285 Abs. 1)"
  | .assignment => "Gläubiger kann Abtretung des erlangten Ersatzanspruchs verlangen (§ 285 Abs. 1)"
  | .deduction => "Bei ausgeübtem Surrogatsrecht mindert sich der Schadensersatz statt der Leistung um den Ersatzwert (§ 285 Abs. 2)"
  | .adjustedAmount value => s!"Nach Anrechnung verbleiben {value} Geldeinheiten aus diesem Schadensersatzanspruch (§ 285 Abs. 2)"
  | .amountToAssess => "Bezifferte Anrechnung anhand von Schadensersatzbetrag und Surrogatswert"
  | .defaultBy trigger => s!"Schuldnerverzug zum geprüften Zeitpunkt gestützt durch {trigger.label}"
  | .deviationReview => "Auf die abweichende Vereinbarung ist § 271a Abs. 1 bis 5 entsprechend anzuwenden (§ 286 Abs. 5)"

def Facts.obligationBase (facts : Facts) (time : Tick) : Guard := .all [
  .fact "Zeitliche Anwendbarkeit der ausgewerteten BGB-Fassung" facts.textApplicable,
  .fact "Geprüfter gesetzlicher Regelungsbereich für diese Schuld" facts.ordinaryRegime,
  .check "Schuldverhältnis, Gläubiger und Schuldner eindeutig bezeichnet"
    (!facts.obligation.isEmpty && !facts.creditor.isEmpty && !facts.debtor.isEmpty &&
      facts.creditor != facts.debtor),
  .check s!"Schuldverhältnis entstanden bei t={facts.aroseAt} bis t={time}" (facts.aroseAt ≤ time),
  .fact "Schuldverhältnis besteht" facts.obligationExists [breachSource],
  .fact "Konkrete Pflicht aus diesem Schuldverhältnis besteht" facts.dutyExists [breachSource]]

def Facts.breachBase (facts : Facts) (time : Tick) : Guard := .all [
  facts.obligationBase time,
  match facts.breachAt with
  | none => .fact "Zeitpunkt der Pflichtverletzung" .unknown [breachSource]
  | some breached => .check s!"Pflichtverletzung t={breached} nach oder bei Entstehen und bis t={time}"
      (facts.aroseAt ≤ breached && breached ≤ time),
  .fact "Verletzung der bezeichneten Pflicht" facts.breach [breachSource]]

def Facts.responsibility (facts : Facts) : Guard :=
  .fact "Vertretenmüssen der konkreten Pflichtverletzung rechtlich festgestellt"
    facts.attributableBreach [exculpationSource]

def Facts.responsibleBreach (facts : Facts) (time : Tick) : Guard :=
  .all [facts.breachBase time, facts.responsibility]

def Facts.causalLoss (facts : Facts) (time : Tick) : Guard := .all [
  facts.loss.occurs time,
  match facts.breachAt, facts.loss.observedAt with
  | some breachAt, some damageAt =>
    if damageAt < breachAt && facts.loss.causedByBreach == .yes then
      .fact "Widersprüchliche Schadenschronologie: behaupteter Kausalschaden vor der Pflichtverletzung"
        .disputed [breachSource]
    else .check "Schaden nach oder bei Pflichtverletzung" (breachAt ≤ damageAt)
  | _, _ => .fact "Zeitliche Zuordnung von Pflichtverletzung und Schaden" .unknown [breachSource]]

def afterMaturity (dueAt eventAt : Tick) (source : String) : Guard :=
  if dueAt == eventAt then
    .fact s!"Reihenfolge Fälligkeit und auslösendes Ereignis bei t={dueAt}" .unknown [source]
  else .check s!"Fälligkeit t={dueAt} vor Ereignis t={eventAt}" (dueAt < eventAt)

def Facts.cureRoute (facts : Facts) (route : CureRoute) (time : Tick) : Guard :=
  match route with
  | .elapsedPeriod => facts.cure.period.guard "Angemessene Fristsetzung" [cureSource] fun period =>
    .all [period.setting.observed time "Wirksame Fristsetzung des Gläubigers gegenüber dem Schuldner"
        [cureSource],
      .deny (.fact "Fristsetzung kommt nach Art dieser Pflichtverletzung nicht in Betracht"
        facts.cure.unsuitableByNature [warningSource]),
      facts.due.apply "Fälligkeit bei Fristsetzung" (fun first =>
        .check s!"Fälligkeit t={first} bis Fristsetzung t={period.setting.atTime}"
          (first ≤ period.setting.atTime)),
      .fact "Frist für Leistung oder Nacherfüllung dieser Pflicht" period.addressedForPerformanceOrCure
        [cureSource],
      .fact "Angemessene Frist" period.appropriateness [cureSource],
      period.expiry.passed period.setting.atTime time "Leistungs- oder Nacherfüllungsfrist" [cureSource],
      .fact "Bis Fristablauf keine geschuldete Leistung oder Nacherfüllung" period.unsuccessful [cureSource]]
  | .finalRefusal => facts.cure.finalRefusal.guard "Ernsthafte und endgültige Leistungsverweigerung"
      [cureRefusalSource] (·.observed time "Ernsthafte und endgültige Leistungsverweigerung" [cureRefusalSource])
  | .extraordinary => facts.cure.extraordinaryBalance.guard "Besondere Umstände nach Interessenabwägung"
      [cureSpecialSource] (·.observed time "Besondere Umstände rechtfertigen sofortige Geltendmachung nach Abwägung"
      [cureSpecialSource])
  | .warning => .all [
    .fact "Fristsetzung kommt nach Art dieser Pflichtverletzung nicht in Betracht"
      facts.cure.unsuitableByNature [warningSource],
    facts.cure.warning.guard "Einschlägige Abmahnung" [warningSource]
      (·.observed time "Wirksame und einschlägige Abmahnung als Ersatz für die Fristsetzung" [warningSource])]

def cureRoutes : List CureRoute := [.elapsedPeriod, .finalRefusal, .extraordinary, .warning]

def Facts.relief (facts : Facts) (time : Tick) (sources : List String)
    (additional : Impediment → Guard := fun _ => .top) : Guard :=
  facts.impediment.guard "Leistungsbefreiung nach § 275 Abs. 1 bis 3" sources (fun obstacle =>
    .all [obstacle.occurred time sources, additional obstacle])

def Facts.lieuEligibility (facts : Facts) (path : CompensationPath) (extent : Extent)
    (time : Tick) : Guard :=
  let specific := match path with
    | .cure => .all [facts.due.byTime time, facts.performance.nonconforming time,
        facts.performance.permitsExtent extent time,
        .any (cureRoutes.map (fun route => facts.cureRoute route time))]
    | .protective => .all [
        .fact "Verletzte Pflicht ist eine Rücksichtnahmepflicht nach § 241 Abs. 2"
          facts.protectiveDuty [protectiveSource],
        .fact "Dem Gläubiger ist die Leistung durch diesen Schuldner nicht mehr zuzumuten"
          facts.performanceIntolerable [protectiveSource]]
    | .impediment => .all [facts.relief time [impedimentSource] (fun obstacle =>
        .check s!"Leistungshindernis t={obstacle.underlyingSince} nach Entstehen der Pflicht"
          (facts.aroseAt < obstacle.underlyingSince)), facts.performance.permitsExtent extent time]
  .all [facts.responsibleBreach time, specific]

def compensationPaths : List CompensationPath := [.cure, .protective, .impediment]

def Facts.lieuDamage (facts : Facts) (path : CompensationPath) (extent : Extent) (time : Tick) : Guard :=
  .all [facts.causalLoss time, facts.loss.category .inLieu "statt der Leistung" lieuDamageSource,
    facts.lieuEligibility path extent time]

def Demand.validInLieu (demand : Demand) (facts : Facts) (path : CompensationPath) : Guard :=
  .all [demand.occurrence.observed facts.asOf "Wirksames Verlangen des Gläubigers gegenüber dem Schuldner"
      [exclusionSource, reimbursementSource],
    .fact "Geltendmachung von Schadensersatz statt der bezeichneten Leistung"
      demand.forThisPerformanceInLieu [exclusionSource, reimbursementSource],
    facts.lieuDamage path demand.extent demand.occurrence.atTime]

def Facts.wholePerformanceNotExcluded (facts : Facts) (time : Tick) : Guard :=
  match facts.demand with
  | none => .top
  | some demand => .deny (.all [
      .check "Das Ersatzverlangen umfasst die ganze geschuldete Leistung nach § 281 Abs. 4"
        (demand.extent == .whole),
      demand.validInLieu { facts with asOf := time } .cure])

def DefaultFacts.notOverridden (delay : DefaultFacts) (trigger : Trigger) (time : Tick) : Guard :=
  .deny (delay.deviation.guard "Wirksame Abweichung für diesen Verzugsweg" [agreementSource] fun agreement =>
    .all [agreement.valid time,
      .check ("Vereinbarung erfasst gesetzlichen Verzugsweg " ++ trigger.label)
        (agreement.displaced.contains trigger)])

def Facts.defaultRoute (facts : Facts) (trigger : Trigger) (time : Tick) : Guard :=
  let delay := facts.delay
  let source := trigger.source
  let named := fun (record : Record Occurrence) => record.guard trigger.label [source] fun event =>
    .all [event.observed time trigger.label [source],
      facts.due.apply "Fälligkeit bei diesem Ereignis" (afterMaturity · event.atTime source)]
  let enough := fun (record : Record Occurrence) => record.guard trigger.label [source]
    (·.observed time trigger.label [source])
  match trigger with
  | .reminder => named delay.reminder
  | .suit => named delay.suit
  | .paymentOrder => named delay.paymentOrder
  | .calendar => delay.calendarDue.guard trigger.label [source] fun last =>
    facts.due.apply "Fälligkeit am kalendermäßig bestimmten Leistungstermin"
      (fun dueAt => last.passed dueAt time trigger.label [source])
  | .afterEvent => delay.eventDue.guard trigger.label [source] fun limit => .all [
    limit.event.observed time "Vorausgehendes Ereignis" [source],
    .fact "Zeit nach dem Ereignis angemessen bestimmt" limit.periodAdequate [source],
    .fact "Zeit ab Ereignis nach dem Kalender berechenbar bestimmt" limit.calendarComputable [source],
    facts.due.apply "Fälligkeit am ereignisabhängigen Leistungstermin"
      (fun dueAt => limit.lastAllowed.passed (max dueAt limit.event.atTime) time trigger.label [source])]
  | .refusal => enough facts.cure.finalRefusal
  | .special => enough delay.specialReasons
  | .invoice => delay.invoice.guard trigger.label [invoiceSource, consumerHintSource] fun invoice => .all [
    .fact "Es handelt sich um eine Entgeltforderung" delay.remuneration [invoiceSource],
    .fact "Rechnung oder gleichwertige Zahlungsaufstellung" invoice.qualifies [invoiceSource],
    invoice.receipt.observed time "Wirksamer Zugang der Rechnung oder Zahlungsaufstellung" [invoiceSource],
    .any [.deny (.fact "Schuldner ist Verbraucher" delay.consumer [consumerHintSource]),
      .fact "In genau dieser Rechnung oder Zahlungsaufstellung ist auf die Verzugsfolge besonders hingewiesen"
        invoice.consumerWarning [consumerHintSource]],
    facts.due.apply "Fälligkeit und Rechnungszugang" (fun dueAt =>
      invoice.lastAllowed.passed (max dueAt invoice.receipt.atTime) time "Rechtlich bestimmte 30-Tage-Frist"
        [invoiceSource])]
  | .uncertainInvoice => delay.uncertainInvoice.guard trigger.label [uncertainSource] fun uncertainty => .all [
    .fact "Es handelt sich um eine Entgeltforderung" delay.remuneration [uncertainSource],
    .deny (.fact "Schuldner ist Verbraucher" delay.consumer [uncertainSource]),
    .fact "Zeitpunkt des Rechnungszugangs rechtlich als unsicher festgestellt"
      uncertainty.uncertainAccessTime [uncertainSource],
    uncertainty.counterperformance.observed time "Empfang der Gegenleistung" [uncertainSource],
    facts.due.apply "Fälligkeit und Empfang der Gegenleistung" (fun dueAt =>
      uncertainty.lastAllowed.passed (max dueAt uncertainty.counterperformance.atTime) time
        "Rechtlich bestimmte 30-Tage-Frist" [uncertainSource])]
  | .divergentAgreement => delay.deviation.guard trigger.label [agreementSource] fun agreement =>
    .all [agreement.valid time,
      .fact "Abweichende Vereinbarung bestimmt einen eigenen Verzugszeitpunkt"
        agreement.setsOwnTrigger [agreementSource],
      facts.due.apply "Fälligkeit nach der Schuldgrundlage" (fun dueAt =>
        agreement.lastAllowed.passed (max dueAt agreement.agreement.atTime) time
          "Wirksam vereinbarte letzte zulässige Zeitmarke" [agreementSource])]

def Facts.delayedPerformance (facts : Facts) (time : Tick) : Guard :=
  .all [facts.obligationBase time, facts.due.byTime time, facts.performance.missing time,
    facts.wholePerformanceNotExcluded time]

def Facts.defaultResponsibility (facts : Facts) : Guard :=
  .fact "Ursache der ausbleibenden Leistung im geprüften Zeitraum zu vertreten"
    facts.delay.attributableNonperformance [defaultFaultSource]

def Facts.defaultBy (facts : Facts) (trigger : Trigger) (time : Tick) : Guard :=
  .all [facts.delayedPerformance time, facts.defaultResponsibility, facts.defaultRoute trigger time,
    match trigger with
    | .divergentAgreement => .top
    | _ => facts.delay.notOverridden trigger time]

def triggers : List Trigger :=
  [.reminder, .suit, .paymentOrder, .calendar, .afterEvent, .refusal, .special, .invoice, .uncertainInvoice,
    .divergentAgreement]

def Facts.defaultRules (facts : Facts) : List (Branch Effect) :=
  let now := facts.asOf
  let triggerRules := triggers.map fun trigger =>
    Branch.mk ("default-" ++ trigger.id)
      (if trigger == .invoice then [invoiceSource, consumerHintSource, defaultFaultSource]
        else [trigger.source, defaultFaultSource])
      facts.obligation (.defaultBy trigger) (facts.defaultBy trigger now) none
  triggerRules ++
    [⟨"default-excused", [defaultFaultSource], facts.obligation, .delayExcused,
      .all [facts.delayedPerformance now, .deny facts.defaultResponsibility], none⟩,
     ⟨"deviation-reviewed-under-section-271a", [agreementSource], facts.obligation, .deviationReview,
      .all [facts.obligationBase now, facts.delay.deviation.guard "Abweichende Vereinbarung"
        [agreementSource] (·.provided now)], none⟩]

def Facts.damageRules (facts : Facts) : List (Branch Effect) :=
  let now := facts.asOf
  let alongside : Branch Effect :=
    ⟨"damage-alongside", [breachSource, exculpationSource], facts.obligation, .alongside,
      .all [facts.responsibleBreach now, facts.causalLoss now,
        facts.loss.category .alongside "neben der Leistung und außerhalb des Verzögerungsschadens"
          breachSource], none⟩
  let delay : Branch Effect :=
    ⟨"damage-for-delay", [breachSource, delayDamageSource], facts.obligation, .delayDamage,
      .all [facts.responsibleBreach now, facts.causalLoss now,
        facts.loss.category .delay "wegen Leistungsverzögerung" delayDamageSource,
        match facts.loss.observedAt with
        | none => .fact "Zeitpunkt des Verzögerungsschadens für die Verzugsprüfung"
            .unknown [delayDamageSource]
        | some damagedAt => .any (triggers.map fun trigger => facts.defaultBy trigger damagedAt),
        .fact "Der konkrete Schaden folgt aus der Verzögerung in diesem Verzugszeitraum"
          facts.loss.delayCausation [delayDamageSource]], none⟩
  let exculpation : Branch Effect :=
    ⟨"damages-exculpated", [exculpationSource], facts.obligation, .debtorExculpated,
      .all [facts.breachBase now, facts.causalLoss now, .deny facts.responsibility], none⟩
  let inLieu := compensationPaths.map fun path =>
    Branch.mk ("damage-in-lieu-" ++ path.id) [lieuDamageSource, path.source] facts.obligation
      (.inLieu path facts.extent) (facts.lieuDamage path facts.extent now) none
  [alongside, delay, exculpation] ++ inLieu

def Facts.cureRules (facts : Facts) : List (Branch Effect) :=
  let now := facts.asOf
  let routes := cureRoutes.map fun route =>
    Branch.mk ("cure-" ++ route.id) [route.source] facts.obligation (.cureSatisfied route)
      (.all [facts.breachBase now, facts.due.byTime now, facts.performance.nonconforming now,
        facts.cureRoute route now]) none
  let whole := Guard.all [facts.breachBase now, facts.performance.observed now,
    .check "Schadensersatz ist statt der ganzen Leistung zu prüfen" (facts.extent == .whole),
    .any [.all [facts.due.byTime now, facts.performance.nonconforming now], facts.relief now [impedimentSource]]]
  routes ++
    [⟨"whole-denied-for-interest-in-part", [partialSource, correspondingSource], facts.obligation,
      .wholeBlockedByInterest, .all [whole, facts.performance.partialBar], none⟩,
     ⟨"whole-denied-for-insignificant-defect", [defectSource, correspondingSource], facts.obligation,
      .wholeBlockedByInsignificance, .all [whole, facts.performance.defectBar], none⟩]

def Facts.demandRules (facts : Facts) : List (Branch Effect) :=
  match facts.demand with
  | none => []
  | some demand =>
    let now := some demand.occurrence.atTime
    let excludes :=
      Branch.mk "performance-claim-excluded-by-demand" [exclusionSource] facts.obligation
        (.principalExcluded demand.extent) (demand.validInLieu facts .cure) now
    let restitution := [.cure, .impediment].map fun path =>
      let sources := if path == .impediment then [reimbursementSource, correspondingSource]
        else [reimbursementSource]
      Branch.mk ("restitution-on-whole-demand-" ++ path.id) sources facts.obligation
        (.restitutionInterface path) (.all [demand.validInLieu facts path,
          .check "Der Gläubiger verlangt Schadensersatz statt der ganzen Leistung" (demand.extent == .whole),
          .fact "Gläubiger hat eine Leistung des Schuldners empfangen"
            facts.performance.receivedPartialOrDefectivePerformance [reimbursementSource]]) now
    excludes :: restitution

def Expense.reliance (expense : Expense) : Guard := .all [
  .check "Aufwendung eindeutig bezeichnet" (!expense.item.isEmpty),
  .fact "Gläubiger hat die Aufwendung tatsächlich getätigt" expense.made [expenditureSource],
  .fact "Aufwendung im Vertrauen auf den Erhalt der Leistung" expense.relyingOnPerformance
    [expenditureSource],
  .fact "Der Gläubiger durfte die Aufwendung billigerweise machen" expense.reasonablyIncurred
    [expenditureSource]]

def Expense.purpose (expense : Expense) : Guard :=
  .fact "Zweck der Aufwendung wäre ohne die konkrete Pflichtverletzung erreicht worden"
    expense.wouldAchievePurposeWithoutBreach [purposeSource]

def Facts.expenseRules (facts : Facts) : List (Branch Effect) :=
  match facts.expense with
  | none => []
  | some expense =>
    let candidates := compensationPaths.map fun path =>
      Branch.mk ("expenses-instead-of-damages-" ++ path.id) [expenditureSource, purposeSource]
        expense.item (.expensesAlternative path)
        (.all [facts.lieuEligibility path facts.extent facts.asOf, expense.reliance, expense.purpose]) none
    ⟨"expense-purpose-exception", [purposeSource], expense.item, .expensePurposeFails,
      .all [.any (compensationPaths.map fun path => facts.lieuEligibility path facts.extent facts.asOf),
        expense.reliance, .deny expense.purpose], none⟩ :: candidates

def Facts.substituteEntitlement (facts : Facts) (substitute : Substitute) (time : Tick) : Guard :=
  let sources := [substituteItemSource, substituteClaimSource]
  .all [facts.obligationBase time,
    substitute.received.observed time "Ersatz oder Ersatzanspruch des Schuldners erlangt" sources,
    .check "Surrogat für den bezeichneten Leistungsgegenstand eindeutig identifiziert" (!substitute.item.isEmpty),
    facts.relief time sources (fun obstacle =>
      .check "Surrogat nach oder bei Verwirklichung des Befreiungsumstands erlangt"
        (obstacle.underlyingSince ≤ substitute.received.atTime)),
    .fact "Ersatz oder Ersatzanspruch für gerade den geschuldeten Gegenstand" substitute.forOwedObject sources,
    .fact "Ersatz oder Ersatzanspruch erlangt infolge genau des Befreiungsumstands"
      substitute.fromSameImpediment sources]

def Facts.substituteRules (facts : Facts) : List (Branch Effect) :=
  match facts.substitute with
  | none => []
  | some substitute =>
    let now := facts.asOf
    let basis := facts.substituteEntitlement substitute now
    let (source, effect) := match substitute.kind with
      | .receivedItem => (substituteItemSource, Effect.surrender)
      | .obtainedClaim => (substituteClaimSource, Effect.assignment)
    let deductions := Guard.all [basis,
      substitute.exercise.guard "Gebrauch vom Surrogatsrecht" [deductionSource] fun event =>
        .all [event.observed now "Wirksame Ausübung des betreffenden Surrogatsrechts" [deductionSource],
          facts.substituteEntitlement substitute event.atTime],
      .any (compensationPaths.map fun path => facts.lieuDamage path facts.extent now)]
    let deductionRules : List (Branch Effect) :=
      [⟨"substitute-recovery", [source], substitute.item, effect, basis, some substitute.received.atTime⟩,
       ⟨"substitute-deduction", [deductionSource], facts.obligation, .deduction, deductions, none⟩]
    match facts.loss.amount, substitute.assessedValue with
    | some original, some value =>
      deductionRules ++ [⟨"post-deduction-amount", [deductionSource], facts.obligation,
        .adjustedAmount (original - value), .all [deductions,
          .fact s!"Ursprünglicher Schadensersatzbetrag rechtlich bestimmt: {original} Geldeinheiten"
            facts.loss.amountDetermined [deductionSource],
          .fact s!"Wert des Surrogats in derselben Recheneinheit rechtlich bestimmt: {value}"
            substitute.valueDetermined [deductionSource]], none⟩]
    | _, _ => deductionRules ++ [⟨"deduction-amount-open", [deductionSource], facts.obligation,
        .amountToAssess, .all [deductions,
          .fact "Schadensersatzbetrag und Surrogatswert für eine bezifferte Anrechnung" .unknown
            [deductionSource]], none⟩]

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.damageRules ++ facts.cureRules ++ facts.demandRules ++ facts.expenseRules ++
    facts.substituteRules ++ facts.defaultRules

def Facts.hasEffect (facts : Facts) (effect : Effect) : Bool :=
  facts.rules.any fun rule => rule.outcome == effect && rule.supported

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && !rule.supported && !rule.guard.established false

/-- § 286 Abs. 4 sperrt sämtliche ausgewerteten Verzugswege. -/
theorem no_default_when_delay_not_attributable (facts : Facts) (trigger : Trigger) (time : Tick)
    (excused : facts.delay.attributableNonperformance = .no) :
    (facts.defaultBy trigger time).established = false := by
  simp [Facts.defaultBy, Facts.defaultResponsibility, Guard.all, Guard.fact, Guard.established, excused]

/-- Die Auswertung des Abschneidens der Leistung benötigt ein belegtes
    Verlangen im maßgeblichen Zeitpunkt, zusätzlich zum materiellen Anspruch. -/
theorem no_performance_exclusion_before_demand (facts : Facts) (demand : Demand)
    (later : facts.asOf < demand.occurrence.atTime) :
    (demand.validInLieu facts .cure).established = false := by
  have beyond := Nat.not_le_of_lt later
  simp [Demand.validInLieu, Occurrence.observed, Guard.all, Guard.check, Guard.established, beyond]

namespace Examples

def absentRecord : Record α := ⟨none, .yes⟩
def recorded (value : α) : Record α := ⟨some value, .yes⟩
def occurred (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
def endAt (time : Tick) : LastAllowed := ⟨some time, .yes⟩

def nonperformance : Performance := {
  fromTime := 10
  state := .omitted
  receivedPartialOrDefectivePerformance := .no
  outstandingForDefault := .yes }

def loss (kind : LossKind) : Loss := {
  kind
  observedAt := some 30
  harm := .yes
  causedByBreach := .yes
  delayCausation := .yes
  amount := some 100
  amountDetermined := .yes }

def noCure : CureOptions := {
  period := absentRecord
  warning := absentRecord
  unsuitableByNature := .no
  finalRefusal := absentRecord
  extraordinaryBalance := absentRecord }

def noDelayTrigger : DefaultFacts := {
  attributableNonperformance := .yes
  reminder := absentRecord
  suit := absentRecord
  paymentOrder := absentRecord
  calendarDue := absentRecord
  eventDue := absentRecord
  specialReasons := absentRecord
  invoice := absentRecord
  uncertainInvoice := absentRecord
  deviation := absentRecord }

def standard : Facts := {
  asOf := 50
  obligation := "Leistung L aus Schuldverhältnis S"
  creditor := "Gläubiger G"
  debtor := "Schuldner S"
  aroseAt := 2
  textApplicable := .yes
  ordinaryRegime := .yes
  obligationExists := .yes
  dutyExists := .yes
  breach := .yes
  breachAt := some 10
  attributableBreach := .yes
  due := ⟨some 10, .yes, .yes⟩
  performance := nonperformance
  loss := loss .alongside
  cure := noCure
  protectiveDuty := .no
  performanceIntolerable := .no
  impediment := absentRecord
  delay := noDelayTrigger }

def exculpated : Facts := { standard with attributableBreach := .no }
def faultOpen : Facts := { standard with attributableBreach := .unknown }
def noCause : Facts := { standard with loss := { loss .alongside with causedByBreach := .no } }
def causalityInverted : Facts := { standard with loss := { loss .alongside with observedAt := some 8 } }

def period : CurePeriod := {
  setting := occurred "Fristsetzung für L" 15
  appropriateness := .yes
  addressedForPerformanceOrCure := .yes
  expiry := endAt 20
  unsuccessful := .yes }

def curedClaim : Facts := {
  standard with loss := loss .inLieu, cure := { noCure with period := recorded period } }

def periodStillRunning : Facts := { curedClaim with asOf := 20 }
def periodFailedOpen : Facts := { curedClaim with cure := { noCure with period := recorded {
  period with unsuccessful := .unknown } } }
def periodAvoided : Facts := {
  curedClaim with
  cure := { noCure with period := recorded { period with unsuccessful := .no } }
  performance := { nonperformance with fromTime := 19, state := .fulfilled, outstandingForDefault := .no } }
def refused : Facts := { standard with
  loss := loss .inLieu, cure := { noCure with finalRefusal := recorded (occurred "Endgültige Verweigerung" 12) } }
def specialCure : Facts := { standard with loss := loss .inLieu, cure := { noCure with
  extraordinaryBalance := recorded (occurred "Besondere Umstände nach beiderseitiger Abwägung" 12) } }
def warned : Facts := { standard with loss := loss .inLieu, cure := { noCure with
  warning := recorded (occurred "Abmahnung" 15), unsuitableByNature := .yes } }
def warningMissing : Facts := { warned with cure := { warned.cure with warning := absentRecord } }

def partCase (interest : Evidence) (extent : Extent) : Facts := {
  curedClaim with
  extent
  performance := {
    nonperformance with
    state := .part
    creditorHasInterestInPart := interest
    receivedPartialOrDefectivePerformance := .yes } }
def minorCase (extent : Extent) : Facts := {
  curedClaim with
  extent
  performance := {
    nonperformance with
    state := .defective
    insignificantDefect := .yes
    receivedPartialOrDefectivePerformance := .yes } }

def wholeDemand (time : Tick) : Demand := ⟨occurred "Ersatzverlangen" time, .whole, .yes⟩
def demanded : Facts := { (partCase .no .whole) with demand := some (wholeDemand 35) }
def earlyDemand : Facts := { demanded with demand := some (wholeDemand 19) }
def futureDemand : Facts := { demanded with asOf := 34 }
def partialDemand : Facts := { demanded with extent := .affected, demand := some {
  wholeDemand 35 with extent := .affected } }
def demandingAndDelayed : Facts := {
  demanded with delay := { noDelayTrigger with calendarDue := recorded (endAt 10) } }

def protective : Facts := { standard with
  loss := loss .inLieu, protectiveDuty := .yes, performanceIntolerable := .yes }
def protectiveOpen : Facts := { protective with performanceIntolerable := .unknown }
def noProtectionDuty : Facts := { protective with protectiveDuty := .no }

def subsequentObstacle : Impediment := {
  underlyingSince := 10
  event := occurred "Rechtlich wirksame Befreiung" 12
  regime := .impossibleForAll
  requirements := .yes }

def reliefCase : Facts := {
  standard with
  loss := loss .inLieu
  due := { standard.due with enforceable := .no }
  impediment := recorded subsequentObstacle }
def initialObstacle : Facts := { reliefCase with impediment := recorded {
  subsequentObstacle with underlyingSince := 2, regime := .disproportionateEffort, refusalExercised := .yes } }
def refusalOpen : Facts := { reliefCase with impediment := recorded {
  subsequentObstacle with regime := .disproportionateEffort, refusalExercised := .unknown } }
def severeEffortRefused : Facts := { reliefCase with impediment := recorded {
  subsequentObstacle with regime := .disproportionateEffort, refusalExercised := .yes } }
def hardshipRefused : Facts := { reliefCase with impediment := recorded {
  subsequentObstacle with regime := .personalHardship, refusalExercised := .yes } }
def impededWholeDemand : Facts := {
  reliefCase with
  demand := some (wholeDemand 35)
  performance := (partCase .no .whole).performance }
def impededInterest : Facts := { impededWholeDemand with performance := (partCase .yes .whole).performance }
def impededMinorDefect : Facts := { impededWholeDemand with performance := (minorCase .whole).performance }

def expense : Expense := ⟨"Vertrauensaufwendung A", .yes, .yes, .yes, .yes⟩
def expenseWithoutDamage : Facts := {
  curedClaim with
  expense := some expense
  loss := { loss .inLieu with
    harm := .no, observedAt := none, amount := none, amountDetermined := .unknown } }
def expensePurposeFails : Facts := { expenseWithoutDamage with expense := some {
  expense with wouldAchievePurposeWithoutBreach := .no } }
def expensePurposeOpen : Facts := { expenseWithoutDamage with expense := some {
  expense with wouldAchievePurposeWithoutBreach := .unknown } }

def itemSubstitute : Substitute := {
  item := "Ersatzgegenstand E"
  kind := .receivedItem
  received := occurred "Erlangung des Surrogats" 16
  forOwedObject := .yes
  fromSameImpediment := .yes
  exercise := absentRecord
  assessedValue := some 30
  valueDetermined := .yes }

def surrogateNoFault : Facts := {
  reliefCase with
  attributableBreach := .no
  substitute := some itemSubstitute }
def substituteClaim : Facts := { reliefCase with substitute := some { itemSubstitute with
  item := "Ersatzanspruch F", kind := .obtainedClaim } }
def substituteOtherCause : Facts := { surrogateNoFault with substitute := some {
  itemSubstitute with fromSameImpediment := .no } }
def deductionTaken : Facts := { reliefCase with substitute := some {
  itemSubstitute with exercise := recorded (occurred "Gebrauch vom Surrogatsrecht" 35) } }
def deductionNotTaken : Facts := { reliefCase with substitute := some itemSubstitute }
def deductionTooEarly : Facts := {
  severeEffortRefused with
  impediment := recorded { subsequentObstacle with
    regime := .disproportionateEffort, refusalExercised := .yes,
    event := occurred "Rechtlich wirksame Befreiung" 18 }
  substitute := some { itemSubstitute with
    exercise := recorded (occurred "Verfrühte Geltendmachung des Surrogatsrechts" 17) } }
def deductionValueOpen : Facts := {
  deductionTaken with
  substitute := some {
    itemSubstitute with
    exercise := recorded (occurred "Gebrauch vom Surrogatsrecht" 35)
    assessedValue := none
    valueDetermined := .unknown } }

def reminderAt (time : Tick) : Facts := {
  standard with
  loss := loss .delay
  delay := { noDelayTrigger with reminder := recorded (occurred "Mahnung des Gläubigers" time) } }
def suit : Facts := { standard with delay := { noDelayTrigger with
  suit := recorded (occurred "Erhebung der Klage auf Leistung" 15) } }
def paymentOrder : Facts := { standard with delay := { noDelayTrigger with
  paymentOrder := recorded (occurred "Zustellung des Mahnbescheids" 15) } }
def calendar : Facts := { standard with delay := { noDelayTrigger with
  calendarDue := recorded (endAt 10) } }
def relativeCalendar : Facts := { standard with delay := { noDelayTrigger with
  eventDue := recorded ⟨occurred "Auslösendes Ereignis" 5, endAt 13, .yes, .yes⟩ } }
def relativeOpen : Facts := { relativeCalendar with delay := { noDelayTrigger with
  eventDue := recorded ⟨occurred "Auslösendes Ereignis" 5, endAt 13, .unknown, .yes⟩ } }
def earlyRefusal : Facts := { refused with asOf := 9, cure := { noCure with
  finalRefusal := recorded (occurred "Endgültige Verweigerung" 8) } }
def immediatelyJustified : Facts := { standard with delay := { noDelayTrigger with
  specialReasons := recorded (occurred "Abgewogene Begründung des sofortigen Verzugs" 12) } }

def invoice (warned : Evidence) : Invoice := ⟨occurred "Rechnung R" 12, .yes, warned, endAt 43⟩
def invoiceCase (consumer hint : Evidence) : Facts := { standard with delay := { noDelayTrigger with
  consumer, remuneration := .yes, invoice := recorded (invoice hint) } }
def uncertainInvoiceCase (consumer uncertain : Evidence) : Facts := { standard with
  delay := {
    noDelayTrigger with
    consumer
    remuneration := .yes
    uncertainInvoice := recorded ⟨uncertain, occurred "Empfang der Gegenleistung" 14, endAt 45⟩ } }
def defaultExcused : Facts := { (invoiceCase .no .no) with delay := {
  (invoiceCase .no .no).delay with attributableNonperformance := .no } }
def defaultFaultOpen : Facts := { (reminderAt 15) with delay := {
  (reminderAt 15).delay with attributableNonperformance := .unknown } }

def deviation : Deviation := {
  agreement := occurred "Abweichung D" 3
  displaced := [.invoice]
  scopeEstablished := .yes
  validUnder271a := .yes
  otherwiseValid := .yes
  setsOwnTrigger := .yes
  lastAllowed := endAt 60 }

def agreementCase (valid : Evidence) (time : Tick) : Facts := { (invoiceCase .no .no) with
  asOf := time
  delay := { (invoiceCase .no .no).delay with
    reminder := recorded (occurred "Unverändert maßgebliche Mahnung" 15)
    deviation := recorded { deviation with validUnder271a := valid } } }

end Examples

open Examples in
theorem causal_damages_and_exculpation :
    standard.hasEffect .alongside = true ∧ noCause.hasEffect .alongside = false ∧
    exculpated.hasEffect .debtorExculpated = true ∧ exculpated.hasEffect .alongside = false ∧
    faultOpen.openFinding "damage-alongside" = true ∧
    causalityInverted.openFinding "damage-alongside" = true := by decide

open Examples in
theorem delayed_damage_requires_default_at_loss :
    (reminderAt 15).hasEffect .delayDamage = true ∧
    (reminderAt 31).hasEffect (.defaultBy .reminder) = true ∧
    (reminderAt 31).hasEffect .delayDamage = false ∧
    (reminderAt 8).hasEffect .delayDamage = false := by decide

open Examples in
theorem cure_paths_and_time :
    curedClaim.hasEffect (.inLieu .cure .whole) = true ∧
    periodStillRunning.hasEffect (.cureSatisfied .elapsedPeriod) = false ∧
    periodFailedOpen.openFinding "damage-in-lieu-281" = true ∧
    periodAvoided.hasEffect (.inLieu .cure .whole) = false ∧
    refused.hasEffect (.cureSatisfied .finalRefusal) = true ∧
    specialCure.hasEffect (.cureSatisfied .extraordinary) = true ∧
    warned.hasEffect (.cureSatisfied .warning) = true ∧
    warningMissing.hasEffect (.inLieu .cure .whole) = false := by decide

open Examples in
theorem extent_limits_distinguish_part_and_defect :
    (partCase .yes .whole).hasEffect .wholeBlockedByInterest = true ∧
    (partCase .yes .whole).hasEffect (.inLieu .cure .whole) = false ∧
    (partCase .no .whole).hasEffect (.inLieu .cure .whole) = true ∧
    (partCase .unknown .whole).openFinding "damage-in-lieu-281" = true ∧
    (minorCase .whole).hasEffect .wholeBlockedByInsignificance = true ∧
    (minorCase .whole).hasEffect (.inLieu .cure .whole) = false ∧
    (minorCase .affected).hasEffect (.inLieu .cure .affected) = true := by decide

open Examples in
theorem demand_excludes_performance_and_whole_enables_return :
    curedClaim.hasEffect (.principalExcluded .whole) = false ∧
    demanded.hasEffect (.principalExcluded .whole) = true ∧
    demanded.hasEffect (.restitutionInterface .cure) = true ∧
    earlyDemand.hasEffect (.principalExcluded .whole) = false ∧
    futureDemand.hasEffect (.principalExcluded .whole) = false ∧
    partialDemand.hasEffect (.principalExcluded .affected) = true ∧
    partialDemand.hasEffect (.restitutionInterface .cure) = false := by decide

open Examples in
theorem default_ends_when_whole_performance_is_excluded :
    (demandingAndDelayed.defaultBy .calendar 34).established = true ∧
    demandingAndDelayed.hasEffect (.principalExcluded .whole) = true ∧
    demandingAndDelayed.hasEffect (.defaultBy .calendar) = false := by decide

open Examples in
theorem protective_duty_cases :
    protective.hasEffect (.inLieu .protective .whole) = true ∧
    protectiveOpen.openFinding "damage-in-lieu-282" = true ∧
    noProtectionDuty.hasEffect (.inLieu .protective .whole) = false := by decide

open Examples in
theorem section_283_checks_relief_and_preserves_limited_reference :
    reliefCase.hasEffect (.inLieu .impediment .whole) = true ∧
    severeEffortRefused.hasEffect (.inLieu .impediment .whole) = true ∧
    hardshipRefused.hasEffect (.inLieu .impediment .whole) = true ∧
    refusalOpen.openFinding "damage-in-lieu-283" = true ∧
    initialObstacle.hasEffect (.inLieu .impediment .whole) = false ∧
    impededWholeDemand.hasEffect (.restitutionInterface .impediment) = true ∧
    impededWholeDemand.hasEffect (.principalExcluded .whole) = false ∧
    impededInterest.hasEffect (.inLieu .impediment .whole) = false ∧
    impededMinorDefect.hasEffect (.inLieu .impediment .whole) = false := by decide

open Examples in
theorem expenditure_without_damage_and_counterfactual_purpose :
    expenseWithoutDamage.hasEffect (.expensesAlternative .cure) = true ∧
    expenseWithoutDamage.hasEffect (.inLieu .cure .whole) = false ∧
    expensePurposeFails.hasEffect .expensePurposeFails = true ∧
    expensePurposeFails.hasEffect (.expensesAlternative .cure) = false ∧
    expensePurposeOpen.openFinding "expenses-instead-of-damages-281" = true := by decide

open Examples in
theorem substitute_claim_and_actual_exercise :
    surrogateNoFault.hasEffect .surrender = true ∧
    surrogateNoFault.hasEffect (.inLieu .impediment .whole) = false ∧
    substituteClaim.hasEffect .assignment = true ∧
    substituteOtherCause.hasEffect .surrender = false ∧
    deductionNotTaken.hasEffect .deduction = false ∧
    deductionTooEarly.hasEffect .surrender = true ∧ deductionTooEarly.hasEffect .deduction = false ∧
    deductionTaken.hasEffect .deduction = true ∧ deductionTaken.hasEffect (.adjustedAmount 70) = true ∧
    deductionValueOpen.openFinding "deduction-amount-open" = true := by decide

open Examples in
theorem reminder_equivalents_and_due_time :
    (reminderAt 15).hasEffect (.defaultBy .reminder) = true ∧
    (reminderAt 8).hasEffect (.defaultBy .reminder) = false ∧
    (reminderAt 10).openFinding "default-reminder" = true ∧
    suit.hasEffect (.defaultBy .suit) = true ∧ paymentOrder.hasEffect (.defaultBy .paymentOrder) = true := by decide

open Examples in
theorem no_reminder_routes_have_distinct_requirements :
    calendar.hasEffect (.defaultBy .calendar) = true ∧
    relativeCalendar.hasEffect (.defaultBy .afterEvent) = true ∧
    relativeOpen.openFinding "default-calendar-after-event" = true ∧
    refused.hasEffect (.defaultBy .refusal) = true ∧ earlyRefusal.hasEffect (.defaultBy .refusal) = false ∧
    immediatelyJustified.hasEffect (.defaultBy .special) = true := by decide

open Examples in
theorem thirty_days_consumer_and_uncertain_receipt :
    (invoiceCase .yes .yes).hasEffect (.defaultBy .invoice) = true ∧
    (invoiceCase .yes .no).hasEffect (.defaultBy .invoice) = false ∧
    (invoiceCase .unknown .no).openFinding "default-invoice-thirty-days" = true ∧
    ({ invoiceCase .no .no with asOf := 43 } : Facts).hasEffect (.defaultBy .invoice) = false ∧
    (uncertainInvoiceCase .no .yes).hasEffect (.defaultBy .uncertainInvoice) = true ∧
    (uncertainInvoiceCase .yes .yes).hasEffect (.defaultBy .uncertainInvoice) = false ∧
    (uncertainInvoiceCase .no .unknown).openFinding "default-uncertain-invoice-thirty-days" = true := by decide

open Examples in
theorem fault_and_agreement_scope :
    defaultExcused.hasEffect .delayExcused = true ∧
    defaultExcused.hasEffect (.defaultBy .invoice) = false ∧
    defaultFaultOpen.openFinding "default-reminder" = true ∧
    (agreementCase .yes 50).hasEffect (.defaultBy .invoice) = false ∧
    (agreementCase .yes 50).hasEffect (.defaultBy .reminder) = true ∧
    (agreementCase .yes 62).hasEffect (.defaultBy .divergentAgreement) = true ∧
    (agreementCase .no 50).hasEffect (.defaultBy .invoice) = true ∧
    (agreementCase .unknown 50).openFinding "default-invoice-thirty-days" = true := by decide

private def exampleCase (id description : String) (facts : Facts) (issues : List String := []) : PackageCase :=
  { id, description, findings := facts.rules.map (Branch.map Effect.render), asOf := some facts.asOf, issues }

open Examples in
def package : Package := {
  id := "performance-breach"
  title := "Schadensersatz, Leistungsstörung und Verzug (§§ 280–286 BGB)"
  cases := [
    exampleCase "P-alongside" "Eine zu vertretende Pflichtverletzung aus S verursacht einen Schaden neben der Leistung." standard,
    exampleCase "P-exculpated" "Kausaler Schaden steht fest. Für die bezeichnete Pflichtverletzung ist fehlendes Vertretenmüssen festgestellt." exculpated,
    exampleCase "P-fault-open" "Pflichtverletzung und Schaden stehen fest, die rechtliche Zurechnung bleibt offen." faultOpen,
    exampleCase "P-no-cause" "Ein Schaden liegt vor, wird aber durch einen anderen Umstand verursacht." noCause,
    exampleCase "P-causality-inverted" "Ein Schaden bei t=8 wird als Folge der erst bei t=10 eintretenden Pflichtverletzung behauptet." causalityInverted,
    exampleCase "P-delay-loss" "S leistet trotz Mahnung bei t=15 nicht; bei t=30 entsteht kausaler Verzögerungsschaden." (reminderAt 15),
    exampleCase "P-damage-before-default" "Der Schaden tritt bei t=30 ein, die einzige Mahnung erst bei t=31." (reminderAt 31),
    exampleCase "P-cure-period" "G setzt nach Fälligkeit bei t=15 eine angemessene Nachfrist bis einschließlich t=20. Geschuldete Leistung oder Nacherfüllung bleibt aus." curedClaim,
    exampleCase "P-period-running" "Die letzte zulässige Zeitmarke t=20 ist noch erreichbar." periodStillRunning,
    exampleCase "P-period-success-open" "Ablauf der angemessenen Frist ist belegt. Ob sie zur Leistung genutzt wurde, ist ungeklärt." periodFailedOpen,
    exampleCase "P-period-succeeded" "Innerhalb der bestimmten Frist erfolgte die geschuldete Abhilfe." periodAvoided,
    exampleCase "P-final-refusal" "S verweigert bei t=12 die Leistung ernsthaft und endgültig." refused,
    exampleCase "P-special-cure" "Besondere Umstände rechtfertigen nach festgestellter Abwägung die sofortige Geltendmachung." specialCure,
    exampleCase "P-warning" "Die Art der Pflichtverletzung schließt eine Fristsetzung aus. G mahnt S bei t=15 wirksam ab." warned,
    exampleCase "P-no-warning" "Die Art der Pflichtverletzung schließt die Fristsetzung aus. G mahnt S nicht ab; weitere Ausnahmen sind ausgeräumt." warningMissing,
    exampleCase "P-interest-in-part" "S hat nur teilweise geleistet. G hat Interesse an dem empfangenen Teil und prüft Schadensersatz statt der ganzen Leistung." (partCase .yes .whole),
    exampleCase "P-no-interest-in-part" "S hat teilweise geleistet. G hat ausdrücklich kein Interesse an der Teilleistung." (partCase .no .whole),
    exampleCase "P-interest-open" "Ob G an der Teilleistung Interesse hat, ist offen." (partCase .unknown .whole),
    exampleCase "P-insignificant-defect-whole" "Bei unerheblicher Schlechtleistung wird Schadensersatz statt der ganzen Leistung geprüft." (minorCase .whole),
    exampleCase "P-insignificant-defect-part" "Bei der gleichen unerheblichen Schlechtleistung wird Schadensersatz im betroffenen Umfang geprüft." (minorCase .affected),
    exampleCase "P-demand-whole" "Bei t=35 verlangt G berechtigt Schadensersatz statt der ganzen Leistung. G hatte eine Teilleistung empfangen." demanded,
    exampleCase "P-demand-too-early" "G verlangt bereits bei t=19 vor Ablauf der Nachfrist Schadensersatz statt der ganzen Leistung." earlyDemand,
    exampleCase "P-demand-in-future" "Die Akte enthält ein Verlangen bei t=35. Bezugspunkt ist t=34." futureDemand,
    exampleCase "P-demand-part" "G verlangt Schadensersatz statt des betroffenen Teils der Leistung." partialDemand,
    exampleCase "P-demand-stops-default" "Die fällige Leistung bleibt nach dem bestimmten Kalendertag aus. Bei t=35 schließt das berechtigte Verlangen nach Schadensersatz statt der ganzen Leistung den Leistungsanspruch aus." demandingAndDelayed,
    exampleCase "P-protective-duty" "S verletzt eine Rücksichtnahmepflicht. G ist Leistung durch S nicht mehr zuzumuten." protective,
    exampleCase "P-protective-open" "Die Rücksichtnahmepflicht ist verletzt. Ob G die Leistung von S zumutbar bleibt, ist offen." protectiveOpen,
    exampleCase "P-no-protective-duty" "Die verletzte Pflicht ist keine Rücksichtnahmepflicht nach § 241 Abs. 2." noProtectionDuty,
    exampleCase "P-subsequent-impossibility" "Die Leistung wird nach Entstehen der Pflicht für jedermann unmöglich. S hat die Pflichtverletzung zu vertreten." reliefCase,
    exampleCase "P-initial-impediment" "Der Befreiungsumstand besteht bereits bei Entstehen der Leistungspflicht. S verweigert erst später wirksam." initialObstacle
      ["Die Haftung bei anfänglichem Leistungshindernis ist gesondert nach § 311a zu prüfen."],
    exampleCase "P-effort-refusal-open" "Das Leistungsverweigerungsrecht wegen groben Missverhältnisses kommt in Betracht. Seine Ausübung ist offen." refusalOpen,
    exampleCase "P-effort-refusal" "S übt sein Leistungsverweigerungsrecht nach § 275 Abs. 2 wegen groben Missverhältnisses wirksam aus." severeEffortRefused,
    exampleCase "P-personal-refusal" "Die Voraussetzungen der persönlichen Unzumutbarkeit liegen vor. S verweigert die Leistung wirksam nach § 275 Abs. 3." hardshipRefused,
    exampleCase "P-impeded-whole-demand" "Nach Leistungsbefreiung fordert G Schadensersatz statt der ganzen Leistung. Eine Teilleistung war zuvor empfangen worden und für G ohne Interesse." impededWholeDemand,
    exampleCase "P-impeded-interest-in-part" "Nach Leistungsbefreiung besteht Interesse an einem bereits empfangenen Teil der Leistung." impededInterest,
    exampleCase "P-impeded-insignificant-defect" "Im konkreten Prüfungsumfang ist die maßgebliche Schlechtleistung ausdrücklich unerheblich." impededMinorDefect,
    exampleCase "P-expenses-no-damage" "G hat billigerweise im Vertrauen auf die Leistung aufgewendet. Ein eigener Schadensposten ist nicht entstanden. Der Zweck wäre bei ordnungsgemäßer Leistung erreicht worden." expenseWithoutDamage,
    exampleCase "P-expenses-purpose-fails" "Der Aufwendungszweck wäre auch ohne Pflichtverletzung verfehlt worden." expensePurposeFails,
    exampleCase "P-expenses-purpose-open" "Ob der Aufwendungszweck bei vertragsgerechter Leistung erreicht worden wäre, ist offen." expensePurposeOpen,
    exampleCase "P-substitute-no-fault" "S erlangt infolge genau des Befreiungsumstands Ersatz für den geschuldeten Gegenstand. S hat die Pflichtverletzung nicht zu vertreten." surrogateNoFault,
    exampleCase "P-substitute-claim" "S erlangt einen Ersatzanspruch für den geschuldeten Gegenstand." substituteClaim,
    exampleCase "P-substitute-other-cause" "Der Ersatz stammt aus einem anderen Umstand als dem Befreiungstatbestand." substituteOtherCause,
    exampleCase "P-substitute-exercised" "G übt das Surrogatsrecht bei t=35 aus. Bezifferter Schadensersatz 100 und Surrogatswert 30 sind belegt." deductionTaken,
    exampleCase "P-substitute-unused" "Ein Ersatzgegenstand ist erlangt. G hat sein Surrogatsrecht noch nicht ausgeübt." deductionNotTaken,
    exampleCase "P-substitute-exercised-early" "G macht bei t=17 das Surrogat geltend. Das Leistungsverweigerungsrecht wird erst bei t=18 wirksam ausgeübt." deductionTooEarly,
    exampleCase "P-substitute-value-open" "G übt das Surrogatsrecht aus, dessen Wert bleibt offen." deductionValueOpen,
    exampleCase "P-reminder-early" "Die einzige Mahnung erfolgt bereits bei t=8 vor Fälligkeit t=10." (reminderAt 8),
    exampleCase "P-reminder-order-open" "Die Fälligkeit tritt in derselben Zeitmarke wie der Zugang der Mahnung ein. Die Reihenfolge ist offen." (reminderAt 10),
    exampleCase "P-suit" "Eine Klage auf die fällige Leistung ist bei t=15 rechtlich erhoben." suit,
    exampleCase "P-payment-order" "Der Mahnbescheid zur fälligen Forderung wird bei t=15 zugestellt." paymentOrder,
    exampleCase "P-calendar" "Die bestimmte kalendermäßige Leistungszeit ist verstrichen." calendar,
    exampleCase "P-event-calendar" "Nach einem bestimmten Ereignis läuft eine angemessene, nach dem Kalender berechenbare Leistungszeit ab." relativeCalendar,
    exampleCase "P-event-calendar-open" "Die kalendermäßige Berechenbarkeit steht fest, die Angemessenheit der Frist bleibt offen." relativeOpen,
    exampleCase "P-refusal-before-maturity" "S verweigert ernsthaft und endgültig, aber der Bewertungszeitpunkt liegt vor Fälligkeit." earlyRefusal,
    exampleCase "P-special-default" "Besondere Gründe rechtfertigen den sofortigen Verzugsbeginn nach Abwägung der beiderseitigen Interessen." immediatelyJustified,
    exampleCase "P-invoice-consumer-warned" "Die bezahlungspflichtige Schuld eines Verbrauchers ist fällig; Zugang einer Rechnung mit besonderem Hinweis und Ablauf der 30-Tage-Frist sind belegt." (invoiceCase .yes .yes),
    exampleCase "P-invoice-consumer-no-warning" "Gleicher Rechnungszugang bei Verbraucher, jedoch ohne besonderen Hinweis." (invoiceCase .yes .no),
    exampleCase "P-invoice-consumer-open" "Ohne besonderen Hinweis bleibt die Verbrauchereigenschaft offen." (invoiceCase .unknown .no),
    exampleCase "P-invoice-boundary" "Bewertungszeitpunkt ist die letzte rechtlich zulässige Zeitmarke der 30-Tage-Frist." { invoiceCase .no .no with asOf := 43 },
    exampleCase "P-uncertain-receipt" "Für Nichtverbraucher ist der Zeitpunkt des Rechnungszugangs rechtlich unsicher; Gegenleistung ist empfangen und die 30-Tage-Frist abgelaufen." (uncertainInvoiceCase .no .yes),
    exampleCase "P-uncertain-receipt-consumer" "Der Auffangweg wird bei einem Verbraucher mit unsicherem Rechnungszugang geprüft." (uncertainInvoiceCase .yes .yes),
    exampleCase "P-missing-invoice-data" "Rechnungszugang ist nicht dokumentiert. Ob eine rechtlich festgestellte Zugangsunsicherheit vorliegt, bleibt offen." (uncertainInvoiceCase .no .unknown),
    exampleCase "P-default-excused" "S leistet nach Ablauf der 30-Tage-Frist aus einem nicht zu vertretenden Umstand nicht." defaultExcused,
    exampleCase "P-default-fault-open" "Der Schuldner leistet auf wirksame Mahnung nicht. Zurechenbarkeit der Ursache bleibt offen." defaultFaultOpen,
    exampleCase "P-agreement-replaces-invoice" "Eine gültige Vereinbarung verschiebt den gesetzlichen Rechnungsverzug. Die Vereinbarung erfasst den Mahnungsweg nicht." (agreementCase .yes 50),
    exampleCase "P-agreed-trigger" "Die wirksam vereinbarte Grenze für den Ersatz des Rechnungswegs ist abgelaufen." (agreementCase .yes 62),
    exampleCase "P-agreement-invalid" "Die Abweichung scheitert nach entsprechender Anwendung des § 271a. Der gesetzliche Rechnungsweg bleibt anwendbar." (agreementCase .no 50),
    exampleCase "P-agreement-open" "Ob die Abweichung der entsprechenden Prüfung nach § 271a standhält, ist offen." (agreementCase .unknown 50) ] }

end GermanLegalLean.BGB.PerformanceBreach
