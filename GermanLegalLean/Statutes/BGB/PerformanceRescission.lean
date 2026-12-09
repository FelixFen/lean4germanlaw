import GermanLegalLean.Statutes.BGB.ReciprocalDefences

namespace GermanLegalLean.BGB.PerformanceRescission

open PerformanceBreach (Occurrence Record LastAllowed Due PerformanceState Impediment Substitute)
open ReciprocalDefences (ObservedPeriod)

abbrev Exchange := ReciprocalDefences.Context
abbrev PerformanceSnapshot := PerformanceBreach.Performance

abbrev breachSource := "bgb.323.1.1.due-breach-and-period"
abbrev refusalSource := "bgb.323.2.1.final-refusal"
abbrev essentialSource := "bgb.323.2.2.essential-contractual-date"
abbrev specialSource := "bgb.323.2.3.special-defective-performance"
abbrev warningSource := "bgb.323.3.1.warning-instead"
abbrev earlySource := "bgb.323.4.1.apparent-anticipated-breach"
abbrev partialSource := "bgb.323.5.1.interest-in-part"
abbrev minorSource := "bgb.323.5.2.insignificant-defect"
abbrev responsibilitySource := "bgb.323.6.1.creditor-responsibility"
abbrev defaultSource := "bgb.323.6.1.acceptance-default"
abbrev protectiveSource := "bgb.324.1.protective-duty-and-intolerability"
abbrev damagesSource := "bgb.325.1.damages-preserved"
abbrev lapseSource := "bgb.326.1.1.counterperformance-lapses"
abbrev proportionSource := "bgb.326.1.1.partial-performance-ratio"
abbrev cureOnlySource := "bgb.326.1.2.cure-only-exception"
abbrev creditorRiskSource := "bgb.326.2.1.creditor-risk-retains-price"
abbrev deductionsSource := "bgb.326.2.2.savings-and-work"
abbrev surrogateSource := "bgb.326.3.1.substitute-demand-retains-price"
abbrev surrogateRatioSource := "bgb.326.3.2.substitute-value-ratio"
abbrev recoverySource := "bgb.326.4.1.recover-undue-counterperformance"
abbrev impossibleExitSource := "bgb.326.5.1.rescission-without-period"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def named (source label id : String) : Guard :=
  if id.isEmpty then fact source label .unknown else fact source (label ++ " · " ++ id) .yes

/-- Vertrag und Leistungspflicht beziehen die Beurteilung einer Pflichtverletzung auf eine Sache. -/
structure RelatedEvent where
  event : Occurrence
  contract : String
  duty : String
  actor : String
  deriving Repr

def RelatedEvent.observed (related : RelatedEvent) (context : Exchange) (actor : String)
    (time : Tick) (label source : String) : Guard := .all [
  .check "Vorgang gehört zu diesem Vertrag, dieser Pflicht und dem rechtlich maßgeblichen Akteur"
    (related.contract == context.contract && related.duty == context.own && related.actor == actor),
  related.event.observed time label [source]]

def RelatedEvent.sinceContract (related : RelatedEvent) (context : Exchange) (actor : String)
    (time : Tick) (label source : String) : Guard := .all [
  related.observed context actor time label source,
  .check "Vorgang liegt beim oder nach Abschluss des bezeichneten Vertrags"
    (context.formed.atTime ≤ related.event.atTime)]

structure PerformanceView where
  performance : PerformanceSnapshot
  through : Tick
  established : Evidence := .unknown
  deriving Repr

def PerformanceView.atTime (view : PerformanceView) (time : Tick) (source : String) : Guard := .all [
  if view.performance.fromTime ≤ time && time ≤ view.through then
    fact source "Leistungsstand ist in dieser Zeitspanne festgestellt" view.established
  else fact source "Leistungsstand ist für diesen Zeitpunkt gesondert festzustellen" .unknown,
  .check "Erste und letzte Zeitmarke des beobachteten Leistungsstands sind chronologisch konsistent"
    (view.performance.fromTime ≤ view.through)]

def partialPerformance (state : PerformanceState) : Evidence := state.test fun
  | .part | .partialAndDefective => true | _ => false

def defectivePerformance (state : PerformanceState) : Evidence := state.test fun
  | .defective | .partialAndDefective => true | _ => false

structure CureDemand where
  delivered : RelatedEvent
  recipient : String
  suitableAndReasonable : Evidence := .unknown
  demandsThisPerformanceOrCure : Evidence := .unknown
  otherwiseEffective : Evidence := .unknown
  expiry : LastAllowed := {}
  unsuccessful : Evidence := .unknown
  deriving Repr

def CureDemand.qualifies (demand : CureDemand) (context : Exchange) (due : Due) (time : Tick) : Guard := .all [
  demand.delivered.sinceContract context context.other time "Fristsetzung für diese Leistung oder Nacherfüllung zugegangen" breachSource,
  .check "Frist ist gegenüber dem Schuldner dieser Leistung gesetzt" (demand.recipient == context.debtor),
  due.byTime demand.delivered.event.atTime,
  fact breachSource "Diese Frist verlangt gerade Leistung oder Nacherfüllung der bezeichneten Pflicht"
    demand.demandsThisPerformanceOrCure,
  fact breachSource "Fristsetzung ist für Leistung oder Nacherfüllung geeignet und angemessen" demand.suitableAndReasonable,
  fact breachSource "Sonstige Voraussetzungen dieser Fristsetzung sind geklärt" demand.otherwiseEffective,
  demand.expiry.passed demand.delivered.event.atTime time "Leistungs- oder Nacherfüllungsfrist" [breachSource],
  fact breachSource "Die geschuldete Leistung oder Nacherfüllung wurde bis zum Fristende nicht bewirkt" demand.unsuccessful]

structure EssentialDate where
  expiry : LastAllowed := {}
  fixedInContract : Evidence := .unknown
  performanceMissingAtDate : Evidence := .unknown
  essentialForCreditor : Evidence := .unknown
  communication : Record RelatedEvent := {}
  addressedToDebtor : Evidence := .unknown
  otherCircumstancesAtConclusion : Evidence := .unknown
  deriving Repr

def EssentialDate.qualifies (fixed : EssentialDate) (context : Exchange) (time : Tick) : Guard := .all [
  fact essentialSource "Leistungstermin oder Frist ist im Vertrag bestimmt" fixed.fixedInContract,
  fixed.expiry.passed context.formed.atTime time "Vertraglicher Termin oder letzte Fristmarke" [essentialSource],
  fact essentialSource "Schuldner hat die konkrete Leistung bis dahin nicht bewirkt" fixed.performanceMissingAtDate,
  fact essentialSource "Termingerechte Leistung war für den Gläubiger wesentlich" fixed.essentialForCreditor,
  .any [fixed.communication.guard "Vorvertragliche Mitteilung der Wesentlichkeit" [essentialSource] fun event => .all [
    event.observed context context.other time "Mitteilung gerade der Wesentlichkeit der Leistungszeit" essentialSource,
    fact essentialSource "Mitteilung des Gläubigers war an den maßgeblichen Schuldner gerichtet" fixed.addressedToDebtor,
    .check "Mitteilung erfolgte vor Vertragsschluss" (event.event.atTime < context.formed.atTime)],
    fact essentialSource "Wesentlichkeit folgt aus anderen den Vertragsabschluss begleitenden Umständen"
      fixed.otherCircumstancesAtConclusion]]

structure Warning where
  notice : RelatedEvent
  recipient : String
  suitable : Evidence := .unknown
  ineffectiveAt : Occurrence
  noCureAfterWarning : Evidence := .unknown
  deriving Repr

def Warning.qualifies (warning : Warning) (context : Exchange) (time : Tick) : Guard := .all [
  warning.notice.sinceContract context context.other time "Einschlägige Abmahnung zugegangen" warningSource,
  .check "Abmahnung richtet sich an den Schuldner gerade dieser Pflicht" (warning.recipient == context.debtor),
  fact warningSource "Abmahnung ist ein geeigneter und wirksamer Ersatz für die hier ungeeignete Fristsetzung" warning.suitable,
  warning.ineffectiveAt.observed time "Frühester belegter Zeitpunkt der Erfolglosigkeit" [warningSource],
  .check "Erfolglosigkeit ist frühestens ab Zugang der Abmahnung festgestellt"
    (warning.notice.event.atTime ≤ warning.ineffectiveAt.atTime),
  fact warningSource "Abmahnung blieb im geprüften Leistungsumfang erfolglos" warning.noCureAfterWarning]

inductive Preparation where
  | period | refusal | essential | special | warning
  deriving BEq, Repr

def Preparation.source : Preparation → String
  | .period => breachSource | .refusal => refusalSource | .essential => essentialSource
  | .special => specialSource | .warning => warningSource

def Preparation.id : Preparation → String
  | .period => "failed-period" | .refusal => "definitive-refusal" | .essential => "essential-date"
  | .special => "special-facts" | .warning => "warning-instead"

def Preparation.label : Preparation → String
  | .period => "erfolglose Leistungs- oder Nacherfüllungsfrist"
  | .refusal => "ernsthafte endgültige Verweigerung"
  | .essential => "versäumter wesentlicher vertraglicher Leistungszeitpunkt"
  | .special => "besondere Umstände bei Schlechtleistung nach Interessenabwägung"
  | .warning => "erfolglose Abmahnung anstelle ungeeigneter Frist"

def Preparation.all : List Preparation := [.period, .refusal, .essential, .special, .warning]

structure Remedies where
  period : Record CureDemand := {}
  refusal : Record RelatedEvent := {}
  refusalSeriousAndFinal : Evidence := .unknown
  fixed : EssentialDate := {}
  special : Record RelatedEvent := {}
  balancedImmediateRescission : Evidence := .unknown
  unsuitableToSetPeriod : Evidence := .unknown
  warning : Record Warning := {}
  deriving Repr

def Remedies.route (preparations : Remedies) (context : Exchange) (due : Due) (view : PerformanceView)
    (route : Preparation) (time : Tick) : Guard :=
  let source := route.source
  match route with
  | .period => preparations.period.guard "Einschlägige angemessene Frist" [source] (·.qualifies context due time)
  | .refusal => .all [
    preparations.refusal.guard "Verweigerung des Schuldners für diese Pflicht" [source]
      (·.sinceContract context context.debtor time "Leistungsverweigerung" source),
    fact source "Die Verweigerung dieser geschuldeten Leistung ist ernsthaft und endgültig" preparations.refusalSeriousAndFinal]
  | .essential => preparations.fixed.qualifies context time
  | .special => .all [view.atTime time source,
    fact source "Schuldner hat nicht vertragsgemäß geleistet" (defectivePerformance view.performance.state),
    preparations.special.guard "Besondere Umstände" [source]
      (·.sinceContract context context.debtor time "Besondere Umstände bei Schlechtleistung" source),
    fact source "Sofortiger Rücktritt wegen dieser Schlechtleistung ist nach Abwägung beiderseitiger Interessen gerechtfertigt"
      preparations.balancedImmediateRescission]
  | .warning => .all [
    fact source "Fristsetzung kommt nach der Art der maßgeblichen Pflichtverletzung nicht in Betracht"
      preparations.unsuitableToSetPeriod,
    preparations.warning.guard "Einschlägige erfolglose Abmahnung" [source] (·.qualifies context time)]

structure Prediction where
  event : RelatedEvent
  expectedPerformance : PerformanceSnapshot
  expectedPreparation : Preparation
  enforceableWhenDue : Evidence := .unknown
  apparentlyWillFail : Evidence := .unknown
  preparationFactsApparent : Evidence := .unknown
  deriving Repr

def Prediction.qualifies (prediction : Prediction) (context : Exchange) (due : Due) (time : Tick) : Guard := .all [
  prediction.event.sinceContract context context.other time "Tatsachengrundlage der Vorausschau liegt vor" earlySource,
  fact earlySource "Der künftige Fälligkeitszeitpunkt ist rechtlich bestimmt" due.legallyDetermined,
  match due.fromTime with
  | none => fact earlySource "Künftiger Fälligkeitszeitpunkt" .unknown
  | some maturity => .check "Bewertung liegt vor der Fälligkeit. Prognostizierter Leistungsstand betrifft diese Fälligkeit"
    (time < maturity && prediction.expectedPerformance.fromTime == maturity),
  fact earlySource "Durchsetzbarkeit bei der prognostizierten Fälligkeit ist offensichtlich" prediction.enforceableWhenDue,
  fact earlySource "Nicht- oder Schlechtleistung zu dem künftigen maßgeblichen Zeitpunkt ist offensichtlich"
    prediction.apparentlyWillFail,
  fact earlySource "Prognostizierter Leistungsstand ist Nicht- oder Schlechtleistung"
    (prediction.expectedPerformance.state.test (· != .fulfilled)),
  fact earlySource ("Offensichtliches künftiges Eintreten der gesonderten Voraussetzungen für " ++ prediction.expectedPreparation.label)
    prediction.preparationFactsApparent,
  if prediction.expectedPreparation == .special then
    fact earlySource "Die auf besondere Umstände gestützte Prognose setzt Schlechtleistung voraus"
      (defectivePerformance prediction.expectedPerformance.state) else .top]

structure AcceptanceWindow where
  contract : String
  relevantPerformance : String
  creditor : String
  delay : ObservedPeriod
  legallyEstablished : Evidence := .unknown
  deriving Repr

def AcceptanceWindow.atCause (window : AcceptanceWindow) (context : Exchange) (time : Tick) (source : String) : Guard := .all [
  .check "Annahmeverzug betrifft den Leistungsgläubiger und die vom Hindernis betroffene Pflicht"
    (window.contract == context.contract && window.relevantPerformance == context.own && window.creditor == context.other),
  .check "Annahmeverzug dieser Vertragspflicht setzt einen bestehenden Vertrag voraus"
    (context.formed.atTime ≤ window.delay.start.atTime),
  window.delay.atTime time "Annahmeverzug beim Eintritt des maßgeblichen Umstands" source,
  fact source "Voraussetzungen des Annahmeverzugs für genau diese Leistung sind rechtlich festgestellt" window.legallyEstablished]

structure Responsibility where
  solelyOrPredominantlyCreditor : Evidence := .unknown
  debtorNotResponsible : Evidence := .unknown
  acceptance : Record AcceptanceWindow := {}
  deriving Repr

def Responsibility.creditorRisk (responsibility : Responsibility) (source : String) : Guard :=
  fact source "Der Gläubiger ist für genau diesen Umstand allein oder weit überwiegend verantwortlich"
    responsibility.solelyOrPredominantlyCreditor

def Responsibility.acceptanceRisk (responsibility : Responsibility) (context : Exchange) (causeTime : Option Tick)
    (source : String) : Guard := .all [
  fact source "Maßgeblichen Umstand hat der Schuldner nicht zu vertreten" responsibility.debtorNotResponsible,
  match causeTime with
  | none => fact source "Zeitpunkt, in dem der maßgebliche Umstand eingetreten ist" .unknown
  | some time => responsibility.acceptance.guard "Annahmeverzug bei Eintritt gerade dieses Umstands" [source]
      (·.atCause context time source)]

inductive ExitScope where
  | whole | part (id : String) (separable : Evidence) | unknown | disputed
  deriving Repr

def ExitScope.permits (scope : ExitScope) (performance : PerformanceSnapshot) : Guard := .all [
  match scope with
  | .whole => .deny (.all [fact partialSource "Teil der geschuldeten Leistung wurde bewirkt" (partialPerformance performance.state),
    fact partialSource "Gläubiger hat Interesse an dieser Teilleistung" performance.creditorHasInterestInPart])
  | .part id separable => .all [named partialSource "Rechtlich abzugrenzender Rücktrittsteil" id,
    fact partialSource "Teilrücktritt im bezeichneten Umfang nach der Art dieses Vertrags möglich" separable]
  | .unknown => fact partialSource "Reichweite des geprüften Rücktritts" .unknown
  | .disputed => fact partialSource "Reichweite des geprüften Rücktritts" .disputed,
  .deny (.all [fact minorSource "Schuldner hat nicht vertragsgemäß geleistet" (defectivePerformance performance.state),
    fact minorSource "Die maßgebliche Verletzung ist unerheblich" performance.insignificantDefect])]

def ExitScope.appliesTo (scope : ExitScope) (affected : String) (source : String) : Guard :=
  match scope with
  | .whole => .top
  | .part id _ =>
    if affected.isEmpty || id.isEmpty then fact source "Zuordnung des gewählten Teilrücktritts zur betroffenen Leistung" .unknown
    else .check "Der konkret geprüfte Teilrücktritt ist diesem betroffenen Leistungsumfang zugeordnet" (affected == id)
  | .unknown => fact source "Reichweite des Rücktritts und Bezug zur Leistungsstörung" .unknown
  | .disputed => fact source "Reichweite des Rücktritts und Bezug zur Leistungsstörung" .disputed

structure ProtectiveBreach where
  violation : RelatedEvent
  protectiveDutyBreached : Evidence := .unknown
  adherenceToContractUnreasonable : Evidence := .unknown
  deriving Repr

def ProtectiveBreach.qualifies (breach : ProtectiveBreach) (context : Exchange) (time : Tick) : Guard := .all [
  breach.violation.sinceContract context context.debtor time "Verletzung der bezeichneten Schutz- oder Rücksichtnahmepflicht" protectiveSource,
  fact protectiveSource "Verletzte Pflicht ist eine Pflicht zur Rücksicht nach § 241 Abs. 2" breach.protectiveDutyBreached,
  fact protectiveSource "Der konkreten Gläubigerseite ist weiteres Festhalten am Vertrag unzumutbar"
    breach.adherenceToContractUnreasonable]

inductive RelievedScope where
  | wholePrimary | partPrimary | cureOnly
  deriving BEq, Repr

structure Relief where
  impediment : Impediment
  contract : String
  performance : String
  affectedPart : String
  scope : RelievedScope
  relatesToPreciselyThisObligation : Evidence := .unknown
  deriving Repr

def Relief.qualifies (relief : Relief) (context : Exchange) (time : Tick) (source : String) : Guard := .all [
  .check "Leistungsbefreiung betrifft genau diesen Vertrag und Leistungsgegenstand"
    (relief.contract == context.contract && relief.performance == context.own),
  named source "Von der Befreiung genau betroffener Leistungsumfang" relief.affectedPart,
  fact source "Die Leistungsbefreiung ist auf die bezeichnete Pflicht und Reichweite bezogen"
    relief.relatesToPreciselyThisObligation,
  match relief.impediment.regime with
  | .disproportionateEffort | .personalHardship =>
    .check "Ausübung des Leistungsverweigerungsrechts erfolgt beim oder nach Vertragsschluss"
      (context.formed.atTime ≤ relief.impediment.event.atTime)
  | _ => .top,
  relief.impediment.occurred time [source]]

def Relief.contradicts (relief : Relief) (view : PerformanceView) (time : Tick) : Bool :=
  (view.atTime time lapseSource).established && (
    match relief.scope, view.performance.state with
    | .wholePrimary, .part | .wholePrimary, .partialAndDefective | .wholePrimary, .fulfilled
    | .partPrimary, .fulfilled | .cureOnly, .omitted | .cureOnly, .fulfilled => true
    | _, _ => false)

inductive ScopeRelation where
  | overlap | separate | unknown | disputed
  deriving Repr

structure ReliefRelation where
  ordinaryPart : String
  reliefPart : String
  relation : ScopeRelation := .unknown
  deriving Repr

def ReliefRelation.overlaps (link : ReliefRelation) (ordinary : String) (relief : Relief) : Guard :=
  if ordinary.isEmpty || link.ordinaryPart != ordinary || link.reliefPart != relief.affectedPart then
    fact breachSource "Sachliche Zuordnung von Pflichtverletzung und teilweiser Leistungsbefreiung ist für diese beiden Umfänge offen"
      .unknown
  else fact breachSource ("Teilweise Leistungsbefreiung überschneidet sich rechtlich mit der gewöhnlichen Leistungsstörung · " ++ ordinary)
    (match link.relation with
      | .overlap => .yes | .separate => .no | .unknown => .unknown | .disputed => .disputed)

/-- Geldbeträge in einer expliziten Einheit. Der Bruch bleibt für Quoten exakt. -/
structure Amount where
  numerator : Nat
  denominator : Nat := 1
  unit : String
  deriving Repr, DecidableEq

def Amount.render (amount : Amount) : String :=
  if 0 < amount.denominator && amount.numerator % amount.denominator == 0 then
    s!"{amount.numerator / amount.denominator} {amount.unit}"
  else s!"{amount.numerator}/{amount.denominator} {amount.unit}"

structure PromisedCounter where
  amount : Option Nat := none
  unit : String := ""
  reliablyDetermined : Evidence := .unknown
  deriving Repr

def PromisedCounter.measure (counter : PromisedCounter) (source : String) : Guard := .all [
  named source "Gemeinsame Recheneinheit der Gegenleistung" counter.unit,
  fact source "Höhe der ursprünglich geschuldeten Gegenleistung ist rechtlich bestimmt" counter.reliablyDetermined,
  match counter.amount with
  | none => fact source "Betrag der ursprünglich geschuldeten Gegenleistung" .unknown
  | some amount => .check s!"Erfasste ursprünglich geschuldete Gegenleistung {amount} {counter.unit}" true]

structure Valuation where
  correspondingValue : Nat
  fullValue : Nat
  event : Occurrence
  valuesLegallyEstablished : Evidence := .unknown
  marksCorrectDate : Evidence := .unknown
  deriving Repr

def Valuation.valid (value : Valuation) (context : Exchange) (isPartial : Bool) (source : String) : Guard := .all [
  value.event.observed context.asOf "Rechtlich maßgeblicher zeitlicher Bezug der Wertermittlung" [source],
  .check "Wert der geschuldeten vollen Leistung ist positiver Bezugswert" (0 < value.fullValue),
  fact source "Beide Werte sind auf den richtigen Leistungsgegenstand und dieselbe Wertgrundlage bezogen"
    value.valuesLegallyEstablished,
  fact source "Bewertungszeitpunkt entspricht dem rechtlich maßgeblichen Bezugspunkt" value.marksCorrectDate,
  if isPartial then .check "Teilwertquote verwendet die Werte zur Zeit des Vertragsschlusses"
    (value.event.atTime == context.formed.atTime) else .top]

def proportional (counter : Nat) (unit : String) (correspondingValue fullValue : Nat) : Amount :=
  ⟨counter * min correspondingValue fullValue, fullValue, unit⟩

structure Deductions where
  savings : Option Nat := none
  replacementEarnings : Option Nat := none
  maliciouslyMissedEarnings : Option Nat := none
  verifiedDistinctAndComparable : Evidence := .unknown
  deriving Repr

def Deductions.total (deduction : Deductions) : Option Nat := do
  let savings ← deduction.savings
  let earnings ← deduction.replacementEarnings
  let omitted ← deduction.maliciouslyMissedEarnings
  pure (savings + earnings + omitted)

def Deductions.assessed (deduction : Deductions) : Guard := .all [
  fact deductionsSource "Ersparnis, Erwerb durch anderweitigen Arbeitskrafteinsatz und böswillig unterlassener Erwerb wurden getrennt ohne Doppelzählung in derselben Einheit ermittelt"
    deduction.verifiedDistinctAndComparable,
  match deduction.savings, deduction.replacementEarnings, deduction.maliciouslyMissedEarnings with
  | some saving, some earnings, some omitted => .check s!"Ersparnis {saving}, anderweitiger Erwerb {earnings}, böswillig unterlassen {omitted}" true
  | _, _, _ => fact deductionsSource "Gesondert ermittelte Beträge der drei möglichen Abzugsposten" .unknown]

structure PaidCounter where
  event : Occurrence
  contract : String
  duty : String
  payer : String
  payee : String
  actuallySatisfied : Evidence := .unknown
  quantity : Option Nat := none
  unit : String := ""
  includingThisClaim : Evidence := .unknown
  deriving Repr

def PaidCounter.qualifies (paid : PaidCounter) (context : Exchange) : Guard := .all [
  .check "Bewirkte Gegenleistung gehört zu dieser Pflicht und wurde dem richtigen Vertragsteil erbracht"
    (paid.contract == context.contract && paid.duty == context.counterperformance &&
      paid.payer == context.other && paid.payee == context.debtor),
  paid.event.observed context.asOf "Gegenleistung tatsächlich bewirkt" [recoverySource],
  .check "Bewirkung liegt beim oder nach Vertragsschluss" (context.formed.atTime ≤ paid.event.atTime),
  match paid.quantity with
  | some amount => .check "Erfasster bezifferter Zahlungsbetrag ist positiv" (0 < amount)
  | none => .top,
  fact recoverySource "Gegenleistung wurde rechtlich bewirkt" paid.actuallySatisfied,
  fact recoverySource "Erbrachte Zahlung ist mit ihren für diese Forderung verrechneten Anteilen festgestellt"
    paid.includingThisClaim]

structure ExitNotice where
  declared : RelatedEvent
  reached : Occurrence
  recipient : String
  expressesThisRescission : Evidence := .unknown
  effectiveOtherwise : Evidence := .unknown
  otherGroundIndependent : Evidence := .unknown
  deriving Repr

def ExitNotice.qualifies (notice : ExitNotice) (context : Exchange) : Guard := .all [
  notice.declared.sinceContract context context.other context.asOf "Rücktrittserklärung abgegeben" protectiveSource,
  notice.reached.observed context.asOf "Empfangsbedürftige Rücktrittserklärung rechtlich zugegangen" [protectiveSource],
  .check "Rücktritt gegenüber dem anderen Vertragsteil erklärt. Zugang frühestens bei Abgabe"
    (notice.recipient == context.debtor && notice.declared.event.atTime ≤ notice.reached.atTime),
  fact protectiveSource "Erklärung ist als Rücktritt im geprüften Umfang auszulegen" notice.expressesThisRescission,
  fact protectiveSource "Sonstige Anforderungen an die Rücktrittserklärung nach § 349 BGB sind belegt" notice.effectiveOtherwise]

structure DamageClaim where
  object : String := ""
  basis : String := ""
  independentlyEstablished : Evidence := .unknown
  deriving Repr

def DamageClaim.assessed (claim : DamageClaim) : Guard := .all [
  named damagesSource "Konkrete Schadensposition" claim.object,
  named damagesSource "Eigene Anspruchsgrundlage für den Schadensersatz" claim.basis,
  fact damagesSource "Materielle Voraussetzungen dieses Schadensersatzanspruchs sind gesondert belegt"
    claim.independentlyEstablished]

structure Facts where
  context : Exchange
  due : Due := {}
  view : PerformanceView
  causesFailure : Record RelatedEvent := {}
  ordinaryPortion : String := ""
  partialRelation : Option ReliefRelation := none
  preparation : Remedies := {}
  prediction : Record Prediction := {}
  risk323 : Responsibility := {}
  protective : Record ProtectiveBreach := {}
  exitScope : ExitScope := .unknown
  relief : Record Relief := {}
  allocation326 : Responsibility := {}
  surrogate : Record Substitute := {}
  counter : PromisedCounter := {}
  partialValue : Option Valuation := none
  surrogateValue : Option Valuation := none
  deductions : Deductions := {}
  paid : Record PaidCounter := {}
  exitNotice : Record ExitNotice := {}
  compensation : DamageClaim := {}
  deriving Repr

def Facts.ordinaryCause (facts : Facts) (time : Tick) : Guard :=
  facts.causesFailure.guard "Maßgeblicher Umstand der Nicht- oder Schlechtleistung" [breachSource]
    (·.sinceContract facts.context facts.context.debtor time "Maßgeblicher Umstand der Pflichtverletzung" breachSource)

def Facts.ordinaryCauseAt (facts : Facts) : Option Tick := facts.causesFailure.selected.map (·.event.atTime)

def Facts.riskPermits (facts : Facts) (risk : Responsibility) (causeTime : Option Tick) : Guard := .all [
  .deny (risk.creditorRisk responsibilitySource), .deny (risk.acceptanceRisk facts.context causeTime defaultSource)]

def Facts.rawReliefAt (facts : Facts) (time : Tick) (source : String) (test : Relief → Guard) : Guard := .all [
  facts.context.validAt time source,
  facts.relief.guard "Wirksame Leistungsbefreiung nach § 275 Abs. 1 bis 3" [source] fun relief => .all [
    relief.qualifies facts.context time source, test relief]]

def Facts.reliefAt (facts : Facts) (time : Tick) (source : String) (test : Relief → Guard) : Guard :=
  facts.rawReliefAt time source fun relief => .all [test relief,
    if relief.contradicts facts.view time then fact source
      "Eingabeproblem: bestätigter Leistungsstand widerspricht dem belegten Umfang der Leistungsbefreiung" .disputed else .top]

def Facts.reliefOverlapsOrdinary (facts : Facts) (time : Tick) : Guard :=
  facts.reliefAt time lapseSource fun relief =>
    if relief.scope == .wholePrimary then .top else
      match facts.partialRelation with
      | none => fact breachSource "Ob Leistungsbefreiung und gewöhnliche Pflichtverletzung denselben Leistungsumfang betreffen, ist offen"
          .unknown
      | some relation => relation.overlaps facts.ordinaryPortion relief

def Facts.performanceBreach (facts : Facts) (time : Tick) : Guard := .all [
  facts.context.validAt time breachSource, facts.due.byTime time, facts.ordinaryCause time, facts.view.atTime time breachSource,
  fact breachSource "Fällige Leistung ist ausgeblieben oder nicht vertragsgemäß erbracht"
    (facts.view.performance.state.test (· != .fulfilled)),
  .deny (facts.reliefOverlapsOrdinary time)]

def Facts.ordinaryExit (facts : Facts) (route : Preparation) (time : Tick) : Guard := .all [
  facts.performanceBreach time, facts.preparation.route facts.context facts.due facts.view route time,
  facts.exitScope.permits facts.view.performance, facts.exitScope.appliesTo facts.ordinaryPortion route.source,
  facts.riskPermits facts.risk323 facts.ordinaryCauseAt]

def Facts.earlyExit (facts : Facts) (time : Tick) : Guard := .all [facts.context.validAt time earlySource,
  .deny (facts.reliefOverlapsOrdinary time),
  facts.prediction.guard "Konkrete und offensichtliche Vorausschau vor Fälligkeit" [earlySource] fun forecast => .all [
    forecast.qualifies facts.context facts.due time,
    facts.exitScope.permits forecast.expectedPerformance,
    facts.exitScope.appliesTo facts.ordinaryPortion earlySource,
    facts.riskPermits facts.risk323 facts.ordinaryCauseAt]]

def Facts.protectiveExit (facts : Facts) (time : Tick) : Guard := .all [facts.context.validAt time protectiveSource,
  facts.protective.guard "Konkrete Verletzung einer Pflicht aus § 241 Abs. 2" [protectiveSource]
    (·.qualifies facts.context time)]

def Facts.exclusion326 (facts : Facts) (time : Tick) (scope : RelievedScope) : Guard :=
  facts.reliefAt time (if scope == .cureOnly then cureOnlySource else lapseSource) fun relief => .all [
    .check "Genau die gesetzlich bezeichnete Leistungsphase und Reichweite ist betroffen" (relief.scope == scope),
    if scope == .cureOnly then .all [facts.view.atTime time cureOnlySource,
      fact cureOnlySource "Erbrachte ursprüngliche Leistung war nicht vertragsgemäß"
        (defectivePerformance facts.view.performance.state)] else .top]

def Facts.impossibilityExit (facts : Facts) (time : Tick) : Guard :=
  facts.reliefAt time impossibleExitSource fun relief => .all [
    facts.view.atTime time impossibleExitSource,
    if relief.scope == .cureOnly then
      fact impossibleExitSource "Gerade die nach Schlechtleistung geschuldete Nacherfüllung ist betroffen"
        (defectivePerformance facts.view.performance.state) else .top,
    facts.exitScope.permits facts.view.performance,
    facts.exitScope.appliesTo relief.affectedPart impossibleExitSource,
    facts.riskPermits facts.allocation326 (some relief.impediment.underlyingSince)]

def Facts.anyExit (facts : Facts) (time : Tick) : Guard := .any [
  .any (Preparation.all.map (fun route => facts.ordinaryExit route time)),
  facts.earlyExit time, facts.protectiveExit time, facts.impossibilityExit time]

def Facts.exercised (facts : Facts) : Guard :=
  facts.exitNotice.guard "Wirksam ausgeübter Rücktritt gegenüber dem anderen Vertragsteil" [protectiveSource] fun notice => .all [
    facts.context.validAt notice.reached.atTime damagesSource, notice.qualifies facts.context,
    .any [facts.anyExit notice.reached.atTime,
      fact damagesSource "Gültiges Rücktrittsrecht bestand bei Zugang aufgrund einer getrennt geprüften anderen Grundlage"
        notice.otherGroundIndependent]]

def Facts.retention326 (facts : Facts) (time : Tick) : Guard :=
  facts.reliefAt time creditorRiskSource fun relief => .all [
    .check "Gegenleistungsrisiko ist auf Leistungsbefreiung für Primärleistung bezogen" (relief.scope != .cureOnly),
    .any [facts.allocation326.creditorRisk creditorRiskSource,
      facts.allocation326.acceptanceRisk facts.context (some relief.impediment.underlyingSince) creditorRiskSource]]

def Facts.surrogateExercised (facts : Facts) (time : Tick) : Guard :=
  facts.surrogate.guard "Konkreter Ersatz oder Ersatzanspruch für die geschuldete Leistung" [surrogateSource] fun substitution =>
    substitution.exercise.guard "Wirksames Verlangen nach § 285" [surrogateSource] fun exercise => .all [
      named surrogateSource "Konkreter Ersatzgegenstand oder Ersatzanspruch" substitution.item,
      exercise.observed time (match substitution.kind with
        | .receivedItem => "Herausgabe des Ersatzes verlangt"
        | .obtainedClaim => "Abtretung des Ersatzanspruchs verlangt") [surrogateSource],
      substitution.received.observed exercise.atTime "Schuldner hat Ersatz oder Ersatzanspruch bereits erlangt" [surrogateSource],
      fact surrogateSource "Surrogat für den bezeichneten geschuldeten Gegenstand" substitution.forOwedObject,
      fact surrogateSource "Surrogat gerade infolge desselben Befreiungsumstands erlangt" substitution.fromSameImpediment,
      facts.reliefAt exercise.atTime surrogateSource fun relief => .all [
        .check "Surrogat gehört zur ausgefallenen Primärleistung" (relief.scope != .cureOnly),
        .check "Surrogat ist nicht vor dem kausalen Befreiungsumstand erlangt"
          (relief.impediment.underlyingSince ≤ substitution.received.atTime)]]

def Facts.counterLapses (facts : Facts) (time : Tick) (scope : RelievedScope) : Guard := .all [
  facts.exclusion326 time scope,
  .check "Gegenleistungsausschluss betrifft einen Ausfall der Primärleistung" (scope != .cureOnly),
  .deny (facts.retention326 time), .deny (facts.surrogateExercised time)]

def Facts.reductionByPartial (facts : Facts) : Guard := .all [
  facts.counterLapses facts.context.asOf .partPrimary, facts.view.atTime facts.context.asOf proportionSource,
  fact proportionSource "Ein Teil der Primärleistung ist rechtlich bewirkt"
    (partialPerformance facts.view.performance.state)]

def Facts.valuation (facts : Facts) (forPart : Bool) (source : String) : Guard := .all [
  facts.counter.measure source,
  match (if forPart then facts.partialValue else facts.surrogateValue) with
  | none => fact source "Maßgebliche Bewertung des Verhältniswerts nach § 441 Abs. 3" .unknown
  | some value => value.valid facts.context forPart source]

def Facts.amountFor (facts : Facts) (forPart : Bool) : Option Amount := do
  let original ← facts.counter.amount
  let value ← if forPart then facts.partialValue else facts.surrogateValue
  pure (proportional original facts.counter.unit value.correspondingValue value.fullValue)

def Facts.partialAmount (facts : Facts) : Guard := .all [facts.reductionByPartial, facts.valuation true proportionSource]

def Facts.deductUnderRisk (facts : Facts) : Guard := .all [facts.retention326 facts.context.asOf,
  facts.counter.measure deductionsSource, facts.deductions.assessed]

def Facts.riskAmount (facts : Facts) : Option Amount := do
  let promised ← facts.counter.amount
  let offsets ← facts.deductions.total
  pure ⟨promised - offsets, 1, facts.counter.unit⟩

def Facts.surrogateAmount (facts : Facts) : Guard := .all [facts.surrogateExercised facts.context.asOf,
  facts.valuation false surrogateRatioSource]

def Facts.belowSurrogateValue (facts : Facts) : Guard := .all [facts.surrogateExercised facts.context.asOf,
  match facts.surrogateValue with
  | none => fact surrogateRatioSource "Wert des Surrogats und Wert der geschuldeten Leistung gegenübergestellt" .unknown
  | some value => .all [value.valid facts.context false surrogateRatioSource,
    .check "Wert des Surrogats bleibt hinter dem der geschuldeten Leistung zurück"
      (value.correspondingValue < value.fullValue)]]

def Facts.retentionOverlap (facts : Facts) : Guard := .all [facts.retention326 facts.context.asOf,
  facts.surrogateExercised facts.context.asOf]

def Facts.recoverWhole (facts : Facts) : Guard := .all [facts.counterLapses facts.context.asOf .wholePrimary,
  facts.paid.guard "Bezeichnete, bereits bewirkte Gegenleistung" [recoverySource] (·.qualifies facts.context)]

def Facts.recoverAfterComputation (facts : Facts) (calculated : Guard) (owed : Option Amount) : Guard := .all [
  calculated,
  facts.paid.guard "Bezeichnete, bereits bewirkte Gegenleistung" [recoverySource] fun payment => .all [
    payment.qualifies facts.context,
    match payment.quantity, owed with
    | some quantity, some due => .all [
      .check "Bewirkter und geschuldeter Betrag sind in derselben rechtlich vergleichbaren Einheit" (payment.unit == due.unit),
      .check "Ein Teil der bewirkten Gegenleistung ist nach § 326 nicht geschuldet"
        (0 < due.denominator && due.numerator < quantity * due.denominator)]
    | _, _ => fact recoverySource "Umfang der bewirkten Gegenleistung im Vergleich zur reduzierten Schuld" .unknown]]

def Facts.paidAbove (facts : Facts) (consideration : Option Amount) : Option Amount := do
  let actual ← facts.paid.selected
  let amount ← actual.quantity
  let due ← consideration
  pure ⟨amount * due.denominator - due.numerator, due.denominator, due.unit⟩

/-- Für § 321 wird nur die konkrete §-323-Teilprüfung übertragen. Die rechtliche Entsprechung
    und die Gefährdungsvoraussetzungen werden weiter im §-321-Modul festgestellt. -/
def Facts.analogousCondition (facts : Facts) (receiving : Exchange) (ground : ReciprocalDefences.AnalogousGround)
    (correspondenceEstablished : Evidence) : Option ReciprocalDefences.CorrespondingCase := do
  if !(facts.context.contract == receiving.contract && facts.context.own == receiving.counterperformance &&
      facts.context.counterperformance == receiving.own && facts.context.debtor == receiving.other &&
      facts.context.other == receiving.debtor && facts.context.asOf == receiving.asOf) then none else
    let time := facts.context.asOf
    let assessment := match ground with
      | .refusal => facts.preparation.route facts.context facts.due facts.view .refusal time
      | .essentialTime => facts.preparation.route facts.context facts.due facts.view .essential time
      | .specialCircumstances => facts.preparation.route facts.context facts.due facts.view .special time
      | .warningInstead => facts.preparation.route facts.context facts.due facts.view .warning time
      | .anticipated => facts.earlyExit time
    let result := if assessment.established then .yes else if assessment.established false then .no else
      if (assessment.gaps).any (·.evidence == .disputed) then .disputed else .unknown
    some ⟨ground, ⟨"Gebundene §-323-Teilprüfung", time, .yes⟩, receiving.contract, receiving.counterperformance,
      correspondenceEstablished, result⟩

end GermanLegalLean.BGB.PerformanceRescission

namespace GermanLegalLean.BGB.PerformanceRescission

inductive Effect where
  | exit323 (preparation : Preparation) | exitEarly | exitProtective | exitWithoutPeriod | exitExercised
  | lossPreserved | establishedLossPreserved
  | blockedByInterestInPart | blockedByMinorDefect | blockedByCreditorRisk | blockedByAcceptanceRisk
  | primaryRelief | reliefInputProblem | priceLapses | partialReduction | cureOnlyException | retentionRisk | riskDeductions
  | retentionSurrogate | reductionSurrogate | competingRetentions
  | precisePrice (basis : String) (amount : Option Amount)
  | recoverWhole | recoverBalance (amount : Option Amount)
  deriving Repr

def Effect.render : Effect → String
  | .exit323 preparation => "Rücktrittsrecht im geprüften Umfang nach § 323. Maßgeblicher Weg ist " ++ preparation.label ++ "."
  | .exitEarly => "Rücktritt ist im geprüften Umfang vor Fälligkeit nach der konkret belegten Vorausschau möglich."
  | .exitProtective => "Rücktritt nach § 324 ist wegen der belegten Rücksichtnahmepflichtverletzung und unzumutbarer Vertragsbindung möglich."
  | .exitWithoutPeriod => "Rücktritt nach § 326 Abs. 5 ist ohne Fristsetzung in dem nach § 323 entsprechend geprüften Umfang möglich."
  | .exitExercised => "Das geprüfte Rücktrittsrecht ist durch wirksam zugegangene Erklärung ausgeübt."
  | .lossPreserved => "Ein wirksamer Rücktritt lässt das anderweitige Recht auf Schadensersatz im geprüften Umfang unberührt."
  | .establishedLossPreserved => "Der separat belegte Schadensersatzanspruch bleibt trotz Rücktritt bestehen."
  | .blockedByInterestInPart => "Interesse an der Teilleistung steht dem Rücktritt vom ganzen Vertrag entgegen."
  | .blockedByMinorDefect => "Unerhebliche Schlechtleistung sperrt den Rücktritt in diesem Umfang."
  | .blockedByCreditorRisk => "Eigene alleinige oder weit überwiegende Verantwortung sperrt den Rücktritt aus dem jeweils geprüften Umstand."
  | .blockedByAcceptanceRisk => "Annahmeverzug sperrt den Rücktritt aus dem geprüften, vom Schuldner nicht zu vertretenden Umstand."
  | .primaryRelief => "Befreiung von der Primärleistung nach § 275 Abs. 1 bis 3 ist Grundlage der Gegenleistungsprüfung."
  | .reliefInputProblem => "Bestätigter Leistungsstand und bestätigter Umfang der Leistungsbefreiung widersprechen einander im maßgeblichen Zeitpunkt."
  | .priceLapses => "Gegenleistungsanspruch entfällt nach § 326 Abs. 1 in dem geprüften gesamten Umfang."
  | .partialReduction => "Gegenleistung ist für die teilweise bewirkte Leistung nach der entsprechenden Wertquote zu bestimmen."
  | .cureOnlyException => "Ausgeschlossene Nacherfüllung nach erbrachter Schlechtleistung fällt unter § 326 Abs. 1 Satz 2."
  | .retentionRisk => "Der Schuldner behält die Gegenleistung nach § 326 Abs. 2 aufgrund der zugeordneten Gläubigergefahr."
  | .riskDeductions => "Ersparnis, anderweitiger Erwerb durch Verwendung der Arbeitskraft und böswillig unterlassener Erwerb sind nach § 326 Abs. 2 anzurechnen."
  | .retentionSurrogate => "Wirksam ausgeübtes Surrogatsrecht erhält die Gegenleistung nach § 326 Abs. 3."
  | .reductionSurrogate => "Das verlangte Surrogat ist weniger wert als die geschuldete Leistung. Die Gegenleistung ist nach der Wertquote des § 441 Abs. 3 zu mindern."
  | .competingRetentions => "§ 326 Abs. 2 und 3 sind beide für die Gegenleistung einschlägig. Die Gesamtbezifferung bleibt bis zur rechtlichen Abstimmung der beiden Folgen offen."
  | .precisePrice basis (some amount) => "Rechnerische Gegenleistung für " ++ basis ++ " beträgt " ++ amount.render ++ "."
  | .precisePrice basis none => "Rechnerische Gegenleistung für " ++ basis ++ " bleibt offen."
  | .recoverWhole => "Die tatsächlich bewirkte und nach § 326 insgesamt ungeschuldete Gegenleistung kann nach §§ 346 bis 348 zurückgefordert werden."
  | .recoverBalance (some amount) => "Der nach § 326 ermittelte ungeschuldete Teil der bewirkten Gegenleistung beträgt " ++ amount.render ++ " und ist nach §§ 346 bis 348 rückforderbar."
  | .recoverBalance none => "Rückforderbarer Umfang der bereits bewirkten Gegenleistung bleibt zu ermitteln."

def Facts.branch (facts : Facts) (id : String) (sources : List String) (effect : Effect) (path : Guard)
    (time : Option Tick := none) : Branch Effect := ⟨id, sources, facts.context.contract, effect, path, time⟩

def Facts.exitRules (facts : Facts) : List (Branch Effect) :=
  let time := facts.context.asOf
  let sourceList := [breachSource, partialSource, minorSource, responsibilitySource, defaultSource]
  (Preparation.all.map fun route => facts.branch ("rescission-" ++ route.id) (route.source :: sourceList)
    (.exit323 route) (facts.ordinaryExit route time)) ++
  [facts.branch "rescission-before-maturity" [earlySource, partialSource, minorSource, responsibilitySource, defaultSource]
      .exitEarly (facts.earlyExit time),
   facts.branch "rescission-protective-duty" [protectiveSource] .exitProtective (facts.protectiveExit time),
   facts.branch "rescission-from-performance-relief" [impossibleExitSource, partialSource, minorSource, responsibilitySource, defaultSource]
      .exitWithoutPeriod (facts.impossibilityExit time),
   facts.branch "rescission-exercised" [breachSource, protectiveSource, impossibleExitSource] .exitExercised facts.exercised
     (facts.exitNotice.selected.map (·.reached.atTime)),
   facts.branch "damages-preserved-after-rescission" [damagesSource] .lossPreserved facts.exercised,
   facts.branch "established-damages-preserved" [damagesSource] .establishedLossPreserved (.all [facts.exercised, facts.compensation.assessed])]

def Facts.limitRules (facts : Facts) : List (Branch Effect) :=
  let time := facts.context.asOf
  let actualState := facts.view.performance
  let base := Guard.all [facts.context.validAt time breachSource, facts.view.atTime time breachSource,
    .any [facts.ordinaryCause time, facts.reliefAt time impossibleExitSource (fun _ => .top)]]
  [facts.branch "whole-rescission-blocked-by-part" [partialSource] .blockedByInterestInPart
    (.all [base, .check "Rücktritt wird für den ganzen Vertrag geprüft" (match facts.exitScope with | .whole => true | _ => false),
      fact partialSource "Teil des Leistungsumfangs ist bewirkt" (partialPerformance actualState.state),
      fact partialSource "Gläubiger hat Interesse an der Teilleistung" actualState.creditorHasInterestInPart]),
   facts.branch "rescission-blocked-by-minor-defect" [minorSource] .blockedByMinorDefect
     (.all [base, fact minorSource "Vorliegende Leistung ist nicht vertragsgemäß" (defectivePerformance actualState.state),
       fact minorSource "Pflichtverletzung rechtlich unerheblich" actualState.insignificantDefect]),
   facts.branch "rescission-blocked-by-creditor-responsibility" [responsibilitySource] .blockedByCreditorRisk
    (.any [.all [facts.context.validAt time responsibilitySource, facts.ordinaryCause time, facts.risk323.creditorRisk responsibilitySource],
      facts.reliefAt time responsibilitySource (fun _ => facts.allocation326.creditorRisk responsibilitySource)]),
   facts.branch "rescission-blocked-by-acceptance-default" [defaultSource] .blockedByAcceptanceRisk
    (.any [.all [facts.context.validAt time defaultSource, facts.ordinaryCause time, facts.risk323.acceptanceRisk facts.context facts.ordinaryCauseAt defaultSource],
      facts.reliefAt time defaultSource fun relief => facts.allocation326.acceptanceRisk facts.context
        (some relief.impediment.underlyingSince) defaultSource])]

def Facts.priceRules (facts : Facts) : List (Branch Effect) :=
  let time := facts.context.asOf
  let partPath := facts.partialAmount
  let risk := facts.deductUnderRisk
  let surrogate := facts.surrogateAmount
  let amountWhen := fun (path : Guard) (amount : Option Amount) => if path.established then amount else none
  [facts.branch "primary-relief-triggers-price-analysis" [lapseSource] .primaryRelief
     (.any [facts.exclusion326 time .wholePrimary, facts.exclusion326 time .partPrimary]),
   facts.branch "relief-input-problem" [lapseSource, cureOnlySource] .reliefInputProblem
     (facts.rawReliefAt time lapseSource fun relief => .check "Widersprechende positive Belege vorhanden"
       (relief.contradicts facts.view time)),
   facts.branch "counterperformance-lapses" [lapseSource, creditorRiskSource, surrogateSource] .priceLapses
     (facts.counterLapses time .wholePrimary),
   facts.branch "partial-performance-reduces-counterperformance" [proportionSource] .partialReduction facts.reductionByPartial,
   facts.branch "only-cure-excluded" [cureOnlySource] .cureOnlyException (facts.exclusion326 time .cureOnly),
   facts.branch "price-retained-by-creditor-risk" [creditorRiskSource] .retentionRisk (facts.retention326 time),
   facts.branch "creditor-risk-offsets-required" [deductionsSource] .riskDeductions (facts.retention326 time),
   facts.branch "price-retained-by-substitute-demand" [surrogateSource] .retentionSurrogate (facts.surrogateExercised time),
   facts.branch "substitute-value-reduces-price" [surrogateRatioSource] .reductionSurrogate facts.belowSurrogateValue,
   facts.branch "both-retention-grounds-apply" [creditorRiskSource, deductionsSource, surrogateSource, surrogateRatioSource]
     .competingRetentions facts.retentionOverlap,
   facts.branch "price-after-partial-performance" [proportionSource]
     (.precisePrice "§ 326 Abs. 1 Satz 1 bei Teilleistung" (amountWhen partPath (facts.amountFor true))) partPath,
   facts.branch "price-with-risk-offsets" [deductionsSource]
     (.precisePrice "§ 326 Abs. 2 isoliert" (amountWhen risk facts.riskAmount)) risk,
   facts.branch "price-with-subrogate-valuation" [surrogateRatioSource]
     (.precisePrice "§ 326 Abs. 3 isoliert" (amountWhen surrogate (facts.amountFor false))) surrogate]

def Facts.recoveryRules (facts : Facts) : List (Branch Effect) :=
  let time := facts.context.asOf
  let partPath := facts.recoverAfterComputation facts.partialAmount (facts.amountFor true)
  let risk := facts.recoverAfterComputation (.all [facts.deductUnderRisk, .deny (facts.surrogateExercised time)]) facts.riskAmount
  let surrogate := facts.recoverAfterComputation (.all [facts.surrogateAmount, .deny (facts.retention326 time)])
    (facts.amountFor false)
  let assigned := fun (path : Guard) (amount : Option Amount) =>
    Effect.recoverBalance (if path.established then facts.paidAbove amount else none)
  [facts.branch "recover-entire-paid-counterperformance" [recoverySource] .recoverWhole facts.recoverWhole,
   facts.branch "recover-excess-on-partial-performance" [recoverySource, proportionSource]
     (assigned partPath (facts.amountFor true)) partPath,
   facts.branch "recover-excess-after-risk-offsets" [recoverySource, deductionsSource] (assigned risk facts.riskAmount) risk,
   facts.branch "recover-excess-on-subrogate" [recoverySource, surrogateRatioSource]
     (assigned surrogate (facts.amountFor false)) surrogate,
   facts.branch "recover-excess-with-both-retention-grounds" [recoverySource, deductionsSource, surrogateRatioSource]
     (.recoverBalance none) (.all [facts.retentionOverlap,
       facts.paid.guard "Bezeichnete, bereits bewirkte Gegenleistung" [recoverySource] (·.qualifies facts.context),
       fact recoverySource "Gegenleistungsbetrag ist nach der Gesamtwürdigung beider Erhaltungsgründe festgestellt" .unknown])]

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.exitRules ++ facts.limitRules ++ facts.priceRules ++ facts.recoveryRules

def Facts.finding (facts : Facts) (id : String) (sign : Bool := true) : Bool :=
  facts.rules.any fun branch => branch.id == id && branch.guard.established sign

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun branch => branch.id == id && !branch.supported && !branch.guard.established false

theorem price_lapse_needs_unavailable_retention (facts : Facts) (time : Tick) (scope : RelievedScope) :
    (facts.counterLapses time scope).Holds true →
      (facts.retention326 time).Holds false ∧ (facts.surrogateExercised time).Holds false := by
  intro supported
  exact supported.2.2

theorem proportional_price_does_not_increase (counter received full : Nat) (unit : String) :
    (proportional counter unit received full).numerator ≤ counter * full :=
  Nat.mul_le_mul_left counter (Nat.min_le_right received full)

end GermanLegalLean.BGB.PerformanceRescission

namespace GermanLegalLean.BGB.PerformanceRescission

open PerformanceBreach (Occurrence Record PerformanceState)

namespace Examples

def seen (label : String) (time : Tick) : Occurrence := ⟨label, time, .yes⟩
def recorded (value : α) : Record α := ⟨some value, .yes⟩
def absent : Record α := { closed := .yes }

def exchange (time : Tick := 25) : Exchange :=
  ⟨"Vertrag V", "Schuldner S", "Gläubiger G", "Leistung L", "Gegenleistung G1", seen "Vertragsschluss" 8,
    time, .yes, .yes, .yes, .yes, .together⟩

def event (actor label : String) (time : Tick) : RelatedEvent :=
  ⟨seen label time, "Vertrag V", "Leistung L", actor⟩

def performance (state : PerformanceState := .omitted) (time : Tick := 12) : PerformanceSnapshot := {
  fromTime := time, state, creditorHasInterestInPart := .no, insignificantDefect := .no }

def view (state : PerformanceState := .omitted) : PerformanceView := ⟨performance state, 40, .yes⟩

def clearedRisk : Responsibility := ⟨.no, .no, absent⟩

def noPreparations : Remedies := {
  period := absent, refusal := absent, refusalSeriousAndFinal := .no,
  fixed := { fixedInContract := .no, communication := absent }, special := absent, balancedImmediateRescission := .no,
  unsuitableToSetPeriod := .no, warning := absent }

def base : Facts := {
  context := exchange, due := ⟨some 12, .yes, .yes⟩, view := view,
  causesFailure := recorded (event "Schuldner S" "Konkrete Nicht- oder Schlechtleistung" 12),
  ordinaryPortion := "Abtrennbare Pflicht",
  preparation := noPreparations, prediction := absent, risk323 := clearedRisk, protective := absent, exitScope := .whole,
  relief := absent, allocation326 := clearedRisk, surrogate := absent, counter := ⟨some 200, "Euro", .yes⟩,
  paid := absent, exitNotice := absent }

def period : CureDemand := {
  delivered := event "Gläubiger G" "Fristsetzung wirksam zugegangen" 14, recipient := "Schuldner S",
  suitableAndReasonable := .yes, demandsThisPerformanceOrCure := .yes, otherwiseEffective := .yes,
  expiry := ⟨some 19, .yes⟩, unsuccessful := .yes }

def withPeriod : Facts := { base with preparation := { noPreparations with period := recorded period } }

def refused : Facts := { base with preparation := { noPreparations with
  refusal := recorded (event "Schuldner S" "Leistungsverweigerung" 13), refusalSeriousAndFinal := .yes } }

def fixed : EssentialDate := {
  expiry := ⟨some 14, .yes⟩, fixedInContract := .yes, performanceMissingAtDate := .yes, essentialForCreditor := .yes,
  communication := recorded (event "Gläubiger G" "Wesentlichkeit vor Vertragsschluss mitgeteilt" 7), addressedToDebtor := .yes,
  otherCircumstancesAtConclusion := .no }

def fixedCase (assessment : EssentialDate := fixed) : Facts := { base with preparation := { noPreparations with fixed := assessment } }

def specialCase (state : PerformanceState := .defective) : Facts := { base with
  view := view state, preparation := { noPreparations with
    special := recorded (event "Schuldner S" "Besondere Umstände nach mangelhafter Leistung" 15),
    balancedImmediateRescission := .yes } }

def warning : Warning := ⟨event "Gläubiger G" "Abmahnung zugegangen" 14, "Schuldner S", .yes,
  seen "Erfolgslosigkeit der Abmahnung" 17, .yes⟩

def warned : Facts := { base with preparation := { noPreparations with
  unsuitableToSetPeriod := .yes, warning := recorded warning } }

def forecast : Prediction := {
  event := event "Gläubiger G" "Konkrete Umstände begründen Leistungsprognose" 10,
  expectedPerformance := performance .omitted 18, expectedPreparation := .refusal,
  enforceableWhenDue := .yes, apparentlyWillFail := .yes, preparationFactsApparent := .yes }

def early (prediction : Prediction := forecast) : Facts := { base with
  context := exchange 14, due := ⟨some 18, .yes, .no⟩, prediction := recorded prediction }

def partWithInterest : PerformanceView := ⟨{(performance .part) with creditorHasInterestInPart := .yes}, 35, .yes⟩
def minorDefect : PerformanceView := ⟨{(performance .defective) with insignificantDefect := .yes}, 35, .yes⟩

def defaultAt (start : Tick) : AcceptanceWindow := ⟨"Vertrag V", "Leistung L", "Gläubiger G",
  ⟨seen "Belegter Annahmeverzug" start, some 40, .yes, .no⟩, .yes⟩

def riskByDefault (start : Tick) : Responsibility := ⟨.no, .yes, recorded (defaultAt start)⟩

def protectiveCase : Facts := { base with
  protective := recorded ⟨event "Schuldner S" "Rücksichtnahmepflicht verletzt" 15, .yes, .yes⟩ }

def notice : ExitNotice := ⟨event "Gläubiger G" "Rücktritt erklärt" 21, seen "Rücktritt zugegangen" 22,
  "Schuldner S", .yes, .yes, .no⟩

def exercised : Facts := { withPeriod with exitNotice := recorded notice }

def relief (scope : RelievedScope := .wholePrimary) : Relief := {
  impediment := ⟨12, seen "Befreiung von der Leistungspflicht" 13, .impossibleForAll, .yes, .no⟩,
  contract := "Vertrag V", performance := "Leistung L", affectedPart := "Bezeichneter Leistungsumfang L1",
  scope, relatesToPreciselyThisObligation := .yes }

def relieved (scope : RelievedScope := .wholePrimary) (state : PerformanceState := .omitted) : Facts :=
  { base with relief := recorded (relief scope), view := view state }

def partialCase : Facts := { relieved .partPrimary .part with
  partialValue := some ⟨35, 100, seen "Teilwert im Verhältnis zur geschuldeten ganzen Leistung" 8, .yes, .yes⟩ }

def distinctPart (relation : ScopeRelation) : Facts := { specialCase .partialAndDefective with
  exitScope := .part "Abtrennbare Pflicht" .yes, relief := recorded (relief .partPrimary),
  partialRelation := some ⟨"Abtrennbare Pflicht", "Bezeichneter Leistungsumfang L1", relation⟩,
  allocation326 := { clearedRisk with solelyOrPredominantlyCreditor := .yes } }

def riskCase : Facts := { relieved with
  allocation326 := { clearedRisk with solelyOrPredominantlyCreditor := .yes },
  deductions := ⟨some 25, some 10, some 5, .yes⟩ }

def substitute : PerformanceBreach.Substitute := {
  item := "Surrogat E", kind := .receivedItem, received := seen "Schuldner erlangt Surrogat" 16,
  forOwedObject := .yes, fromSameImpediment := .yes, exercise := recorded (seen "Gläubiger verlangt Ersatzherausgabe" 17) }

def substituteCase (amount : Nat := 60) : Facts := { relieved with
  surrogate := recorded substitute, surrogateValue := some ⟨amount, 100, seen "Rechtlich einschlägige Wertermittlung" 8, .yes, .yes⟩ }

def pay (amount : Nat := 200) : PaidCounter := ⟨seen "Gegenleistung bewirkt" 15, "Vertrag V", "Gegenleistung G1",
  "Gläubiger G", "Schuldner S", .yes, some amount, "Euro", .yes⟩

def returnWhole : Facts := { relieved with paid := recorded (pay 200) }

def returnPart : Facts := { partialCase with paid := recorded (pay 100) }

def bothRisks : Facts := { substituteCase with
  allocation326 := riskCase.allocation326,
  deductions := riskCase.deductions, paid := recorded (pay 200) }

def reversed : Exchange := { exchange with
  debtor := "Gläubiger G", other := "Schuldner S", own := "Gegenleistung G1", counterperformance := "Leistung L",
  order := .examinedPartyFirst }

end Examples

open Examples

theorem ordinary_requires_due_failure_and_cure_period :
    withPeriod.finding "rescission-failed-period" = true ∧
    ({withPeriod with context := exchange 19} : Facts).finding "rescission-failed-period" false = true ∧
    ({withPeriod with view := view .fulfilled} : Facts).finding "rescission-failed-period" false = true ∧
    Facts.finding {withPeriod with preparation := {noPreparations with period := recorded {period with unsuccessful := .no}}}
      "rescission-failed-period" false = true ∧
    Facts.finding {withPeriod with preparation := {noPreparations with period := recorded {period with recipient := "Dritter"}}}
      "rescission-failed-period" false = true := by decide

theorem distinct_exceptions_to_deadline :
    refused.finding "rescission-definitive-refusal" = true ∧
    fixedCase.finding "rescission-essential-date" = true ∧
    Facts.finding (fixedCase { fixed with communication := absent, otherCircumstancesAtConclusion := .yes })
      "rescission-essential-date" = true ∧
    Facts.finding (fixedCase { fixed with communication := recorded (event "Gläubiger G" "Erst später mitgeteilt" 9) })
      "rescission-essential-date" false = true ∧
    (specialCase .defective).finding "rescission-special-facts" = true ∧
    (specialCase .omitted).finding "rescission-special-facts" false = true ∧
    warned.finding "rescission-warning-instead" = true ∧
    Facts.finding {warned with preparation := {warned.preparation with unsuitableToSetPeriod := .no}}
      "rescission-warning-instead" false = true := by decide

theorem anticipation_is_before_maturity :
    early.finding "rescission-before-maturity" = true ∧
    Facts.openFinding (early {forecast with preparationFactsApparent := .unknown}) "rescission-before-maturity" = true ∧
    Facts.finding {early with context := exchange 18} "rescission-before-maturity" false = true ∧
    Facts.finding (early {forecast with expectedPreparation := .special}) "rescission-before-maturity" false = true := by decide

theorem part_interest_and_minor_defect_differ :
    Facts.finding {withPeriod with view := partWithInterest} "rescission-failed-period" false = true ∧
    Facts.finding {withPeriod with view := partWithInterest, exitScope := .part "Abtrennbare Pflicht" .yes}
      "rescission-failed-period" = true ∧
    Facts.finding {withPeriod with view := minorDefect, exitScope := .part "Abtrennbare Pflicht" .yes}
      "rescission-failed-period" false = true ∧
    (relieved .cureOnly .defective).finding "rescission-from-performance-relief" = true ∧
    Facts.finding {relieved .cureOnly .defective with view := minorDefect}
      "rescission-from-performance-relief" false = true := by decide

theorem separate_defect_and_relief_can_coexist :
    (distinctPart .separate).finding "rescission-special-facts" = true ∧
    (distinctPart .separate).finding "rescission-from-performance-relief" false = true ∧
    (distinctPart .overlap).finding "rescission-special-facts" false = true ∧
    (distinctPart .unknown).openFinding "rescission-special-facts" = true ∧
    Facts.finding {partialCase with exitScope := .part "Anderer Umfang" .yes} "rescission-from-performance-relief" false = true := by decide

theorem creditor_risk_uses_the_cause_time :
    Facts.finding {withPeriod with risk323 := {clearedRisk with solelyOrPredominantlyCreditor := .yes}}
      "rescission-failed-period" false = true ∧
    Facts.finding {withPeriod with risk323 := riskByDefault 11} "rescission-failed-period" false = true ∧
    Facts.finding {withPeriod with risk323 := riskByDefault 13} "rescission-failed-period" = true ∧
    Facts.finding {relieved with allocation326 := riskByDefault 11} "price-retained-by-creditor-risk" = true ∧
    Facts.finding {relieved with allocation326 := riskByDefault 13} "counterperformance-lapses" = true := by decide

theorem protective_and_damages_require_separate_facts :
    protectiveCase.finding "rescission-protective-duty" = true ∧
    Facts.finding {protectiveCase with protective := recorded ⟨event "Schuldner S" "Pflichtverletzung" 15, .yes, .no⟩}
      "rescission-protective-duty" false = true ∧
    withPeriod.finding "damages-preserved-after-rescission" false = true ∧
    exercised.finding "damages-preserved-after-rescission" = true ∧
    exercised.openFinding "established-damages-preserved" = true ∧
    Facts.finding {exercised with compensation := ⟨"Schadensposition", "§ 280 BGB", .yes⟩}
      "established-damages-preserved" = true ∧
    Facts.finding {exercised with compensation := ⟨"Schadensposition", "§ 280 BGB", .no⟩}
      "established-damages-preserved" false = true := by decide

theorem primary_relief_and_cure_exception_differ :
    relieved.finding "counterperformance-lapses" = true ∧
    relieved.finding "rescission-from-performance-relief" = true ∧
    (relieved .cureOnly .defective).finding "only-cure-excluded" = true ∧
    (relieved .cureOnly .defective).finding "counterperformance-lapses" false = true ∧
    Facts.finding {relieved with relief := recorded {relief with impediment :=
      ⟨12, seen "Verweigerung wegen Aufwand" 13, .disproportionateEffort, .yes, .no⟩}}
      "counterperformance-lapses" false = true ∧
    Facts.finding {relieved with relief := recorded {relief with impediment :=
      ⟨12, seen "Verweigerung wegen persönlicher Härte" 13, .personalHardship, .yes, .yes⟩}}
      "counterperformance-lapses" = true ∧
    (relieved .wholePrimary .part).finding "relief-input-problem" = true ∧
    (relieved .wholePrimary .part).openFinding "counterperformance-lapses" = true := by decide

theorem exact_value_ratios_and_offsets :
    partialCase.finding "price-after-partial-performance" = true ∧
    partialCase.amountFor true = some ⟨7000, 100, "Euro"⟩ ∧
    riskCase.riskAmount = some ⟨160, 1, "Euro"⟩ ∧ riskCase.finding "price-with-risk-offsets" = true ∧
    substituteCase.amountFor false = some ⟨12000, 100, "Euro"⟩ ∧
    substituteCase.finding "substitute-value-reduces-price" = true ∧
    (substituteCase 150).amountFor false = some ⟨20000, 100, "Euro"⟩ ∧
    (substituteCase 150).finding "substitute-value-reduces-price" false = true := by decide

theorem substitute_needs_a_timely_exercise :
    substituteCase.finding "price-retained-by-substitute-demand" = true ∧
    Facts.finding {substituteCase with surrogate := recorded {substitute with exercise := absent}}
      "price-retained-by-substitute-demand" false = true ∧
    Facts.finding {substituteCase with surrogate := recorded {substitute with
      exercise := recorded (seen "Verlangen vor Erlangung" 15)}} "price-retained-by-substitute-demand" false = true ∧
    Facts.finding {substituteCase with relief := recorded {relief with
      impediment := ⟨12, seen "Spätere wirksame Leistungsverweigerung" 18, .personalHardship, .yes, .yes⟩}}
      "price-retained-by-substitute-demand" false = true ∧
    bothRisks.finding "both-retention-grounds-apply" = true := by decide

theorem recovery_requires_undue_paid_performance :
    returnWhole.finding "recover-entire-paid-counterperformance" = true ∧
    relieved.finding "recover-entire-paid-counterperformance" false = true ∧
    returnPart.finding "recover-excess-on-partial-performance" = true ∧
    returnPart.paidAbove (returnPart.amountFor true) = some ⟨3000, 100, "Euro"⟩ ∧
    Facts.finding {partialCase with paid := recorded (pay 70)} "recover-excess-on-partial-performance" false = true ∧
    Facts.finding {riskCase with paid := recorded (pay 200)} "recover-excess-after-risk-offsets" = true ∧
    Facts.finding {substituteCase with paid := recorded (pay 200)} "recover-excess-on-subrogate" = true ∧
    bothRisks.finding "recover-excess-on-subrogate" false = true ∧
    bothRisks.finding "recover-excess-after-risk-offsets" false = true ∧
    bothRisks.openFinding "recover-excess-with-both-retention-grounds" = true := by decide

theorem analogous_route_keeps_caller_assessment :
    ((refused.analogousCondition reversed .refusal .unknown).map (·.circumstancesOfThisGroundEstablished)) = some .yes ∧
    ((refused.analogousCondition reversed .refusal .unknown).map (·.correspondenceEstablished)) = some .unknown ∧
    (refused.analogousCondition exchange .refusal .yes).isNone = true := by decide

private def exampleCase (id description : String) (facts : Facts) (issues : List String := []) : PackageCase :=
  ⟨"RS-" ++ id, description, facts.rules.map (·.map Effect.render), some facts.context.asOf, [], issues⟩

def package : Package := ⟨"performance-rescission", "§§ 323–326 BGB – Rücktritt und Gegenleistung bei Leistungsstörung",
  [exampleCase "ordinary-deadline" "Gegenseitiger Vertrag. Fällige Leistung bleibt trotz angemessener zugegangener Frist aus." withPeriod,
   exampleCase "last-day-of-deadline" "Bewertung bei der letzten zulässigen Zeitmarke. Die Frist ist noch nicht erfolglos abgelaufen." {withPeriod with context := exchange 19},
   exampleCase "performed-in-time" "Bis zum gesetzlichen Bezugspunkt wurde vertragsgemäß geleistet." {withPeriod with view := view .fulfilled},
   exampleCase "deadline-performance-cured" "Die fällige Pflichtverletzung wurde innerhalb der Frist behoben." {withPeriod with preparation := {noPreparations with period := recorded {period with unsuccessful := .no}}},
   exampleCase "deadline-misdirected" "Die Fristsetzung ist einem Unbeteiligten statt dem Schuldner zugegangen." {withPeriod with preparation := {noPreparations with period := recorded {period with recipient := "Dritter"}}},
   exampleCase "definitive-refusal" "Der Schuldner verweigert die konkret zugeordnete fällige Leistung ernsthaft und endgültig." refused,
   exampleCase "immaterial-refusal" "Schuldner äußert sich ablehnend. Ernsthaftigkeit und Endgültigkeit sind ausdrücklich verneint." {refused with preparation := {refused.preparation with refusalSeriousAndFinal := .no}},
   exampleCase "essential-date" "Vertraglich bestimmter Termin versäumt. Die Wesentlichkeit wurde dem Schuldner vor Vertragsschluss mitgeteilt." fixedCase,
   exampleCase "essential-date-circumstances" "Andere den Abschluss begleitende Umstände belegen die besondere Wesentlichkeit." (fixedCase {fixed with communication := absent, otherCircumstancesAtConclusion := .yes}),
   exampleCase "essential-date-late-message" "Die Mitteilung ging erst nach Abschluss zu. Andere einschlägige Umstände bestehen nicht." (fixedCase {fixed with communication := recorded (event "Gläubiger G" "Erst später mitgeteilt" 9)}),
   exampleCase "nonessential-date" "Ein vereinbarter Termin wurde versäumt. Seine Wesentlichkeit ist ausdrücklich verneint." (fixedCase {fixed with essentialForCreditor := .no}),
   exampleCase "special-if-defective" "Eine Schlechtleistung und besondere Umstände tragen nach der Interessenabwägung den sofortigen Rücktritt." (specialCase .defective),
   exampleCase "special-not-omission" "Der Schuldner hat überhaupt nicht geleistet. Als einziger zusätzlicher Grund werden besondere Umstände geltend gemacht." (specialCase .omitted),
   exampleCase "separate-defect-and-relief" "Eine Schlechtleistung betrifft den abtrennbaren gelieferten Teil. Die rechtlich getrennte Teilbefreiung nach § 275 betrifft ausschließlich den ausstehenden Rest." (distinctPart .separate),
   exampleCase "overlap-between-defect-and-relief" "Schlechtleistung und Teilbefreiung sind rechtlich derselben Schnittmenge zugeordnet." (distinctPart .overlap),
   exampleCase "relation-between-defect-and-relief-open" "Es ist noch nicht festgestellt, ob der betreffende Mangel in den Umfang der leistungsbefreiten Pflicht fällt." (distinctPart .unknown),
   exampleCase "warning-instead" "Fristsetzung kommt nach der Art der Pflichtverletzung nicht in Betracht. Einschlägige wirksame Abmahnung blieb erfolglos." warned,
   exampleCase "warning-without-necessity" "Eine Abmahnung blieb erfolglos. Für sich ersetzt sie hier keine geeignete Leistungsfrist." {warned with preparation := {warned.preparation with unsuitableToSetPeriod := .no}},
   exampleCase "obvious-anticipation" "Bewertung vor Fälligkeit. Nichtleistung und die Voraussetzungen endgültiger Verweigerung werden erkennbar eintreten." early,
   exampleCase "anticipation-open" "Künftige Nichtleistung ist offensichtlich. Das künftige Vorliegen einer ersetzenden Bedingung ist offen." (early {forecast with preparationFactsApparent := .unknown}),
   exampleCase "whole-with-interest-in-part" "Der Gläubiger hat Interesse an der Teilleistung. Geprüft ist der Rücktritt vom ganzen Vertrag." {withPeriod with view := partWithInterest},
   exampleCase "separable-part-with-interest" "Der Gläubiger hat Interesse an der Teilleistung. Gegenstand der Prüfung ist nur der gesondert bezeichnete abtrennbare Teil." {withPeriod with view := partWithInterest, exitScope := .part "Abtrennbare Pflicht" .yes},
   exampleCase "insignificant-nonconformity-part" "Die Schlechtleistung ist unerheblich. Geprüft wird der Rücktritt im betroffenen Teilumfang." {withPeriod with view := minorDefect, exitScope := .part "Abtrennbare Pflicht" .yes},
   exampleCase "creditor-responsible" "Der Gläubiger ist für den Umstand allein oder weit überwiegend verantwortlich." {withPeriod with risk323 := {clearedRisk with solelyOrPredominantlyCreditor := .yes}},
   exampleCase "acceptance-default-when-cause" "Bei Eintritt des nicht vom Schuldner zu vertretenden Umstands bestand bereits Annahmeverzug." {withPeriod with risk323 := riskByDefault 11},
   exampleCase "acceptance-default-after-cause" "Annahmeverzug begann erst nach dem maßgeblichen Umstand." {withPeriod with risk323 := riskByDefault 13},
   exampleCase "protective-breach" "Schuldner verletzt eine Rücksichtnahmepflicht. Festhalten am Vertrag ist dem Gläubiger unzumutbar." protectiveCase,
   exampleCase "protective-still-tolerable" "Rücksichtnahmepflicht ist verletzt. Weiteres Festhalten am Vertrag ist zumutbar." {protectiveCase with protective := recorded ⟨event "Schuldner S" "Pflichtverletzung" 15, .yes, .no⟩},
   exampleCase "exit-without-notice" "Rücktrittsrecht besteht. Rücktrittserklärung ist in der vollständigen Akte nicht vorhanden." withPeriod,
   exampleCase "exit-notice" "Rücktrittserklärung wurde nach Fristablauf dem richtigen Teil gegenüber wirksam erklärt." exercised,
   exampleCase "exit-wrong-notice-recipient" "Erklärung wird einem Dritten statt dem anderen Vertragsteil gegenüber abgegeben." {exercised with exitNotice := recorded {notice with recipient := "Dritter"}},
   exampleCase "damages-independently-established" "Wirksamer Rücktritt neben einem eigenständig hergeleiteten Schadensersatzanspruch." {exercised with compensation := ⟨"Schadensposition", "§ 280 BGB", .yes⟩},
   exampleCase "damages-no-independent-claim" "Wirksamer Rücktritt. Eigene Schadensersatzvoraussetzungen wurden ausdrücklich verneint." {exercised with compensation := ⟨"Schadensposition", "§ 280 BGB", .no⟩},
   exampleCase "payment-lapses" "Die vertragliche Primärleistung ist im Ganzen unmöglich. Belegte Ausnahmen greifen nicht ein." relieved,
   exampleCase "whole-relief-contradiction" "Zugleich sind bereits bewirkte Teilleistung und Ausschluss der gesamten Primärleistung ausgewiesen." (relieved .wholePrimary .part)
     ["Der Leistungsstand widerspricht dem Eingabebefund zum gesamten Ausfall. Die Gegenleistungsfolge bleibt offen."],
   exampleCase "initial-impossibility" "Die Leistung war schon vor Vertragsschluss unmöglich. Die sonstigen Vertragsvoraussetzungen sind bejaht." {relieved with relief := recorded {relief with impediment := ⟨5, seen "Anfängliche Unmöglichkeit festgestellt" 6, .impossibleForAll, .yes, .no⟩}},
   exampleCase "refusal-not-exercised" "Aufwandsmissverhältnis nach § 275 Abs. 2 liegt vor. Das Recht wurde ausdrücklich nicht ausgeübt." {relieved with relief := recorded {relief with impediment := ⟨12, seen "Aufwandsmissverhältnis" 13, .disproportionateEffort, .yes, .no⟩}},
   exampleCase "refusal-exercised" "Die auf persönliche Unzumutbarkeit gestützte Verweigerung ist wirksam ausgeübt." {relieved with relief := recorded {relief with impediment := ⟨12, seen "Wirksame Verweigerung" 13, .personalHardship, .yes, .yes⟩}},
   exampleCase "cure-only-exempt" "Schlechtleistung wurde bewirkt. Unmöglich ist nur Nacherfüllung. § 326 Abs. 5 bleibt zu prüfen." (relieved .cureOnly .defective),
   exampleCase "cure-only-minor-defect" "Ausgeschlossene Nacherfüllung betrifft nur eine unerhebliche Pflichtverletzung." {relieved .cureOnly .defective with view := minorDefect},
   exampleCase "part-performance-ratio" "Von geschuldeten 200 Euro ist die Quote 35 zu 100 für den rechtlich bewirkten Teil der Leistung maßgeblich." partialCase,
   exampleCase "relief-not-this-portion" "Die Leistungsbefreiung betrifft einen anderen Umfang als den hier konkret gewählten Teilrücktritt."
     {partialCase with exitScope := .part "Anderer Umfang" .yes},
   exampleCase "part-value-open" "Teilbewirkung und quotale Reduktion stehen fest, die rechtliche Wertermittlung fehlt." {partialCase with partialValue := none},
   exampleCase "part-value-wrong-date" "Die bezifferten Werte sind nicht auf den Vertragsschluss bezogen." {partialCase with partialValue := some ⟨35, 100, seen "Andere Bewertungszeit" 11, .yes, .yes⟩},
   exampleCase "creditor-risk-offsets" "Gläubiger trägt den Befreiungsumstand. Ersparnis 25 Euro, Arbeitserwerb 10 Euro, böswillig unterlassener Erwerb 5 Euro." riskCase,
   exampleCase "creditor-risk-default-before-cause" "Der vom Schuldner nicht zu vertretende Umstand tritt im bereits bestehenden Annahmeverzug des Gläubigers ein." {relieved with allocation326 := riskByDefault 11},
   exampleCase "creditor-risk-default-too-late" "Annahmeverzug setzt erst nach Eintritt des maßgeblichen Umstands ein." {relieved with allocation326 := riskByDefault 13},
   exampleCase "substitute-low-value" "Wirksames Herausgabeverlangen. Surrogatwert 60 im Verhältnis zum vollen Wert 100." substituteCase,
   exampleCase "substitute-high-value" "Wirksames Herausgabeverlangen. Surrogat ist mehr wert als die geschuldete Leistung." (substituteCase 150),
   exampleCase "substitute-assignment" "Der Gläubiger verlangt die Abtretung des rechtlich bereits erlangten Ersatzanspruchs." {substituteCase with surrogate := recorded {substitute with kind := .obtainedClaim}},
   exampleCase "substitute-no-exercise" "Schuldner hat Ersatz erhalten. Gläubiger hat sein Recht nicht ausgeübt." {substituteCase with surrogate := recorded {substitute with exercise := absent}},
   exampleCase "substitute-before-receipt" "Verlangen wird vor der Erlangung des Ersatzes erhoben." {substituteCase with surrogate := recorded {substitute with exercise := recorded (seen "Verlangen vor Erlangung" 15)}},
   exampleCase "substitute-before-exercised-refusal" "Bei dem Verlangen war das Leistungsverweigerungsrecht noch nicht wirksam ausgeübt." {substituteCase with relief := recorded {relief with impediment := ⟨12, seen "Spätere Verweigerung" 18, .personalHardship, .yes, .yes⟩}},
   exampleCase "both-retention-grounds" "Beide Gründe der Erhaltung der Gegenleistung werden im selben Fall bejaht. Ihre Bezifferung wird gesondert ausgewiesen, die Gesamtabstimmung ist offen." bothRisks,
   exampleCase "return-entire-payment" "Die gesamte ungeschuldete Gegenleistung wurde bereits bewirkt. Rücktritt ist nicht erklärt." returnWhole,
   exampleCase "return-overpayment" "Von 100 Euro gezahlter Gegenleistung sind bei der rechtlichen Teilwertquote nur 70 Euro geschuldet." returnPart,
   exampleCase "no-overpayment" "Die Höhe des bewirkten Gegenleistungsanteils entspricht exakt der Teilwertquote." {partialCase with paid := recorded (pay 70)},
   exampleCase "return-after-risk-offsets" "Gezahlt sind 200 Euro. Nach allein anwendbarem § 326 Abs. 2 sind 160 Euro geschuldet." {riskCase with paid := recorded (pay 200)},
   exampleCase "return-after-surrogate-ratio" "Gezahlt sind 200 Euro. Nach allein anwendbarem § 326 Abs. 3 sind 120 Euro geschuldet." {substituteCase with paid := recorded (pay 200)}]⟩

end GermanLegalLean.BGB.PerformanceRescission
