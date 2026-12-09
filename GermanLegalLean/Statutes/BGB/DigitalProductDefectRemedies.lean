import GermanLegalLean.Statutes.BGB.DigitalProductConformity

namespace GermanLegalLean.BGB.DigitalProductDefectRemedies

open DigitalProductScope (UnitRef ConsumerNotice TerminationDeclaration)
open DigitalProductConformity (Interval ProvisionMode ProvisionPoint)
open PerformanceBreach (Occurrence Record Loss LossKind Expense)

abbrev QualityFacts := DigitalProductConformity.Facts
abbrev SupplyContext := DigitalProductScope.Context
abbrev SupplyDuty := DigitalProductScope.Duty

abbrev cureRightId := "bgb.327i.1.1.cure-right"
abbrev adjustmentRightsId := "bgb.327i.1.2.termination-or-price-reduction"
abbrev damageRightId := "bgb.327i.1.3.damages-or-futile-expenditure"
abbrev twoYearId := "bgb.327j.1.1.two-year-limitation"
abbrev startId := "bgb.327j.1.2.limitation-starts-at-provision"
abbrev continuousFloorId := "bgb.327j.2.1.twelve-month-continuous-floor"
abbrev updateFloorId := "bgb.327j.3.1.twelve-month-update-floor"
abbrev appearanceFloorId := "bgb.327j.4.1.four-month-first-appearance-floor"
abbrev adjustmentLimitationId := "bgb.327j.5.1.analogous-limitation-defense"
abbrev presumptionPointId := "bgb.327k.1.1.presumption-at-individual-provision"
abbrev presumptionPeriodId := "bgb.327k.2.1.presumption-during-elapsed-period"
abbrev incompatibleEnvironmentId := "bgb.327k.3.1.1.incompatible-consumer-environment"
abbrev noncooperationId := "bgb.327k.3.1.2.necessary-cooperation-with-least-intrusion"
abbrev precontractTechnicalId := "bgb.327k.4.1.1.prior-information-on-technical-requirements"
abbrev precontractCooperationId := "bgb.327k.4.1.2.prior-information-on-cooperation"
abbrev cureWorkId := "bgb.327l.1.1.cure-and-expenses"
abbrev cureTimeId := "bgb.327l.1.2.reasonable-period-after-information"
abbrev inconvenienceId := "bgb.327l.1.2.no-major-inconvenience"
abbrev impossibleId := "bgb.327l.2.1.impossible-cure"
abbrev unreasonableCostId := "bgb.327l.2.1.only-disproportionate-cost"
abbrev factorsId := "bgb.327l.2.2.value-and-importance"
abbrev no275Id := "bgb.327l.2.3.sections-275-two-and-three-inapplicable"
abbrev exclusionExitId := "bgb.327m.1.1.1.cure-excluded"
abbrev nonperformanceExitId := "bgb.327m.1.1.2.cure-not-performed"
abbrev failedAttemptId := "bgb.327m.1.1.3.defect-after-attempted-cure"
abbrev severeDefectId := "bgb.327m.1.1.4.severe-defect"
abbrev refusedExitId := "bgb.327m.1.1.5.refusal-of-proper-cure"
abbrev obviousExitId := "bgb.327m.1.1.6.obvious-future-cure-failure"
abbrev minorBarId := "bgb.327m.2.1.minor-defect-bar"
abbrev dataExceptionId := "bgb.327m.2.2.data-only-exception"
abbrev replacementId := "bgb.327m.3.1.damages-instead-of-performance"
abbrev wholeMinorId := "bgb.327m.3.2.nontrivial-defect-for-whole-damages"
abbrev excludesPerformanceId := "bgb.327m.3.2.effective-demand-excludes-performance"
abbrev wholeRestitutionId := "bgb.327m.3.3.recovery-after-entire-performance-demand"
abbrev cumulativeId := "bgb.327m.3.4.damages-and-termination"
abbrev packageExitId := "bgb.327m.4.1.termination-of-whole-package"
abbrev telecomBarId := "bgb.327m.4.2.telecom-package-exception"
abbrev linkedExitId := "bgb.327m.5.1.termination-of-whole-linked-contract"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (premise source label value)
private def unresolved (source label : String) : Guard := premise source label .unknown

inductive DefectClass where
  | product | legalRights | statutoryUpdateFailure
  deriving BEq, Repr

structure DefectRef where
  unit : UnitRef
  label : String
  kind : DefectClass
  deriving BEq, Repr

def DefectRef.identified (ref : DefectRef) : Guard :=
  .all [ref.unit.identified, .check "Der konkret geprüfte Mangel ist bezeichnet" !ref.label.isEmpty]

structure RelatedAct where
  event : Occurrence
  unit : UnitRef
  specificDefect : String
  concernsThisDefect : Evidence := .unknown
  deriving Repr

def RelatedAct.unitBy (e : RelatedAct) (unit : UnitRef) (t : Tick) (source label : String) : Guard :=
  .all [.check "Vorgang gehört zu genau diesem Vertrag, Produkt und dieser Bereitstellung" (unit == e.unit),
    e.event.observed t label [source]]

def RelatedAct.by (e : RelatedAct) (defect : DefectRef) (t : Tick) (source label : String) : Guard :=
  .all [e.unitBy defect.unit t source label, .check "Vorgang bezeichnet denselben Mangel" (e.specificDefect == defect.label),
    premise source "Feststellung ist der ausgewerteten Rechtsfrage zu genau diesem Mangel zugeordnet" e.concernsThisDefect]

structure CaseContext where
  quality : QualityFacts
  defect : DefectRef
  deriving Repr

def CaseContext.atTime (c : CaseContext) (t : Tick) : QualityFacts :=
  { c.quality with context := { c.quality.context with asOf := t } }

def CaseContext.scope (c : CaseContext) : Guard :=
  .all [c.quality.scope, c.defect.identified,
    .check "Mangel ist der beim Digitalprodukt geprüften Einzelpflicht zugeordnet" (c.defect.unit == c.quality.duty.ref)]

structure DefectShowing where
  event : RelatedAct
  demonstrableDepartureUnder327eOr327g : Evidence := .unknown
  firstAppearance : Evidence := .unknown
  legallyCategorizedAsTheDefect : Evidence := .unknown
  deriving Repr

def DefectShowing.shown (f : DefectShowing) (c : CaseContext) (t : Tick) (source : String) : Guard :=
  .all [f.event.by c.defect t source "Abweichender Zustand des Digitalprodukts zeigt sich",
    premise source "Der gezeigte Zustand weicht von den einschlägigen Anforderungen nach § 327e oder § 327g ab"
      f.demonstrableDepartureUnder327eOr327g]

structure ActualContinuousStart where
  event : Occurrence
  unit : UnitRef
  firstEffectiveProvisionOfOngoingService : Evidence := .unknown
  deriving Repr

structure ProvisionReference where
  continuousStart : Option ActualContinuousStart := none
  deriving Repr

def ProvisionReference.time (r : ProvisionReference) (c : CaseContext) : Option Tick :=
  match c.quality.mode with
  | .atPoint point => point.time
  | .continuous .. => r.continuousStart.map (·.event.atTime)
  | _ => none

def ProvisionReference.verified (r : ProvisionReference) (c : CaseContext) (t : Tick) : Guard :=
  match c.quality.mode with
  | .atPoint point => point.legal (c.atTime t).context c.quality.duty
  | .continuous period _ =>
    match r.continuousStart with
    | some start => .all [c.quality.mode.continuousAgreed c.quality.context,
        .check "Der tatsächliche erste Bereitstellungszeitpunkt gehört zur gleichen Einzelpflicht" (start.unit == c.defect.unit),
        start.event.observed t "Beginn der tatsächlichen dauerhaften Bereitstellung" [startId],
        .check "Tatsächliche Bereitstellung fällt in den vertraglichen Zeitraum" (period.contains start.event.atTime),
        premise startId "Ereignis stellt den ersten rechtlich maßgeblichen Beginn der fortlaufenden Bereitstellung dar"
          start.firstEffectiveProvisionOfOngoingService]
    | none => unresolved startId "Tatsächliche erste Bereitstellung des fortlaufenden Produkts"
  | .unknown => unresolved startId "Vertraglicher und tatsächlicher Bereitstellungsbeginn"
  | .disputed => premise startId "Bereitstellungsmodalität ist widersprüchlich" .disputed

inductive LegalIntervalKind where
  | twoYears | oneYear | twelveMonths | fourMonths | reasonableCure
  deriving BEq, Repr

structure Boundary where
  unit : UnitRef
  anchor : Tick
  endsBefore : Tick
  kind : LegalIntervalKind
  identifiedLegalBoundary : Evidence := .unknown
  deriving Repr

def Boundary.qualified (value : Boundary) (unit : UnitRef) (starts : Tick) (kind : LegalIntervalKind)
    (source label : String) : Guard :=
  if value.unit == unit && value.anchor == starts && value.kind == kind && starts < value.endsBefore then
    premise source (label ++ " rechtlich bestimmt") (if value.identifiedLegalBoundary == .no then .unknown else value.identifiedLegalBoundary)
  else premise source (label ++ " ist einem anderen Auslöser, Zeitraum oder Gegenstand zugeordnet") .disputed

def Boundary.elapsed (value : Boundary) (unit : UnitRef) (starts cutoff : Tick)
    (kind : LegalIntervalKind) (source label : String) : Guard :=
  let qualification := value.qualified unit starts kind source label
  if qualification.established then
    .all [qualification, .check s!"{label} t={value.endsBefore} (erste ausgeschlossene Zeitmarke) ist bei t={cutoff} erreicht"
      (value.endsBefore ≤ cutoff)]
  else qualification

def optionalElapsed (value : Option Boundary) (unit : UnitRef) (starts cutoff : Tick)
    (kind : LegalIntervalKind) (source label : String) : Guard :=
  match value with
  | some boundary => boundary.elapsed unit starts cutoff kind source label
  | none => unresolved source (label ++ " als rechtlich bestimmte Grenze")

structure RelevantPeriodEnd where
  unit : UnitRef
  ends : Tick
  legallyDeterminedForThisDuty : Evidence := .unknown
  specificUpdateDefect : Option String := none
  deriving Repr

def RelevantPeriodEnd.qualifies (e : RelevantPeriodEnd) (c : CaseContext) (source label : String) : Guard :=
  .all [.check "Zeitende betrifft denselben Vertrag und Wirkungsumfang" (c.defect.unit == e.unit),
    .check "Zeitende liegt nach Vertragsschluss" (c.quality.context.contract.atTime < e.ends),
    premise source label e.legallyDeterminedForThisDuty]

structure LimitationPeriods where
  provision : ProvisionReference := {}
  twoYearLimit : Option Boundary := none
  actualContinuousEnd : Option RelevantPeriodEnd := none
  continuousFloor : Option Boundary := none
  statutoryUpdatePeriodEnd : Option RelevantPeriodEnd := none
  updateFloor : Option Boundary := none
  firstShowing : Record DefectShowing := {}
  afterShowingFloor : Option Boundary := none
  /-- Die Fallakte bestätigt die rechtliche Einordnung allgemeiner Ablaufänderungen im konkreten Fristenbefund. -/
  generalLimitationLawAssessed : Evidence := .unknown
  deriving Repr

def LimitationPeriods.baseElapsed (f : LimitationPeriods) (c : CaseContext) (cutoff : Tick) : Guard :=
  .all [f.provision.verified c cutoff,
    match f.provision.time c with
    | some initial => optionalElapsed f.twoYearLimit c.defect.unit initial cutoff .twoYears twoYearId "Zweijährige Verjährungsfrist ab Bereitstellung"
    | none => unresolved startId "Rechtlich erheblicher Bereitstellungszeitpunkt als Beginn der Verjährung"]

def LimitationPeriods.continuousFloorElapsed (f : LimitationPeriods) (c : CaseContext) (cutoff : Tick) : Guard :=
  match c.quality.mode with
  | .atPoint _ => .top
  | .continuous period _ =>
    match f.actualContinuousEnd with
    | some ending => .all [ending.qualifies c continuousFloorId "Maßgebliches Ende der Dauerbereitstellung ist rechtlich bestimmt",
        (match f.provision.time c with
         | some began => .check "Ende liegt nach vereinbartem und nach tatsächlichem Beginn der Bereitstellung"
             (period.starts ≤ began && began < ending.ends)
         | none => unresolved continuousFloorId "Maßgebliches Ende liegt nach dem tatsächlichen Beginn"),
        optionalElapsed f.continuousFloor c.defect.unit ending.ends cutoff .twelveMonths continuousFloorId
          "Mindestgrenze zwölf Monate seit Ende der dauerhaften Bereitstellung"]
    | none => unresolved continuousFloorId "Ende der dauerhaften Bereitstellung und gesetzlicher Mindestablauf"
  | _ => unresolved continuousFloorId "Einordnung der Bereitstellung für die Zwölfmonatsgrenze"

def LimitationPeriods.updateFloorElapsed (f : LimitationPeriods) (c : CaseContext) (cutoff : Tick) : Guard :=
  if c.defect.kind != .statutoryUpdateFailure then .top else
    match f.statutoryUpdatePeriodEnd with
    | some ending => .all [ending.qualifies c updateFloorId "Rechtliches Ende des gerade für die gesetzliche Aktualisierungspflicht maßgeblichen Zeitraums",
        (if ending.specificUpdateDefect == some c.defect.label then Guard.top
         else unresolved updateFloorId "Zeitraumende ist der konkreten verletzten Aktualisierungspflicht zugeordnet"),
        optionalElapsed f.updateFloor c.defect.unit ending.ends cutoff .twelveMonths updateFloorId
          "Mindestgrenze zwölf Monate seit Ende des Aktualisierungszeitraums"]
    | none => unresolved updateFloorId "Rechtlich bestimmtes Ende des maßgeblichen Aktualisierungszeitraums"

def LimitationPeriods.elapsedBeforeAppearanceFloor (f : LimitationPeriods) (c : CaseContext) (cutoff : Tick) : Guard :=
  .all [f.baseElapsed c cutoff, f.continuousFloorElapsed c cutoff, f.updateFloorElapsed c cutoff]

def LimitationPeriods.firstShowingDuringPreliminaryPeriod (f : LimitationPeriods) (c : CaseContext) (r : DefectShowing)
    (cutoff : Tick) : Guard :=
  .all [r.shown c cutoff appearanceFloorId,
    premise appearanceFloorId "Erstmalig sichtbar gewordene Abweichung ist gerade der rechtlich qualifizierte Mangel" r.legallyCategorizedAsTheDefect,
    premise appearanceFloorId "Festgestelltes Auftreten des Mangels ist sein erstes Auftreten" r.firstAppearance,
    f.provision.verified c r.event.event.atTime,
    .deny (f.elapsedBeforeAppearanceFloor c r.event.event.atTime)]

def LimitationPeriods.appearanceFloorElapsed (f : LimitationPeriods) (c : CaseContext) (cutoff : Tick) : Guard :=
  let relevant := f.firstShowing.guard "Erstmals innerhalb der Verjährungsfrist aufgetretener Mangel" [appearanceFloorId]
    (fun showing => f.firstShowingDuringPreliminaryPeriod c showing cutoff)
  .any [.deny relevant, match f.firstShowing.selected with
    | some showing => .all [f.firstShowingDuringPreliminaryPeriod c showing cutoff,
        optionalElapsed f.afterShowingFloor c.defect.unit showing.event.event.atTime cutoff .fourMonths appearanceFloorId
          "Mindestgrenze vier Monate seit erstem Auftreten"]
    | none => unresolved appearanceFloorId "Gesetzlicher Mindestablauf ab erstmaligem Auftreten"]

def LimitationPeriods.elapsed (f : LimitationPeriods) (c : CaseContext) (cutoff : Tick) : Guard :=
  .all [f.elapsedBeforeAppearanceFloor c cutoff, f.appearanceFloorElapsed c cutoff,
    premise twoYearId "Allgemeine Verjährungsvorschriften einschließlich etwaiger Hemmung und Neubeginn sind auf den konkreten Zeitbefund bezogen"
      (if f.generalLimitationLawAssessed == .no then .unknown else f.generalLimitationLawAssessed)]

inductive Adjustment where
  | termination | priceReduction
  deriving BEq, Repr

inductive ClaimKind where
  | cure | damagesAlongside | damagesInstead | expenses
  deriving BEq, Repr

inductive LimitationTarget where
  | claim (kind : ClaimKind) | adjustment (kind : Adjustment)
  deriving BEq, Repr

structure LimitationInvocation where
  event : RelatedAct
  byTrader : Evidence := .unknown
  target : LimitationTarget
  actsAsLimitationDefense : Evidence := .unknown
  deriving Repr

def LimitationInvocation.covers (f : LimitationInvocation) (c : CaseContext) (target : LimitationTarget) (asOf : Tick) : Guard :=
  .all [.check "Einrede bezieht sich auf den bezeichneten Anspruch oder das konkrete Gestaltungsrecht" (f.target == target),
    f.event.by c.defect asOf adjustmentLimitationId "Verjährungseinrede geltend gemacht",
    premise adjustmentLimitationId "Unternehmer beruft sich hier rechtlich auf die einschlägige Verjährung" f.byTrader,
    premise adjustmentLimitationId "Erklärung ist als Verjährungseinrede zur geprüften Rechtsfolge eingeordnet" f.actsAsLimitationDefense]

structure HypotheticalLimitation where
  unit : UnitRef
  specificDefect : String
  cutoff : Tick
  legallyApplicableDefense : Evidence := .unknown
  deriving Repr

def HypotheticalLimitation.applies (proof : HypotheticalLimitation) (c : CaseContext) (atTime : Tick) : Guard :=
  if proof.unit == c.defect.unit && proof.specificDefect == c.defect.label && proof.cutoff == atTime then
    premise adjustmentLimitationId "Rechtlich gleichgestellter hypothetischer Verjährungsfall nach § 218 Absatz 1 Satz 2 ist einschlägig" proof.legallyApplicableDefense
  else unresolved adjustmentLimitationId "Hypothetische Verjährung ist dem bezeichneten Mangel und dem Zeitpunkt der Ausübung zugeordnet"

structure LimitationFacts where
  periods : LimitationPeriods := {}
  invocation : List LimitationInvocation := []
  invocationInquiryComplete : Evidence := .unknown
  hypotheticalAssessment : Option HypotheticalLimitation := none
  hypotheticalExceptionDefinitelyInapplicable : Evidence := .unknown
  deriving Repr

def LimitationFacts.invoked (f : LimitationFacts) (c : CaseContext) (target : LimitationTarget) (asOf : Tick) : Guard :=
  .any ((f.invocation.map (fun entry => entry.covers c target asOf)) ++
    [.all [absent adjustmentLimitationId "Weitere Einreden für dieses bezeichnete Recht sind vollständig ermittelt" f.invocationInquiryComplete,
      unresolved adjustmentLimitationId "Weitere Einrede für diesen Anspruch oder dieses Gestaltungsrecht"]])

def LimitationFacts.claimDefense (f : LimitationFacts) (c : CaseContext) (target : ClaimKind) (cutoff : Tick) : Guard :=
  .all [f.periods.elapsed c cutoff, f.invoked c (.claim target) cutoff]

def LimitationFacts.adjustmentDefense (f : LimitationFacts) (c : CaseContext) (target : Adjustment)
    (exerciseAt assessedAt : Tick) : Guard :=
  .all [f.invoked c (.adjustment target) assessedAt,
    .any [f.periods.elapsed c exerciseAt,
      match f.hypotheticalAssessment with
      | some report => report.applies c exerciseAt
      | none => absent adjustmentLimitationId "Ein hypothetischer Verjährungsfall nach § 218 Absatz 1 Satz 2 ist rechtlich ausgeschlossen"
        f.hypotheticalExceptionDefinitelyInapplicable]]

inductive NoticeTopic where
  | technicalRequirements | dutyToCooperate
  deriving BEq, Repr

def NoticeTopic.source : NoticeTopic → String
  | .technicalRequirements => precontractTechnicalId
  | .dutyToCooperate => precontractCooperationId

structure PrecontractInformation where
  event : Occurrence
  unit : UnitRef
  recipient : String
  topic : NoticeTopic
  clearAndComprehensible : Evidence := .unknown
  coversExactMatter : Evidence := .unknown
  deriving Repr

def PrecontractInformation.qualifies (f : PrecontractInformation) (c : CaseContext) (topic : NoticeTopic) (cutoff : Tick) : Guard :=
  .all [.check "Hinweis gehört zum selben Digitalprodukt, Empfänger und genau diesem Ausnahmegrund"
      (f.unit == c.defect.unit && f.recipient == c.quality.context.contract.customer && f.topic == topic),
    f.event.observed cutoff "Vorvertragliche Unterrichtung" [topic.source],
    .check "Unterrichtung erfolgte vor Abschluss des bezeichneten Vertrags" (f.event.atTime < c.quality.context.contract.atTime),
    premise topic.source "Information war klar und verständlich" f.clearAndComprehensible,
    premise topic.source "Hinweis umfasste die technischen Anforderungen oder die Obliegenheit in der hier einschlägigen Reichweite"
      f.coversExactMatter]

structure TechnicalEnvironment where
  event : RelatedAct
  relevantFrom : Tick
  relevantThrough : Tick
  wasIncompatibleWithTechnicalRequirements : Evidence := .unknown
  deriving Repr

def TechnicalEnvironment.qualifies (f : TechnicalEnvironment) (c : CaseContext) (start latest cutoff : Tick) : Guard :=
  .all [f.event.by c.defect cutoff incompatibleEnvironmentId "Inkompatibilität der konkreten digitalen Umgebung ist festgestellt",
    .check "Tatsachenbeleg umfasst die rechtlich maßgebliche Zeit für diesen Gegenstand"
      (f.relevantFrom ≤ start && latest ≤ f.relevantThrough && f.relevantThrough ≤ cutoff),
    premise incompatibleEnvironmentId "Die digitale Umgebung des Verbrauchers war mit den konkreten technischen Anforderungen nicht kompatibel"
      f.wasIncompatibleWithTechnicalRequirements]

structure CooperationOpportunity where
  identifiedOpportunity : RelatedAct
  relevantFrom : Tick
  relevantThrough : Tick
  traderUnableToDetermineCompatibility : Evidence := .unknown
  inabilityCausedByOmittedCooperation : Evidence := .unknown
  necessaryToDetermineCompatibility : Evidence := .unknown
  possibleForConsumer : Evidence := .unknown
  cooperationPerformed : Evidence := .unknown
  toolProposedForConsumersEnvironment : Evidence := .unknown
  legallyLeastIntrusiveAvailableMeans : Evidence := .unknown
  deriving Repr

def CooperationOpportunity.qualifies (f : CooperationOpportunity) (c : CaseContext) (start latest cutoff : Tick) : Guard :=
  .all [f.identifiedOpportunity.by c.defect cutoff noncooperationId "Gelegenheit zur konkreten Mitwirkung ist festgestellt",
    .check "Mitwirkung betrifft die digitale Umgebung zur maßgeblichen Zeit"
      (f.relevantFrom ≤ start && latest ≤ f.relevantThrough && f.relevantThrough ≤ cutoff),
    premise noncooperationId "Unternehmer kann die Kompatibilität der maßgeblichen digitalen Umgebung nicht feststellen"
      f.traderUnableToDetermineCompatibility,
    premise noncooperationId "Gerade die unterlassene Mitwirkung verhindert diese Feststellung" f.inabilityCausedByOmittedCooperation,
    premise noncooperationId "Die konkrete Handlung ist zur Klärung dieser Kompatibilität notwendig" f.necessaryToDetermineCompatibility,
    premise noncooperationId "Die konkrete Handlung ist dem Verbraucher tatsächlich und rechtlich möglich" f.possibleForConsumer,
    absent noncooperationId "Die bezeichnete Mitwirkungshandlung wurde vorgenommen" f.cooperationPerformed,
    premise noncooperationId "Unternehmer wollte für gerade diese Feststellung das bezeichnete technische Mittel einsetzen" f.toolProposedForConsumersEnvironment,
    premise noncooperationId "Mittel stellt den geringsten verfügbaren Eingriff für den Verbraucher dar" f.legallyLeastIntrusiveAvailableMeans]

structure PresumptionFacts where
  showing : Record DefectShowing := {}
  oneYearFromIndividualProvision : Option Boundary := none
  technicalInformation : Record PrecontractInformation := {}
  cooperationInformation : Record PrecontractInformation := {}
  incompatibility : Record TechnicalEnvironment := {}
  cooperation : Record CooperationOpportunity := {}
  contraryProofAccepted : Evidence := .unknown
  deriving Repr

inductive PresumptionPath where
  | individual | continuous
  deriving BEq, Repr

def PresumptionPath.source : PresumptionPath → String
  | .individual => presumptionPointId
  | .continuous => presumptionPeriodId

def PresumptionFacts.individualWindow (f : PresumptionFacts) (r : ProvisionReference) (c : CaseContext)
    (showing : DefectShowing) (cutoff : Tick) : Guard :=
  match c.quality.mode, r.time c with
  | .atPoint _, some start => .all [r.verified c cutoff,
      .check "Abweichung zeigt sich bei oder nach der einzelnen Bereitstellung" (start ≤ showing.event.event.atTime),
      .deny (optionalElapsed f.oneYearFromIndividualProvision c.defect.unit start showing.event.event.atTime
        .oneYear presumptionPointId "Jahresgrenze ab dieser Bereitstellung")]
  | .continuous .., _ => .bottom
  | _, _ => unresolved presumptionPointId "Zeitbezug einer einzelnen rechtlich maßgeblichen Bereitstellung"

def PresumptionFacts.continuousWindow (r : ProvisionReference) (c : CaseContext)
    (showing : DefectShowing) (cutoff : Tick) : Guard :=
  match c.quality.mode, r.time c with
  | .continuous period _, some start => .all [r.verified c cutoff,
      .check "Abweichung zeigt sich während der tatsächlich begonnenen dauerhaften Bereitstellung"
        (start ≤ showing.event.event.atTime && period.contains showing.event.event.atTime)]
  | .atPoint _, _ => .bottom
  | _, _ => unresolved presumptionPeriodId "Dauerhafte Bereitstellung und Zeitraum ihres bisherigen Verlaufs"

def PresumptionFacts.notice (f : PresumptionFacts) (c : CaseContext) (topic : NoticeTopic) (cutoff : Tick) : Guard :=
  let reports := match topic with
    | .technicalRequirements => f.technicalInformation
    | .dutyToCooperate => f.cooperationInformation
  reports.guard "Einschlägige vorvertragliche Unterrichtung des Verbrauchers" [topic.source]
    (fun entry => entry.qualifies c topic cutoff)

def PresumptionFacts.technicalException (f : PresumptionFacts) (c : CaseContext) (rightFrom rightThrough cutoff : Tick) : Guard :=
  .all [f.notice c .technicalRequirements cutoff,
    f.incompatibility.guard "Einschlägige technische Inkompatibilität" [incompatibleEnvironmentId]
      (fun entry => entry.qualifies c rightFrom rightThrough cutoff)]

def PresumptionFacts.cooperationException (f : PresumptionFacts) (c : CaseContext) (rightFrom rightThrough cutoff : Tick) : Guard :=
  .all [f.notice c .dutyToCooperate cutoff,
    f.cooperation.guard "Einschlägige unterlassene Mitwirkung" [noncooperationId]
      (fun entry => entry.qualifies c rightFrom rightThrough cutoff)]

def PresumptionFacts.positionForShowing (f : PresumptionFacts) (r : ProvisionReference) (c : CaseContext)
    (path : PresumptionPath) (showing : DefectShowing) (cutoff : Tick) : Guard :=
  let window := match path with
    | .individual => f.individualWindow r c showing cutoff
    | .continuous => continuousWindow r c showing cutoff
  .all [showing.shown c cutoff path.source, window,
    match r.time c with
    | some start =>
      let latest := if path == .individual then start else showing.event.event.atTime
      .deny (.any [f.technicalException c start latest cutoff, f.cooperationException c start latest cutoff])
    | none => unresolved path.source "Zeitlicher Umfang der Vermutung und der möglichen Ausnahme"]

def PresumptionFacts.position (f : PresumptionFacts) (r : ProvisionReference) (c : CaseContext)
    (path : PresumptionPath) (cutoff : Tick) : Guard :=
  f.showing.guard "Beleg einer rechtzeitigen tatsächlichen Abweichung" [path.source]
    (fun showing => f.positionForShowing r c path showing cutoff)

inductive DefectBasis where
  | qualityAssessment (decisionConcernsThisSpecificDefect : Evidence)
  | separatelyEstablished (evidenceForSpecificMatureDefect : Evidence)
  | proceduralPresumption (path : PresumptionPath) (usedInThisProceedingForThisRequirement : Evidence)
  | unknown
  deriving Repr

inductive UpdateLiability where
  | assessedForThisDefect (exceptionApplies : Evidence)
  | fromQuality (sameParticularDefect : Evidence)
  | unknown
  deriving Repr

def UpdateLiability.excludes (f : UpdateLiability) (c : CaseContext) (cutoff : Tick) : Guard :=
  match f with
  | .assessedForThisDefect applies => premise cureRightId "Haftung für genau diesen Mangel ist rechtlich nach § 327f Absatz 2 ausgeschlossen" applies
  | .fromQuality same => .all [premise cureRightId "Die Prüfung der Nichtinstallation betrifft genau diesen Mangel" same,
      (c.atTime cutoff).updateLiabilityException]
  | .unknown => unresolved cureRightId "Einschlägiger Haftungsausschluss wegen Nichtinstallation für diesen Mangel"

structure DefectEvidence where
  basis : DefectBasis := .unknown
  checkedEvent : RelatedAct
  stillLegallyRelevant : Evidence := .unknown
  updateLiability : UpdateLiability := .unknown
  deriving Repr

def DefectEvidence.established (f : DefectEvidence) (c : CaseContext) (ref : ProvisionReference)
    (proof : PresumptionFacts) (cutoff : Tick) : Guard :=
  .all [f.checkedEvent.by c.defect cutoff cureRightId "Sachverhaltsprüfung des konkret geltend gemachten Mangels",
    premise cureRightId "Der konkret geprüfte Mangel trägt am fraglichen Zeitpunkt noch eine Mängelposition" f.stillLegallyRelevant,
    match f.basis with
    | .qualityAssessment matched => .all [premise cureRightId "Die ausgeführte Konformitätsprüfung bezieht sich auf genau diesen Mangel" matched,
        match c.defect.kind with
        | .legalRights => (c.atTime cutoff).legalDefect
        | .product | .statutoryUpdateFailure => (c.atTime cutoff).productDefect]
    | .separatelyEstablished proof => premise cureRightId "Rechtlich erheblicher Produkt- oder Rechtsmangel im geprüften Zeitraum ist separat festgestellt" proof
    | .proceduralPresumption path considered => .all [proof.position ref c path cutoff,
        absent path.source "Gerichtsfester Gegenbeweis hat diese konkrete Vermutung widerlegt" proof.contraryProofAccepted,
        premise path.source "Vermutung trägt in dieser Verfahrenslage das zeitliche Vorliegen gerade des rechtlich qualifizierten Mangels" considered]
    | .unknown => unresolved cureRightId "Tragfähiger Befund zum konkreten Mangel"]

structure CureAlternative where
  name : String
  physicallyPossible : Evidence := .unknown
  legallyPossible : Evidence := .unknown
  proportionateCosts : Evidence := .unknown
  valueIfConformingConsidered : Evidence := .unknown
  importanceOfDefectConsidered : Evidence := .unknown
  deriving Repr

def CureAlternative.possible (f : CureAlternative) : Guard :=
  .all [.check "Möglichkeit zur Herstellung des vertragsgemäßen Zustands ist eindeutig bezeichnet" !f.name.isEmpty,
    premise impossibleId s!"Nacherfüllung durch {f.name} ist tatsächlich möglich" f.physicallyPossible,
    premise impossibleId s!"Nacherfüllung durch {f.name} ist rechtlich möglich" f.legallyPossible]

def CureAlternative.costFactors (f : CureAlternative) : Guard :=
  .all [premise factorsId s!"Wert des mangelfreien Digitalprodukts wurde für {f.name} berücksichtigt" f.valueIfConformingConsidered,
    premise factorsId s!"Bedeutung des konkreten Mangels wurde für {f.name} berücksichtigt" f.importanceOfDefectConsidered]

def CureAlternative.costDisproportionate (f : CureAlternative) : Guard :=
  .all [f.costFactors, absent unreasonableCostId s!"Kosten der möglichen Nacherfüllung durch {f.name} sind verhältnismäßig"
      f.proportionateCosts]

structure CureOptions where
  availableAlternatives : List CureAlternative := []
  allRelevantAlternativesDetermined : Evidence := .unknown
  deriving Repr

def CureOptions.complete (f : CureOptions) : Guard :=
  premise impossibleId "Alle für den konkreten Mangel rechtlich in Betracht kommenden Nacherfüllungsmöglichkeiten sind bestimmt"
    (if f.allRelevantAlternativesDetermined == .no then .unknown else f.allRelevantAlternativesDetermined)

def CureOptions.impossible (f : CureOptions) : Guard :=
  .all [f.complete, .deny (.any (f.availableAlternatives.map CureAlternative.possible))]

def CureOptions.onlyDisproportionateCost (f : CureOptions) : Guard :=
  .all [f.complete, .any (f.availableAlternatives.map CureAlternative.possible),
    .all (f.availableAlternatives.map (fun option => .any [.deny option.possible, .all [option.possible, option.costDisproportionate]]))]

def CureOptions.excluded (f : CureOptions) : Guard := .any [f.impossible, f.onlyDisproportionateCost]

structure DefectNotice where
  notice : ConsumerNotice
  defect : String
  informsOfConcreteDeficiency : Evidence := .unknown
  requiresRestorationOfConformity : Evidence := .unknown
  deriving Repr

def DefectNotice.received (f : DefectNotice) (c : CaseContext) (cutoff : Tick) (source : String) : Guard :=
  .all [.check "Verbrauchererklärung nennt den konkret geprüften Mangel" (f.defect == c.defect.label),
    f.notice.received c.quality.context c.quality.duty cutoff source]

def DefectNotice.informs (f : DefectNotice) (c : CaseContext) (cutoff : Tick) : Guard :=
  .all [f.received c cutoff cureTimeId,
    premise cureTimeId "Unternehmer erhielt ausreichend konkrete Information über diesen Mangel" f.informsOfConcreteDeficiency]

def DefectNotice.demands (f : DefectNotice) (c : CaseContext) (cutoff : Tick) : Guard :=
  .all [f.received c cutoff cureWorkId,
    premise cureWorkId "Verbraucher verlangt ausdrücklich oder nach Inhalt der Erklärung Herstellung des vertragsgemäßen Zustands"
      f.requiresRestorationOfConformity]

structure CureCompletion where
  action : RelatedAct
  conformingStateRestored : Evidence := .unknown
  restorationAttributableToTrader : Evidence := .unknown
  withoutSubstantialInconvenience : Evidence := .unknown
  requiredExpensesBorneByTrader : Evidence := .unknown
  deriving Repr

def CureCompletion.qualifies (f : CureCompletion) (c : CaseContext) (informed demand cutoff : Tick) : Guard :=
  .all [f.action.by c.defect cutoff cureWorkId "Nacherfüllungsleistung des Unternehmers",
    .check "Erledigung folgt auf die konkret zugeordnete Information und das Verlangen"
      (informed ≤ f.action.event.atTime && demand ≤ f.action.event.atTime),
    premise cureWorkId "In der bezeichneten Sache wurde der vertragsgemäße Zustand hergestellt" f.conformingStateRestored,
    premise cureWorkId "Herstellung ist dem vertraglich gebundenen Unternehmer als Nacherfüllung zuzurechnen" f.restorationAttributableToTrader,
    premise inconvenienceId "Nacherfüllung erfolgte ohne erhebliche Unannehmlichkeiten für den Verbraucher" f.withoutSubstantialInconvenience,
    premise cureWorkId "Unternehmer trägt die erforderlichen Nacherfüllungsaufwendungen" f.requiredExpensesBorneByTrader]

structure CureMisconduct where
  event : RelatedAct
  majorInconvenienceForConsumer : Evidence := .unknown
  necessaryCostsPassedToConsumer : Evidence := .unknown
  failureAlreadyLegallyEstablished : Evidence := .unknown
  deriving Repr

def CureMisconduct.qualifies (m : CureMisconduct) (c : CaseContext) (demandedAt cutoff : Tick) : Guard :=
  .all [m.event.by c.defect cutoff nonperformanceExitId "Einschlägiges Verhalten bei der Nacherfüllung",
    .check "Nacherfüllungsverhalten ist nach oder bei Zugang des Verlangens einzuordnen" (demandedAt ≤ m.event.event.atTime),
    .any [premise inconvenienceId "Erhebliche Unannehmlichkeiten für den Verbraucher sind konkret belegt" m.majorInconvenienceForConsumer,
      premise cureWorkId "Unternehmer hat erforderliche Nacherfüllungskosten auf den Verbraucher verlagert" m.necessaryCostsPassedToConsumer],
    premise nonperformanceExitId "Im konkreten Ablauf ist diese Nacherfüllung bereits als nicht vertragsgemäß zu werten"
      m.failureAlreadyLegallyEstablished]

structure CureFacts where
  options : CureOptions := {}
  information : Record DefectNotice := {}
  request : Record DefectNotice := {}
  legalBoundary : Option Boundary := none
  completion : Record CureCompletion := {}
  improperConduct : Record CureMisconduct := {}
  deriving Repr

def CureFacts.informed (f : CureFacts) (c : CaseContext) (cutoff : Tick) : Guard :=
  let qualifies := fun notice => DefectNotice.informs notice c cutoff
  .any [f.information.guard "Rechtlich einschlägige Mangelinformation" [cureTimeId] qualifies,
    f.request.guard "Mangelinformation im Nacherfüllungsverlangen" [cureTimeId] qualifies]

def CureFacts.firstInformation (f : CureFacts) (c : CaseContext) (cutoff : Tick) (test : DefectNotice → Guard) : Guard :=
  let reports := [f.information.selected, f.request.selected].filterMap id
  let candidates := reports.filter (fun notice => (notice.informs c cutoff).established)
  let knownFirst := candidates.foldl (fun (previous : Option DefectNotice) notice =>
    match previous with
    | none => some notice
    | some earlier => some (if earlier.notice.event.atTime ≤ notice.notice.event.atTime then earlier else notice)) none
  let information := f.informed c cutoff
  if information.established false then information
  else if f.information.closed == .yes && f.request.closed == .yes then
    match knownFirst with
    | some primary =>
      if reports.any (fun earlier => earlier.notice.event.atTime < primary.notice.event.atTime &&
          !(earlier.informs c cutoff).established false) then
        unresolved cureTimeId "Rechtliche Eignung einer möglicherweise früheren Mangelinformation"
      else .all [primary.informs c cutoff, test primary]
    | none => unresolved cureTimeId "Rechtlich maßgebliche früheste Information über den Mangel"
  else unresolved cureTimeId "Weitere frühere Mitteilungen des konkreten Mangels sind noch nicht vollständig geprüft"

def CureFacts.requested (f : CureFacts) (c : CaseContext) (cutoff : Tick) : Guard :=
  f.request.guard "Wirksames Verlangen nach Nacherfüllung" [cureWorkId] (fun notice => notice.demands c cutoff)

def CureFacts.periodElapsed (f : CureFacts) (c : CaseContext) (cutoff : Tick) : Guard :=
  f.firstInformation c cutoff (fun info =>
    optionalElapsed f.legalBoundary c.defect.unit info.notice.event.atTime cutoff .reasonableCure cureTimeId
      "Angemessene Nacherfüllungsfrist ab Mangelinformation")

def CureFacts.inTimeCompletion (f : CureFacts) (c : CaseContext) (cutoff : Tick) : Guard :=
  f.firstInformation c cutoff (fun info =>
    f.request.guard "Wirksames Nacherfüllungsverlangen" [cureWorkId] (fun demand =>
        .all [demand.demands c cutoff,
          match f.legalBoundary with
          | some boundary => .all [boundary.qualified c.defect.unit info.notice.event.atTime .reasonableCure cureTimeId
                "Angemessene Nacherfüllungsfrist ab Mangelinformation",
              f.completion.guard "Ordnungsgemäße Nacherfüllung innerhalb dieser Frist" [cureWorkId, cureTimeId, inconvenienceId] (fun completed =>
                .all [completed.qualifies c info.notice.event.atTime demand.notice.event.atTime cutoff,
                  .check "Nacherfüllung erfolgte vor der ersten ausgeschlossenen Zeitmarke" (completed.action.event.atTime < boundary.endsBefore)])]
          | none => unresolved cureTimeId "Angemessene Nacherfüllungsfrist für diesen Mangel"]))

def CureFacts.stateRestored (f : CureFacts) (c : CaseContext) (cutoff : Tick) : Guard :=
  f.completion.guard "Herstellung des vertragsgemäßen Zustands für den noch geltend gemachten Mangel" [cureWorkId]
    (fun report => .all [report.action.by c.defect cutoff cureWorkId "Nacherfüllungsvorgang für diesen Mangel",
      premise cureWorkId "Vertragsgemäßer Zustand ist durch den Unternehmer hergestellt" report.conformingStateRestored,
      premise cureWorkId "Herstellung des vertragsgemäßen Zustands ist dem Unternehmer zuzurechnen" report.restorationAttributableToTrader])

def CureFacts.nonperformance (f : CureFacts) (c : CaseContext) (cutoff : Tick) : Guard :=
  .all [.deny f.options.excluded, f.requested c cutoff,
    .any [.all [f.periodElapsed c cutoff, .deny (f.inTimeCompletion c cutoff)],
      f.request.guard "Rechtlich maßgebliches Nacherfüllungsverlangen" [cureWorkId]
        (fun request => .all [request.demands c cutoff,
          f.improperConduct.guard "Nicht ordnungsgemäße Nacherfüllung im konkreten Ablauf" [nonperformanceExitId]
            (fun conduct => conduct.qualifies c request.notice.event.atTime cutoff)])]]

structure PostAttemptDefect where
  attempt : RelatedAct
  qualifiesAsCureAttempt : Evidence := .unknown
  laterDefect : DefectShowing
  deriving Repr

def PostAttemptDefect.qualifies (f : PostAttemptDefect) (c : CaseContext) (cutoff : Tick) : Guard :=
  .all [f.attempt.unitBy c.defect.unit cutoff failedAttemptId "Nacherfüllungsversuch des Unternehmers",
    .check "Die von diesem Versuch betroffene ursprüngliche Beanstandung ist bezeichnet" !f.attempt.specificDefect.isEmpty,
    premise failedAttemptId "Unternehmer hat im konkreten Vertrag eine rechtlich erhebliche Nacherfüllung versucht" f.qualifiesAsCureAttempt,
    f.laterDefect.shown c cutoff failedAttemptId,
    .check "Der gleiche oder ein anderer rechtlich erheblicher Mangel zeigt sich nach dem Nacherfüllungsversuch"
      (f.attempt.event.atTime < f.laterDefect.event.event.atTime)]

structure TraderCurePosition where
  event : RelatedAct
  qualifiesLegally : Evidence := .unknown
  deriving Repr

def TraderCurePosition.guard (p : TraderCurePosition) (c : CaseContext) (cutoff : Tick) (source label : String) : Guard :=
  .all [p.event.by c.defect cutoff source label,
    premise source label p.qualifiesLegally]

structure DefectSeverity where
  severeEnoughForImmediateEnding : Evidence := .unknown
  legallyMinor : Evidence := .unknown
  deriving Repr

def DefectSeverity.immediate (f : DefectSeverity) : Guard :=
  if f.severeEnoughForImmediateEnding == .yes && f.legallyMinor == .yes then
    premise severeDefectId "Erhebliche und unerhebliche Einordnung desselben Mangels stehen im Widerspruch" .disputed
  else if f.legallyMinor == .yes && f.severeEnoughForImmediateEnding == .unknown then
    .check "Als unerheblich beurteilter Mangel rechtfertigt keine sofortige Beendigung wegen besonderer Schwere" false
  else premise severeDefectId "Dieser Mangel rechtfertigt nach Interessenabwägung eine sofortige Beendigung" f.severeEnoughForImmediateEnding

def DefectSeverity.minor (f : DefectSeverity) : Guard :=
  if f.severeEnoughForImmediateEnding == .yes && f.legallyMinor == .yes then
    premise minorBarId "Unvereinbare Einordnungen der Schwere dieses Mangels" .disputed
  else if f.severeEnoughForImmediateEnding == .yes && f.legallyMinor == .unknown then
    .check "Ein die sofortige Beendigung rechtfertigender schwerer Mangel ist erheblich" false
  else premise minorBarId "Dieser festgestellte Mangel ist rechtlich unerheblich" f.legallyMinor

structure TerminationGrounds where
  afterAttempt : Record PostAttemptDefect := {}
  severity : DefectSeverity := {}
  refusal : Record TraderCurePosition := {}
  obviousFutureFailure : Record TraderCurePosition := {}
  deriving Repr

inductive EndingPath where
  | excludedCure | improperCure | failedAttempt | severeDefect | refusedCure | obviousFailure
  deriving BEq, Repr

def EndingPath.source : EndingPath → String
  | .excludedCure => exclusionExitId | .improperCure => nonperformanceExitId | .failedAttempt => failedAttemptId
  | .severeDefect => severeDefectId | .refusedCure => refusedExitId | .obviousFailure => obviousExitId

def EndingPath.id : EndingPath → String
  | .excludedCure => "excluded-cure" | .improperCure => "improper-cure" | .failedAttempt => "defect-after-cure-attempt"
  | .severeDefect => "severe-defect" | .refusedCure => "refused-cure" | .obviousFailure => "obvious-future-cure-failure"

def EndingPath.reason (path : EndingPath) (grounds : TerminationGrounds) (cure : CureFacts) (c : CaseContext) (cutoff : Tick) : Guard :=
  match path with
  | .excludedCure => cure.options.excluded
  | .improperCure => cure.nonperformance c cutoff
  | .failedAttempt => grounds.afterAttempt.guard "Fortbestehender oder anderer Mangel nach Nacherfüllungsversuch" [failedAttemptId]
      (fun evidence => evidence.qualifies c cutoff)
  | .severeDefect => grounds.severity.immediate
  | .refusedCure => grounds.refusal.guard "Verweigerung der gesetzlich ordnungsgemäßen Nacherfüllung" [refusedExitId]
      (fun position => position.guard c cutoff refusedExitId "Unternehmer hat Nacherfüllung unter den Bedingungen des § 327l Absatz 1 Satz 2 verweigert")
  | .obviousFailure => grounds.obviousFutureFailure.guard "Offensichtlich ausbleibende ordnungsgemäße Nacherfüllung" [obviousExitId]
      (fun position => position.guard c cutoff obviousExitId "Nach den Umständen ist offensichtlich, dass der Unternehmer nicht ordnungsgemäß nacherfüllen wird")

def paths : List EndingPath := [.excludedCure, .improperCure, .failedAttempt, .severeDefect, .refusedCure, .obviousFailure]

inductive EndingExtent where
  | digitalComponent | wholeBundle | wholeLinkedContract
  deriving BEq, Repr

structure DefectTermination where
  declaration : TerminationDeclaration
  extent : EndingExtent
  specificDefect : String
  deriving Repr

inductive CompensationExtent where
  | affected | whole
  deriving BEq, Repr

structure CompensationRequest where
  notice : ConsumerNotice
  extent : CompensationExtent
  specificDefect : String
  actualDemandForDamagesInstead : Evidence := .unknown
  deriving Repr

structure CompensationFacts where
  breach : Record RelatedAct := {}
  traderResponsible : Evidence := .unknown
  loss : Loss := {}
  lossArisesFromThisDeficiency : Evidence := .unknown
  expense : Option Expense := none
  expenseRelatesToThisDefect : Evidence := .unknown
  claimed : Record CompensationRequest := {}
  previousPerformanceSubjectToRestitution : Evidence := .unknown
  deriving Repr

def CompensationFacts.responsibleBreach (f : CompensationFacts) (c : CaseContext) (cutoff : Tick) : Guard :=
  .all [f.breach.guard "Maßgebliche Verletzung gerade der geprüften Pflicht" [replacementId]
      (fun event => .all [event.by c.defect cutoff replacementId "Pflichtverletzung des Unternehmers",
        .check "Bezeichnete Pflichtverletzung liegt bei oder nach Vertragsschluss" (c.quality.context.contract.atTime ≤ event.event.atTime)]),
    premise replacementId "Unternehmer hat diese Pflichtverletzung zu vertreten" f.traderResponsible]

def CompensationFacts.lossFor (f : CompensationFacts) (c : CaseContext) (kind : LossKind) (cutoff : Tick) : Guard :=
  .all [f.loss.category kind "aus demselben Mangel" damageRightId,
    f.loss.occurs cutoff,
    premise damageRightId "Der konkrete Schaden ist gerade dieser mangelhaften Bereitstellung oder Nacherfüllung zugeordnet" f.lossArisesFromThisDeficiency,
    f.breach.guard "Zeitlich vorausgegangene Pflichtverletzung für den Schaden" [replacementId]
      (fun event => .all [event.by c.defect cutoff replacementId "Bezeichnete Pflichtverletzung",
        match f.loss.observedAt with
        | some occurred => .check "Dieser kausale Schaden ist bei oder nach der konkreten Pflichtverletzung eingetreten" (event.event.atTime ≤ occurred)
        | none => unresolved damageRightId "Schadenszeitpunkt und konkrete Pflichtverletzung"]) ]

structure Facts where
  ctx : CaseContext
  defect : DefectEvidence
  limitation : LimitationFacts := {}
  presumption : PresumptionFacts := {}
  cure : CureFacts := {}
  grounds : TerminationGrounds := {}
  compensation : CompensationFacts := {}
  termination : Record DefectTermination := {}
  priorReductionPrecludesTermination : Evidence := .unknown
  deriving Repr

def Facts.now (f : Facts) : Tick := f.ctx.quality.context.asOf

def Facts.defectGroundAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.ctx.scope, .check "Geprüfter Zeitpunkt liegt spätestens bei der Bewertung" (cutoff ≤ f.now),
    f.defect.established f.ctx f.limitation.periods.provision f.presumption cutoff,
    .deny (f.defect.updateLiability.excludes f.ctx cutoff)]

def Facts.cureClaimAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.defectGroundAt cutoff, .deny f.cure.options.excluded]

def Facts.outstandingCureClaimAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.cureClaimAt cutoff, .deny (f.cure.stateRestored f.ctx cutoff)]

def Facts.performCureDutyAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.cureClaimAt cutoff, f.cure.requested f.ctx cutoff]

def Facts.pathSupportedAt (f : Facts) (path : EndingPath) (cutoff : Tick) : Guard :=
  .all [f.defectGroundAt cutoff, path.reason f.grounds f.cure f.ctx cutoff]

def Facts.secondStageAt (f : Facts) (cutoff : Tick) : Guard :=
  .any (paths.map (fun path => f.pathSupportedAt path cutoff))

def Facts.onlyPersonalData (f : Facts) : Guard :=
  .all [f.ctx.quality.context.personalDataBasis,
    .deny f.ctx.quality.context.price.hasPrice,
    .assumed "Das Grundprofil verlangt nach der Gesetzesbegründung zu Absatz 2 bei einem Datenvertrag eine ausschließliche Datengegenleistung"
      true [dataExceptionId]]

def Facts.minorBar (f : Facts) : Guard := .all [f.grounds.severity.minor, .deny f.onlyPersonalData]

def Facts.terminationRightAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.secondStageAt cutoff, .deny f.minorBar,
    absent adjustmentRightsId "Eine wirksame frühere Minderung schließt in derselben Reichweite die Beendigung rechtlich aus"
      f.priorReductionPrecludesTermination,
    .deny (f.limitation.adjustmentDefense f.ctx .termination cutoff f.now)]

def Facts.priceReductionRightAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.secondStageAt cutoff, f.ctx.quality.context.price.hasPrice,
    .deny (f.limitation.adjustmentDefense f.ctx .priceReduction cutoff f.now)]

def Facts.endingPackageAt (f : Facts) (cutoff : Tick) : Guard :=
  let c := f.ctx.quality.context
  let package := c.bundle
  .all [f.terminationRightAt cutoff, package.qualifies c.product.id,
    premise packageExitId "Alle verbleibenden Bestandteile des bezeichneten Paketvertrags sind bestimmt" package.partsComplete,
    .all (package.otherParts.map fun part => absent packageExitId s!"Interesse an {part.id} bleibt ohne das mangelhafte Digitalprodukt erhalten"
      part.interestWithoutDigitalProduct),
    .deny (.any (package.otherParts.map DigitalProductScope.OtherPart.telecomGuard))]

structure LinkedEffect where
  thing : String
  product : String
  ordinaryUsePreventedByDefect : Evidence := .unknown
  deriving Repr

def LinkedEffect.qualifies (effect : LinkedEffect) (c : SupplyContext) : Guard :=
  match c.linked with
  | .linked thing => .all [c.linked.underThisContract c.product.id,
      .check "Bezeichnete Sache und Digitalprodukt stimmen mit der verbundenen Sache in demselben Vertrag überein"
        (effect.thing == thing.id && effect.product == c.product.id),
      .deny (c.linked.essentialGoods c.product.id),
      premise linkedExitId "Gerade der Mangel dieses Digitalprodukts verhindert die gewöhnliche Verwendung der Sache"
        effect.ordinaryUsePreventedByDefect]
  | .independent => .bottom
  | .unknown => unresolved linkedExitId "Vertrag über die Sache und ihre Verbindung zum mangelhaften Digitalprodukt"
  | .disputed => premise linkedExitId "Zuordnung der verbundenen Sache ist streitig" .disputed

structure EndingAssessment where
  facts : Facts
  linkedEffect : Option LinkedEffect := none
  deriving Repr

def EndingAssessment.linkedAt (f : EndingAssessment) (cutoff : Tick) : Guard :=
  .all [f.facts.terminationRightAt cutoff,
    match f.linkedEffect with
    | some affected => affected.qualifies f.facts.ctx.quality.context
    | none => unresolved linkedExitId "Gewöhnliche Verwendung dieser Sache ist aufgrund des Produktmangels ausgeschlossen"]

def EndingAssessment.entitledAt (f : EndingAssessment) (extent : EndingExtent) (cutoff : Tick) : Guard :=
  match extent with
  | .digitalComponent => f.facts.terminationRightAt cutoff
  | .wholeBundle => f.facts.endingPackageAt cutoff
  | .wholeLinkedContract => f.linkedAt cutoff

def EndingAssessment.effective (f : EndingAssessment) : Guard :=
  let c := f.facts.ctx
  f.facts.termination.guard "Wirksame Beendigungserklärung zum bezeichneten Umfang" [adjustmentRightsId]
    (fun action =>
      let declaration := action.declaration
      let event := declaration.notice.event
      .all [.check "Beendigungserklärung betrifft genau den geprüften Mangel und Wirkungsumfang" (action.specificDefect == c.defect.label),
        declaration.notice.received c.quality.context c.quality.duty f.facts.now adjustmentRightsId,
        f.entitledAt action.extent event.atTime,
        premise adjustmentRightsId "Erklärung bringt den Beendigungsentschluss zum geprüften Umfang zum Ausdruck"
          declaration.expressesDecisionToTerminate,
        premise adjustmentRightsId "Beteiligung aller im bezeichneten Fall gemäß § 327o Absatz 1 in Verbindung mit § 351 erforderlichen Personen ist gewahrt"
          declaration.requiredParticipantsCovered])

def EndingAssessment.stillAvailable (f : EndingAssessment) (extent : EndingExtent) : Guard :=
  .all [f.entitledAt extent f.facts.now, .deny f.effective]

def Facts.seEligibilityAt (f : Facts) (extent : CompensationExtent) (cutoff : Tick) : Guard :=
  .all [f.secondStageAt cutoff, f.compensation.responsibleBreach f.ctx cutoff,
    match extent with
    | .affected => .top
    | .whole => .deny f.grounds.severity.minor]

def Facts.consequentialDamagesAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.defectGroundAt cutoff, f.compensation.responsibleBreach f.ctx cutoff,
    f.compensation.lossFor f.ctx .alongside cutoff,
    .deny (f.limitation.claimDefense f.ctx .damagesAlongside cutoff)]

def Facts.replacementDamagesAt (f : Facts) (extent : CompensationExtent) (cutoff : Tick) : Guard :=
  .all [f.seEligibilityAt extent cutoff, f.compensation.lossFor f.ctx .inLieu cutoff,
    .deny (f.limitation.claimDefense f.ctx .damagesInstead cutoff)]

def Facts.expensesAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.seEligibilityAt .affected cutoff,
    .deny (f.limitation.claimDefense f.ctx .expenses cutoff),
    premise damageRightId "Vergebliche Aufwendung bezieht sich auf den bezeichneten Mangel und Leistungsumfang" f.compensation.expenseRelatesToThisDefect,
    match f.compensation.expense with
    | some outlay => .all [outlay.reliance, outlay.purpose]
    | none => unresolved damageRightId "Aufwendung und ihr Zweck sind bestimmt"]

def Facts.validDamagesDemanded (f : Facts) (extent : CompensationExtent) : Guard :=
  let c := f.ctx
  f.compensation.claimed.guard "Wirksames Verlangen nach Schadensersatz statt der Leistung" [excludesPerformanceId]
    (fun demand => .all [.check "Verlangen betrifft denselben Mangel und den konkret ausgewerteten Umfang"
          (demand.specificDefect == c.defect.label && demand.extent == extent),
      demand.notice.received c.quality.context c.quality.duty f.now excludesPerformanceId,
      premise excludesPerformanceId "Verbrauchererklärung verlangt Schadensersatz statt Leistung und bezeichnet ihren Umfang" demand.actualDemandForDamagesInstead,
      f.replacementDamagesAt extent demand.notice.event.atTime])

def Facts.restitutionInPlaceOfWholePerformance (f : Facts) : Guard :=
  .all [f.validDamagesDemanded .whole,
    premise wholeRestitutionId "Unternehmer hat die nach §§ 327o und 327p betroffene frühere Leistung erbracht"
      f.compensation.previousPerformanceSubjectToRestitution]

inductive PresumptionException where
  | incompatible | noCooperation
  deriving Repr

def Facts.presumptionException (f : Facts) (kind : PresumptionException) : Guard :=
  let c := f.ctx
  let ref := f.limitation.periods.provision
  let source := match kind with | .incompatible => incompatibleEnvironmentId | .noCooperation => noncooperationId
  f.presumption.showing.guard "Zeitlich einschlägiger Beleg der Abweichung zur Ausnahmeregelung" [source] (fun showing =>
    let region := match c.quality.mode with
      | .atPoint _ => f.presumption.individualWindow ref c showing f.now
      | .continuous .. => PresumptionFacts.continuousWindow ref c showing f.now
      | _ => unresolved source "Bereitstellungsmodalität für den maßgeblichen Zeitbezug"
    .all [showing.shown c f.now source, region,
      match ref.time c with
      | some start =>
        let last := match c.quality.mode with | .continuous .. => showing.event.event.atTime | _ => start
        match kind with
        | .incompatible => f.presumption.technicalException c start last f.now
        | .noCooperation => f.presumption.cooperationException c start last f.now
      | none => unresolved source "Bezugszeit für die technische oder mitwirkungsbezogene Ausnahme"])

private def makeBranch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, guard, none⟩

def Facts.limitationRules (f : Facts) : List (Branch String) :=
  let subject := f.ctx.defect.label
  let periods := f.limitation.periods
  let scope := f.ctx.scope
  let now := f.now
  let provision := periods.provision.verified f.ctx now
  [makeBranch subject "two-year-limit-reached" [twoYearId] "Die zweijährige Grundfrist ab der einschlägigen Bereitstellung ist erreicht. Gesetzliche Mindestabläufe werden zusätzlich geprüft"
      (.all [scope, periods.baseElapsed f.ctx now]),
   { makeBranch subject "limitation-begins-at-provision" [startId] "Die Verjährung beginnt mit der rechtlich bestimmten Bereitstellung"
      (.all [scope, provision]) with eventAt := if provision.established then periods.provision.time f.ctx else none },
   makeBranch subject "continuous-floor-reached" [continuousFloorId] "Seit dem maßgeblichen Ende der dauerhaften Bereitstellung ist die zwölfmonatige Mindestgrenze erreicht"
      (.all [scope, f.ctx.quality.mode.continuousAgreed f.ctx.quality.context, periods.continuousFloorElapsed f.ctx now]),
   makeBranch subject "update-floor-reached" [updateFloorId] "Seit dem rechtlich bestimmten Ende des Aktualisierungszeitraums für diese verletzte Pflicht ist die zwölfmonatige Mindestgrenze erreicht"
      (.all [scope, .check "Anspruch beruht auf einer Verletzung der gesetzlichen Aktualisierungspflicht" (f.ctx.defect.kind == .statutoryUpdateFailure),
        periods.updateFloorElapsed f.ctx now]),
   makeBranch subject "appearance-floor-applies" [appearanceFloorId] "Ein innerhalb der vorläufigen Verjährungsfrist erstmals aufgetretener Mangel löst eine viermonatige Mindestfrist aus"
      (.all [scope, periods.firstShowing.guard "Erstmals vor vorläufigem Ablauf gezeigter Mangel" [appearanceFloorId]
        (fun showing => periods.firstShowingDuringPreliminaryPeriod f.ctx showing now)]),
   makeBranch subject "defect-claims-limitation-elapsed" [twoYearId, continuousFloorId, updateFloorId, appearanceFloorId]
      "Die Frist der geprüften Ansprüche ist einschließlich sämtlicher einschlägiger Mindestabläufe erreicht. Einrede und Gestaltungsrechte sind eigene Folgen"
      (.all [scope, periods.elapsed f.ctx now]),
   makeBranch subject "termination-barred-by-corresponding-limitation" [adjustmentLimitationId]
      "Gegen die Beendigung dieses Mangelfalls greift unter den konkret ausgewerteten Voraussetzungen die Einrede entsprechend § 218"
      (.all [f.secondStageAt now, f.limitation.adjustmentDefense f.ctx .termination now now]),
   makeBranch subject "price-reduction-barred-by-corresponding-limitation" [adjustmentLimitationId]
      "Gegen die Minderung dieses Mangelfalls greift unter den konkret ausgewerteten Voraussetzungen die Einrede entsprechend § 218"
      (.all [f.secondStageAt now, f.ctx.quality.context.price.hasPrice, f.limitation.adjustmentDefense f.ctx .priceReduction now now])]

def Facts.presumptionRules (f : Facts) : List (Branch String) :=
  let subject := f.ctx.defect.label
  let scope := f.ctx.scope
  let ref := f.limitation.periods.provision
  let applicable := fun path => Guard.all [scope, f.presumption.position ref f.ctx path f.now]
  let individual := applicable .individual
  let continuous := applicable .continuous
  [{ makeBranch subject "individual-provision-presumption" [presumptionPointId]
      "Das Vorliegen des Mangels bei dieser einzelnen Bereitstellung wird vermutet. Die Vermutung ist eine widerlegliche Beweisregel"
      individual with eventAt := if individual.established then ref.time f.ctx else none },
   { makeBranch subject "continuous-provision-presumption" [presumptionPeriodId]
      "Das Vorliegen des Mangels während der bisherigen Dauer dieser Bereitstellung wird vermutet"
      continuous with eventAt := if continuous.established then f.presumption.showing.selected.map (·.event.event.atTime) else none },
   makeBranch subject "presumption-rebutted" [presumptionPointId, presumptionPeriodId]
      "Ein gegenläufiger Nachweis hat die für den bezeichneten Mangel einschlägige Vermutung widerlegt"
      (.all [.any [individual, continuous], premise presumptionPointId "Gegenbeweis zu gerade diesem gesetzlichen Ausgangspunkt ist rechtlich anerkannt"
        f.presumption.contraryProofAccepted]),
   makeBranch subject "technical-exception-to-presumption" [incompatibleEnvironmentId, precontractTechnicalId]
      "Die Inkompatibilität der maßgeblichen Umgebung und der einschlägige vorvertragliche Hinweis sperren die Vermutung"
      (.all [scope, f.presumptionException .incompatible]),
   makeBranch subject "cooperation-exception-to-presumption" [noncooperationId, precontractCooperationId]
      "Unterbliebene notwendige und mögliche Mitwirkung sperrt die Vermutung nur mit geringstem Eingriff und einschlägigem vorvertraglichem Hinweis"
      (.all [scope, f.presumptionException .noCooperation]),
   makeBranch subject "clear-prior-information-about-technology" [precontractTechnicalId]
      "Unternehmer hat vor Vertragsschluss klar und verständlich über die konkreten technischen Anforderungen informiert"
      (.all [scope, f.presumption.notice f.ctx .technicalRequirements f.now]),
   makeBranch subject "clear-prior-information-about-cooperation" [precontractCooperationId]
      "Unternehmer hat vor Vertragsschluss klar und verständlich über die einschlägige Mitwirkungsobliegenheit informiert"
      (.all [scope, f.presumption.notice f.ctx .dutyToCooperate f.now])]

def Facts.currentCureClaim (f : Facts) (terminated : Guard) : Guard :=
  .all [f.outstandingCureClaimAt f.now, .deny terminated,
    .deny (.any [f.validDamagesDemanded .affected, f.validDamagesDemanded .whole])]

def Facts.cureRules (f : Facts) (terminated : Guard) : List (Branch String) :=
  let subject := f.ctx.defect.label
  let scope := f.defectGroundAt f.now
  let current := f.currentCureClaim terminated
  [makeBranch subject "cure-claim" [cureRightId] "Der Verbraucher hat einen Anspruch auf Herstellung des vertragsgemäßen Zustands"
    current,
   makeBranch subject "enforceable-cure-claim" [cureRightId, twoYearId]
    "Die geprüfte Verjährungseinrede steht dem bestehenden Nacherfüllungsanspruch nicht entgegen"
    (.all [current, .deny (f.limitation.claimDefense f.ctx .cure f.now)]),
   makeBranch subject "cure-demanded-restoration-and-expenses" [cureWorkId]
    "Auf das wirksame Verlangen muss der Unternehmer den vertragsgemäßen Zustand herstellen und die dafür erforderlichen Aufwendungen tragen"
    (f.performCureDutyAt f.now),
   makeBranch subject "reasonable-cure-time-after-information" [cureTimeId]
    "Die rechtlich angemessene Frist ab Information zum bezeichneten Mangel ist abgelaufen"
    (.all [f.performCureDutyAt f.now, f.cure.periodElapsed f.ctx f.now]),
   makeBranch subject "cure-without-major-inconvenience" [inconvenienceId]
    "Die erfolgte Nacherfüllung wahrt im geprüften Ablauf die Frist und erfolgte ohne erhebliche Unannehmlichkeiten"
    (.all [f.performCureDutyAt f.now, f.cure.inTimeCompletion f.ctx f.now]),
   makeBranch subject "cure-impossible" [impossibleId]
    "Die tatsächlichen und rechtlichen Möglichkeiten zur Herstellung des vertragsgemäßen Zustands sind ausgeschlossen"
    (.all [scope, f.cure.options.impossible]),
   makeBranch subject "cure-only-at-disproportionate-cost" [unreasonableCostId, factorsId]
    "Die rechtlich und tatsächlich möglichen Wege sind nach Prüfung von Wert und Mangelbedeutung nur mit unverhältnismäßigen Kosten umsetzbar"
    (.all [scope, f.cure.options.onlyDisproportionateCost]),
   makeBranch subject "sections-275-two-and-three-inapplicable" [no275Id]
    "Für diesen Nacherfüllungsanspruch regelt § 327l Absatz 2 die Ausschlussgründe. § 275 Absatz 2 und 3 sind nicht anwendbar"
    scope]

def EndingAssessment.endingRules (f : EndingAssessment) : List (Branch String) :=
  let base := f.facts
  let subject := base.ctx.defect.label
  let c := base.ctx.quality.context
  let now := base.now
  let effective := f.effective
  (paths.map fun path => makeBranch subject path.id [path.source] "Der bezeichnete Tatbestand eröffnet die zweite Stufe der Mängelrechte"
      (base.pathSupportedAt path now)) ++
  [makeBranch subject "minor-defect-bars-termination" [minorBarId]
      "Der unerhebliche Mangel sperrt die Beendigung im konkret geprüften Bereich"
      (.all [base.secondStageAt now, base.minorBar]),
   makeBranch subject "only-data-disapplies-minor-bar" [dataExceptionId]
      "Die Unerheblichkeitsschwelle sperrt den geprüften reinen Datenvertrag nicht"
      (.all [base.secondStageAt now, base.onlyPersonalData]),
   makeBranch subject "may-terminate-digital-component" [adjustmentRightsId, minorBarId, dataExceptionId]
      "Verbraucher kann den vom Mangel betroffenen digitalen Vertragsumfang beenden"
      (f.stillAvailable .digitalComponent),
   makeBranch subject "price-reduction-path-available" [adjustmentRightsId]
      "Für den Preisvertrag bleibt bei einem Tatbestand der zweiten Stufe der eigenständige Minderungsweg nach § 327n eröffnet"
      (.all [base.priceReductionRightAt now, .deny effective]),
   { makeBranch subject "effective-termination-for-defect" [adjustmentRightsId]
      "Die Beendigungserklärung wirkt im geprüften Umfang. Die nachgelagerten Erstattungs- und Nutzungsfolgen werden nach §§ 327o und 327p geprüft"
      effective with eventAt := if effective.established then base.termination.selected.map (·.declaration.notice.event.atTime) else none },
   makeBranch c.contract.id "may-terminate-entire-bundle" [packageExitId]
      "Verbraucher kann sich im geprüften Fall von allen Bestandteilen des Paketvertrags lösen"
      (f.stillAvailable .wholeBundle),
   makeBranch c.contract.id "telecom-service-bars-bundle-extension" [telecomBarId]
      "Ein anderer Paketbestandteil ist ein Telekommunikationsdienst nach § 3 Nummer 61 TKG. Die Erstreckung auf das Paket greift deshalb nicht"
      (.all [f.stillAvailable .digitalComponent, c.bundle.qualifies c.product.id,
        .any (c.bundle.otherParts.map DigitalProductScope.OtherPart.telecomGuard)]),
   makeBranch c.contract.id "may-terminate-complete-linked-contract" [linkedExitId]
      "Verbraucher kann sich wegen fehlender gewöhnlicher Verwendbarkeit von allen Teilen des Vertrags über die verbundene Sache lösen"
      (f.stillAvailable .wholeLinkedContract)]

def EndingAssessment.damageRules (f : EndingAssessment) : List (Branch String) :=
  let base := f.facts
  let subject := base.ctx.defect.label
  let now := base.now
  let alongside := base.consequentialDamagesAt now
  let instead := base.replacementDamagesAt .affected now
  let whole := base.replacementDamagesAt .whole now
  let demand := Guard.any [base.validDamagesDemanded .affected, base.validDamagesDemanded .whole]
  [makeBranch subject "damages-alongside-performance" [damageRightId]
      "Für den jeweils geprüften Mangelfolgeschaden sind die Voraussetzungen des § 280 Absatz 1 gestützt" alongside,
   makeBranch subject "damages-instead-of-affected-performance" [damageRightId, replacementId]
      "Schadensersatz statt der Leistung ist im betroffenen Umfang nach § 327m Absatz 3 Satz 1 gestützt" instead,
   makeBranch subject "damages-instead-of-entire-performance" [wholeMinorId]
      "Beim Schadensersatz statt der ganzen Leistung ist die Erheblichkeit des Mangels entsprechend § 281 Absatz 1 Satz 3 belegt" whole,
   makeBranch subject "futile-expenses-instead" [damageRightId]
      "Vergebliche Aufwendungen sind als Ersatzalternative zum Schadensersatz statt der Leistung im geprüften Umfang gestützt" (base.expensesAt now),
   { makeBranch subject "damages-demand-excludes-performance" [excludesPerformanceId]
      "Wirksames Verlangen nach Schadensersatz statt der Leistung schließt den Anspruch auf die Leistung im erklärten Umfang entsprechend § 281 Absatz 4 aus"
      demand with eventAt := if demand.established then base.compensation.claimed.selected.map (·.notice.event.atTime) else none },
   makeBranch subject "trader-restitution-after-entire-performance-demand" [wholeRestitutionId]
      "Bei wirksamem Ersatzverlangen statt der ganzen Leistung kann der Unternehmer die einschlägige erbrachte Leistung nach §§ 327o und 327p zurückfordern"
      base.restitutionInPlaceOfWholePerformance,
   makeBranch subject "damages-compatible-with-termination" [cumulativeId]
      "Wirksame Beendigung und ein selbständig belegter Schadensersatzanspruch können entsprechend § 325 zusammentreffen"
      (.all [f.effective, .any [alongside, instead, whole]])]

def EndingAssessment.rules (f : EndingAssessment) : List (Branch String) :=
  f.facts.limitationRules ++ f.facts.presumptionRules ++ f.facts.cureRules f.effective ++ f.endingRules ++ f.damageRules

def EndingAssessment.hasEffect (f : EndingAssessment) (id : String) : Bool :=
  f.rules.any fun branch => branch.id == id && branch.supported

def EndingAssessment.hasNegativeFinding (f : EndingAssessment) (id : String) : Bool :=
  f.rules.any fun branch => branch.id == id && branch.guard.established false

def EndingAssessment.hasOpenFinding (f : EndingAssessment) (id : String) : Bool :=
  f.rules.any fun branch => branch.id == id && !branch.supported && !branch.guard.established false

namespace Examples

private def noEvent : Record α := ⟨none, .yes⟩
private def recorded (value : α) : Record α := ⟨some value, .yes⟩
private def occurred (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
private def unit : UnitRef := ⟨"Vertrag-R", "Zeichendienst", "Monat-1", none⟩
private def particularDefect := "Exportfehler"
private def obligation : SupplyDuty := { ref := unit, specificallyOwed := .yes }
private def term (anchor ending : Tick) (kind : LegalIntervalKind) : Boundary := ⟨unit, anchor, ending, kind, .yes⟩
private def act (name : String) (time : Tick) : RelatedAct := ⟨occurred name time, unit, particularDefect, .yes⟩
private def otherAct (name : String) (time : Tick) : RelatedAct := ⟨occurred name time, { unit with item := "Monat-2" }, particularDefect, .yes⟩
private def notice (name : String) (time : Tick) : ConsumerNotice := ⟨occurred name time, unit, "Nora", "Studio-G", .yes⟩
private def baseContext : SupplyContext := {
  contract := {
    id := unit.contract, customer := "Nora", business := "Studio-G", atTime := 5, concluded := .yes,
    otherwiseEffective := .yes, customerStatus := .given .yes, businessStatus := .given .yes, normApplicable := .yes },
  asOf := 55, product := {
    id := unit.product, kind := .service { enablesCreation := .yes }, objectOfPromisedSupplyByTrader := .yes,
    carrier := .noPhysicalCarrier }, price := .monetary, transition := .contractFrom2022, linked := .independent,
  exceptions := {
    telecommunications := .notTelecom, treatmentUnder630a := .no, gambling := { gamblingService := .no },
    financialService := .no, software := { provisionOfSoftware := .no }, informationWithinReferencedIwg := .no } }
private def access : DigitalProductScope.Delivery := {
  event := occurred "Dienst rechtlich zugänglich" 10, ref := unit, attributedToTrader := .yes, recipient := .directlyTo "Nora",
  provided := .accessibleService .yes, quantity := .complete }
private def completeQuality : QualityFacts := {
  context := baseContext, duty := obligation, mode := .atPoint (.digital access .yes),
  snapshots := [{
    unit, span := ⟨10, 11⟩, representativeForEntireSpan := .yes,
    subjective := { quantity := { applicable := .yes, met := .no } } }],
  deviationsComplete := .yes, wrongProduct := noEvent }
private def defectEstablished : DefectEvidence := {
  checkedEvent := act "Konkreter Exportfehler rechtlich belegt" 12, basis := .separatelyEstablished .yes,
  stillLegallyRelevant := .yes, updateLiability := .assessedForThisDefect .no }
private def affordableCure : CureAlternative := ⟨"Fehlerbehebung", .yes, .yes, .yes, .yes, .yes⟩
private def noCureMethod : CureAlternative := ⟨"Einzige technische Abhilfe", .no, .yes, .unknown, .unknown, .unknown⟩
private def expensiveCure : CureAlternative := ⟨"Erneute Entwicklung", .yes, .yes, .no, .yes, .yes⟩
private def primaryCure : CureFacts := {
  options := ⟨[affordableCure], .yes⟩,
  information := noEvent, request := noEvent, completion := noEvent, improperConduct := noEvent }
private def groundNo : TerminationGrounds := {
  afterAttempt := noEvent, severity := ⟨.no, .no⟩,
  refusal := noEvent, obviousFutureFailure := noEvent }
private def limit : LimitationFacts := {
  periods := { twoYearLimit := some (term 10 60 .twoYears), firstShowing := noEvent, generalLimitationLawAssessed := .yes },
  invocationInquiryComplete := .yes, hypotheticalExceptionDefinitelyInapplicable := .yes }
private def noPresumption : PresumptionFacts := {
  showing := noEvent, technicalInformation := noEvent,
  cooperationInformation := noEvent, incompatibility := noEvent, cooperation := noEvent, contraryProofAccepted := .no }
private def standard : Facts := {
  ctx := ⟨completeQuality, ⟨unit, particularDefect, .product⟩⟩, defect := defectEstablished,
  limitation := limit, presumption := noPresumption, cure := primaryCure, grounds := groundNo,
  compensation := { breach := noEvent, claimed := noEvent }, termination := noEvent, priorReductionPrecludesTermination := .no }
private def withTime (f : Facts) (time : Tick) : Facts := { f with ctx := { f.ctx with quality := f.ctx.atTime time } }
private def showAt (name : String) (time : Tick) : DefectShowing := ⟨act name time, .yes, .yes, .yes⟩
private def claimKnownFromQuality : Facts := { standard with defect := { defectEstablished with basis := .qualityAssessment .yes } }
private def nonInstallation : Facts := { standard with defect := { defectEstablished with updateLiability := .assessedForThisDefect .yes } }

private def nearingExpiry : Facts := { standard with limitation := { limit with periods := { limit.periods with
  firstShowing := recorded (showAt "Erstmals rechtlich qualifizierter Fehler" 57), afterShowingFloor := some (term 57 75 .fourMonths) } } }
private def afterExpiryAppears : Facts := { standard with limitation := { limit with periods := { limit.periods with
  firstShowing := recorded (showAt "Mangel ist erstmals nach Ablauf erkennbar" 61), afterShowingFloor := some (term 61 85 .fourMonths) } } }
private def misanchoredAppearance : Facts := { nearingExpiry with limitation := { nearingExpiry.limitation with periods := {
  nearingExpiry.limitation.periods with afterShowingFloor := some (term 56 75 .fourMonths) } } }
private def continuousLimitation : LimitationPeriods := { limit.periods with
  provision := ⟨some ⟨occurred "Fortlaufende Bereitstellung beginnt tatsächlich" 11, unit, .yes⟩⟩,
  twoYearLimit := some (term 11 60 .twoYears), actualContinuousEnd := some ⟨unit, 41, .yes, none⟩,
  continuousFloor := some (term 41 80 .twelveMonths) }
private def continuousContract : Facts := { standard with
  ctx := { standard.ctx with quality := { completeQuality with mode := .continuous ⟨8, 41⟩ .yes } },
  limitation := { limit with periods := continuousLimitation } }
private def updateLimitation : LimitationPeriods := { limit.periods with
  statutoryUpdatePeriodEnd := some ⟨unit, 52, .yes, some particularDefect⟩, updateFloor := some (term 52 85 .twelveMonths) }
private def updateDefect : Facts := { standard with
  ctx := { standard.ctx with defect := { standard.ctx.defect with kind := .statutoryUpdateFailure } },
  limitation := { limit with periods := updateLimitation } }
private def showingAfterBase : LimitationPeriods := { continuousLimitation with
  firstShowing := recorded (showAt "Mangel erstmals während gültiger Mindestfrist" 74), afterShowingFloor := some (term 74 92 .fourMonths) }
private def floorAcrossFirstShowing : Facts := { continuousContract with limitation := { limit with periods := showingAfterBase } }
private def evaluationRight : Facts := { standard with grounds := { groundNo with severity := ⟨.yes, .unknown⟩ } }
private def defenseAt (f : Facts) (target : LimitationTarget) (time : Tick) : Facts := { f with limitation := { f.limitation with
  invocation := [⟨act "Verjährungseinrede" time, .yes, target, .yes⟩] } }
private def cureBarred : Facts := withTime (defenseAt standard (.claim .cure) 61) 65
private def terminationBarred : Facts := withTime (defenseAt evaluationRight (.adjustment .termination) 61) 65
private def reductionBarred : Facts := withTime (defenseAt evaluationRight (.adjustment .priceReduction) 61) 65
private def hypotheticalDefense : Facts := { (defenseAt evaluationRight (.adjustment .termination) 42) with limitation := { limit with
  invocation := [⟨act "Hypothetische Verjährung bei ausgeschlossener Nacherfüllung" 42, .yes, .adjustment .termination, .yes⟩],
  hypotheticalAssessment := some ⟨unit, particularDefect, 55, .yes⟩, hypotheticalExceptionDefinitelyInapplicable := .no } }

private def presumptionFor (time : Tick) : PresumptionFacts := {
  noPresumption with
  showing := recorded (showAt "Exportfehler ist tatsächlich sichtbar" time),
  oneYearFromIndividualProvision := some (term 10 27 .oneYear) }
private def individualPresumption : Facts := { standard with presumption := presumptionFor 24 }
private def latePresumption : Facts := { standard with presumption := presumptionFor 27 }
private def inContinuousPresumption : Facts := { continuousContract with presumption := presumptionFor 25 }
private def afterContinuousPresumption : Facts := { continuousContract with presumption := presumptionFor 41 }
private def earlyInfo (topic : NoticeTopic) : PrecontractInformation :=
  ⟨occurred "Verständliche technische Vorunterrichtung" 4, unit, "Nora", topic, .yes, .yes⟩
private def technicallyIncompatible : TechnicalEnvironment := ⟨act "Inkompatible Umgebung aus maßgeblichem Zeitraum" 25, 10, 10, .yes⟩
private def incompatibilityButNoWarning : Facts := { individualPresumption with presumption := { individualPresumption.presumption with
  incompatibility := recorded technicallyIncompatible } }
private def technicalExceptionPresent : Facts := { incompatibilityButNoWarning with presumption := { incompatibilityButNoWarning.presumption with
  technicalInformation := recorded (earlyInfo .technicalRequirements) } }
private def technicalExceptionLateWarning : Facts := { technicalExceptionPresent with presumption := { technicalExceptionPresent.presumption with
  technicalInformation := recorded { (earlyInfo .technicalRequirements) with event := occurred "Mitteilung bei Vertragsschluss" 5 } } }
private def technicalExceptionWrongTime : Facts := { technicalExceptionPresent with presumption := { technicalExceptionPresent.presumption with
  incompatibility := recorded { technicallyIncompatible with relevantFrom := 11, relevantThrough := 11 } } }
private def missingCooperation : CooperationOpportunity := {
  identifiedOpportunity := act "Mitwirkung bzgl. Kompatibilität konkret ermöglicht" 25, relevantFrom := 10, relevantThrough := 10,
  traderUnableToDetermineCompatibility := .yes, inabilityCausedByOmittedCooperation := .yes, necessaryToDetermineCompatibility := .yes,
  possibleForConsumer := .yes, cooperationPerformed := .no, toolProposedForConsumersEnvironment := .yes,
  legallyLeastIntrusiveAvailableMeans := .yes }
private def noCooperationWithWarning : Facts := { individualPresumption with presumption := { individualPresumption.presumption with
  cooperation := recorded missingCooperation, cooperationInformation := recorded (earlyInfo .dutyToCooperate) } }
private def intrusiveInvestigation : Facts := { noCooperationWithWarning with presumption := { noCooperationWithWarning.presumption with
  cooperation := recorded { missingCooperation with legallyLeastIntrusiveAvailableMeans := .no } } }
private def cooperationPossibilityOpen : Facts := { noCooperationWithWarning with presumption := { noCooperationWithWarning.presumption with
  cooperation := recorded { missingCooperation with possibleForConsumer := .unknown } } }
private def rebutted : Facts := { individualPresumption with presumption := { individualPresumption.presumption with contraryProofAccepted := .yes } }
private def relyingOnPresumption (f : Facts) : Facts := { f with defect := { f.defect with basis := .proceduralPresumption .individual .yes } }

private def requiredCure : CureFacts := { primaryCure with
  information := recorded ⟨notice "Mitteilung des Exportfehlers" 15, particularDefect, .yes, .no⟩,
  request := recorded ⟨notice "Verlangen nach Nacherfüllung" 18, particularDefect, .yes, .yes⟩,
  legalBoundary := some (term 15 30 .reasonableCure) }
private def paidCure : CureCompletion := ⟨act "Nacherfüllung tatsächlich erfolgt" 27, .yes, .yes, .yes, .yes⟩
private def neglectedCure : Facts := { standard with cure := requiredCure }
private def properCure : Facts := { neglectedCure with cure := { requiredCure with completion := recorded paidCure } }
private def lateCure : Facts := { neglectedCure with cure := { requiredCure with completion := recorded {
  paidCure with action := act "Nacherfüllung nach Fristablauf" 33 } } }
private def inconvenience : Facts := { neglectedCure with cure := { requiredCure with improperConduct := recorded ⟨act "Erhebliche und rechtlich einschlägige Belastung" 20, .yes, .no, .yes⟩ } }
private def demandOnly : Facts := { neglectedCure with cure := { requiredCure with
  information := noEvent, request := recorded ⟨notice "Nacherfüllungsverlangen ohne ausreichende Mangelbeschreibung" 18, particularDefect, .no, .yes⟩ } }
private def demandWithInformation : Facts := { neglectedCure with cure := { requiredCure with
  information := noEvent, legalBoundary := some (term 18 32 .reasonableCure) } }
private def earlierInformationOpen : Facts := { demandWithInformation with cure := { demandWithInformation.cure with
  information := recorded ⟨notice "Mitteilung mit ungeklärtem Inhalt" 15, particularDefect, .unknown, .no⟩ } }
private def cureUnavailable (alternatives : List CureAlternative) : Facts := { standard with cure := { primaryCure with options := ⟨alternatives, .yes⟩ } }
private def impossible : Facts := cureUnavailable [noCureMethod]
private def costly : Facts := cureUnavailable [noCureMethod, expensiveCure]
private def affordableAlternative : Facts := cureUnavailable [expensiveCure, affordableCure]
private def costUnclear : Facts := cureUnavailable [{ expensiveCure with importanceOfDefectConsidered := .unknown }]
private def recalledDefect : Facts := { standard with grounds := { groundNo with afterAttempt := recorded ⟨{ (act "Nacherfüllungsversuch wegen früherer Anmeldung" 20) with specificDefect := "Anmeldefehler" }, .yes, showAt "Anderer Mangel zeigt sich nach Versuch" 23⟩ } }
private def pretendedOlderDefect : Facts := { standard with grounds := { groundNo with afterAttempt := recorded ⟨act "Späterer Nacherfüllungsversuch" 25, .yes, showAt "Mangel zeigt sich zuerst vor dem Versuch" 23⟩ } }
private def refused : Facts := { standard with grounds := { groundNo with refusal := recorded ⟨act "Unternehmer verweigert ordnungsgemäße Nacherfüllung" 19, .yes⟩ } }
private def apparentFailure : Facts := { standard with grounds := { groundNo with obviousFutureFailure := recorded ⟨act "Konkrete Umstände belegen offensichtliches Ausbleiben" 20, .yes⟩ } }
private def refusalAboutOtherDuty : Facts := { standard with grounds := { groundNo with refusal := recorded ⟨otherAct "Verweigerung nur einer anderen Bereitstellung" 19, .yes⟩ } }
private def minorPriced : Facts := { refused with grounds := { refused.grounds with severity := ⟨.no, .yes⟩ } }
private def withQualifiedData (f : Facts) (price : DigitalProductScope.Price) : Facts := { f with ctx := { f.ctx with quality := { f.ctx.quality with
  context := { f.ctx.quality.context with price, data := ⟨.yes, .no, .no, .yes⟩ } } } }
private def minorDataOnly : Facts := withQualifiedData minorPriced .noPrice
private def minorMixed : Facts := withQualifiedData minorPriced .monetary

private def endBy (f : Facts) (time : Tick) (extent : EndingExtent := .digitalComponent) : Facts := { f with termination := recorded ⟨⟨notice "Vertragsbeendigung" time, .yes, .yes⟩, extent, particularDefect⟩ }
private def ended : Facts := endBy refused 35
private def endedTooSoon : Facts := endBy refused 17
private def trackedBundle (kind : DigitalProductScope.OtherKind) : Facts := { refused with ctx := { refused.ctx with quality := { completeQuality with
  context := { baseContext with bundle := ⟨.yes, [⟨"Begleitbuch oder Anschluss", kind, .no⟩], .yes⟩ } } } }
private def bundleRelease : Facts := trackedBundle .thing
private def telecomPackage : Facts := trackedBundle (.service .numberIndependentInterpersonal)
private def associatedThing : DigitalProductScope.LinkedThing := {
  id := "Lesestation", relation := .connected, contractIsSaleOfGoods := .yes, thingCanFunctionWithoutProduct := .yes,
  whichDigitalSupplySellerOwesIsInDoubt := .no, thingAlsoCoveredByThisContract := .yes }
private def linkedFacts (sameContract : Evidence) : Facts := { refused with ctx := { refused.ctx with quality := { completeQuality with
  context := { baseContext with linked := .linked { associatedThing with thingAlsoCoveredByThisContract := sameContract } } } } }
private def linkedEnding (sameContract causal : Evidence) : EndingAssessment :=
  ⟨linkedFacts sameContract, some ⟨associatedThing.id, unit.product, causal⟩⟩

private def damagesBasic : CompensationFacts := {
  breach := recorded (act "Zurechenbare mangelhafte Bereitstellung" 12), traderResponsible := .yes,
  loss := { kind := .inLieu, observedAt := some 22, harm := .yes, causedByBreach := .yes },
  lossArisesFromThisDeficiency := .yes, claimed := noEvent,
  expense := some ⟨"Vertrauensaufwendung für Zeichenvorlage", .yes, .yes, .yes, .yes⟩,
  expenseRelatesToThisDefect := .yes, previousPerformanceSubjectToRestitution := .yes }
private def claimedWhole : CompensationFacts := { damagesBasic with claimed := recorded ⟨notice "Wirksames Verlangen nach Ganzleistungsschaden" 30, .whole, particularDefect, .yes⟩ }
private def successfulDamage : Facts := { refused with compensation := claimedWhole }
private def damageTooEarly : Facts := { successfulDamage with compensation := { claimedWhole with claimed := recorded ⟨notice "Verlangen vor Eröffnung der zweiten Stufe" 16, .whole, particularDefect, .yes⟩ } }
private def damageWithoutFault : Facts := { successfulDamage with compensation := { claimedWhole with traderResponsible := .no } }
private def freelyCombining : Facts := { ended with compensation := damagesBasic }
private def minorDamage : Facts := { minorDataOnly with compensation := claimedWhole }
private def expensesWithoutHarm : Facts := { refused with compensation := { damagesBasic with loss := { kind := .unknown, harm := .no } } }
private def incidentalDamage : Facts := { standard with compensation := { damagesBasic with loss := { damagesBasic.loss with kind := .alongside } } }
private def asCase (f : Facts) : EndingAssessment := ⟨f, none⟩
private def demo (id description : String) (assessment : EndingAssessment) (issues : List String := []) : PackageCase :=
  ⟨"DIGI-R-" ++ id, description, assessment.rules, some assessment.facts.now, [], issues⟩
private def showCase (id description : String) (f : Facts) (issues : List String := []) : PackageCase :=
  demo id description (asCase f) issues

def cases : List PackageCase := [
  showCase "CURE-AVAILABLE" "Der ausgeführte § 327e-Befund stützt den konkret geprüften Mangel und eine verhältnismäßige Abhilfe ist möglich." claimKnownFromQuality,
  showCase "INSTALLATION-EXCEPTION-ATTACHED" "Der Haftungsausschluss wegen Nichtinstallation trifft gerade diesen einzelnen behaupteten Mangel." nonInstallation,
  showCase "LIMITATION-BASE-REACHED" "Zur maßgeblichen Bereitstellung gehört die rechtlich ermittelte Zweijahresgrenze t=60. Bewertung erfolgt bei t=60." (withTime standard 60),
  showCase "LIMITATION-BASE-BOUNDARY-RUNNING" "Bei t=59 ist die rechtlich bezeichnete Zweijahresgrenze t=60 noch nicht erreicht." (withTime standard 59),
  showCase "LIMITATION-CONTINUOUS-FLOOR" "Der Dauervertrag begann tatsächliche Bereitstellung bei t=11 und endete bei t=41. Zwölfmonatsgrenze t=80 wahrt die Ansprüche zur Bewertung t=70." (withTime continuousContract 70),
  showCase "LIMITATION-CONTINUOUS-FLOOR-ELAPSED" "Die rechtlich bestimmte Zwölfmonatsgrenze für den Dauerdienst ist nun ebenfalls erreicht." (withTime continuousContract 80),
  showCase "LIMITATION-UPDATE-FLOOR" "Für die verletzte gesetzliche Aktualisierungspflicht endet der rechtlich abgegrenzte Zeitraum bei t=52. Die Zwölfmonatsgrenze t=85 ist bei t=70 noch offen." (withTime updateDefect 70),
  showCase "LIMITATION-UPDATE-FLOOR-ELAPSED" "Die Zwölfmonatsgrenze nach dem Ende der rechtlich maßgeblichen Aktualisierungspflicht ist erreicht." (withTime updateDefect 85),
  showCase "LIMITATION-FIRST-SHOWING-FLOOR" "Der Mangel zeigt sich bei t=57 vor Grundfrist t=60. Viermonatsgrenze t=75 greift zusätzlich." (withTime nearingExpiry 65),
  showCase "LIMITATION-FIRST-SHOWING-FLOOR-ELAPSED" "Bei t=75 ist auch die Viermonatsfrist seit erstmaligem Auftreten erreicht." (withTime nearingExpiry 75),
  showCase "LIMITATION-APPEARANCE-AFTER-EXPIRY" "Der Mangel zeigt sich erst nach der ohne Sonderfrist bereits abgelaufenen Zweijahresfrist." (withTime afterExpiryAppears 70),
  showCase "LIMITATION-APPEARANCE-WRONG-ANCHOR" "Der Befund setzt die Viermonatsgrenze an einem anderen Zeitpunkt an als beim belegten erstmaligen Auftreten." (withTime misanchoredAppearance 76),
  showCase "LIMITATION-APPEARANCE-DURING-CONTINUOUS-FLOOR" "Der Mangel zeigt sich erstmals nach der Grundfrist, aber innerhalb der Zwölfmonatsgrenze des Dauerdienstes." (withTime floorAcrossFirstShowing 85),
  showCase "TIME-BAR-CLAIM-ONLY" "Unternehmer erhebt gegenüber diesem Nacherfüllungsanspruch die rechtlich erhebliche Verjährungseinrede." cureBarred,
  showCase "TIME-BAR-TERMINATION-ONLY" "Gegen die Beendigung, aber nicht gegen eine Minderung erhebt der Unternehmer die einschlägige Einrede." terminationBarred,
  showCase "TIME-BAR-REDUCTION-ONLY" "Gegen die Minderung erhebt der Unternehmer die einschlägige Einrede. Die Beendigung bleibt eigenständig geprüft." reductionBarred,
  showCase "TIME-BAR-HYPOTHETICAL" "Für genau den geprüften Stichtag ist ein gleichgestellter hypothetischer Verjährungsfall nach § 218 Absatz 1 Satz 2 rechtlich festgestellt." hypotheticalDefense,
  showCase "PRESUMPTION-ONE-YEAR" "Bei t=24 zeigt sich eine belegte Abweichung. Die rechtlich bestimmte Jahresgrenze ab Einzelbereitstellung ist t=27." individualPresumption,
  showCase "PRESUMPTION-AT-BOUNDARY" "Die Abweichung zeigt sich erst auf der rechtlich festgestellten ersten ausgeschlossenen Zeitmarke t=27." latePresumption,
  showCase "PRESUMPTION-DURING-CONTINUOUS" "Die Abweichung zeigt sich beim laufenden Dauerdienst und somit im bisher durchlaufenen Bereitstellungszeitraum." inContinuousPresumption,
  showCase "PRESUMPTION-AFTER-CONTINUOUS" "Die Abweichung zeigt sich erst nach Ende des rechtlich zugeordneten Dauerzeitraums." afterContinuousPresumption,
  showCase "INCOMPATIBLE-NO-NOTICE" "Historische Inkompatibilität ist belegt. Der Unternehmer unterrichtete vor Vertragsschluss nicht über die technischen Anforderungen." incompatibilityButNoWarning,
  showCase "INCOMPATIBLE-WITH-NOTICE" "Technische Inkompatibilität betrifft den maßgeblichen Bereitstellungszeitpunkt. Vorvertragliche klare Information ist belegt." technicalExceptionPresent,
  showCase "INCOMPATIBLE-LATE-NOTICE" "Technische Information wurde erst bei Vertragsschluss mitgeteilt." technicalExceptionLateWarning,
  showCase "INCOMPATIBLE-OTHER-TIME" "Eine spätere Inkompatibilität wird nachgewiesen. Für den maßgeblichen Bereitstellungszeitpunkt ist sie nicht festgestellt." technicalExceptionWrongTime,
  showCase "NONCOOPERATION-LEAST-INTRUSION" "Unternehmer kann die Kompatibilität ohne notwendige mögliche Mitwirkung nicht feststellen und schlägt das mildeste Mittel vor. Der einschlägige Hinweis ist rechtzeitig." noCooperationWithWarning,
  showCase "NONCOOPERATION-INTRUSIVE" "Zur Fehlersuche wird ein Mittel vorgeschlagen, das ausdrücklich nicht den geringsten Eingriff darstellt." intrusiveInvestigation,
  showCase "NONCOOPERATION-POSSIBILITY-OPEN" "Ob die verlangte Mitwirkung der Verbraucherin möglich war, ist ungeklärt." cooperationPossibilityOpen,
  showCase "PRESUMPTION-NO-REBUTTAL" "Für diese Verfahrenslage ist die zeitliche Vermutung zum rechtlich qualifizierten Mangel anerkannt und kein tragfähiger Gegenbeweis festgestellt." (relyingOnPresumption individualPresumption),
  showCase "PRESUMPTION-REBUTTED" "Der rechtlich maßgebliche Gegenbeweis erschüttert die zuvor gesetzlich anwendbare Beweisvermutung." (relyingOnPresumption rebutted),
  showCase "CURE-PERIOD-RUNNING" "Rechtlich einschlägige Mangelmitteilung t=15. Tatsächliches Nacherfüllungsverlangen erst t=18. Die Frist als erste ausgeschlossene Zeitmarke t=30 ist bei t=29 nicht abgelaufen." (withTime neglectedCure 29),
  showCase "CURE-PERIOD-MISSED" "Nacherfüllung wurde nach rechtlich wirksamer Mangelmitteilung verlangt. Frist ab Mangelmitteilung ist abgelaufen und vollständige Akte belegt keine Erfüllung." neglectedCure,
  showCase "CURE-PROPER" "Unternehmer stellt den vertragsgemäßen Zustand rechtzeitig und ohne erhebliche Unannehmlichkeiten her und trägt die erforderlichen Kosten." properCure,
  showCase "CURE-LATE" "Vertragsgemäßer Zustand wird durch den Unternehmer erst nach der rechtlich bestimmten Nacherfüllungsfrist hergestellt." lateCure,
  showCase "CURE-MAJOR-INCONVENIENCE" "Eine bereits rechtlich nicht ordnungsgemäße Nacherfüllung verursacht bei t=20 erhebliche Unannehmlichkeiten. Die normale Frist wäre erst bei t=30 beendet." (withTime inconvenience 24),
  showCase "CURE-NO-LEGAL-INFORMATION" "Verbraucherin hat die erforderliche getrennt ausgewertete ausreichende Information über diesen Defekt dem Unternehmer noch nicht zugänglich gemacht." demandOnly,
  showCase "CURE-INFORMATION-IN-DEMAND" "Das Verlangen enthält selbst die ausreichende Mitteilung des konkreten Mangels. Die rechtlich bestimmte Frist beginnt daher mit Zugang dieses Verlangens." demandWithInformation,
  showCase "CURE-EARLIER-INFORMATION-OPEN" "Ein späteres Verlangen enthält eine ausreichende Mangelinformation, eine frühere Mitteilung könnte den Fristenlauf bereits ausgelöst haben." earlierInformationOpen,
  showCase "CURE-IMPOSSIBLE" "Keine der abschließend geprüften Möglichkeiten zur Nacherfüllung ist tatsächlich und rechtlich möglich." impossible,
  showCase "CURE-ONLY-DISPROPORTIONATE" "Ein einziger möglicher Weg bleibt. Unter Berücksichtigung von Wert und Bedeutung des Mangels wäre er unverhältnismäßig teuer." costly,
  showCase "CURE-AFFORDABLE-ALTERNATIVE" "Ein möglicher Weg ist unverhältnismäßig, ein anderer möglicher Weg verhältnismäßig." affordableAlternative,
  showCase "CURE-COST-OPEN" "Der Wert ist bereits berücksichtigt, die Bedeutung des Mangels im rechtlichen Kostenvergleich ist noch ungeklärt." costUnclear,
  showCase "OTHER-DEFECT-AFTER-ATTEMPT" "Der Unternehmer versucht die Nacherfüllung wegen des Anmeldefehlers. Derselbe digitale Gegenstand zeigt danach den konkret geprüften Exportfehler." recalledDefect,
  showCase "DEFECT-ONLY-BEFORE-ATTEMPT" "Der konkrete Mangel zeigt sich nur vor dem späteren Nacherfüllungsversuch." pretendedOlderDefect,
  showCase "SEVERE-DEFECT" "Schwere des Mangels rechtfertigt nach der konkreten Interessenabwägung sofortige Beendigung." evaluationRight,
  showCase "REFUSED-CURE" "Der Unternehmer verweigert ordnungsgemäße Nacherfüllung, obwohl weiterhin eine Abhilfe möglich wäre." refused,
  showCase "REFUSAL-OTHER-PROVISION" "Die Weigerung betrifft eine andere Bereitstellung in demselben Vertrag." refusalAboutOtherDuty,
  showCase "OBVIOUS-NONFULFILLMENT" "Es ist nach den konkreten Umständen offensichtlich, dass ordnungsgemäße Nacherfüllung ausbleiben wird." apparentFailure,
  showCase "MINOR-PRICE" "Der Mangel ist unerheblich. Ein Preis ist vereinbart und eine ordnungsgemäße Nacherfüllung wurde verweigert." minorPriced,
  showCase "MINOR-DATA-ONLY" "Mangel ist unerheblich. Die Verbraucherin verspricht ausschließlich personenbezogene Daten mit weiterem Verarbeitungszweck." minorDataOnly,
  showCase "MINOR-DATA-AND-PRICE" "Der gleiche Datenzweck liegt bei einem zusätzlich vereinbarten Geldpreis vor." minorMixed
    ["Das Grundprofil nimmt die in der Gesetzesbegründung bezeichnete Ausnahme für reine Datengegenleistung an."],
  showCase "TERMINATION-AFTER-REFUSAL" "Verbraucher erklärt die Beendigung nach festgestellter Verweigerung wirksam gegenüber dem Unternehmer." ended,
  showCase "TERMINATION-BEFORE-REFUSAL" "Beendigungserklärung geht vor dem späteren Ereignis der Nacherfüllungsverweigerung zu." endedTooSoon,
  showCase "BUNDLE-EXTENSION" "An der anderen Leistung dieses einen Paketvertrags fehlt ohne das mangelhafte Produkt das Interesse." bundleRelease,
  showCase "BUNDLE-TELECOM" "Der andere Paketbestandteil ist ein nummernunabhängiger Telekommunikationsdienst nach § 3 Nummer 61 TKG." telecomPackage,
  demo "LINKED-EXTENSION" "Bei demselben Vertrag wird die gewöhnliche Verwendung der verknüpften Sache gerade durch den Digitalmangel verhindert." (linkedEnding .yes .yes),
  demo "LINKED-OTHER-CONTRACT" "Die Sache gehört einem anderen Vertrag an, obwohl der Digitalmangel ihre gewöhnliche Verwendung beeinträchtigt." (linkedEnding .no .yes),
  demo "LINKED-CAUSATION-OPEN" "Die kausale Einwirkung des Digitalmangels auf die gewöhnliche Verwendung bleibt ungeklärt." (linkedEnding .yes .unknown),
  showCase "DAMAGES-INSTEAD-DEMANDED" "Nach Verweigerung der Nacherfüllung wird ein zurechenbarer Schaden statt der ganzen Leistung wirksam verlangt." successfulDamage,
  showCase "DAMAGES-DEMAND-BEFORE-ENTITLEMENT" "Schadensersatz statt der ganzen Leistung wird vor der Verweigerung und vor Eintritt des konkret belegten Schadens verlangt." damageTooEarly,
  showCase "DAMAGES-NO-RESPONSIBILITY" "Unternehmer hat die aus dem Mangel folgende konkrete Pflichtverletzung nach festgestellter Entlastung nicht zu vertreten." damageWithoutFault,
  showCase "MINOR-DEFECT-WHOLE-DAMAGES" "Der Datenvertrag kann trotz unerheblichen Mangels beendet werden. Für den Schadensersatz statt der ganzen Leistung greift die gesonderte Unerheblichkeitsschranke." minorDamage,
  showCase "CONSEQUENTIAL-DAMAGES" "Bitte um Ersatz eines zurechenbaren Mangelfolgeschadens neben der Leistung ohne Fall der zweiten Nacherfüllungsstufe." incidentalDamage,
  showCase "EXPENSES-WITHOUT-LOSS" "Vergebliche Aufwendung erfüllt die Voraussetzungen des § 284, ein konkreter Schadensbetrag statt der Leistung ist nicht belegt." expensesWithoutHarm,
  showCase "DAMAGES-AND-TERMINATION" "Wirksam erklärte Beendigung tritt neben einen separat tatbestandlich belegten Schadensersatzanspruch." freelyCombining
]


set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem remedy_uses_the_specific_defect :
    (asCase claimKnownFromQuality).hasEffect "cure-claim" = true ∧
    (asCase nonInstallation).hasNegativeFinding "cure-claim" = true ∧
    (asCase refusalAboutOtherDuty).hasNegativeFinding "refused-cure" = true := by decide

theorem basic_limitation_starts_at_actual_provision :
    (asCase (withTime standard 59)).hasNegativeFinding "two-year-limit-reached" = true ∧
    (asCase (withTime standard 60)).hasEffect "two-year-limit-reached" = true ∧
    (((asCase standard).rules.find? (·.id == "limitation-begins-at-provision")).bind (·.eventAt)) = some 10 ∧
    (((asCase continuousContract).rules.find? (·.id == "limitation-begins-at-provision")).bind (·.eventAt)) = some 11 := by decide

theorem continuous_and_update_floors_can_prevent_expiry :
    (asCase (withTime continuousContract 70)).hasEffect "two-year-limit-reached" = true ∧
    (asCase (withTime continuousContract 70)).hasNegativeFinding "defect-claims-limitation-elapsed" = true ∧
    (asCase (withTime continuousContract 80)).hasEffect "continuous-floor-reached" = true ∧
    (asCase (withTime continuousContract 80)).hasEffect "defect-claims-limitation-elapsed" = true ∧
    (asCase (withTime updateDefect 70)).hasNegativeFinding "defect-claims-limitation-elapsed" = true ∧
    (asCase (withTime updateDefect 85)).hasEffect "update-floor-reached" = true := by decide

theorem appearance_floor_is_anchored_and_additional :
    (asCase (withTime nearingExpiry 65)).hasEffect "appearance-floor-applies" = true ∧
    (asCase (withTime nearingExpiry 65)).hasNegativeFinding "defect-claims-limitation-elapsed" = true ∧
    (asCase (withTime nearingExpiry 75)).hasEffect "defect-claims-limitation-elapsed" = true ∧
    (asCase (withTime afterExpiryAppears 70)).hasEffect "defect-claims-limitation-elapsed" = true ∧
    (asCase (withTime misanchoredAppearance 76)).hasOpenFinding "defect-claims-limitation-elapsed" = true ∧
    (asCase (withTime floorAcrossFirstShowing 85)).hasEffect "appearance-floor-applies" = true ∧
    (asCase (withTime floorAcrossFirstShowing 85)).hasNegativeFinding "defect-claims-limitation-elapsed" = true := by decide

theorem limitation_defense_is_tied_to_the_exercised_right :
    (asCase cureBarred).hasEffect "cure-claim" = true ∧
    (asCase cureBarred).hasNegativeFinding "enforceable-cure-claim" = true ∧
    (asCase terminationBarred).hasEffect "termination-barred-by-corresponding-limitation" = true ∧
    (asCase terminationBarred).hasEffect "price-reduction-path-available" = true ∧
    (asCase reductionBarred).hasEffect "price-reduction-barred-by-corresponding-limitation" = true ∧
    (asCase reductionBarred).hasEffect "may-terminate-digital-component" = true ∧
    (asCase hypotheticalDefense).hasEffect "termination-barred-by-corresponding-limitation" = true := by decide

theorem presumptions_use_the_correct_provision_and_horizon :
    (asCase individualPresumption).hasEffect "individual-provision-presumption" = true ∧
    (asCase latePresumption).hasNegativeFinding "individual-provision-presumption" = true ∧
    (asCase inContinuousPresumption).hasEffect "continuous-provision-presumption" = true ∧
    (asCase inContinuousPresumption).hasNegativeFinding "individual-provision-presumption" = true ∧
    (asCase afterContinuousPresumption).hasNegativeFinding "continuous-provision-presumption" = true := by decide

theorem technical_exception_needs_accurate_time_and_prior_information :
    (asCase technicalExceptionPresent).hasEffect "technical-exception-to-presumption" = true ∧
    (asCase technicalExceptionPresent).hasNegativeFinding "individual-provision-presumption" = true ∧
    (asCase incompatibilityButNoWarning).hasEffect "individual-provision-presumption" = true ∧
    (asCase technicalExceptionLateWarning).hasEffect "individual-provision-presumption" = true ∧
    (asCase technicalExceptionWrongTime).hasEffect "individual-provision-presumption" = true := by decide

theorem cooperation_exception_needs_legal_protection :
    (asCase noCooperationWithWarning).hasEffect "clear-prior-information-about-cooperation" = true ∧
    (asCase noCooperationWithWarning).hasEffect "cooperation-exception-to-presumption" = true ∧
    (asCase noCooperationWithWarning).hasNegativeFinding "individual-provision-presumption" = true ∧
    (asCase intrusiveInvestigation).hasEffect "individual-provision-presumption" = true ∧
    (asCase cooperationPossibilityOpen).hasOpenFinding "individual-provision-presumption" = true := by decide

theorem proof_presumption_is_rebuttable :
    (asCase (relyingOnPresumption individualPresumption)).hasEffect "cure-claim" = true ∧
    (asCase (relyingOnPresumption rebutted)).hasEffect "presumption-rebutted" = true ∧
    (asCase (relyingOnPresumption rebutted)).hasNegativeFinding "cure-claim" = true := by decide

theorem all_cure_methods_matter_for_exclusion :
    (asCase impossible).hasEffect "cure-impossible" = true ∧ (asCase impossible).hasEffect "excluded-cure" = true ∧
    (asCase costly).hasEffect "cure-only-at-disproportionate-cost" = true ∧
    (asCase affordableAlternative).hasEffect "cure-claim" = true ∧
    (asCase affordableAlternative).hasNegativeFinding "cure-only-at-disproportionate-cost" = true ∧
    (asCase costUnclear).hasOpenFinding "cure-claim" = true ∧
    (asCase impossible).hasEffect "sections-275-two-and-three-inapplicable" = true := by decide

theorem cure_deadline_follows_first_effective_notice :
    (asCase (withTime neglectedCure 29)).hasNegativeFinding "improper-cure" = true ∧
    (asCase neglectedCure).hasEffect "reasonable-cure-time-after-information" = true ∧
    (asCase neglectedCure).hasEffect "improper-cure" = true ∧
    (asCase properCure).hasEffect "cure-without-major-inconvenience" = true ∧
    (asCase properCure).hasNegativeFinding "cure-claim" = true ∧
    (asCase lateCure).hasEffect "improper-cure" = true ∧
    (asCase (withTime inconvenience 24)).hasEffect "improper-cure" = true ∧
    (asCase demandOnly).hasNegativeFinding "improper-cure" = true ∧
    (asCase demandWithInformation).hasEffect "improper-cure" = true ∧
    (asCase earlierInformationOpen).hasOpenFinding "improper-cure" = true := by decide

theorem independent_routes_open_secondary_remedies :
    (asCase recalledDefect).hasEffect "defect-after-cure-attempt" = true ∧
    (asCase pretendedOlderDefect).hasNegativeFinding "defect-after-cure-attempt" = true ∧
    (asCase evaluationRight).hasEffect "severe-defect" = true ∧
    (asCase refused).hasEffect "refused-cure" = true ∧
    (asCase apparentFailure).hasEffect "obvious-future-cure-failure" = true := by decide

theorem minor_defect_affects_termination_and_damages_separately :
    (asCase minorPriced).hasEffect "minor-defect-bars-termination" = true ∧
    (asCase minorPriced).hasEffect "price-reduction-path-available" = true ∧
    (asCase minorDataOnly).hasEffect "only-data-disapplies-minor-bar" = true ∧
    (asCase minorDataOnly).hasEffect "may-terminate-digital-component" = true ∧
    (asCase minorMixed).hasNegativeFinding "may-terminate-digital-component" = true ∧
    (asCase minorDamage).hasEffect "damages-instead-of-affected-performance" = true ∧
    (asCase minorDamage).hasNegativeFinding "damages-instead-of-entire-performance" = true := by decide

theorem proper_termination_requires_the_right_at_exercise :
    (asCase ended).hasEffect "effective-termination-for-defect" = true ∧
    (((asCase ended).rules.find? (·.id == "effective-termination-for-defect")).bind (·.eventAt)) = some 35 ∧
    (asCase ended).hasNegativeFinding "may-terminate-digital-component" = true ∧
    (asCase ended).hasNegativeFinding "cure-claim" = true ∧
    (asCase endedTooSoon).hasNegativeFinding "effective-termination-for-defect" = true := by decide

theorem termination_extent_is_bound_to_same_contract :
    (asCase bundleRelease).hasEffect "may-terminate-entire-bundle" = true ∧
    (asCase telecomPackage).hasEffect "may-terminate-digital-component" = true ∧
    (asCase telecomPackage).hasEffect "telecom-service-bars-bundle-extension" = true ∧
    (asCase telecomPackage).hasNegativeFinding "may-terminate-entire-bundle" = true ∧
    (linkedEnding .yes .yes).hasEffect "may-terminate-complete-linked-contract" = true ∧
    (linkedEnding .no .yes).hasNegativeFinding "may-terminate-complete-linked-contract" = true ∧
    (linkedEnding .yes .unknown).hasOpenFinding "may-terminate-complete-linked-contract" = true := by decide

theorem compensation_preserves_its_distinct_requirements :
    (asCase successfulDamage).hasEffect "damages-instead-of-affected-performance" = true ∧
    (asCase successfulDamage).hasEffect "damages-instead-of-entire-performance" = true ∧
    (asCase successfulDamage).hasEffect "damages-demand-excludes-performance" = true ∧
    (asCase successfulDamage).hasNegativeFinding "cure-claim" = true ∧
    (asCase successfulDamage).hasEffect "trader-restitution-after-entire-performance-demand" = true ∧
    (asCase damageTooEarly).hasNegativeFinding "damages-demand-excludes-performance" = true ∧
    (asCase damageWithoutFault).hasNegativeFinding "damages-instead-of-affected-performance" = true ∧
    (asCase expensesWithoutHarm).hasEffect "futile-expenses-instead" = true ∧
    (asCase incidentalDamage).hasEffect "damages-alongside-performance" = true ∧
    (asCase freelyCombining).hasEffect "damages-compatible-with-termination" = true := by decide

end Examples

theorem unrelated_boundary_can_neither_support_nor_refute_elapsed
    (boundary : Boundary) (unit : UnitRef) (anchor cutoff : Tick) (kind : LegalIntervalKind)
    (source label : String) (mismatch : (boundary.unit == unit) = false) :
    (boundary.elapsed unit anchor cutoff kind source label).established = false ∧
    (boundary.elapsed unit anchor cutoff kind source label).established false = false := by
  simp [Boundary.elapsed, Boundary.qualified, Guard.established, Guard.fact, premise, mismatch]

theorem minor_defect_bars_whole_damages (f : Facts) (t : Tick)
    (minor : f.grounds.severity.minor.established = true) :
    (f.seEligibilityAt .whole t).established false = true := by
  simp [Facts.seEligibilityAt, Guard.all, Guard.established, Guard.deny, minor]

def package : Package :=
  ⟨"digital-product-defect-remedies", "Verbraucherrechte, Verjährung, Beweislast und Nacherfüllung nach §§ 327i–327m BGB", Examples.cases⟩

end GermanLegalLean.BGB.DigitalProductDefectRemedies
