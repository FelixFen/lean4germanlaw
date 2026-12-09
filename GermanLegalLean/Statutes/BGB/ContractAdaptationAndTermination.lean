import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.ContractAdaptationAndTermination

open PerformanceBreach (Occurrence Record LastAllowed)

abbrev changeSource := "bgb.313.1.1.material-change"
abbrev partiesSource := "bgb.313.1.1.counterfactual-agreement"
abbrev adjustmentSource := "bgb.313.1.1.adjustment-and-risk"
abbrev falseSource := "bgb.313.2.1.false-assumptions"
abbrev rescissionSource := "bgb.313.3.1.subsidiary-rescission"
abbrev replacementSource := "bgb.313.3.2.continuing-termination"
abbrev terminationSource := "bgb.314.1.1.immediate-termination"
abbrev reasonSource := "bgb.314.1.2.important-ground"
abbrev cureSource := "bgb.314.2.1.failed-remedial-period"
abbrev warningSource := "bgb.314.2.1.failed-warning"
abbrev refusalSource := "bgb.314.2.2.final-refusal"
abbrev termSource := "bgb.314.2.2.essential-contractual-term"
abbrev immediateSource := "bgb.314.2.3.special-circumstances"
abbrev limitSource := "bgb.314.3.1.reasonable-knowledge-period"
abbrev compensationSource := "bgb.314.4.1.damages-preserved"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def named (source label id : String) : Guard :=
  if id.isEmpty then fact source label .unknown else fact source (label ++ " · " ++ id) .yes

inductive ContractKind where
  | continuing | other | unknown | disputed
  deriving BEq, Repr

def ContractKind.continuingEvidence : ContractKind → Evidence
  | .continuing => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed

structure Contract where
  id : String
  claimant : String
  counterparty : String
  concluded : Occurrence
  kind : ContractKind := .unknown
  bindingContractInScope : Evidence := .unknown
  /-- Fortbestand ohne die im Paket gerade geprüfte Gestaltungserklärung. -/
  aliveWithoutTestedNotice : Evidence := .unknown
  deriving Repr

def Contract.base (contract : Contract) (time : Tick) (source : String) : Guard := .all [
  named source "Betroffener Vertrag eindeutig bezeichnet" contract.id,
  named source "Der Teil, dessen Rechtsposition geprüft wird, ist bezeichnet" contract.claimant,
  named source "Der andere Vertragsteil ist bezeichnet" contract.counterparty,
  .check "Die bezeichneten Vertragsparteien sind verschieden" (contract.claimant != contract.counterparty),
  contract.concluded.observed time "Vertragsschluss" [source],
  fact source "Bindender Vertrag mit gerade diesen Parteien liegt im sachlichen Ausschnitt vor" contract.bindingContractInScope,
  fact source "Vertrag besteht bei dieser Prüfung ohne Berücksichtigung der gerade untersuchten Erklärung fort"
    contract.aliveWithoutTestedNotice]

def Contract.continues (contract : Contract) (source : String) : Guard :=
  fact source "Der bezeichnete Vertrag ist ein Dauerschuldverhältnis" contract.kind.continuingEvidence

/-- Die jeweils bezeichnete Pflicht zur Prüfung von EU-Recht und SAG bleibt extern. -/
structure BankingScope where
  kwgApplicable : Evidence := .unknown
  capitalProvidedForArticle72Equity : Evidence := .unknown
  createsInstitutionLiability : Evidence := .unknown
  meetsSrmArticle12ExceptD : Evidence := .unknown
  meetsSag49Except4 : Evidence := .unknown
  atLeastOneYear : Evidence := .unknown
  contractualStart : Option Tick := none
  contractualStartDetermined : Evidence := .unknown
  /-- Letzter Zeitpunkt innerhalb der vereinbarten Laufzeit, rechtlich vorbestimmt. -/
  contractualMaturity : LastAllowed := {}
  deriving Repr

def BankingScope.equityExcluded (scope : BankingScope) (source : String) : Guard := .all [
  fact source "§ 10 Abs. 5 KWG gilt für diese Kapitalüberlassung" scope.kwgApplicable,
  fact source "Zweck der Kapitalüberlassung ist die Überlassung von Eigenmitteln im Sinne von Art. 72 VO (EU) Nr. 575/2013"
    scope.capitalProvidedForArticle72Equity]

def BankingScope.liabilityExcluded (scope : BankingScope) (time : Tick) (source : String) : Guard := .all [
  fact source "§ 10 Abs. 5 KWG gilt für diesen Vertrag" scope.kwgApplicable,
  fact source "Vertrag begründet eine Verbindlichkeit eines Instituts" scope.createsInstitutionLiability,
  .any [fact source "Verbindlichkeit erfüllt Art. 12 Abs. 16 Satz 1 VO (EU) Nr. 806/2014 mit Ausnahme von Buchstabe d"
    scope.meetsSrmArticle12ExceptD,
    fact source "Verbindlichkeit erfüllt § 49 Abs. 2 SAG mit Ausnahme von Nr. 4" scope.meetsSag49Except4],
  fact source "Rechtlich ermittelte Mindestlaufzeit beträgt mindestens ein Jahr" scope.atLeastOneYear,
  fact source "Beginn der vereinbarten Laufzeit ist eigenständig rechtlich bestimmt" scope.contractualStartDetermined,
  fact source "Letzte zulässige Zeitmarke innerhalb der vereinbarten Laufzeit ist rechtlich bestimmt"
    scope.contractualMaturity.legallyDetermined,
  match scope.contractualStart, scope.contractualMaturity.last with
  | some first, some last => .check s!"Bewertungszeit t={time} liegt innerhalb der vereinbarten Laufzeit [t={first}, t={last}]"
    (first ≤ time && time ≤ last)
  | _, _ => fact source "Erste und letzte Zeitmarke der vereinbarten Laufzeit sind bestimmt" .unknown]

structure Context where
  contract : Contract
  asOf : Tick
  textApplicable : Evidence := .unknown
  ordinaryScope : Evidence := .unknown
  banking : BankingScope := {}
  deriving Repr

def Context.active (context : Context) (time : Tick) (source : String) : Guard := .all [
  .check "Geprüfter Zeitpunkt liegt bis zum Bewertungszeitpunkt" (time ≤ context.asOf),
  context.contract.base time source,
  fact source "Gepinnte BGB-Fassung ist zum geprüften Zeitpunkt anwendbar" context.textApplicable,
  fact source "Sonstige vorrangige besondere Regelung oder Einschränkung ist im geprüften Ausschnitt ausgeschlossen"
    context.ordinaryScope]

def Context.unexcluded (context : Context) (time : Tick) (source : String) : Guard := .all [
  context.active time source,
  .deny (context.banking.equityExcluded source),
  .deny (context.banking.liabilityExcluded time source)]

inductive HypotheticalAgreement where
  | unchanged | absent | different | unknown | disputed
  deriving Repr

def HypotheticalAgreement.diverges (agreement : HypotheticalAgreement) : Guard :=
  fact partiesSource "Die Parteien hätten bei Voraussicht diesen Vertrag gar nicht oder mit anderem Inhalt geschlossen"
    (match agreement with
      | .unchanged => .no | .absent | .different => .yes | .unknown => .unknown | .disputed => .disputed)

inductive RiskAllocation where
  | claimant | counterparty | shared | unallocated | unknown | disputed
  deriving Repr

def RiskAllocation.describe : RiskAllocation → String
  | .claimant => "Risiko beim Anspruchsteller" | .counterparty => "Risiko beim anderen Teil"
  | .shared => "Risiko aufgeteilt" | .unallocated => "keine bestimmte Zuweisung"
  | .unknown => "Zuweisung noch nicht bestimmt" | .disputed => "widersprüchliche Zuweisungsbelege"

def RiskAllocation.determined (allocation : RiskAllocation) (origin : String) : Guard :=
  fact adjustmentSource (origin ++ " Risikoverteilung: " ++ allocation.describe)
    (match allocation with | .unknown => .unknown | .disputed => .disputed | _ => .yes)

structure AdherenceAssessment where
  contractualRisk : RiskAllocation := .unknown
  statutoryRisk : RiskAllocation := .unknown
  survivesAllPlausibleRiskAllocations : Evidence := .unknown
  allCircumstancesConsidered : Evidence := .unknown
  unchangedContractUnreasonable : Evidence := .unknown
  deriving Repr

def AdherenceAssessment.qualifies (assessment : AdherenceAssessment) : Guard := .all [
  .any [.all [assessment.contractualRisk.determined "Vertragliche", assessment.statutoryRisk.determined "Gesetzliche"],
    fact adjustmentSource "Die konkrete Abwägung trägt bei allen im Fall verbleibenden vertretbaren Risikozuweisungen"
      assessment.survivesAllPlausibleRiskAllocations],
  fact adjustmentSource "Alle maßgeblichen Einzelfallumstände einschließlich der Risikoverteilung sind berücksichtigt"
    assessment.allCircumstancesConsidered,
  fact adjustmentSource "Gerade dem geprüften Vertragsteil ist das Festhalten am unveränderten Vertrag unzumutbar"
    assessment.unchangedContractUnreasonable]

structure AdjustmentPlan where
  id : String
  possible : Evidence := .unknown
  reasonableForClaimant : Evidence := .unknown
  reasonableForCounterparty : Evidence := .unknown
  limitedToNecessaryAdjustment : Evidence := .unknown
  deriving Repr

def AdjustmentPlan.feasible (plan : AdjustmentPlan) : Guard := .all [
  named adjustmentSource "Konkrete Anpassungsvariante mit bezeichnetem Regelungsumfang" plan.id,
  fact adjustmentSource "Diese Variante ist rechtlich und tatsächlich möglich" plan.possible]

def AdjustmentPlan.suitable (plan : AdjustmentPlan) : Guard := .all [plan.feasible,
  fact adjustmentSource "Diese Variante ist dem geprüften Vertragsteil zumutbar" plan.reasonableForClaimant,
  fact adjustmentSource "Diese Variante ist dem anderen Teil zumutbar" plan.reasonableForCounterparty,
  fact adjustmentSource "Diese Variante bleibt im Umfang, in dem unveränderte Bindung unzumutbar ist"
    plan.limitedToNecessaryAdjustment]

structure AdjustmentAssessment where
  plan : Record AdjustmentPlan := {}
  noPossibleAdjustment : Evidence := .unknown
  everyPossibleAdjustmentUnreasonableForAParty : Evidence := .unknown
  deriving Repr

def AdjustmentAssessment.candidate (assessment : AdjustmentAssessment) : Guard :=
  assessment.plan.guard "Weitere konkrete geeignete Anpassung" [adjustmentSource] AdjustmentPlan.suitable

def AdjustmentAssessment.impossible (assessment : AdjustmentAssessment) : Guard :=
  fact rescissionSource "Es ist festgestellt, dass keine rechtlich und tatsächlich mögliche Anpassung zur Behebung dieser Störung besteht"
    assessment.noPossibleAdjustment

def AdjustmentAssessment.failed (assessment : AdjustmentAssessment) : Guard := .any [
  assessment.impossible,
  fact rescissionSource "Jede mögliche Anpassung ist mindestens einem Vertragsteil unzumutbar"
    assessment.everyPossibleAdjustmentUnreasonableForAParty]

def AdjustmentAssessment.inconsistent (assessment : AdjustmentAssessment) : Bool :=
  let possible := assessment.plan.guard "Weitere rechtlich und tatsächlich mögliche Variante" [adjustmentSource]
    AdjustmentPlan.feasible
  (assessment.impossible.established && possible.established) ||
    (assessment.failed.established && assessment.candidate.established)

def AdjustmentAssessment.consistent (assessment : AdjustmentAssessment) : Guard :=
  if assessment.inconsistent then fact adjustmentSource
    "Widersprüchliche Eingabe: Geeignete Anpassung und zugleich vollständige Unmöglichkeit oder Unzumutbarkeit belegt"
    .disputed else .top

def AdjustmentAssessment.available (assessment : AdjustmentAssessment) : Guard :=
  .all [assessment.candidate, assessment.consistent]

def AdjustmentAssessment.unavailable (assessment : AdjustmentAssessment) : Guard :=
  .all [assessment.failed, assessment.consistent]

theorem adjustment_and_fallback_disjoint (assessment : AdjustmentAssessment) :
    ¬ (assessment.available.Holds true ∧ assessment.unavailable.Holds true) := by
  intro ⟨adapt, exit⟩
  change assessment.candidate.Holds true ∧ assessment.consistent.Holds true at adapt
  change assessment.failed.Holds true ∧ assessment.consistent.Holds true at exit
  have candidate := (Guard.established_iff _ _).mpr adapt.1
  have failed := (Guard.established_iff _ _).mpr exit.1
  have inconsistent : assessment.inconsistent = true := by
    simp [AdjustmentAssessment.inconsistent, candidate, failed]
  have valid := adapt.2
  simp [AdjustmentAssessment.consistent, inconsistent, fact, Guard.fact, Guard.Holds] at valid

structure Disturbance where
  event : Occurrence
  id : String
  becameBasisOfThisContract : Evidence := .unknown
  specificallyMaterial : Evidence := .unknown
  hypothetical : HypotheticalAgreement := .unknown
  adherence : AdherenceAssessment := {}
  adjustments : AdjustmentAssessment := {}
  claimantDisadvantaged : Evidence := .unknown
  deriving Repr

inductive BasisRoute where
  | changed | falseAssumption
  deriving BEq, Repr

def BasisRoute.source : BasisRoute → String
  | .changed => changeSource | .falseAssumption => falseSource

def BasisRoute.id : BasisRoute → String
  | .changed => "changed" | .falseAssumption => "false-assumption"

def BasisRoute.description : BasisRoute → String
  | .changed => "schwerwiegende nachträgliche Änderung"
  | .falseAssumption => "als falsch festgestellte wesentliche Grundvorstellung"

def BasisRoute.all : List BasisRoute := [.changed, .falseAssumption]

def Disturbance.qualifies (ground : Disturbance) (route : BasisRoute) (contractAt time : Tick) : Guard :=
  let source := route.source
  .all [named source "Konkreter Umstand oder konkrete Grundvorstellung bezeichnet" ground.id,
    ground.event.observed time route.description [source],
    fact source "Dieser Umstand oder diese Vorstellung war Grundlage genau dieses Vertrags"
      ground.becameBasisOfThisContract,
    match route with
    | .changed => .all [.check "Die schwerwiegende Änderung trat nach Vertragsschluss ein" (contractAt < ground.event.atTime),
      fact source "Nachträgliche Veränderung ist schwerwiegend" ground.specificallyMaterial]
    | .falseAssumption => .all [.check "Die Unrichtigkeit ist frühestens bei Vertragsschluss festgestellt"
        (contractAt ≤ ground.event.atTime), fact source "Die unrichtige Grundvorstellung ist wesentlich" ground.specificallyMaterial],
    ground.hypothetical.diverges,
    ground.adherence.qualifies]

/-- Empfängerbezogene Abgabe und Zugang bleiben gesonderte Vorgänge. -/
structure AddressedStep where
  id : String
  contractId : String
  groundId : String
  sender : String
  recipient : String
  dispatched : Occurrence
  received : Occurrence
  otherRequiredFormalities : Evidence := .unknown
  deriving Repr

def AddressedStep.qualifies (step : AddressedStep) (contract : Contract) (groundId label source : String)
    (time : Tick) : Guard := .all [
  named source (label ++ " ist konkret bezeichnet") step.id,
  .check (label ++ " betrifft diesen Vertrag, diesen Grund und die bezeichneten Vertragsparteien")
    (step.contractId == contract.id && step.groundId == groundId &&
      step.sender == contract.claimant && step.recipient == contract.counterparty),
  .check (label ++ " zeitlich bei oder nach Vertragsschluss und Zugang frühestens bei Abgabe")
    (contract.concluded.atTime ≤ step.dispatched.atTime && step.dispatched.atTime ≤ step.received.atTime),
  step.dispatched.observed time (label ++ " abgegeben") [source],
  step.received.observed time (label ++ " dem Empfänger rechtlich zugegangen") [source],
  fact source (label ++ " erfüllt sonstige Anforderungen einschließlich ggf. Vertretung und Form") step.otherRequiredFormalities]

structure RemedyPeriod where
  instruction : AddressedStep
  expiry : LastAllowed := {}
  aptToCureThisBreach : Evidence := .unknown
  endedWithoutRemedy : Evidence := .unknown
  deriving Repr

def RemedyPeriod.qualifies (period : RemedyPeriod) (contract : Contract) (groundId : String)
    (groundAt time : Tick) : Guard := .all [
  period.instruction.qualifies contract groundId "Bestimmung einer Frist zur Abhilfe" cureSource time,
  fact cureSource "Rechtlich geeignete Frist bezweckt Abhilfe für die maßgebliche Vertragsverletzung" period.aptToCureThisBreach,
  period.expiry.passed period.instruction.received.atTime time "Abhilfefrist" [cureSource],
  match period.expiry.last with
  | none => fact cureSource "Fristende im Verhältnis zum Auftreten der betroffenen Vertragsverletzung" .unknown
  | some last => .check "Die letzte Zeitmarke der Abhilfefrist liegt frühestens beim Auftreten der betroffenen Verletzung"
      (groundAt ≤ last),
  fact cureSource "Die Abhilfefrist ist für diese Pflichtverletzung erfolglos geblieben" period.endedWithoutRemedy]

structure Warning where
  instruction : AddressedStep
  relatesToThisBreach : Evidence := .unknown
  failed : Record Occurrence := {}
  deriving Repr

def Warning.qualifies (warning : Warning) (contract : Contract) (groundId : String) (groundAt time : Tick) : Guard := .all [
  warning.instruction.qualifies contract groundId "Abmahnung" warningSource time,
  fact warningSource "Abmahnung ist inhaltlich für diese Pflichtverletzung einschlägig"
    warning.relatesToThisBreach,
  warning.failed.guard "Für diese Abmahnung festgestellte Erfolglosigkeit" [warningSource] fun event => .all [
    event.observed time "Abmahnung blieb erfolglos" [warningSource],
    .check "Erfolglosigkeit der Abmahnung festgestellt frühestens bei ihrer Abgabe mit Zugang und Auftreten der Bezugsverletzung"
      (warning.instruction.received.atTime ≤ event.atTime && groundAt ≤ event.atTime)]]

structure PerformanceRefusal where
  event : Occurrence
  contractId : String
  groundId : String
  debtor : String
  forThisPerformance : Evidence := .unknown
  seriousAndFinal : Evidence := .unknown
  deriving Repr

def PerformanceRefusal.qualifies (refusal : PerformanceRefusal) (contract : Contract) (groundId : String)
    (time : Tick) : Guard := .all [
  refusal.event.observed time "Leistungsverweigerung" [refusalSource],
  .check "Verweigerung ist dem Schuldner und genau diesem Vertrag sowie Kündigungsgrund zugeordnet"
    (refusal.contractId == contract.id && refusal.groundId == groundId && refusal.debtor == contract.counterparty),
  .check "Leistungsverweigerung ist für dieses bestehende Vertragsverhältnis festgestellt"
    (contract.concluded.atTime ≤ refusal.event.atTime),
  fact refusalSource "Schuldner verweigert gerade die für diese Pflicht maßgebliche Leistung" refusal.forThisPerformance,
  fact refusalSource "Die Verweigerung ist ernsthaft und endgültig" refusal.seriousAndFinal]

structure EssentialTerm where
  deadline : LastAllowed := {}
  fixedInContract : Evidence := .unknown
  performanceNotMadeInTime : Evidence := .unknown
  essentialForCreditor : Evidence := .unknown
  priorNotificationFromCreditorToDebtor : Record Occurrence := {}
  circumstancesAtConclusion : Evidence := .unknown
  deriving Repr

def EssentialTerm.qualifies (term : EssentialTerm) (contractAt time : Tick) : Guard := .all [
  fact termSource "Termin oder Frist für diese Leistung vertraglich bestimmt" term.fixedInContract,
  term.deadline.passed contractAt time "Vertraglich bestimmter Termin oder Fristende" [termSource],
  fact termSource "Schuldner hat diese Leistung bis dahin nicht bewirkt" term.performanceNotMadeInTime,
  fact termSource "Termin- oder fristgerechte Leistung war für den Gläubiger wesentlich" term.essentialForCreditor,
  .any [term.priorNotificationFromCreditorToDebtor.guard "Mitteilung der Wesentlichkeit" [termSource] fun notice => .all [
    notice.observed time "Wesentlichkeit dem Schuldner vom Gläubiger mitgeteilt" [termSource],
    .check "Mitteilung lag vor Vertragsschluss" (notice.atTime < contractAt)],
    fact termSource "Wesentlichkeit ergibt sich aus anderen den Vertragsabschluss begleitenden Umständen"
      term.circumstancesAtConclusion]]

inductive Prerequisite where
  | noBreach | expiredPeriod | failedWarning | definitiveRefusal | essentialTerm | immediateJustification
  deriving BEq, Repr

def Prerequisite.source : Prerequisite → String
  | .noBreach => reasonSource | .expiredPeriod => cureSource | .failedWarning => warningSource
  | .definitiveRefusal => refusalSource | .essentialTerm => termSource | .immediateJustification => immediateSource

def Prerequisite.id : Prerequisite → String
  | .noBreach => "other-ground" | .expiredPeriod => "failed-remedial-period" | .failedWarning => "failed-warning"
  | .definitiveRefusal => "definitive-refusal" | .essentialTerm => "essential-term"
  | .immediateJustification => "special-circumstances"

def Prerequisite.describe : Prerequisite → String
  | .noBreach => "wichtiger Grund außerhalb einer vertraglichen Pflichtverletzung"
  | .expiredPeriod => "erfolglose Frist zur Abhilfe"
  | .failedWarning => "erfolglose Abmahnung"
  | .definitiveRefusal => "ernsthafte und endgültige Leistungsverweigerung entsprechend § 323 Abs. 2 Nr. 1"
  | .essentialTerm => "versäumter qualifizierter Vertragszeitpunkt entsprechend § 323 Abs. 2 Nr. 2"
  | .immediateJustification => "besondere Umstände, die nach Interessenabwägung sofortige Kündigung rechtfertigen"

def Prerequisite.all : List Prerequisite :=
  [.noBreach, .expiredPeriod, .failedWarning, .definitiveRefusal, .essentialTerm, .immediateJustification]

structure Preparations where
  period : Record RemedyPeriod := {}
  warning : Record Warning := {}
  refusedSeriouslyAndFinally : Record PerformanceRefusal := {}
  essential : EssentialTerm := {}
  specialCircumstances : Record Occurrence := {}
  balancedImmediateTermination : Evidence := .unknown
  deriving Repr

def Preparations.route (preparation : Preparations) (way : Prerequisite) (contract : Contract)
    (groundId : String) (groundAt time : Tick) : Guard :=
  let source := way.source
  match way with
  | .noBreach => .top
  | .expiredPeriod => preparation.period.guard "Abhilfefrist für die maßgebliche Pflicht" [source]
      (·.qualifies contract groundId groundAt time)
  | .failedWarning => preparation.warning.guard "Einschlägige Abmahnung" [source]
      (·.qualifies contract groundId groundAt time)
  | .definitiveRefusal => preparation.refusedSeriouslyAndFinally.guard "Ernsthafte endgültige Leistungsverweigerung" [source]
      (·.qualifies contract groundId time)
  | .essentialTerm => preparation.essential.qualifies contract.concluded.atTime time
  | .immediateJustification => .all [
      preparation.specialCircumstances.guard "Besondere Umstände" [source]
        (·.observed time "Die konkreten besonderen Umstände liegen vor" [source]),
      fact source "Diese besonderen Umstände rechtfertigen nach Abwägung der beiderseitigen Interessen sofortige Kündigung"
        preparation.balancedImmediateTermination]

inductive Horizon where
  | agreedEnding (time : Tick) | ordinaryNotice (time : Tick) | unknown | disputed
  deriving Repr

def Horizon.assessed (horizon : Horizon) (time : Tick) : Guard :=
  match horizon with
  | .agreedEnding last => .check s!"Rechtlich bestimmte vereinbarte Beendigung t={last} liegt ab t={time}"
      (time ≤ last)
  | .ordinaryNotice last => .check s!"Rechtlich bestimmter Ablauf der regulären Kündigungsfrist t={last} liegt ab t={time}"
      (time ≤ last)
  | .unknown => fact reasonSource "Einschlägiger regulärer Fortsetzungshorizont rechtlich festgestellt" .unknown
  | .disputed => fact reasonSource "Einschlägiger regulärer Fortsetzungshorizont rechtlich festgestellt" .disputed

structure ContinuationAssessment where
  horizon : Horizon := .unknown
  allCircumstancesConsidered : Evidence := .unknown
  bothInterestsBalanced : Evidence := .unknown
  continuationUnreasonableUntilHorizon : Evidence := .unknown
  deriving Repr

def ContinuationAssessment.qualifies (assessment : ContinuationAssessment) (time : Tick) : Guard := .all [
  assessment.horizon.assessed time,
  fact reasonSource "Alle Umstände dieses Kündigungsgrundes berücksichtigt" assessment.allCircumstancesConsidered,
  fact reasonSource "Die beiderseitigen Interessen am Fortbestand oder Ende sind abgewogen"
    assessment.bothInterestsBalanced,
  fact reasonSource "Fortsetzung bis zu diesem Ende ist dem kündigenden Teil unzumutbar"
    assessment.continuationUnreasonableUntilHorizon]

structure KnowledgePeriod where
  actualKnowledge : Occurrence
  byParty : String
  ground : String
  cutoff : LastAllowed := {}
  knownBeforeExerciseAtSameTick : Evidence := .unknown
  deriving Repr

def KnowledgePeriod.qualifies (period : KnowledgePeriod) (party ground : String)
    (groundAt time : Tick) (within : Bool) : Guard := .all [
  .check "Kenntnis der konkret berechtigten Partei betrifft gerade diesen Kündigungsgrund"
    (period.byParty == party && period.ground == ground),
  period.actualKnowledge.observed time "Kenntnis vom Grund erlangt" [limitSource],
  .check "Kenntnis betrifft den festgestellten Kündigungsgrund ab seinem Auftreten"
    (groundAt ≤ period.actualKnowledge.atTime),
  if period.actualKnowledge.atTime == time then
    fact limitSource "Bei gleicher Zeitmarke war der Kündigungsgrund bereits vor der Kündigung bekannt"
      period.knownBeforeExerciseAtSameTick else .top,
  fact limitSource "Letzter Zeitpunkt der im Einzelfall angemessenen Frist ab Kenntnis ist rechtlich bestimmt"
    period.cutoff.legallyDetermined,
  match period.cutoff.last with
  | none => fact limitSource "Letzte zulässige Zeitmarke der Kenntnisfrist" .unknown
  | some last => .all [.check "Letzte Fristmarke liegt frühestens bei Kenntnis"
        (period.actualKnowledge.atTime ≤ last),
      if within then .check s!"Maßgeblicher Zeitpunkt t={time} ist spätestens beim Fristende t={last}" (time ≤ last)
      else .check s!"Fristende t={last} liegt vor dem maßgeblichen Zeitpunkt t={time}" (last < time)]]

structure ImportantGround where
  id : String
  event : Occurrence
  isContractualBreach : Evidence := .unknown
  assessment : ContinuationAssessment := {}
  preparation : Preparations := {}
  knowledge : Record KnowledgePeriod := {}
  deriving Repr

def ImportantGround.qualifies (ground : ImportantGround) (time : Tick) : Guard := .all [
  named reasonSource "Kündigungsgrund ist eindeutig bezeichnet" ground.id,
  ground.event.observed time "Konkret bezeichneter Grund ist eingetreten" [reasonSource],
  ground.assessment.qualifies time]

def ImportantGround.procedure (ground : ImportantGround) (way : Prerequisite) (contract : Contract)
    (time : Tick) : Guard :=
  let breach := fact way.source "Der wichtige Grund besteht in einer vertraglichen Pflichtverletzung" ground.isContractualBreach
  .all [if way == .noBreach then .deny breach else breach,
    ground.preparation.route way contract ground.id ground.event.atTime time]

def ImportantGround.timing (ground : ImportantGround) (contract : Contract) (time : Tick) (within : Bool) : Guard :=
  ground.knowledge.guard "Kenntnis vom Kündigungsgrund samt angemessener Frist" [limitSource]
    fun period => period.qualifies contract.claimant ground.id ground.event.atTime time within

def ImportantGround.exerciseRequirements (ground : ImportantGround) (contract : Contract) (time : Tick) : Guard := .all [
  .any (Prerequisite.all.map fun way => ground.procedure way contract time),
  ground.timing contract time true]

structure TerminationDeclaration where
  act : AddressedStep
  expressesImmediateTermination : Evidence := .unknown
  deriving Repr

def TerminationDeclaration.qualifies (declaration : TerminationDeclaration) (contract : Contract)
    (ground : ImportantGround) (asOf : Tick) : Guard := .all [
  declaration.act.qualifies contract ground.id "Außerordentliche Kündigungserklärung" terminationSource asOf,
  fact terminationSource "Erklärung ist als Kündigung aus wichtigem Grund im geprüften Umfang auszulegen"
    declaration.expressesImmediateTermination]

structure CompensationClaim where
  id : String
  basedOn : String
  otherwiseEstablished : Evidence := .unknown
  deriving Repr

def CompensationClaim.qualifies (claim : CompensationClaim) : Guard := .all [
  named compensationSource "Konkret bezeichnete Schadensersatzposition" claim.id,
  named compensationSource "Gesonderte Anspruchsgrundlage für diese Schadensersatzposition" claim.basedOn,
  fact compensationSource "Voraussetzungen des Schadensersatzanspruchs aus der gesonderten Anspruchsgrundlage sind belegt"
    claim.otherwiseEstablished]

structure Facts where
  context : Context
  change : Record Disturbance := {}
  error : Record Disturbance := {}
  ground : Record ImportantGround := {}
  declaration : Record TerminationDeclaration := {}
  compensation : CompensationClaim := ⟨"", "", .unknown⟩
  deriving Repr

def Facts.disturbance (facts : Facts) (route : BasisRoute) (additional : Disturbance → Guard) : Guard :=
  let time := facts.context.asOf
  let records := match route with | .changed => facts.change | .falseAssumption => facts.error
  .all [facts.context.unexcluded time route.source,
    records.guard route.description [route.source] fun ground => .all [
      ground.qualifies route facts.context.contract.concluded.atTime time, additional ground]]

def Facts.adaptation (facts : Facts) (route : BasisRoute) : Guard :=
  facts.disturbance route (·.adjustments.available)

def Facts.subsidiaryExit (facts : Facts) (route : BasisRoute) (continuing : Bool) : Guard :=
  let kind := facts.context.contract.continues replacementSource
  .all [if continuing then kind else .deny kind,
    facts.disturbance route fun ground => .all [
      fact rescissionSource "Der geprüfte Vertragsteil ist durch die Störung benachteiligt" ground.claimantDisadvantaged,
      ground.adjustments.unavailable]]

def Facts.reason (facts : Facts) (time : Tick) (extra : ImportantGround → Guard) : Guard := .all [
  facts.context.unexcluded time terminationSource,
  facts.context.contract.continues terminationSource,
  facts.ground.guard "Bezeichneter wichtiger Grund" [reasonSource] fun ground =>
    .all [ground.qualifies time, extra ground]]

def Facts.readyToTerminate (facts : Facts) (time : Tick) : Guard :=
  facts.reason time (·.exerciseRequirements facts.context.contract time)

def Facts.exercised (facts : Facts) : Guard :=
  facts.declaration.guard "Wirksam zugegangene konkrete Kündigungserklärung" [terminationSource] fun declaration =>
    let time := declaration.act.received.atTime
    facts.reason time fun ground => .all [
      declaration.qualifies facts.context.contract ground facts.context.asOf,
      ground.exerciseRequirements facts.context.contract time]

def Facts.damagesSurvive (facts : Facts) : Guard := facts.exercised

def Facts.establishedDamagesSurvive (facts : Facts) : Guard :=
  .all [facts.damagesSurvive, facts.compensation.qualifies]

inductive Effect where
  | excluded (description : String) | disturbed (route : BasisRoute) | inputProblem (route : BasisRoute)
  | adapt (route : BasisRoute) | rescind (route : BasisRoute) | cancelUnder313 (route : BasisRoute)
  | importantGround | preparation (way : Prerequisite) | window (within : Bool)
  | cancelUnder314 | exercised | damagesUnaffected | establishedClaimPreserved
  deriving Repr

def Effect.render : Effect → String
  | .excluded description => "§§ 313 und 314 sind im geprüften Umfang nach § 10 Abs. 5 KWG ausgeschlossen. " ++ description
  | .disturbed route => "Unzumutbare Bindung aufgrund von Geschäftsgrundlagenstörung festgestellt: " ++ route.description
  | .inputProblem route => "Widersprüchliche Angaben zur Möglichkeit einer Anpassung bei " ++ route.description
  | .adapt route => "Anpassung im konkret geprüften Umfang kann verlangt werden bei " ++ route.description
  | .rescind route => "Der benachteiligte Teil kann nach § 313 Abs. 3 Satz 1 zurücktreten bei " ++ route.description
  | .cancelUnder313 route => "Bei diesem Dauerschuldverhältnis kann der benachteiligte Teil nach § 313 Abs. 3 Satz 2 kündigen bei " ++ route.description
  | .importantGround => "Wichtiger Grund nach § 314 Abs. 1 Satz 2 für den geprüften Teil festgestellt"
  | .preparation way => "§ 314 Abs. 2 steht der Kündigung über diesen Weg nicht entgegen: " ++ way.describe
  | .window true => "§ 314 Abs. 3 erlaubt die Kündigung innerhalb der rechtlich bestimmten angemessenen Frist zum geprüften Zeitpunkt"
  | .window false => "Die angemessene Frist ab Kenntnis dieses Kündigungsgrundes ist abgelaufen"
  | .cancelUnder314 => "Der geprüfte Teil kann nach § 314 ohne Einhaltung einer Kündigungsfrist kündigen"
  | .exercised => "Kündigungsrecht nach § 314 durch die zugegangene Erklärung im geprüften Umfang ausgeübt"
  | .damagesUnaffected => "Die Kündigung nach § 314 lässt eine anderweitige Berechtigung, Schadensersatz zu verlangen, unberührt"
  | .establishedClaimPreserved => "Die getrennt belegte Schadensersatzberechtigung bleibt trotz Kündigung nach § 314 erhalten"

def Facts.branch (facts : Facts) (id : String) (sources : List String) (effect : Effect) (path : Guard)
    (time : Option Tick := none) : Branch Effect := ⟨id, sources, facts.context.contract.id, effect, path, time⟩

def Facts.adaptationRules (facts : Facts) : List (Branch Effect) := BasisRoute.all.flatMap fun route =>
  let refs := if route == .changed then [changeSource, partiesSource, adjustmentSource]
    else [falseSource, partiesSource, adjustmentSource]
  let suffix := "-" ++ route.id
  [facts.branch ("disturbance" ++ suffix) refs (.disturbed route) (facts.disturbance route (fun _ => .top)),
   facts.branch ("adjustment-input-problem" ++ suffix) refs (.inputProblem route)
      (facts.disturbance route (fun ground => .check "Entgegengesetzte selbständige Belege liegen vor" ground.adjustments.inconsistent)),
   facts.branch ("adjustment" ++ suffix) refs (.adapt route) (facts.adaptation route),
   facts.branch ("rescission" ++ suffix) (refs ++ [rescissionSource]) (.rescind route) (facts.subsidiaryExit route false),
   facts.branch ("termination-instead-of-rescission" ++ suffix) (refs ++ [rescissionSource, replacementSource])
     (.cancelUnder313 route) (facts.subsidiaryExit route true)]

def Facts.terminationRules (facts : Facts) : List (Branch Effect) :=
  let now := facts.context.asOf
  let receipt := facts.declaration.selected.map (·.act.received.atTime)
  let refs := [terminationSource, reasonSource, cureSource, warningSource, refusalSource, termSource, immediateSource, limitSource]
  [facts.branch "important-ground" [reasonSource] .importantGround (facts.reason now (fun _ => .top)),
   facts.branch "knowledge-window-open" [limitSource] (.window true)
     (facts.reason now fun ground => ground.timing facts.context.contract now true) (some now),
   facts.branch "knowledge-window-expired" [limitSource] (.window false)
     (facts.reason now fun ground => ground.timing facts.context.contract now false) (some now),
   facts.branch "may-terminate-under-314" refs .cancelUnder314 (facts.readyToTerminate now) (some now),
   facts.branch "termination-exercised" refs .exercised facts.exercised receipt,
   facts.branch "damages-unaffected" [compensationSource] .damagesUnaffected facts.damagesSurvive receipt,
   facts.branch "separately-established-damages-preserved" [compensationSource] .establishedClaimPreserved
     facts.establishedDamagesSurvive receipt] ++
  (Prerequisite.all.map fun way => facts.branch ("preparation-" ++ way.id) [way.source] (.preparation way)
    (facts.reason now fun ground => ground.procedure way facts.context.contract now) (some now))

def Facts.bankingRules (facts : Facts) : List (Branch Effect) :=
  let context := facts.context
  let refs := [adjustmentSource, terminationSource]
  [facts.branch "kwg-equity-exclusion" refs (.excluded "Eigenmittelzweck nach Satz 1.")
    (.all [context.active context.asOf adjustmentSource, context.banking.equityExcluded adjustmentSource]),
   facts.branch "kwg-liability-exclusion" refs (.excluded "Qualifizierte Institutsverbindlichkeit während der vereinbarten Laufzeit nach Satz 3.")
    (.all [context.active context.asOf adjustmentSource,
      context.banking.liabilityExcluded context.asOf adjustmentSource])]

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.adaptationRules ++ facts.terminationRules ++ facts.bankingRules

def Facts.finding (facts : Facts) (id : String) (sign : Bool := true) : Bool :=
  facts.rules.any fun branch => branch.id == id && branch.guard.established sign

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun branch => branch.id == id && !branch.supported && !branch.guard.established false

namespace Examples

def seen (label : String) (when : Tick) : Occurrence := ⟨label, when, .yes⟩
def recorded (event : α) : Record α := ⟨some event, .yes⟩
def absent : Record α := { closed := .yes }

def contract (kind : ContractKind := .other) : Contract :=
  ⟨"Vertrag V", "Vertragsteil A", "Vertragsteil B", seen "Vertragsschluss" 8, kind, .yes, .yes⟩

def context (kind : ContractKind := .other) (time : Tick := 25) : Context :=
  ⟨contract kind, time, .yes, .yes, { kwgApplicable := .no }⟩

def plan : AdjustmentPlan := ⟨"Anpassung nur der betroffenen Leistungsmodalität", .yes, .yes, .yes, .yes⟩

def change : Disturbance := {
  event := seen "Schwerwiegende nachträgliche Änderung" 12, id := "Gemeinsame Betriebsgrundlage G1",
  becameBasisOfThisContract := .yes, specificallyMaterial := .yes, hypothetical := .different,
  adherence := ⟨.shared, .unallocated, .no, .yes, .yes⟩,
  adjustments := ⟨recorded plan, .no, .no⟩, claimantDisadvantaged := .yes }

def changeCase (ground : Disturbance := change) (kind : ContractKind := .other) : Facts :=
  { context := context kind, change := recorded ground, error := absent }

def errorCase (ground : Disturbance := change) : Facts := {
  context := context .other, change := absent,
  error := recorded { ground with
    event := seen "Objektiv unrichtige Grundvorstellung festgestellt" 12,
    id := "Wesentliche gemeinsame Vorstellung G2" } }

def impossible : Disturbance := { change with adjustments := ⟨absent, .yes, .no⟩ }
def intolerable : Disturbance := { change with adjustments := ⟨absent, .no, .yes⟩ }
def unresolved : Disturbance := { change with adjustments := { plan := absent } }
def conflicting : Disturbance := { change with adjustments := { change.adjustments with noPossibleAdjustment := .yes } }
def possibleButConflicted : Disturbance := { conflicting with adjustments := { conflicting.adjustments with
  plan := recorded { plan with reasonableForCounterparty := .no } } }

def address (label : String) (sent received : Tick) : AddressedStep :=
  ⟨label, "Vertrag V", "Kündigungsgrund K", "Vertragsteil A", "Vertragsteil B", seen (label ++ " abgesandt") sent,
    seen (label ++ " zugegangen") received, .yes⟩

def noPreparations : Preparations := {
  period := absent, warning := absent, refusedSeriouslyAndFinally := absent,
  essential := { fixedInContract := .no, priorNotificationFromCreditorToDebtor := absent },
  specialCircumstances := absent, balancedImmediateTermination := .no }

def knowledge : KnowledgePeriod := {
  actualKnowledge := seen "A erlangt Kenntnis" 16, byParty := "Vertragsteil A", ground := "Kündigungsgrund K",
  cutoff := ⟨some 30, .yes⟩ }

def ground : ImportantGround := {
  id := "Kündigungsgrund K", event := seen "Wichtiger Grund eingetreten" 12, isContractualBreach := .no,
  assessment := ⟨.ordinaryNotice 60, .yes, .yes, .yes⟩,
  preparation := noPreparations, knowledge := recorded knowledge }

def gCase (reason : ImportantGround := ground) (time : Tick := 25) : Facts :=
  { context := context .continuing time, ground := recorded reason, declaration := absent }

def breach : ImportantGround := { ground with isContractualBreach := .yes }

def period : RemedyPeriod := ⟨address "Fristbestimmung" 15 16, ⟨some 22, .yes⟩, .yes, .yes⟩

def warned : Warning := ⟨address "Abmahnung" 15 16, .yes, recorded (seen "Weitere Pflichtverletzung trotz Abmahnung" 20)⟩

def withPreparation (preparation : Preparations) : Facts := gCase { breach with preparation }

def waitForCure : Facts := withPreparation { noPreparations with period := recorded period }

def periodBeforeBreach : Facts := withPreparation { noPreparations with
  period := recorded { period with instruction := address "Fristbestimmung" 8 9, expiry := ⟨some 10, .yes⟩ } }

def warnedCase : Facts := withPreparation { noPreparations with warning := recorded warned }

def refusal : PerformanceRefusal :=
  ⟨seen "Ernsthafte und endgültige Leistungsverweigerung" 15, "Vertrag V", "Kündigungsgrund K", "Vertragsteil B", .yes, .yes⟩

def refused : Facts := withPreparation { noPreparations with refusedSeriouslyAndFinally := recorded refusal }

def refusedOtherPerformance : Facts := withPreparation { noPreparations with
  refusedSeriouslyAndFinally := recorded { refusal with contractId := "Anderer Vertrag", forThisPerformance := .no } }

def refusalBeforeContract : Facts := withPreparation { noPreparations with
  refusedSeriouslyAndFinally := recorded { refusal with event := seen "Verweigerung vor Vertragsschluss" 7 } }

def fixed : EssentialTerm := {
  deadline := ⟨some 19, .yes⟩, fixedInContract := .yes, performanceNotMadeInTime := .yes,
  essentialForCreditor := .yes, priorNotificationFromCreditorToDebtor := recorded (seen "Wesentlichkeit dem Schuldner mitgeteilt" 7),
  circumstancesAtConclusion := .no }

def fixedCase (term : EssentialTerm := fixed) : Facts := withPreparation { noPreparations with essential := term }

def special (balance : Evidence) : Facts := withPreparation { noPreparations with
  specialCircumstances := recorded (seen "Besondere Dringlichkeit im Einzelfall festgestellt" 17),
  balancedImmediateTermination := balance }

def exercised (receipt : Tick := 30) : Facts := { (gCase ground 35) with
  declaration := recorded ⟨address "Außerordentliche Kündigung" 23 receipt, .yes⟩ }

def debt : BankingScope := {
  kwgApplicable := .yes, capitalProvidedForArticle72Equity := .no, createsInstitutionLiability := .yes,
  meetsSrmArticle12ExceptD := .yes, meetsSag49Except4 := .no, atLeastOneYear := .yes,
  contractualStart := some 10, contractualStartDetermined := .yes, contractualMaturity := ⟨some 25, .yes⟩ }

def withBanking (facts : Facts) (banking : BankingScope) : Facts := { facts with
  context := { facts.context with banking } }

end Examples

open Examples

theorem changed_basis_and_counterfactual_will :
    (changeCase).finding "adjustment-changed" = true ∧
    (changeCase { change with event := seen "Änderung vor Vertragsschluss" 7 }).finding "adjustment-changed" false = true ∧
    (changeCase { change with specificallyMaterial := .no }).finding "adjustment-changed" false = true ∧
    (changeCase { change with becameBasisOfThisContract := .no }).finding "adjustment-changed" false = true ∧
    (changeCase { change with hypothetical := .unchanged }).finding "adjustment-changed" false = true := by decide

theorem false_basis_carries_other_requirements :
    (errorCase { change with hypothetical := .absent }).finding "adjustment-false-assumption" = true ∧
    (errorCase { change with specificallyMaterial := .no }).finding "adjustment-false-assumption" false = true ∧
    (errorCase { change with hypothetical := .unknown }).openFinding "adjustment-false-assumption" = true := by decide

theorem risk_is_part_of_full_assessment :
    Facts.openFinding (changeCase { change with adherence := { change.adherence with statutoryRisk := .unknown } })
      "adjustment-changed" = true ∧
    Facts.finding (changeCase { change with adherence := { change.adherence with
      statutoryRisk := .unknown, survivesAllPlausibleRiskAllocations := .yes } }) "adjustment-changed" = true ∧
    Facts.finding (changeCase { change with adherence := { change.adherence with
      contractualRisk := .claimant, unchangedContractUnreasonable := .no } }) "adjustment-changed" false = true := by decide

theorem qualified_fallback_and_replacement :
    (changeCase impossible).finding "rescission-changed" = true ∧
    (changeCase intolerable .continuing).finding "termination-instead-of-rescission-changed" = true ∧
    (changeCase intolerable .continuing).finding "rescission-changed" false = true ∧
    (changeCase { impossible with claimantDisadvantaged := .no }).finding "rescission-changed" false = true ∧
    (changeCase unresolved).openFinding "rescission-changed" = true ∧
    (changeCase conflicting).finding "adjustment-input-problem-changed" = true ∧
    (changeCase conflicting).openFinding "adjustment-changed" = true ∧
    (changeCase conflicting).openFinding "rescission-changed" = true ∧
    (changeCase possibleButConflicted).finding "adjustment-input-problem-changed" = true ∧
    (changeCase possibleButConflicted).openFinding "rescission-changed" = true := by decide

theorem important_ground_and_continuation :
    (gCase).finding "may-terminate-under-314" = true ∧
    (gCase).finding "preparation-other-ground" = true ∧
    ({ (gCase) with context := context .other } : Facts).finding "may-terminate-under-314" false = true ∧
    Facts.finding (gCase { ground with assessment := { ground.assessment with continuationUnreasonableUntilHorizon := .no } })
      "important-ground" false = true ∧
    Facts.openFinding (gCase { ground with assessment := { ground.assessment with horizon := .unknown } })
      "important-ground" = true ∧
    (gCase breach).finding "may-terminate-under-314" false = true := by decide

theorem cure_and_warning_require_failure :
    waitForCure.finding "may-terminate-under-314" = true ∧
    periodBeforeBreach.finding "preparation-failed-remedial-period" false = true ∧
    ({waitForCure with context := context .continuing 22} : Facts).finding "preparation-failed-remedial-period" false = true ∧
    Facts.finding (withPreparation { noPreparations with period := recorded { period with endedWithoutRemedy := .no } })
      "may-terminate-under-314" false = true ∧
    warnedCase.finding "may-terminate-under-314" = true ∧
    Facts.finding (withPreparation { noPreparations with warning := recorded { warned with failed := absent } })
      "may-terminate-under-314" false = true ∧
    Facts.finding (withPreparation { noPreparations with warning := recorded { warned with instruction :=
      { warned.instruction with groundId := "Anderer Kündigungsgrund" } } })
      "preparation-failed-warning" false = true := by decide

theorem exceptions_require_their_own_elements :
    refused.finding "may-terminate-under-314" = true ∧
    refusedOtherPerformance.finding "preparation-definitive-refusal" false = true ∧
    refusalBeforeContract.finding "preparation-definitive-refusal" false = true ∧
    (fixedCase).finding "may-terminate-under-314" = true ∧
    Facts.finding (fixedCase { fixed with priorNotificationFromCreditorToDebtor := absent, circumstancesAtConclusion := .yes })
      "preparation-essential-term" = true ∧
    Facts.finding (fixedCase { fixed with priorNotificationFromCreditorToDebtor := recorded (seen "Mitteilung nach Schluss" 9) })
      "may-terminate-under-314" false = true ∧
    (fixedCase { fixed with essentialForCreditor := .no }).finding "preparation-essential-term" false = true ∧
    (special .yes).finding "may-terminate-under-314" = true ∧
    (special .unknown).openFinding "may-terminate-under-314" = true := by decide

theorem knowledge_period_uses_receipt_time :
    (gCase ground 30).finding "may-terminate-under-314" = true ∧
    (gCase ground 31).finding "knowledge-window-expired" = true ∧
    (gCase { ground with knowledge := {} }).openFinding "may-terminate-under-314" = true ∧
    (gCase { ground with knowledge := recorded { knowledge with cutoff := {} } }).openFinding "may-terminate-under-314" = true ∧
    (exercised 30).finding "termination-exercised" = true ∧
    (exercised 31).finding "termination-exercised" false = true ∧
    (exercised 22).finding "termination-exercised" false = true := by decide

theorem compensation_preservation_needs_no_new_claim :
    (exercised).finding "damages-unaffected" = true ∧
    (exercised).openFinding "separately-established-damages-preserved" = true ∧
    Facts.finding { exercised with compensation := ⟨"Ersatzposition S", "§ 280 BGB", .yes⟩ }
      "separately-established-damages-preserved" = true ∧
    Facts.finding { exercised with compensation := ⟨"Ersatzposition S", "§ 280 BGB", .no⟩ }
      "separately-established-damages-preserved" false = true ∧
    (gCase).finding "damages-unaffected" false = true := by decide

theorem kwg_exclusions_are_scope_and_time_bound :
    (withBanking (changeCase) { debt with capitalProvidedForArticle72Equity := .yes }).finding "kwg-equity-exclusion" = true ∧
    (withBanking (changeCase) debt).finding "adjustment-changed" false = true ∧
    (withBanking (gCase ground 25) debt).finding "may-terminate-under-314" false = true ∧
    (withBanking (gCase ground 25) { debt with contractualStart := some 26 }).finding "may-terminate-under-314" = true ∧
    (withBanking (gCase ground 26) debt).finding "may-terminate-under-314" = true ∧
    (withBanking (gCase ground 25) { debt with
      meetsSrmArticle12ExceptD := .no, meetsSag49Except4 := .yes }).finding "kwg-liability-exclusion" = true ∧
    (withBanking (gCase ground 25) { debt with atLeastOneYear := .no }).finding "may-terminate-under-314" = true ∧
    (withBanking (gCase ground 25) { debt with atLeastOneYear := .unknown }).openFinding "may-terminate-under-314" = true := by decide

private def exampleCase (id description : String) (facts : Facts) (issues : List String := []) : PackageCase :=
  ⟨"AT-" ++ id, description, facts.rules.map (·.map Effect.render), some facts.context.asOf, [], issues⟩

def package : Package := ⟨"contract-adaptation-and-termination", "§§ 313–314 BGB – Vertragsanpassung und Kündigung aus wichtigem Grund",
  [exampleCase "adjustment" "Schwerwiegende Änderung einer Vertragsgrundlage. Ein anderer Vertrag wäre geschlossen worden. Die konkret begrenzte Anpassung ist zumutbar." changeCase,
   exampleCase "prior-change" "Die eingetragene Änderung liegt bei t7 vor dem Vertragsschluss bei t8." (changeCase { change with event := seen "Änderung" 7 }),
   exampleCase "no-contractual-basis" "Ein äußerer Umstand änderte sich. Er war ausdrücklich keine Grundlage des Vertrags." (changeCase { change with becameBasisOfThisContract := .no }),
   exampleCase "minor-change" "Eine Veränderung trat nach Vertragsschluss ein. Ihr Gewicht ist ausdrücklich gering." (changeCase { change with specificallyMaterial := .no }),
   exampleCase "same-bargain" "Die Parteien hätten den Vertrag bei Voraussicht unverändert geschlossen." (changeCase { change with hypothetical := .unchanged }),
   exampleCase "false-assumption" "Eine wesentliche gemeinsame Grundvorstellung erweist sich als falsch. Bei Voraussicht wäre kein Vertrag geschlossen worden." (errorCase { change with hypothetical := .absent }),
   exampleCase "false-assumption-open-will" "Wesentliche falsche Grundvorstellung. Hypothetischer Vertragsschluss offen." (errorCase { change with hypothetical := .unknown }),
   exampleCase "risk-open" "Gesetzliche Risikoverteilung noch offen. Tragfähigkeit der Abwägung unabhängig davon nicht belegt." (changeCase { change with adherence := { change.adherence with statutoryRisk := .unknown } }),
   exampleCase "risk-assumed" "Risikozuordnung zum Antragsteller und Zumutbarkeit der unveränderten Bindung sind ausdrücklich festgestellt." (changeCase { change with adherence := { change.adherence with contractualRisk := .claimant, unchangedContractUnreasonable := .no } }),
   exampleCase "adjustment-impossible" "Jede Anpassung ist unmöglich. Benachteiligter Teil eines anderen Vertrags als eines Dauerschuldverhältnisses." (changeCase impossible),
   exampleCase "adaptation-unreasonable" "Jede mögliche Anpassung ist mindestens einem Vertragsteil unzumutbar. Dauerschuldverhältnis." (changeCase intolerable .continuing),
   exampleCase "adaptation-open" "Die Störung ist belegt. Geeignete Anpassung fehlt in der Liste, ihre Unmöglichkeit oder Unzumutbarkeit ist noch nicht ermittelt." (changeCase unresolved),
   exampleCase "adaptation-contradiction" "Eine geeignete Variante ist positiv bewertet. Zugleich ist jede mögliche Anpassung ausdrücklich verneint." (changeCase conflicting)
     ["Die positive Variante und der umfassende Gegenbeleg sind als Eingabeproblem angezeigt."],
   exampleCase "adaptation-possibility-contradiction" "Eine benannte mögliche Variante ist für den anderen Teil unzumutbar. Zugleich ist jede Möglichkeit ausdrücklich verneint."
     (changeCase possibleButConflicted) ["Widersprüchliche Belege zum tatsächlichen und rechtlichen Möglichsein bleiben sichtbar."],
   exampleCase "not-disadvantaged" "Unmögliche Anpassung ist festgestellt. Der geprüfte Teil ist durch die Störung ausdrücklich nicht benachteiligt." (changeCase { impossible with claimantDisadvantaged := .no }),
   exampleCase "important-nonbreach" "Dauerschuldverhältnis mit wichtigem Grund außerhalb einer Vertragsverletzung. Angemessene Frist ab Kenntnis läuft." gCase,
   exampleCase "not-continuing" "Derselbe Kündigungsgrund bei ausdrücklich fehlendem Dauerschuldverhältnis." { gCase with context := context .other },
   exampleCase "continuation-reasonable" "Nach Interessenabwägung bleibt Fortsetzung bis zum regulären Ende zumutbar." (gCase { ground with assessment := { ground.assessment with continuationUnreasonableUntilHorizon := .no } }),
   exampleCase "regular-horizon-open" "Rechtlich einschlägiges reguläres Ende noch offen." (gCase { ground with assessment := { ground.assessment with horizon := .unknown } }),
   exampleCase "abstained-from-remedy" "Vertragspflicht verletzt. Keine Frist, Warnung oder gesetzliche Entbehrlichkeit." (gCase breach),
   exampleCase "remedial-period-expired" "Rechtlich geeignete Frist ab Zugang t16 lief erfolglos nach dem letzten zulässigen Zeitpunkt t22 ab." waitForCure,
   exampleCase "remedial-period-still-open" "Am letzten zulässigen Zeitpunkt t22 ist die Abhilfefrist noch nicht abgelaufen." { waitForCure with context := context .continuing 22 },
   exampleCase "remedial-period-successful" "Die Abhilfefrist wurde erfolgreich genutzt." (withPreparation { noPreparations with period := recorded { period with endedWithoutRemedy := .no } }),
   exampleCase "remedial-period-before-breach" "Vorgegebene Abhilfefrist endet bei t10. Die konkrete Pflichtverletzung tritt erst bei t12 ein." periodBeforeBreach,
   exampleCase "effective-warning-failed" "Einschlägige Abmahnung zugegangen. Weitere Pflichtverletzung belegt die Erfolglosigkeit." warnedCase,
   exampleCase "warning-without-failure" "Die zugegangene Abmahnung blieb nach vollständiger Akte ausdrücklich nicht erfolglos." (withPreparation { noPreparations with warning := recorded { warned with failed := absent } }),
   exampleCase "warning-other-ground" "Die Abmahnung betrifft ausdrücklich einen anderen Grund." (withPreparation { noPreparations with warning := recorded { warned with instruction := { warned.instruction with groundId := "Anderer Kündigungsgrund" } } }),
   exampleCase "essential-term-notification" "Vereinbarte Leistungsfrist versäumt. Vor Vertragsschluss mitgeteilte Wesentlichkeit ist festgestellt." fixedCase,
   exampleCase "essential-term-context" "Wesentlichkeit folgt ohne vorherige Mitteilung aus den Umständen beim Vertragsschluss." (fixedCase { fixed with priorNotificationFromCreditorToDebtor := absent, circumstancesAtConclusion := .yes }),
   exampleCase "retrospective-notification" "Die Wesentlichkeit wurde erst nach Vertragsschluss mitgeteilt. Keine sonstigen sie tragenden Abschlussumstände." (fixedCase { fixed with priorNotificationFromCreditorToDebtor := recorded (seen "Mitteilung nach Schluss" 9) }),
   exampleCase "nonessential-term" "Eine Frist ist vereinbart und versäumt, ihre rechtliche Wesentlichkeit ist ausdrücklich verneint." (fixedCase { fixed with essentialForCreditor := .no }),
   exampleCase "final-refusal" "Eindeutig belegte ernsthafte und endgültige Leistungsverweigerung des Schuldners für die betroffene Pflicht." refused,
   exampleCase "refusal-of-different-performance" "Die endgültig verweigerte Leistung gehört zu einem anderen Vertrag." refusedOtherPerformance,
   exampleCase "refusal-before-contract" "Die eingetragene Verweigerung liegt vor Vertragsschluss." refusalBeforeContract,
   exampleCase "special-circumstances" "Besondere Umstände rechtfertigen sofortige Kündigung nach gesonderter Interessenabwägung." (special .yes),
   exampleCase "special-balance-open" "Besondere Umstände stehen fest. Ihre Abwägung im Hinblick auf die sofortige Kündigung ist offen." (special .unknown),
   exampleCase "knowledge-last-tick" "Kenntnis t16. Die rechtlich angemessene Frist endet mit letzter Zeitmarke t30. Bewertung bei t30." (gCase ground 30),
   exampleCase "knowledge-expired" "Bewertung nach rechtlich bestimmtem Fristende t30." (gCase ground 31),
   exampleCase "knowledge-open" "Kenntnis von diesem Kündigungsgrund wurde nicht zuverlässig ermittelt." (gCase { ground with knowledge := {} }),
   exampleCase "deadline-open" "Kenntnis festgestellt. Letzter rechtlich zulässiger Zeitpunkt bleibt offen." (gCase { ground with knowledge := recorded { knowledge with cutoff := {} } }),
   exampleCase "termination-in-time" "Abgabe t23, Zugang genau bei der letzten zulässigen Zeitmarke t30, spätere Bewertung t35." (exercised 30),
   exampleCase "termination-received-late" "Abgabe t23, Zugang t31 erst nach Fristende t30." (exercised 31),
   exampleCase "termination-receipt-before-abgabe" "Der eingegebene Zugang t22 liegt vor der Abgabe t23." (exercised 22),
   exampleCase "separate-damage" "Eine fristgerechte Kündigung wurde wirksam erklärt. Der bezeichnete Schadensersatzanspruch aus § 280 ist getrennt belegt."
     { exercised 30 with compensation := ⟨"Ersatzposition S", "§ 280 BGB", .yes⟩ },
   exampleCase "no-separate-damage" "Kündigung wurde wirksam erklärt. Eigenständige Schadensersatzvoraussetzungen wurden ausdrücklich verneint."
     { exercised 30 with compensation := ⟨"Ersatzposition S", "§ 280 BGB", .no⟩ },
   exampleCase "kwg-equity-purpose" "Kapitalüberlassung dient rechtlich der Eigenmittelbereitstellung nach Art. 72 VO (EU) 575/2013." (withBanking changeCase { debt with capitalProvidedForArticle72Equity := .yes, createsInstitutionLiability := .no }),
   exampleCase "kwg-liability-within-term" "Qualifizierte Institutsverbindlichkeit mit Mindestlaufzeit von mindestens einem Jahr. Bewertung innerhalb der vereinbarten Laufzeit." (withBanking (gCase ground 25) debt),
   exampleCase "kwg-liability-before-term" "Am geprüften Zeitpunkt besteht der Vertrag bereits. Die vereinbarte Laufzeit beginnt jedoch erst später." (withBanking (gCase ground 25) { debt with contractualStart := some 26 }),
   exampleCase "kwg-liability-outside-term" "Dieselbe Verbindlichkeit. Am geprüften Zeitpunkt ist die vereinbarte Laufzeit bereits abgelaufen." (withBanking (gCase ground 26) debt),
   exampleCase "kwg-sag-alternative" "Die alternative Qualifikation nach § 49 Abs. 2 SAG liegt vor. Der EU-Weg ist verneint." (withBanking (gCase ground 25) { debt with meetsSrmArticle12ExceptD := .no, meetsSag49Except4 := .yes }),
   exampleCase "kwg-minimum-open" "Die rechtlich maßgebliche Mindestlaufzeit ist noch offen." (withBanking (gCase ground 25) { debt with atLeastOneYear := .unknown }),
   exampleCase "kwg-short-term" "Die Mindestlaufzeit unterschreitet ein Jahr. Sonstige Voraussetzungen gleichen dem Fall einer qualifizierten Schuld." (withBanking (gCase ground 25) { debt with atLeastOneYear := .no })]⟩

end GermanLegalLean.BGB.ContractAdaptationAndTermination
