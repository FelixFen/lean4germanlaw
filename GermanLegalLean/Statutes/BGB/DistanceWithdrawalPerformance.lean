import GermanLegalLean.Statutes.BGB.DistanceWithdrawalPeriod
import GermanLegalLean.Statutes.BGB.ConsumerContractDuties

namespace GermanLegalLean.BGB.DistanceWithdrawalPerformance

open DistanceWithdrawalPeriod (Scope)
open ConsumerWithdrawalBasics (Notice)
open PerformanceBreach (Occurrence Record)
open WorkContracts (fact gap)

abbrev freeServiceSource := "bgb.356.5.1.free-service-completed"
abbrev paidServiceSource := "bgb.356.5.2.paid-service-completed"
abbrev earlyServiceSource := "bgb.356.5.2a.prior-express-consent-to-early-start"
abbrev outsideConsentSource := "bgb.356.5.2b.off-premises-consent-on-durable-medium"
abbrev serviceKnowledgeSource := "bgb.356.5.2c.prior-acknowledgement-of-loss-on-completion"
abbrev repairSource := "bgb.356.5.3.explicitly-requested-visit-for-repair"
abbrev financialFullSource := "bgb.356.5.4.financial-service-fully-performed-by-both-parties"
abbrev freeDigitalSource := "bgb.356.6.1.free-intangible-digital-content-performance-starts"
abbrev paidDigitalSource := "bgb.356.6.2.paid-intangible-digital-content"
abbrev digitalStartSource := "bgb.356.6.2a.digital-performance-start"
abbrev digitalConsentSource := "bgb.356.6.2b.express-consent-to-early-digital-performance"
abbrev digitalKnowledgeSource := "bgb.356.6.2c.acknowledgement-of-digital-loss-on-start"
abbrev digitalConfirmationSource := "bgb.356.6.2d.contract-confirmation-under-312f"

structure PerformanceEvent where
  contract : String
  performance : String
  actor : String
  act : Occurrence
  legallyQualifiedForThisPhase : Evidence := .unknown
  deriving Repr

def PerformanceEvent.qualifies (e : PerformanceEvent) (c : Scope) (performance actor source label : String) :
    Guard := .all [
  .check "Der Vorgang betrifft diese Vertragsleistung und die richtige beteiligte Person"
    (e.contract == c.withdrawal.contract.id && e.performance == performance && !e.performance.isEmpty &&
     e.actor == actor && !e.act.name.isEmpty),
  e.act.observed c.withdrawal.asOf label [source],
  .check "Beginn oder Erfüllung der konkret geschuldeten Leistung fällt frühestens auf den Vertragsschluss"
    (c.withdrawal.contract.atTime ≤ e.act.atTime),
  fact source "Die tatsächliche Leistung erfüllt die geprüfte rechtliche Phase für genau diesen Vertragsinhalt"
    e.legallyQualifiedForThisPhase]

private def sameTimeForSameEvent (before after : Occurrence) (source : String) : Guard :=
  if before.established == .yes && after.established == .yes && before.name == after.name &&
      before.atTime != after.atTime then fact source "Ereignisakte weist derselben Kennung zwei verschiedene belegte Zeiten zu" .disputed
  else .top

private def chronological (before after : Occurrence) (source label : String) (atSharedTick : Evidence := .yes) :
    Guard :=
  let coherence := sameTimeForSameEvent before after source
  if !coherence.established then coherence
  else if before.atTime == after.atTime then fact source label atSharedTick
  else .check label (before.atTime < after.atTime)

structure PerformanceHistory where
  promisedPerformance : String
  underway : Record PerformanceEvent := {}
  finished : Record PerformanceEvent := {}
  finishedByConsumer : Record PerformanceEvent := {}
  deriving Repr

private def PerformanceHistory.establishedEvent (h : PerformanceHistory) (c : Scope) (source label actor : String)
    (record : Record PerformanceEvent) : Guard × Option Occurrence :=
  let g := record.guard label [source] (fun event => event.qualifies c h.promisedPerformance actor source label)
  (g,if g.established then record.selected.map (·.act) else none)

def PerformanceHistory.started (h : PerformanceHistory) (c : Scope) (source : String) : Guard × Option Occurrence :=
  h.establishedEvent c source "Beginn der Leistung durch den Unternehmer" c.withdrawal.contract.business h.underway

def PerformanceHistory.completed (h : PerformanceHistory) (c : Scope) (source : String) : Guard × Option Occurrence :=
  let entered := h.establishedEvent c source "Vollständige Leistung des Unternehmers"
    c.withdrawal.contract.business h.finished
  let begun := h.started c source
  let consistency :=
    if entered.1.established && begun.1.established false then
      fact source "Belegte vollständige Leistung ist mit dem ausgeschlossenen Beginn derselben Leistung unvereinbar" .disputed
    else match begun.2,entered.2 with
      | some first,some final => chronological first final source "Vollständige Leistung erfolgt frühestens mit Beginn der Erbringung"
      | _,_ => .top
  let result := Guard.all [entered.1,consistency]
  (result,if result.established then entered.2 else none)

def PerformanceHistory.consumerCompleted (h : PerformanceHistory) (c : Scope) (source : String) :
    Guard × Option Occurrence :=
  h.establishedEvent c source "Vollständige Leistung des Verbrauchers" c.withdrawal.contract.customer h.finishedByConsumer

structure ConsumerDecision where
  contract : String
  performance : String
  consumer : String
  act : Occurrence
  exactExpressMeaning : Evidence := .unknown
  precedesTriggerAtSameTick : Evidence := .unknown
  medium : Form.DeclarationFacts := {}
  deriving Repr

private def decisionsCoherent (agreement knowledge : Record ConsumerDecision) (source : String) : Guard :=
  match agreement.selected,knowledge.selected with
  | some assent,some informed => sameTimeForSameEvent assent.act informed.act source
  | _,_ => .top

def ConsumerDecision.qualifies (d : ConsumerDecision) (c : Scope) (h : PerformanceHistory) (source label : String) :
    Guard := .all [
  .check "Erklärung dieses Verbrauchers betrifft dieselbe Vertragsleistung"
    (d.contract == c.withdrawal.contract.id && d.performance == h.promisedPerformance &&
      d.consumer == c.withdrawal.contract.customer && !d.act.name.isEmpty),
  d.act.observed c.withdrawal.asOf label [source],
  fact source label d.exactExpressMeaning]

def ConsumerDecision.before (d : ConsumerDecision) (c : Scope) (h : PerformanceHistory)
    (start : Guard × Option Occurrence) (source label : String) : Guard := .all [
  d.qualifies c h source label,start.1,
  match start.2 with
  | some trigger => chronological d.act trigger source "Erklärung liegt vor dem Beginn der Leistung"
      d.precedesTriggerAtSameTick
  | none => gap source "Zeitpunkt des Leistungsbeginns für den Vergleich mit dieser Erklärung"]

inductive ExerciseHistory where
  | noExerciseThrough (contract : String) (observation : Tick) (checked : Evidence)
  | exercised (notice : Notice) (actOfExerciseEstablished : Evidence)
      (earlierPerformanceAtSameTick : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

def ExerciseHistory.afterFullPerformance (history : ExerciseHistory) (c : Scope)
    (business consumer : Occurrence) : Guard :=
  let completion := max business.atTime consumer.atTime
  match history with
  | .noExerciseThrough contract observation checked =>
    if contract == c.withdrawal.contract.id && completion ≤ observation && observation ≤ c.withdrawal.asOf then
      fact financialFullSource "Bis einschließlich beiderseitiger vollständiger Erfüllung ist nach geprüfter Akte kein Widerruf ausgeübt"
        (if checked == .no then .unknown else checked)
    else gap financialFullSource "Belegte Widerrufshistorie umfasst diesen Vertrag bis zur beiderseitigen Erfüllung"
  | .exercised notice verified atSameTick => .all [
    notice.statement c.withdrawal,
    fact financialFullSource "Rechtlich maßgebliche Ausübung des Widerrufs bei diesem konkreten Vertrag ist belegt" verified,
    chronological business notice.made financialFullSource
      "Vollständige Erfüllung des Unternehmers liegt vor der ausgeübten Erklärung" atSameTick,
    chronological consumer notice.made financialFullSource
      "Vollständige Erfüllung des Verbrauchers liegt vor der ausgeübten Erklärung" atSameTick]
  | .unknown => gap financialFullSource "Ob der Widerruf bei beiderseitiger Erfüllung schon ausgeübt war"
  | .disputed => fact financialFullSource "Ausübung des Widerrufs und zeitliche Reihenfolge sind streitig" .disputed

structure ServiceFile where
  scope : Scope
  history : PerformanceHistory
  serviceContract : Evidence := .unknown
  consumerOwesPrice : Evidence := .unknown
  ordinaryServiceRulesAlsoApplyToFinancialContract : Evidence := .unknown
  expressAdvanceConsent : Record ConsumerDecision := {}
  acknowledgementOfLossAtCompletion : Record ConsumerDecision := {}
  consumerRequestedRepairVisit : Record ConsumerDecision := {}
  expressRequestForFullPerformance : Record ConsumerDecision := {}
  exercise : ExerciseHistory := .unknown
  deriving Repr

def ServiceFile.base (f : ServiceFile) (source : String) : Guard := .all [
  f.scope.bound source,
  fact source "Der konkret benannte Vertrag verpflichtet zur Erbringung dieser Dienstleistung" f.serviceContract]

def ServiceFile.ordinary (f : ServiceFile) (source : String) : Guard := .all [
  f.base source,
  .any [.deny f.scope.finance.guard,
    fact source "Der allgemeine Tatbestand ist für diesen Finanzdienstleistungsvertrag zusätzlich rechtlich einschlägig"
      f.ordinaryServiceRulesAlsoApplyToFinancialContract]]

def ServiceFile.completeFree (f : ServiceFile) : Guard × Option Tick :=
  let (complete,when) := f.history.completed f.scope freeServiceSource
  let g := Guard.all [f.ordinary freeServiceSource,complete,
    .deny (fact freeServiceSource "Dieser konkrete Dienstleistungsvertrag verpflichtet zur Zahlung eines Preises" f.consumerOwesPrice)]
  (g,if g.established then when.map (·.atTime) else none)

private def ServiceFile.expressBeforeStart (f : ServiceFile) (source : String) : Guard :=
  f.expressAdvanceConsent.guard "Vorherige ausdrückliche Zustimmung zum Leistungsbeginn" [source] fun d =>
    d.before f.scope f.history (f.history.started f.scope source) source
      "Verbraucher hat ausdrücklich einem Leistungsbeginn vor Ablauf der Widerrufsfrist zugestimmt"

def ServiceFile.advanceConsent (f : ServiceFile) : Guard :=
  f.expressBeforeStart earlyServiceSource

def ServiceFile.outsideConsent (f : ServiceFile) : Guard :=
  let contract := {f.scope.withdrawal.contractFacts with sales := f.scope.sales}
  .all [contract.offPremises,
    f.expressAdvanceConsent.guard "Die vorherige Zustimmung wurde auf einem dauerhaften Datenträger übermittelt"
      [outsideConsentSource] (fun d => .all [
        d.before f.scope f.history (f.history.started f.scope outsideConsentSource) outsideConsentSource
          "Verbraucher hat diese vorherige ausdrückliche Zustimmung übermittelt",
        ElectronicWithdrawal.durableMedium outsideConsentSource d.medium])]

private def ServiceFile.satisfiesOutsideConsent (f : ServiceFile) : Guard :=
  let contract := {f.scope.withdrawal.contractFacts with sales := f.scope.sales}
  .any [.deny contract.offPremises,f.outsideConsent]

def ServiceFile.acknowledgedFullCompletionLoss (f : ServiceFile) : Guard :=
  f.acknowledgementOfLossAtCompletion.guard "Vorherige Bestätigung der Kenntnis vom Rechtsverlust bei vollständiger Unternehmerleistung"
    [serviceKnowledgeSource] fun d =>
    d.before f.scope f.history (f.history.started f.scope serviceKnowledgeSource) serviceKnowledgeSource
      "Verbraucher hat bestätigt, dass das Widerrufsrecht mit vollständiger Erbringung durch den Unternehmer erlischt"

def ServiceFile.completePaid (f : ServiceFile) : Guard × Option Tick :=
  let (complete,when) := f.history.completed f.scope paidServiceSource
  let g := Guard.all [f.ordinary paidServiceSource,complete,
    fact paidServiceSource "Dieser konkrete Dienstleistungsvertrag verpflichtet zur Zahlung eines Preises" f.consumerOwesPrice,
    f.advanceConsent,f.satisfiesOutsideConsent,f.acknowledgedFullCompletionLoss,
    decisionsCoherent f.expressAdvanceConsent f.acknowledgementOfLossAtCompletion serviceKnowledgeSource]
  (g,if g.established then when.map (·.atTime) else none)

def ServiceFile.completeRequestedRepair (f : ServiceFile) : Guard × Option Tick :=
  let (complete,when) := f.history.completed f.scope repairSource
  let visit := f.consumerRequestedRepairVisit.guard "Ausdrückliche Aufforderung zu einem Besuch für diese Reparatur"
    [repairSource] fun d =>
      d.before f.scope f.history (f.history.started f.scope repairSource) repairSource
        "Verbraucher hat den Unternehmer ausdrücklich aufgefordert, ihn für diese Reparaturarbeiten aufzusuchen"
  let g := Guard.all [f.ordinary repairSource,visit,complete,f.advanceConsent,f.satisfiesOutsideConsent]
  (g,if g.established then when.map (·.atTime) else none)

private def later (a b : Occurrence) : Occurrence := if a.atTime ≤ b.atTime then b else a

def ServiceFile.fullyPerformedFinancial (f : ServiceFile) : Guard × Option Tick :=
  let (businessG,business) := f.history.completed f.scope financialFullSource
  let (consumerG,consumer) := f.history.consumerCompleted f.scope financialFullSource
  let chronology := match business,consumer with
    | some traderOccurred,some customerOccurred => .all [
      if traderOccurred.name == customerOccurred.name && traderOccurred.atTime != customerOccurred.atTime then
        fact financialFullSource "Erfüllung der Vertragsseiten ist derselben Identität mit zwei Zeiten zugeordnet" .disputed else .top,
      f.expressRequestForFullPerformance.guard "Vollständige beiderseitige Erfüllung beruht auf dem ausdrücklichen Wunsch"
        [financialFullSource] (fun desire => .all [
          desire.qualifies f.scope f.history financialFullSource "Beide Seiten erfüllen vollständig auf ausdrücklichen Wunsch des Verbrauchers",
          chronological desire.act traderOccurred financialFullSource "Ausdrücklicher Wunsch liegt vor der vollständigen Erfüllung des Unternehmers"
            desire.precedesTriggerAtSameTick,
          chronological desire.act customerOccurred financialFullSource "Ausdrücklicher Wunsch liegt vor der vollständigen Erfüllung des Verbrauchers"
            desire.precedesTriggerAtSameTick]),
      f.exercise.afterFullPerformance f.scope traderOccurred customerOccurred]
    | _,_ => gap financialFullSource "Vollständige Erfüllung auf beiden Seiten ist zeitlich zugeordnet"
  let g := Guard.all [f.base financialFullSource,f.scope.finance.guard,businessG,consumerG,chronology]
  (g,if g.established then (later <$> business <*> consumer).map (·.atTime) else none)

structure ExternalDigitalDocument where
  contract : String
  consumer : String
  business : String
  provision : Occurrence
  qualifiedUnder312f : Evidence := .unknown
  deriving Repr

inductive DigitalConfirmation where
  | checked (source : ConsumerContractDuties.Facts)
  | external (evidence : ExternalDigitalDocument)
  | unknown | disputed
  deriving Repr

private def matchingContractDocumentation (f : ConsumerContractDuties.Facts) (c : Scope) : Bool :=
  let target := c.withdrawal.contract
  f.scope.contract.id == target.id && f.scope.contract.business == target.business &&
    f.scope.contract.customer == target.customer && f.scope.contract.atTime == target.atTime &&
    f.scope.asOf == c.withdrawal.asOf

def DigitalConfirmation.verified (k : DigitalConfirmation) (c : Scope) : Guard × Option Occurrence :=
  let target := c.withdrawal.contract
  let (g,when) := match k with
    | .external d => (Guard.all [
        .check "Bestätigung betrifft denselben Vertrag und dieselben Vertragsparteien"
          (d.contract == target.id && d.business == target.business && d.consumer == target.customer),
        d.provision.observed c.withdrawal.asOf "Unternehmer stellt Vertragsbestätigung zur Verfügung" [digitalConfirmationSource],
        .check "Bestätigung wurde frühestens bei Vertragsschluss zur Verfügung gestellt" (target.atTime ≤ d.provision.atTime),
        fact digitalConfirmationSource "Die bezeichnete Bestätigung nach § 312f ist geprüft rechtmäßig bereitgestellt"
          d.qualifiedUnder312f],some d.provision)
    | .checked f =>
      if !matchingContractDocumentation f c then
        (gap digitalConfirmationSource "Vertragsdokumentation nach § 312f ist demselben Vertrag zugeordnet",none)
      else (.any [f.outsideConfirmation,f.distanceConfirmation],f.confirmations.confirmation.selected.map (·.event))
    | .unknown => (gap digitalConfirmationSource "Zugeordnete Bestätigung nach § 312f wurde bereitgestellt",none)
    | .disputed => (fact digitalConfirmationSource "Bereitstellung der Bestätigung nach § 312f ist streitig" .disputed,none)
  (g,if g.established then when else none)

structure DigitalFile where
  scope : Scope
  history : PerformanceHistory
  digitalContentWithoutPhysicalMedium : Evidence := .unknown
  consumerOwesPrice : Evidence := .unknown
  expressAdvanceConsent : Record ConsumerDecision := {}
  acknowledgedLossAtBeginning : Record ConsumerDecision := {}
  confirmation : DigitalConfirmation := .unknown
  deriving Repr

def DigitalFile.base (f : DigitalFile) (source : String) : Guard := .all [
  f.scope.bound source,
  fact source "Vertragsgegenstand sind nicht auf einem körperlichen Datenträger befindliche digitale Inhalte"
    f.digitalContentWithoutPhysicalMedium]

def DigitalFile.begun (f : DigitalFile) : Guard × Option Occurrence :=
  f.history.started f.scope digitalStartSource

def DigitalFile.advanceConsent (f : DigitalFile) : Guard :=
  f.expressAdvanceConsent.guard "Vorherige ausdrückliche Zustimmung zur digitalen Leistung vor Fristablauf"
    [digitalConsentSource] fun d =>
      d.before f.scope f.history f.begun digitalConsentSource
        "Verbraucher hat ausdrücklich dem digitalen Leistungsbeginn vor Ablauf der Widerrufsfrist zugestimmt"

def DigitalFile.lossAcknowledged (f : DigitalFile) : Guard :=
  f.acknowledgedLossAtBeginning.guard "Verbraucher hatte bestätigt, dass er durch seine Zustimmung mit Beginn das Widerrufsrecht verliert"
    [digitalKnowledgeSource] fun d =>
      d.before f.scope f.history f.begun digitalKnowledgeSource
        "Kenntnisbestätigung erstreckt sich auf den Verlust durch diese Zustimmung mit Beginn der digitalen Leistung"

private def matchesDocumentedEvent (expected identified : Occurrence) (label : String) : Guard :=
  let agrees := sameTimeForSameEvent expected identified digitalConfirmationSource
  if !agrees.established then agrees
  else .check label (expected.name == identified.name && expected.atTime == identified.atTime)

private def DigitalFile.matchesDocumentedDecision (f : DigitalFile) (observed : Record ConsumerDecision)
    (documented : Record ConsumerContractDuties.DigitalDeclaration) (label : String) : Guard :=
  match observed.selected with
  | some decision =>
    documented.guard label [digitalConfirmationSource] fun row => .all [
      matchesDocumentedEvent decision.act row.event label,
      row.event.observed f.scope.withdrawal.asOf label [digitalConfirmationSource],
      fact digitalConfirmationSource "Dokumentationsakte bestätigt den konkreten erforderlichen Erklärungsinhalt"
        row.relevantExpressContent]
  | none => gap digitalConfirmationSource label

private def DigitalFile.checkedDocumentDetails (f : DigitalFile) (proof : ConsumerContractDuties.Facts) : Guard :=
  let typing := proof.confirmations.digital
  if !matchingContractDocumentation proof f.scope || proof.subject != f.history.promisedPerformance then
    gap digitalConfirmationSource "§-312f-Dokumentation ist demselben Vertrag und genau der bezeichneten digitalen Leistung zugeordnet"
  else if f.digitalContentWithoutPhysicalMedium == .yes &&
      (typing.suppliedDigitalContent327 == .no || typing.noPhysicalMedium == .no) then
    fact digitalConfirmationSource "Leistungsakte und derselben Leistung zugeordnete Vertragsdokumentation widersprechen sich zur Einordnung des körperlosen digitalen Inhalts"
      .disputed
  else .all [
    fact digitalConfirmationSource "Auch die Vertragsdokumentation prüft einen digitalen Inhalt nach § 327 Absatz 2 Satz 1"
      typing.suppliedDigitalContent327,
    fact digitalConfirmationSource "Auch die Vertragsdokumentation prüft denselben Inhalt ohne körperlichen Datenträger"
      typing.noPhysicalMedium,
    f.matchesDocumentedDecision f.expressAdvanceConsent typing.beforeExpiryConsent
      "Dokumentierter vorzeitiger Leistungsbeginn bezieht sich auf genau die festgestellte Zustimmung",
    f.matchesDocumentedDecision f.acknowledgedLossAtBeginning typing.lossAcknowledgement
      "Dokumentierte Kenntnisbestätigung ist genau die festgestellte Erklärung",
    match f.begun.2 with
    | some start => typing.implementationStarts.guard "Beginn genau derselben digitalen Leistung" [digitalConfirmationSource]
      (fun performanceStart => .all [
        matchesDocumentedEvent start performanceStart "Beide Akten führen den gleichen tatsächlichen Leistungsbeginn",
        performanceStart.observed f.scope.withdrawal.asOf "Leistungsbeginn in der Dokumentationsakte" [digitalConfirmationSource]])
    | none => gap digitalConfirmationSource "Die Vergleichsdokumentation ist dem konkreten digitalen Leistungsbeginn zugeordnet",
    proof.confirmations.confirmation.guard "Zugeordnete Bestätigung hält beide Erklärungen fest" [digitalConfirmationSource]
      (fun document => .all [
        fact digitalConfirmationSource "Bestätigung hält die bereits tatsächlich erteilte Zustimmung fest" document.statesPriorExpressConsent,
        fact digitalConfirmationSource "Bestätigung hält die bereits tatsächlich gegebene Kenntnisbestätigung fest" document.statesPriorAcknowledgment])]

def DigitalFile.properConfirmation (f : DigitalFile) : Guard × Option Occurrence :=
  let (provided,when) := f.confirmation.verified f.scope
  let details := match f.confirmation with
    | .checked proof => f.checkedDocumentDetails proof
    | _ => .top
  let reviewed := if details.gaps.any (·.evidence == .disputed) then details
    else Guard.all [provided,details]
  (reviewed,if reviewed.established then when else none)

def DigitalFile.freeStarted (f : DigitalFile) : Guard × Option Tick :=
  let (began,when) := f.begun
  let g := Guard.all [f.base freeDigitalSource,began,
    .deny (fact freeDigitalSource "Der Vertrag verpflichtet seinen Verbraucher zur Zahlung eines Preises" f.consumerOwesPrice)]
  (g,if g.established then when.map (·.atTime) else none)

def DigitalFile.paidStarted (f : DigitalFile) : Guard × Option Tick :=
  let (start,startEvent) := f.begun
  let (confirmed,confirmationEvent) := f.properConfirmation
  let coherent := match startEvent,confirmationEvent with
    | some a,some b =>
      if a.name == b.name && a.atTime != b.atTime then
        fact digitalConfirmationSource "Bereitstellung der Bestätigung und Leistung verwenden dieselbe Kennung mit verschiedenen Zeitpunkten"
          .disputed else .top
    | _,_ => .top
  let g := Guard.all [f.base paidDigitalSource,
    fact paidDigitalSource "Der Vertrag verpflichtet seinen Verbraucher zur Zahlung eines Preises" f.consumerOwesPrice,
    start,f.advanceConsent,f.lossAcknowledged,confirmed,coherent,
    decisionsCoherent f.expressAdvanceConsent f.acknowledgedLossAtBeginning digitalKnowledgeSource]
  (g,if g.established then (later <$> startEvent <*> confirmationEvent).map (·.atTime) else none)

end GermanLegalLean.BGB.DistanceWithdrawalPerformance
