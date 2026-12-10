import GermanLegalLean.Statutes.BGB.EnrichmentDefences

namespace GermanLegalLean.BGB.ProhibitedRestitution

open EnrichmentClaims (Benefit BenefitKey Attribution Review)
open EnrichmentDefences (Fulfillment)
open PerformanceBreach (Occurrence)
open SuretyAgreement (PrincipalKey fact gap followedBy)

abbrev prohibitionSource := "bgb.817.1.recipient-accepts-in-violation-of-a-statutory-prohibition"
abbrev moralsSource := "bgb.817.1.recipient-accepts-against-good-morals"
abbrev mutualSource := "bgb.817.2.performer-also-at-fault-bars-recovery-of-ordinary-performance"
abbrev obligationSource := "bgb.817.2.original-undertaking-excepted-from-the-mutual-violation-bar"
abbrev fulfillmentSource := "bgb.817.2.later-performance-of-the-tainted-undertaking-cannot-be-reclaimed"

structure IllegalPurpose where
  benefit : BenefitKey
  purpose : String
  fixed : Occurrence
  thisWasTheLegallyRelevantPurposeOfPerformance : Evidence := .unknown
  fixedBeforeThePerformanceIfAtSameTime : Evidence := .unknown
  deriving Repr

def IllegalPurpose.applies (aim : IllegalPurpose) (r : Review) (performed : Occurrence)
    (asOf : Tick) (source : String) : Guard :=
  if aim.benefit != r.benefit.key || aim.purpose.isEmpty then
    gap source "Rechtlich maßgebliche Zweckbestimmung für genau die bezeichnete Leistung"
  else .all [aim.fixed.observed asOf "Dokumentierte Zweckbestimmung" [source],
    followedBy aim.fixed performed aim.fixedBeforeThePerformanceIfAtSameTime source,
    fact source "Der bezeichnete Zweck bestimmte die konkret erbrachte Leistung"
      aim.thisWasTheLegallyRelevantPurposeOfPerformance]

structure ViolationEvidence where
  benefit : BenefitKey
  purpose : String
  byPerson : String
  actName : String
  atTime : Tick
  legalBasis : String
  ownRelevantViolation : Evidence := .unknown
  deriving Repr

def ViolationEvidence.established (e : ViolationEvidence) (key : BenefitKey) (purpose person : String)
    (act : Occurrence) (source label : String) : Guard :=
  if e.benefit != key || e.purpose != purpose || e.byPerson != person ||
      e.actName != act.name || e.atTime != act.atTime || e.legalBasis.isEmpty then
    gap source (label ++ " für den benannten Beteiligten und den konkret zugeordneten Vorgang")
  else fact source (label ++ " nach dem festgehaltenen Rechtsmaßstab " ++ e.legalBasis) e.ownRelevantViolation

structure ViolationReview where
  statutoryProhibition : ViolationEvidence
  goodMorals : ViolationEvidence
  deriving Repr

inductive ViolationCategory where
  | statutoryProhibition
  | goodMorals
  deriving BEq, Repr

def ViolationReview.established (review : ViolationReview) (kind : ViolationCategory) (key : BenefitKey)
    (purpose person : String) (act : Occurrence) (source : String) : Guard :=
  match kind with
  | .statutoryProhibition => review.statutoryProhibition.established key purpose person act source
      "Dieser Person zurechenbarer Verstoß gegen das bezeichnete gesetzliche Verbot"
  | .goodMorals => review.goodMorals.established key purpose person act source
      "Dieser Person zurechenbarer Verstoß gegen die guten Sitten"

structure AcceptanceReview where
  enrichment : Review
  purpose : IllegalPurpose
  accepted : Occurrence
  receiptWasByThisAcceptance : Evidence := .unknown
  recipient : ViolationReview
  deriving Repr

def AcceptanceReview.recipientViolation (acceptance : AcceptanceReview) (kind : ViolationCategory) (asOf : Tick)
    (source : String) : Guard :=
  let r := acceptance.enrichment
  let basis := match r.attribution.performanceEvent with
    | none => gap source "Tatsächlich bewirkte und diesem Zweck zugeordnete Leistung"
    | some performed => .all [acceptance.purpose.applies r performed asOf source,
        .check "Die erfasste Annahme war die Annahme der bereits bewirkten Zuwendung"
          (performed.atTime ≤ acceptance.accepted.atTime)]
  .all [r.attribution.performance r.benefit asOf source,basis,
    acceptance.accepted.observed asOf "Konkrete Annahme durch den Leistungsempfänger" [source],
    fact source "Der Empfänger erwarb den Vorteil durch die konkret erfasste Annahmehandlung"
      acceptance.receiptWasByThisAcceptance,
    .check "Die den Verstoß tragende Annahme war spätestens beim erfassten Empfang bewirkt"
      (acceptance.accepted.atTime ≤ r.benefit.received.atTime),
    acceptance.recipient.established kind r.benefit.key acceptance.purpose.purpose r.benefit.key.recipient
      acceptance.accepted source]

def AcceptanceReview.candidate (acceptance : AcceptanceReview) (asOf : Tick) : Guard :=
  .any [acceptance.recipientViolation .statutoryProhibition asOf prohibitionSource,
    acceptance.recipientViolation .goodMorals asOf moralsSource]

inductive ProvisionNature where
  | otherThanUndertaking (proved : Evidence)
  | undertaking (obligation : PrincipalKey) (actuallyEnteredThisUndertaking : Evidence)
  | unknown | disputed
  deriving Repr

def ProvisionNature.isUndertaking (nature : ProvisionNature) (benefit : Benefit) (source : String) : Guard :=
  match nature with
  | .undertaking debt entered =>
    if !debt.identified || debt.debtor != benefit.key.claimant || debt.creditor != benefit.key.recipient then
      gap source "Die eingegangene Verbindlichkeit ist dem Leistenden und dem Leistungsempfänger zuzuordnen"
    else .all [
      .check "Die erlangte Zuwendung ist als Rechtsposition erfasst"
        (match benefit.kind with | .legalPosition => true | _ => false),
      fact source "Die Leistung bestand im Eingehen der konkret bezeichneten Verbindlichkeit" entered]
  | .otherThanUndertaking proved =>
    if proved == .no then gap source "Einordnung nach dem widerlegten Befund zu einer anderen Leistung"
    else .deny (fact source "Die bewirkte Leistung bestand aus einer anderen Zuwendung als dem Eingehen einer Verbindlichkeit" proved)
  | .unknown => gap source "Rechtliche Einordnung der Leistung als Eingehung einer Verbindlichkeit oder andere Zuwendung"
  | .disputed => fact source "Einordnung der bewirkten Leistung als Eingehung einer Verbindlichkeit ist streitig" .disputed

def ProvisionNature.isOther (nature : ProvisionNature) (benefit : Benefit) (source : String) : Guard :=
  match nature with
  | .otherThanUndertaking proved =>
    if proved == .no then gap source "Einordnung nach dem widerlegten Befund zu einer anderen Leistung"
    else fact source "Die Leistung bestand aus einer anderen Zuwendung als dem Eingehen einer Verbindlichkeit" proved
  | _ =>
    let undertaking := nature.isUndertaking benefit source
    if undertaking.established false then
      gap source "Rechtliche Einordnung nach dem widerlegten Befund zu einer eingegangenen Verbindlichkeit"
    else .deny undertaking

structure ProhibitedPerformance where
  acceptance : AcceptanceReview
  performer : ViolationReview
  nature : ProvisionNature
  deriving Repr

def ProhibitedPerformance.mutualViolation (record : ProhibitedPerformance) (asOf : Tick) (source : String) : Guard :=
  let r := record.acceptance.enrichment
  let s := record.acceptance.purpose.purpose
  .all [record.acceptance.candidate asOf,
    match r.attribution.performanceEvent with
    | none => gap source "Zurechnung eines eigenen Verstoßes zur tatsächlich leistenden Person und dieser Leistung"
    | some performed => .any [record.performer.established .statutoryProhibition r.benefit.key s
          r.benefit.key.claimant performed source,
        record.performer.established .goodMorals r.benefit.key s r.benefit.key.claimant performed source]]

def ProhibitedPerformance.mutualBar (record : ProhibitedPerformance) (asOf : Tick) : Guard :=
  .all [record.mutualViolation asOf mutualSource,
    record.nature.isOther record.acceptance.enrichment.benefit mutualSource]

def ProhibitedPerformance.exceptionForUndertaking (record : ProhibitedPerformance) (asOf : Tick) : Guard :=
  .all [record.mutualViolation asOf obligationSource,
    record.nature.isUndertaking record.acceptance.enrichment.benefit obligationSource]

structure SubsequentFulfillment where
  originalUndertaking : ProhibitedPerformance
  fulfillment : Fulfillment
  afterUndertakingIfAtSameTime : Evidence := .unknown
  deriving Repr

def SubsequentFulfillment.bar (entry : SubsequentFulfillment) (performed : Review) (asOf : Tick) : Guard :=
  let original := entry.originalUndertaking
  let r := original.acceptance.enrichment
  let f := entry.fulfillment
  .all [original.exceptionForUndertaking asOf,
    match original.nature,r.attribution.performanceEvent with
    | .undertaking debt _,some undertaking =>
      let benefit := performed.benefit.key
      if debt != f.link.debt || benefit == r.benefit.key ||
          benefit.claimant != debt.debtor || benefit.recipient != debt.creditor then
        gap fulfillmentSource "Spätere Erfüllung des konkret zuvor eingegangenen Schuldverhältnisses als eigener Vorgang"
      else .all [f.established performed asOf fulfillmentSource,
        .check "Die Erfüllung ist ein eigenständiger Vorgang mit eigener Kennung" (undertaking.name != f.link.act.name),
        followedBy undertaking f.link.act entry.afterUndertakingIfAtSameTime fulfillmentSource]
    | _,_ => gap fulfillmentSource "Früher nachgewiesenes Eingehen der konkret bezeichneten Verbindlichkeit"]

inductive UndertakingConnection where
  | previous (record : SubsequentFulfillment)
  | noRelevantUndertaking (checked : Evidence)
  | unknown | disputed
  deriving Repr

def UndertakingConnection.bar (connection : UndertakingConnection) (performed : Review) (asOf : Tick) : Guard :=
  match connection with
  | .previous record => record.bar performed asOf
  | .noRelevantUndertaking checked =>
    if checked == .no then gap fulfillmentSource "Ausschlusswirkung einer konkret bezeichneten früheren Verbindlichkeit"
    else .deny (fact fulfillmentSource "Erfüllung einer entsprechend eingegangenen Verbindlichkeit ist ausdrücklich ausgeschlossen" checked)
  | .unknown => gap fulfillmentSource "Bezug der erbrachten Leistung zu einer früheren beiderseits beanstandeten Verbindlichkeit"
  | .disputed => fact fulfillmentSource "Der Bezug zu einer früheren beiderseits beanstandeten Verbindlichkeit ist streitig" .disputed

def ProhibitedPerformance.recovery (record : ProhibitedPerformance) (connection : UndertakingConnection)
    (asOf : Tick) : Guard :=
  .all [record.acceptance.candidate asOf,
    .deny (.any [record.mutualBar asOf,connection.bar record.acceptance.enrichment asOf])]

end GermanLegalLean.BGB.ProhibitedRestitution
