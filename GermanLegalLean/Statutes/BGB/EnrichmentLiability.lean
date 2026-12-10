import GermanLegalLean.Statutes.BGB.EnrichmentScope

namespace GermanLegalLean.BGB.EnrichmentLiability

open EnrichmentClaims (Benefit BenefitKey)
open EnrichmentScope (RestitutionBasis)
open PerformanceBreach (Occurrence)
open ProhibitedRestitution (ViolationReview ViolationCategory)
open SuretyAgreement (fact gap)

abbrev actualPendencySource := "bgb.818.4.1.general-rules-apply-on-actual-pendency-of-the-restitution-claim"
abbrev existingKnowledgeSource := "bgb.819.1.1.knowledge-of-the-defect-at-receipt-triggers-liability-from-receipt"
abbrev laterKnowledgeSource := "bgb.819.1.1.later-knowledge-triggers-liability-from-actual-knowledge"
abbrev illegalAcceptanceSource := "bgb.819.2.1.illegal-acceptance-triggers-liability-from-receipt"
abbrev immoralAcceptanceSource := "bgb.819.2.1.immoral-acceptance-triggers-liability-from-receipt"

structure ReceiptKey where
  benefit : BenefitKey
  act : String
  receivedAt : Tick
  deriving BEq, Repr

def ReceiptKey.fromBenefit (benefit : Benefit) : ReceiptKey :=
  ⟨benefit.key,benefit.received.name,benefit.received.atTime⟩

inductive LiabilityMeasure where
  | generalRulesOnActualPendency
  | generalRulesAsIfPending
  deriving BEq, Repr

structure ActualPendency where
  item : ReceiptKey
  action : String
  establishment : Occurrence
  legallyPendingFrom : Tick
  thisReturnClaimBecamePending : Evidence := .unknown
  deriving Repr

def ActualPendency.applies (entry : ActualPendency) (basis : RestitutionBasis) (asOf : Tick) : Guard :=
  let b := basis.original
  if entry.item != ReceiptKey.fromBenefit b || entry.action.isEmpty then
    gap actualPendencySource "Tatsächliche Rechtshängigkeit genau des Anspruchs auf Herausgabe dieses Vorteils"
  else .all [basis.established asOf,
    entry.establishment.observed asOf ("Beleg der Rechtshängigkeit des Anspruchs in " ++ entry.action) [actualPendencySource],
    .check s!"Rechtlich bestimmter Beginn der Rechtshängigkeit t={entry.legallyPendingFrom}"
      (b.received.atTime ≤ entry.legallyPendingFrom && entry.legallyPendingFrom ≤ asOf),
    fact actualPendencySource "Dieser konkrete Anspruch ist zum bestimmten Zeitpunkt rechtshängig geworden"
      entry.thisReturnClaimBecamePending]

def ActualPendency.finding (entry : ActualPendency) (basis : RestitutionBasis) (asOf : Tick) : Branch LiabilityMeasure :=
  ⟨"enrichment-actual-pendency",[actualPendencySource],basis.original.key.subject,.generalRulesOnActualPendency,
    entry.applies basis asOf,some entry.legallyPendingFrom⟩

structure DefectEvidence where
  item : ReceiptKey
  grounds : String
  missingFrom : Tick
  thisDefectAffectsThisBenefit : Evidence := .unknown
  deriving Repr

def DefectEvidence.binds (defect : DefectEvidence) (basis : RestitutionBasis) (source : String) : Guard :=
  match basis with
  | .enrichment r .subsequentLoss =>
    match r.enrichment.groundLoss with
    | none => gap source "Der später weggefallene ursprüngliche Rechtsgrund ist konkret festgestellt"
    | some loss =>
      if defect.grounds != loss.title then gap source "Kenntnisbefund über genau den weggefallenen Titel"
      else if defect.missingFrom != loss.ended.atTime then
        fact source "Zeitpunkt des für denselben Titel erfassten Rechtsgrundmangels widerspricht dem festgestellten Wegfall" .disputed
      else .top
  | .enrichment r .failedPurpose =>
    match r.enrichment.agreedPurpose with
    | none => gap source "Beurteilter Ausfall des konkreten Leistungszwecks"
    | some (purpose, outcome) =>
      if defect.grounds != purpose.specificPurpose then gap source "Kenntnisbefund über genau den ausgebliebenen Erfolg"
      else if defect.missingFrom != outcome.determined.atTime then
        fact source "Zeitpunkt des auf denselben Erfolg bezogenen Mangels widerspricht dem festgestellten Nichteintritt" .disputed
      else .top
  | .enrichment r .initialPerformance | .enrichment r .initialNonPerformance =>
    if !r.enrichment.initial.title.isEmpty && defect.grounds != r.enrichment.initial.title then
      gap source "Kenntnisbefund über den bei Empfang fehlenden konkret bezeichneten Rechtsgrund"
    else .check "Der bereits bei Empfang fehlende Rechtsgrund war zu diesem Zeitpunkt rechtlich mangelhaft"
      (defect.missingFrom ≤ basis.original.received.atTime)
  | _ => .top

structure DefectKnowledge where
  item : ReceiptKey
  grounds : String
  person : String
  knew : Occurrence
  positiveKnowledgeOfThatDefect : Evidence := .unknown
  knowledgeStillHeldAtReceiptIfPreviouslyKnown : Evidence := .unknown
  firstLearnedAtThisTimeIfAfterReceipt : Evidence := .unknown
  alreadyKnownOnReceiptWhenEventsShareTheSameTime : Evidence := .unknown
  deriving Repr

inductive KnowledgeRoute where | atReceipt | learnedLater
  deriving BEq, Repr

def KnowledgeRoute.source : KnowledgeRoute → String
  | .atReceipt => existingKnowledgeSource
  | .learnedLater => laterKnowledgeSource

def DefectKnowledge.applies (awareness : DefectKnowledge) (defect : DefectEvidence)
    (route : KnowledgeRoute) (basis : RestitutionBasis) (asOf : Tick) : Guard :=
  let b := basis.original
  let key := ReceiptKey.fromBenefit b
  let source := route.source
  if awareness.item != key || defect.item != key || awareness.person != b.key.recipient ||
      awareness.grounds != defect.grounds || defect.grounds.isEmpty then
    gap source "Kenntnis der empfangenden Person vom konkret bezeichneten Mangel gerade bei diesem Vorteil"
  else .all [basis.established asOf,
    awareness.knew.observed asOf "Belegter Vorgang, der die positive Kenntnis trägt" [source],
    defect.binds basis source,
    if awareness.knew.name == b.received.name && awareness.knew.atTime != b.received.atTime then
      fact source "Die einheitliche Ereigniskennung von Kenntnis und Empfang hat widersprüchliche Zeitpunkte" .disputed
    else .top,
    .check "Der konkret bekannte Rechtsgrundmangel lag bei der belegten Kenntnis bereits vor"
      (defect.missingFrom ≤ awareness.knew.atTime),
    fact source "Der bezeichnete Mangel betrifft gerade den Rechtsgrund dieses konkret empfangenen Vorteils"
      defect.thisDefectAffectsThisBenefit,
    fact source "Der Empfänger hatte im bezeichneten Zeitpunkt positive Kenntnis von diesem Mangel"
      awareness.positiveKnowledgeOfThatDefect,
    match route with
    | .atReceipt => .all [
        .check "Die dokumentierte Kenntnis bestand beim Empfang oder war bereits zuvor erlangt worden"
          (awareness.knew.atTime ≤ b.received.atTime),
        if awareness.knew.atTime < b.received.atTime then
          fact source "Die zuvor erlangte positive Kenntnis bestand bei Empfang noch fort"
            awareness.knowledgeStillHeldAtReceiptIfPreviouslyKnown
        else if awareness.knew.name == b.received.name then .top
        else fact source "Die im selben Zeitabschnitt gesondert belegte Kenntnis bestand bei Empfang bereits"
          awareness.alreadyKnownOnReceiptWhenEventsShareTheSameTime]
    | .learnedLater => .all [
        if b.received.atTime == awareness.knew.atTime && awareness.knew.name != b.received.name then
          .deny (fact source "Die im selben Zeitabschnitt belegte Kenntnis bestand bereits bei Empfang"
            awareness.alreadyKnownOnReceiptWhenEventsShareTheSameTime)
        else .check "Die belegte Kenntniserlangung erfolgte nach dem Empfang" (b.received.atTime < awareness.knew.atTime),
        fact source "Der Empfänger erfuhr zu diesem Zeitpunkt erstmals vom konkret bezeichneten Mangel"
          awareness.firstLearnedAtThisTimeIfAfterReceipt]]

def DefectKnowledge.finding (awareness : DefectKnowledge) (defect : DefectEvidence)
    (route : KnowledgeRoute) (basis : RestitutionBasis) (asOf : Tick) : Branch LiabilityMeasure :=
  let (id, start) := match route with
    | .atReceipt => ("enrichment-defect-known-on-receipt",basis.original.received.atTime)
    | .learnedLater => ("enrichment-defect-known-later",awareness.knew.atTime)
  ⟨id,[route.source],basis.original.key.subject,.generalRulesAsIfPending,
    awareness.applies defect route basis asOf,some start⟩

structure ViolationByAcceptance where
  receipt : ReceiptKey
  accepted : Occurrence
  legalContext : String
  thisReceiptWasByThisActualAcceptance : Evidence := .unknown
  recipient : ViolationReview
  deriving Repr

def ViolationByAcceptance.source : ViolationCategory → String
  | .statutoryProhibition => illegalAcceptanceSource
  | .goodMorals => immoralAcceptanceSource

def ViolationByAcceptance.performanceEvent : RestitutionBasis → Option Occurrence
  | .enrichment chosen _ => chosen.enrichment.attribution.performanceEvent
  | .paidToNoncreditor payment => some payment.transfer
  | .prohibitedAcceptance chosen _ => chosen.acceptance.enrichment.attribution.performanceEvent
  | _ => none

def ViolationByAcceptance.applies (violation : ViolationByAcceptance) (kind : ViolationCategory)
    (basis : RestitutionBasis) (asOf : Tick) : Guard :=
  let b := basis.original
  let source := ViolationByAcceptance.source kind
  if violation.receipt != ReceiptKey.fromBenefit b || violation.legalContext.isEmpty then
    gap source "Beurteilung der Annahme gerade der tatsächlich empfangenen Leistung und ihres rechtlichen Zusammenhangs"
  else .all [basis.established asOf,
    violation.accepted.observed asOf "Belegte tatsächliche Annahme der Leistung" [source],
    fact source "Dies ist die zur erfassten Leistung gehörige tatsächliche Annahme durch den Empfänger"
      violation.thisReceiptWasByThisActualAcceptance,
    match ViolationByAcceptance.performanceEvent basis with
    | none => gap source "Erfasster Zeitpunkt der tatsächlich bewirkten Leistung"
    | some performed => .check "Leistung, zugeordnete Annahme und Empfang sind zeitlich miteinander vereinbar"
        (performed.atTime ≤ violation.accepted.atTime && violation.accepted.atTime ≤ b.received.atTime),
    violation.recipient.established kind b.key violation.legalContext b.key.recipient violation.accepted source]

def ViolationByAcceptance.finding (violation : ViolationByAcceptance) (kind : ViolationCategory)
    (basis : RestitutionBasis) (asOf : Tick) : Branch LiabilityMeasure :=
  let id := match kind with
    | .statutoryProhibition => "enrichment-liability-statutory-violation"
    | .goodMorals => "enrichment-liability-immoral-acceptance"
  ⟨id,[ViolationByAcceptance.source kind],basis.original.key.subject,.generalRulesAsIfPending,
    violation.applies kind basis asOf,some basis.original.received.atTime⟩

end GermanLegalLean.BGB.EnrichmentLiability
