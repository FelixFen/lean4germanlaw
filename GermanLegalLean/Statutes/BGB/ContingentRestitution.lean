import GermanLegalLean.Statutes.BGB.EnrichmentLiability

namespace GermanLegalLean.BGB.ContingentRestitution

open EnrichmentClaims (Review)
open EnrichmentScope (RestitutionBasis RestitutionItem FurtherBenefit BalanceAtReview Valuation)
open EnrichmentLiability (ReceiptKey LiabilityMeasure)
open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)

abbrev uncertainPurposeSource := "bgb.820.1.1.failed-purpose-contemplated-as-uncertain-triggers-liability-from-receipt"
abbrev uncertainGroundSource := "bgb.820.1.2.envisaged-later-loss-of-the-legal-ground-triggers-liability-from-receipt"
abbrev interestSource := "bgb.820.2.1.interest-from-actual-knowledge-of-purpose-failure-or-loss-of-ground"
abbrev usesSource := "bgb.820.2.1.yields-are-limited-by-enrichment-remaining-when-the-recipient-learns"

inductive ConditionSubject where
  | purpose (name : String)
  | legalGround (name : String)
  deriving BEq, Repr

def ConditionSubject.source : ConditionSubject → String
  | .purpose _ => uncertainPurposeSource
  | .legalGround _ => uncertainGroundSource

structure ContingentRecovery where
  receipt : ReceiptKey
  concerns : ConditionSubject
  termsEstablished : Occurrence
  includedInThisLegalTransaction : Evidence := .unknown
  anticipatedUncertaintyOrPossibleLoss : Evidence := .unknown
  deriving Repr

def ContingentRecovery.reviewFor (caseFile : ContingentRecovery) (basis : RestitutionBasis) : Option Review :=
  match caseFile.concerns,basis with
  | .purpose _,.enrichment selected .failedPurpose => some selected.enrichment
  | .legalGround _,.enrichment selected .subsequentLoss => some selected.enrichment
  | _,_ => none

def ContingentRecovery.events (caseFile : ContingentRecovery) (r : Review) : Option (Occurrence × Occurrence) :=
  match caseFile.concerns with
  | .purpose name =>
    match r.agreedPurpose,r.attribution.performanceEvent with
    | some (aim,result),some provided =>
      if name == aim.specificPurpose then some (provided,result.determined) else none
    | _,_ => none
  | .legalGround name =>
    match r.groundLoss,r.attribution.performanceEvent with
    | some loss,some provided =>
      if name == r.initial.title && name == loss.title then some (provided,loss.ended) else none
    | _,_ => none

def ContingentRecovery.applies (caseFile : ContingentRecovery) (basis : RestitutionBasis) (asOf : Tick) : Guard :=
  let source := caseFile.concerns.source
  let original := ReceiptKey.fromBenefit basis.original
  if caseFile.receipt != original then
    gap source "Vertraglich erfasste Unsicherheit gerade beim Rechtsgrund oder Leistungszweck dieses Erwerbs"
  else .all [basis.established asOf,
    caseFile.termsEstablished.observed asOf "Zeitlich belegter Vertragsinhalt zur Unsicherheit" [source],
    fact source "Die Zuordnung der möglichen Änderung ergibt sich aus genau diesem Rechtsgeschäft"
      caseFile.includedInThisLegalTransaction,
    fact source "Die Rechtsgeschäftsparteien behandelten diesen Erfolg als ungewiss oder den Wegfall des Titels als möglich"
      caseFile.anticipatedUncertaintyOrPossibleLoss,
    match caseFile.reviewFor basis with
    | none => gap source "Einschlägige leistungsbezogene Herausgabeprüfung aus demselben Nichteintritt oder Rechtsgrundwegfall"
    | some r =>
      match caseFile.events r with
      | none => gap source "Identifizierte tatsächliche Leistung und konkreter Nichteintritt oder Rechtsgrundwegfall"
      | some (provided,_) => .all [
          .check "Die bezeichnete Unsicherheit war spätestens bei Bewirkung in das Rechtsgeschäft einbezogen"
            (caseFile.termsEstablished.atTime ≤ provided.atTime),
          r.attribution.performance r.benefit asOf source]]

def ContingentRecovery.liability (caseFile : ContingentRecovery) (basis : RestitutionBasis) (asOf : Tick) : Branch LiabilityMeasure :=
  let id := match caseFile.concerns with
    | .purpose _ => "enrichment-uncertainty-purpose-failed"
    | .legalGround _ => "enrichment-uncertainty-ground-lost"
  ⟨id,[caseFile.concerns.source],basis.original.key.subject,.generalRulesAsIfPending,
    caseFile.applies basis asOf,some basis.original.received.atTime⟩

structure OutcomeKnowledge where
  receipt : ReceiptKey
  outcome : ConditionSubject
  learnedBy : String
  learned : Occurrence
  actuallyLearnedTheRealOutcome : Evidence := .unknown
  firstKnewThisOutcomeAtThatTime : Evidence := .unknown
  deriving Repr

def OutcomeKnowledge.established (knowledge : OutcomeKnowledge) (caseFile : ContingentRecovery)
    (basis : RestitutionBasis) (asOf : Tick) (source : String) : Guard :=
  let b := basis.original
  if knowledge.receipt != ReceiptKey.fromBenefit b || knowledge.outcome != caseFile.concerns ||
      knowledge.learnedBy != b.key.recipient then
    gap source "Tatsächliche Kenntnis des Empfängers gerade vom bezeichneten Nichteintritt oder Rechtsgrundwegfall"
  else .all [caseFile.applies basis asOf,knowledge.learned.observed asOf "Beleg der Kenntnis vom wirklichen Ausgang" [source],
    match (caseFile.reviewFor basis).bind caseFile.events with
    | none => gap source "Rechtsgrundwegfall oder Ausbleiben des Erfolgs zu einem ermittelten Zeitpunkt"
    | some (_,outcome) => .check "Der konkrete Ausgang lag bei der Kenntnis bereits vor" (outcome.atTime ≤ knowledge.learned.atTime),
    fact source "Der Empfänger erfuhr vom tatsächlichen statt nur vom möglichen Nichteintritt oder Wegfall"
      knowledge.actuallyLearnedTheRealOutcome,
    fact source "Dies ist der maßgebliche Zeitpunkt der erstmaligen Kenntniserlangung" knowledge.firstKnewThisOutcomeAtThatTime]

def OutcomeKnowledge.interestFrom (knowledge : OutcomeKnowledge) (caseFile : ContingentRecovery)
    (basis : RestitutionBasis) (asOf : Tick) : Branch String :=
  ⟨"enrichment-interest-after-knowledge",[interestSource],basis.original.key.subject,
    "Auf diesem Haftungsweg beginnt die Verzinsung mit der tatsächlichen Kenntniserlangung, sofern für die Forderung Zinsen geschuldet sind.",
    knowledge.established caseFile basis asOf interestSource,some knowledge.learned.atTime⟩

def OutcomeKnowledge.yieldLimit (knowledge : OutcomeKnowledge) (caseFile : ContingentRecovery)
    (basis : RestitutionBasis) (yield : FurtherBenefit) (balance : BalanceAtReview) (valuation : Valuation)
    (asOf : Tick) : Guard :=
  .all [knowledge.established caseFile basis asOf usesSource,
    match yield.kind with
    | .yield .. => yield.included basis asOf
    | _ => .bottom,
    .check "Die erfasste Nutzung war zum Zeitpunkt der Kenntnis bereits gezogen"
      (yield.acquired.received.atTime ≤ knowledge.learned.atTime),
    balance.limitsRestitution (.further basis yield) valuation knowledge.learned.atTime]

end GermanLegalLean.BGB.ContingentRestitution
