import GermanLegalLean.Statutes.BGB.EnrichmentClaims

namespace GermanLegalLean.BGB.UnauthorizedEnrichment

open EnrichmentClaims (Benefit BenefitKey)
open PerformanceBreach (Occurrence)
open SuretyAgreement (PrincipalKey fact gap)

abbrev dispositionSource := "bgb.816.1.1.nonentitled-disposer-surrenders-what-the-effective-disposition-produced"
abbrev directAdvantageSource := "bgb.816.1.2.direct-legal-beneficiary-of-effective-gratuitous-disposition-surrenders-advantage"
abbrev paymentSource := "bgb.816.2.1.nonentitled-recipient-surrenders-performance-effective-against-entitled-person"

structure DispositionKey where
  disposition : String
  subject : String
  disposer : String
  entitled : String
  deriving BEq, Repr

def DispositionKey.identified (key : DispositionKey) : Bool :=
  !key.disposition.isEmpty && !key.subject.isEmpty && !key.disposer.isEmpty && !key.entitled.isEmpty &&
    key.disposer != key.entitled

inductive EffectScope where
  | disposition (key : DispositionKey) (actedAt : Tick)
  | performance (debt : PrincipalKey) (benefit : BenefitKey) (performedAt : Tick)
  deriving BEq, Repr

/-- The legal effect and the evidence from which it is assessed may have different dates. -/
structure Opposability where
  scope : EffectScope
  assessment : Occurrence
  effectiveFrom : Tick
  legallyEffectiveAgainstThisPerson : Evidence := .unknown
  deriving Repr

def Opposability.established (effect : Opposability) (expected : EffectScope) (act : Occurrence)
    (asOf : Tick) (source : String) : Guard :=
  if effect.scope != expected then
    gap source "Wirksamkeitsprüfung für genau diese Handlung, diesen Gegenstand oder Anspruch und die berechtigte Person"
  else .all [effect.assessment.observed asOf "Beleg der Wirksamkeitsbeurteilung" [source],
    .check s!"Ermittelte Wirkung ab t={effect.effectiveFrom} ab der Handlung und bis zum Bezugspunkt"
      (act.atTime ≤ effect.effectiveFrom && effect.effectiveFrom ≤ asOf),
    .check "Die erfasste Beurteilung betrifft die bereits geschehene Handlung" (act.atTime ≤ effect.assessment.atTime),
    fact source "Genau diese Handlung ist gegenüber der maßgeblichen berechtigten Person wirksam"
      effect.legallyEffectiveAgainstThisPerson]

structure Disposition where
  key : DispositionKey
  act : Occurrence
  opposability : Opposability
  accomplishedARealDispositionOfThisSubject : Evidence := .unknown
  entitledHeldTheRightAtDisposition : Evidence := .unknown
  disposerLackedPowerInThisScope : Evidence := .unknown
  gratuitous : Evidence := .unknown
  pinnedNormApplies : Evidence := .unknown
  deriving Repr

def Disposition.eligible (record : Disposition) (asOf : Tick) (source : String) : Guard :=
  .all [.check "Verfügung, Gegenstand, verfügende und berechtigte Person entsprechen der Fallakte"
      (record.key.identified && record.key.disposition == record.act.name),
    record.act.observed asOf "Tatsächlich vollzogene Verfügung über den Gegenstand" [source],
    fact source "Die konkrete Handlung ist eine Verfügung über den bezeichneten Gegenstand"
      record.accomplishedARealDispositionOfThisSubject,
    fact source "Die bezeichnete berechtigte Person hatte das Recht bei der Verfügung"
      record.entitledHeldTheRightAtDisposition,
    fact source "Die verfügende Person war im maßgeblichen Umfang nicht verfügungsberechtigt"
      record.disposerLackedPowerInThisScope,
    record.opposability.established (.disposition record.key record.act.atTime) record.act asOf source,
    fact source "§ 816 BGB in der gepinnten Fassung ist für den Vorgang anwendbar" record.pinnedNormApplies]

structure DispositionGain where
  disposition : DispositionKey
  obtained : Benefit
  obtainedThroughThisDisposition : Evidence := .unknown
  deriving Repr

def DispositionGain.disposerMustSurrender (gain : DispositionGain) (record : Disposition) (asOf : Tick) : Guard :=
  let key := record.key
  .all [record.eligible asOf dispositionSource,
    if gain.disposition != key || gain.obtained.key.claimant != key.entitled ||
        gain.obtained.key.recipient != key.disposer || gain.obtained.key.exchange != key.disposition then
      gap dispositionSource "Erlangter Vorteil gerade des Verfügenden gegenüber der bestimmten berechtigten Person"
    else .all [gain.obtained.acquired asOf dispositionSource,
      fact dispositionSource "Dieser Vorteil wurde gerade durch die bestimmte Verfügung erlangt"
        gain.obtainedThroughThisDisposition]]

structure DirectLegalGain where
  benefit : DispositionGain
  legalPosition : String
  acquiredThisLegalPositionFromTheDisposal : Evidence := .unknown
  deriving Repr

def DirectLegalGain.beneficiaryMustSurrender (gain : DirectLegalGain) (record : Disposition)
    (asOf : Tick) : Guard :=
  let key := record.key
  let actual := gain.benefit.obtained
  .all [record.eligible asOf directAdvantageSource,
    fact directAdvantageSource "Die konkret geprüfte Verfügung ist unentgeltlich" record.gratuitous,
    if gain.benefit.disposition != key || actual.key.claimant != key.entitled ||
        actual.key.recipient == key.disposer || actual.key.exchange != key.disposition || gain.legalPosition.isEmpty then
      gap directAdvantageSource "Konkret bezeichneter rechtlicher Vorteil eines Dritten aus der geprüften Verfügung"
    else .all [actual.acquired asOf directAdvantageSource,
      .check "Der Erwerb der Rechtsposition erfolgte frühestens bei der Verfügung"
        (record.act.atTime ≤ actual.received.atTime),
      fact directAdvantageSource ("Der festgestellte Zufluss umfasst die erworbene Rechtsposition " ++ gain.legalPosition)
        gain.acquiredThisLegalPositionFromTheDisposal,
      fact directAdvantageSource "Der Vorteil wurde unmittelbar durch die bezeichnete Verfügung erworben"
        gain.benefit.obtainedThroughThisDisposition]]

structure PaymentToNoncreditor where
  debt : PrincipalKey
  providedBy : String
  transfer : Occurrence
  received : Benefit
  opposability : Opposability
  actedToDischargeThisDebt : Evidence := .unknown
  recipientWasNotEntitledToThisPerformance : Evidence := .unknown
  deriving Repr

def PaymentToNoncreditor.recipientMustSurrender (payment : PaymentToNoncreditor) (asOf : Tick) : Guard :=
  .all [.check "Forderung, Leistender, tatsächlicher Empfänger und von der Forderung Berechtigter sind bestimmt"
      (payment.debt.identified && !payment.providedBy.isEmpty &&
        payment.received.key.claimant == payment.debt.creditor &&
        payment.received.key.exchange == payment.transfer.name),
    payment.transfer.observed asOf "Festgestellte Leistung auf die bezeichnete Forderung" [paymentSource],
    payment.received.acquired asOf paymentSource,
    .check "Der Empfang erfolgte frühestens bei der bezeichneten Leistung"
      (payment.transfer.atTime ≤ payment.received.received.atTime),
    fact paymentSource "Das zugeflossene Gut ist die auf genau diese Forderung bewirkte Leistung"
      payment.actedToDischargeThisDebt,
    fact paymentSource "Der tatsächliche Empfänger war für diese Leistung nicht berechtigt"
      payment.recipientWasNotEntitledToThisPerformance,
    payment.opposability.established (.performance payment.debt payment.received.key payment.transfer.atTime)
      payment.transfer asOf paymentSource]

end GermanLegalLean.BGB.UnauthorizedEnrichment
