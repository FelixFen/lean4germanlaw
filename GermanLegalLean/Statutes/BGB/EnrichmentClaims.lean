import GermanLegalLean.Statutes.BGB.DebtInstruments

namespace GermanLegalLean.BGB.EnrichmentClaims

open SuretyAgreement (fact gap followedBy PrincipalKey)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev performanceSource := "bgb.812.1.1.restitution-for-benefit-by-performance-without-legal-ground"
abbrev otherAcquisitionSource := "bgb.812.1.1.restitution-for-other-benefit-at-claimants-expense-without-legal-ground"
abbrev basisLostSource := "bgb.812.1.2.restitution-after-subsequent-loss-of-legal-ground"
abbrev purposeSource := "bgb.812.1.2.restitution-when-the-specifically-agreed-purpose-fails"
abbrev acknowledgmentSource := "bgb.812.2.1.contractual-acknowledgment-of-existence-or-nonexistence-counts-as-performance"

structure BenefitKey where
  exchange : String
  subject : String
  claimant : String
  recipient : String
  deriving BEq, Repr

def BenefitKey.identified (key : BenefitKey) : Bool :=
  !key.exchange.isEmpty && !key.subject.isEmpty && !key.claimant.isEmpty && !key.recipient.isEmpty &&
    key.claimant != key.recipient

inductive BenefitKind where
  | money (currency : String) (amount : Datum Nat)
  | physicalThing
  | legalPosition
  deriving Repr

structure Benefit where
  key : BenefitKey
  kind : BenefitKind
  received : Occurrence
  actuallyGainedTheIdentifiedBenefit : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def Benefit.acquired (benefit : Benefit) (asOf : Tick) (source : String) : Guard :=
  let receipt :=
    if benefit.received.established == .no && benefit.actuallyGainedTheIdentifiedBenefit == .yes then
      fact source "Belege zum Zufluss desselben konkret bezeichneten Vorteils widersprechen sich" .disputed
    else benefit.received.observed asOf "Tatsächlicher Zufluss des bezeichneten Vorteils an den Empfänger" [source]
  .all [.check "Empfänger, Anspruchsteller und erlangter Vorteil aus dem Vorgang sind bestimmt" benefit.key.identified,
    receipt,
    fact source "Der konkret bezeichnete Vorteil wurde durch genau diesen Empfänger erworben"
      benefit.actuallyGainedTheIdentifiedBenefit,
    fact source "Die geprüfte Bereicherungsnorm ist für den konkreten Vorgang zeitlich anwendbar" benefit.pinnedLawApplies,
    match benefit.kind with
    | .money _ (.found 0) =>
      fact source "Belegter Betrag null widerspricht dem behaupteten Erwerb des bezeichneten Geldvorteils"
        (if benefit.actuallyGainedTheIdentifiedBenefit == .yes then .disputed else .no)
    | .money currency _ => .check "Die Währung des Geldvorteils ist bezeichnet" !currency.isEmpty
    | _ => .top]

structure Performance where
  key : BenefitKey
  made : Occurrence
  actor : String
  beneficiary : String
  theProvisionEstablishedThisBenefit : Evidence := .unknown
  legallyAttributedToClaimantForThisRecipient : Evidence := .unknown
  simultaneousWithReceipt : Evidence := .unknown
  deriving Repr

def Performance.forBenefit (intent : Performance) (benefit : Benefit) (asOf : Tick) (source : String) : Guard :=
  if intent.key != benefit.key || intent.actor.isEmpty || intent.beneficiary != benefit.key.recipient then
    gap source "Die leistungsbezogene Zurechnung muss den konkret erworbenen Vorteil und die beteiligten Personen erfassen"
  else .all [intent.made.observed asOf "Tatsächlich bewirkter Leistungsvorgang" [source],
    if intent.made.name == benefit.received.name then
      if intent.made.atTime != benefit.received.atTime then
        fact source "Derselbe Leistungsvorgang und sein Zufluss sind widersprüchlich datiert" .disputed
      else fact source "Die belegte Leistung und der Zufluss sind derselbe Vorgang" intent.simultaneousWithReceipt
    else followedBy intent.made benefit.received intent.simultaneousWithReceipt source,
    fact source "Der genau zugeordnete Vorgang war eine bewusste und zweckgerichtete Zuwendung gerade dieses Vorteils"
      intent.theProvisionEstablishedThisBenefit,
    fact source "Diese Leistung an den bezeichneten Empfänger ist dem Anspruchsteller rechtlich zugeordnet"
      intent.legallyAttributedToClaimantForThisRecipient]

inductive AcknowledgmentType where
  | existingRelationship | noExistingRelationship
  deriving Repr

structure Acknowledgment where
  key : BenefitKey
  acknowledgedDebt : PrincipalKey
  statement : AcknowledgmentType
  bindingAgreement : Occurrence
  contractualRecognitionActuallyAgreed : Evidence := .unknown
  placesThisLegalBenefitWithRecipient : Evidence := .unknown
  formAndLegalEffectEstablishedForThisAgreement : Evidence := .unknown
  concludedWithReceiptAtSameTime : Evidence := .unknown
  deriving Repr

def Acknowledgment.countsAsPerformance (a : Acknowledgment) (b : Benefit) (asOf : Tick) : Guard :=
  if a.key != b.key || !a.acknowledgedDebt.identified then
    gap acknowledgmentSource "Vertragliches Anerkenntnis eines konkreten Schuldverhältnisses mit genau dem erlangten Vorteil"
  else .all [b.acquired asOf acknowledgmentSource,
    .check "Der erlangte Vorteil aus dem Anerkenntnis ist als konkrete Rechtsposition erfasst"
      (match b.kind with | .legalPosition => true | _ => false),
    a.bindingAgreement.observed asOf "Tatsächlich abgeschlossener Anerkenntnisvertrag" [acknowledgmentSource],
    if a.bindingAgreement.name == b.received.name then
      if a.bindingAgreement.atTime != b.received.atTime then
        fact acknowledgmentSource "Dieselbe Vereinbarung und die Erlangung sind widersprüchlich datiert" .disputed
      else fact acknowledgmentSource "Anerkenntnisvertrag und Erlangung sind als derselbe Vorgang belegt"
        a.concludedWithReceiptAtSameTime
    else followedBy a.bindingAgreement b.received a.concludedWithReceiptAtSameTime acknowledgmentSource,
    fact acknowledgmentSource (match a.statement with
      | .existingRelationship => "Der Vertrag erkennt das Bestehen des bezeichneten Schuldverhältnisses an"
      | .noExistingRelationship => "Der Vertrag erkennt das Nichtbestehen des bezeichneten Schuldverhältnisses an")
      a.contractualRecognitionActuallyAgreed,
    fact acknowledgmentSource "Wirksamkeit einschließlich der einschlägigen Form dieser Vereinbarung ist festgestellt"
      a.formAndLegalEffectEstablishedForThisAgreement,
    fact acknowledgmentSource "Die durch das Anerkenntnis erlangte Rechtsposition ist diesem Empfänger auf Leistung des Anspruchstellers zugeordnet"
      a.placesThisLegalBenefitWithRecipient]

inductive Attribution where
  | actOfPerformance (performance : Performance)
  | contractualAcknowledgment (acknowledgment : Acknowledgment)
  | otherwiseAcquired (key : BenefitKey) (onApplicantsSpecificExpense : Evidence)
      (legallyClassifiedAsNonPerformanceAcquisition : Evidence)
  | unknown | disputed
  deriving Repr

def Attribution.performanceEvent : Attribution → Option Occurrence
  | .actOfPerformance performed => some performed.made
  | .contractualAcknowledgment recognized => some recognized.bindingAgreement
  | _ => none

def Attribution.performance (route : Attribution) (b : Benefit) (asOf : Tick) (source : String) : Guard :=
  match route with
  | .actOfPerformance performed => .all [b.acquired asOf source,performed.forBenefit b asOf source]
  | .contractualAcknowledgment recognition => recognition.countsAsPerformance b asOf
  | .otherwiseAcquired key _ classified =>
    if key != b.key || classified == .no then gap source "Eigenständig belegter Leistungsgrund für genau diesen Erwerb"
    else fact source "Eine Leistung des Anspruchstellers trägt gerade diesen Erwerb" (absentEvidence classified)
  | .unknown => gap source "Zuordnung des Erwerbs zu einer Leistung der konkret anspruchstellenden Person"
  | .disputed => fact source "Einordnung des erfassten Erwerbs als Leistung ist streitig" .disputed

def Attribution.nonPerformance (route : Attribution) (b : Benefit) (asOf : Tick) (source : String) : Guard :=
  match route with
  | .otherwiseAcquired key expense classified =>
    if key != b.key then gap source "Sonstiger Erwerb auf Kosten genau der anspruchstellenden Person"
    else .all [b.acquired asOf source,
      fact source "Der konkret sonst erlangte Vorteil ging zu Lasten des bezeichneten Anspruchstellers" expense,
      fact source "Der Erwerb ist für diese Beziehung rechtlich als Erwerb in sonstiger Weise eingeordnet" classified]
  | .actOfPerformance _ | .contractualAcknowledgment _ =>
    let performance := route.performance b asOf source
    if performance.established then .deny performance
    else gap source "Eigenständig belegter sonstiger Erwerb auf Kosten der anspruchstellenden Person"
  | .unknown => gap source "Sonstiger Erwerb und Zuordnung zu den Kosten des Anspruchstellers"
  | .disputed => fact source "Einordnung als sonstiger Erwerb ist streitig" .disputed

structure InitialGround where
  key : BenefitKey
  title : String
  atReceipt : Tick
  effectiveLegalGroundEstablished : Evidence := .unknown
  deriving Repr

def InitialGround.effective (ground : InitialGround) (b : Benefit) (source : String) : Guard :=
  if ground.key != b.key || ground.atReceipt != b.received.atTime ||
    (ground.effectiveLegalGroundEstablished == .yes && ground.title.isEmpty) then
    gap source "Rechtlicher Grund für genau diesen Erwerb im Zeitpunkt seines Zuflusses"
  else fact source "Für den konkret erlangten Vorteil ist nach Prüfung ein wirksamer rechtlicher Grund beim Erwerb festgestellt"
    ground.effectiveLegalGroundEstablished

structure GroundLoss where
  key : BenefitKey
  title : String
  ended : Occurrence
  actuallyEliminatedTheOriginForThisBenefit : Evidence := .unknown
  laterIfAtSameTime : Evidence := .unknown
  effectiveAlternativeGroundStillCoversBenefit : Evidence := .unknown
  deriving Repr

def GroundLoss.titleEnded (loss : GroundLoss) (ground : InitialGround) (b : Benefit) (asOf : Tick) : Guard :=
  if loss.key != b.key || loss.title != ground.title || loss.title.isEmpty then
    gap basisLostSource "Wegfall gerade des rechtlichen Grundes, auf dem dieser konkrete Erwerb beruhte"
  else .all [ground.effective b basisLostSource,
    loss.ended.observed asOf "Tatsächlich belegter späterer Wegfall des Rechtsgrunds" [basisLostSource],
    followedBy b.received loss.ended loss.laterIfAtSameTime basisLostSource,
    fact basisLostSource "Der angegebene Umstand beseitigt den Rechtsgrund für diesen Vorteil rechtlich"
      loss.actuallyEliminatedTheOriginForThisBenefit]

def GroundLoss.applies (loss : GroundLoss) (ground : InitialGround) (b : Benefit) (asOf : Tick) : Guard :=
  .all [loss.titleEnded ground b asOf,
    .deny (fact basisLostSource "Ein anderer wirksamer Rechtsgrund deckt denselben Vorteil im maßgeblichen Zeitpunkt"
      loss.effectiveAlternativeGroundStillCoversBenefit)]

structure AgreedPurpose where
  key : BenefitKey
  specificPurpose : String
  agreement : Occurrence
  establishedInTheLegalTransaction : Evidence := .unknown
  wasTheAimOfThisSpecificPerformance : Evidence := .unknown
  agreedBeforePerformanceIfAtSameTime : Evidence := .unknown
  deriving Repr

structure PurposeResult where
  key : BenefitKey
  specificPurpose : String
  determined : Occurrence
  failedAfterPerformance : Evidence := .unknown
  afterPerformanceIfAtSameTime : Evidence := .unknown
  deriving Repr

def AgreedPurpose.failed (aim : AgreedPurpose) (result : PurposeResult) (b : Benefit)
    (performed : Occurrence) (asOf : Tick) : Guard :=
  if aim.key != b.key || result.key != b.key || result.specificPurpose != aim.specificPurpose ||
    aim.specificPurpose.isEmpty then
    gap purposeSource "Im Rechtsgeschäft bezweckter Erfolg und späterer Ergebnisbefund müssen sich decken"
  else .all [aim.agreement.observed asOf "Festgestellter Inhalt des Rechtsgeschäfts zur Zweckbestimmung" [purposeSource],
    followedBy aim.agreement performed aim.agreedBeforePerformanceIfAtSameTime purposeSource,
    fact purposeSource "Der konkrete Erfolg ist nach dem Inhalt des beiderseitigen Rechtsgeschäfts bezweckt"
      aim.establishedInTheLegalTransaction,
    fact purposeSource "Gerade die konkret erlangte Leistung war auf diesen Erfolg gerichtet"
      aim.wasTheAimOfThisSpecificPerformance,
    result.determined.observed asOf "Zeitlich bestimmter Befund zum tatsächlichen Erreichen des vereinbarten Erfolgs" [purposeSource],
    followedBy b.received result.determined result.afterPerformanceIfAtSameTime purposeSource,
    fact purposeSource "Der bezweckte Erfolg ist für diese Leistung zum rechtlich maßgeblichen Zeitpunkt ausgeblieben"
      result.failedAfterPerformance]

structure Review where
  benefit : Benefit
  attribution : Attribution
  initial : InitialGround
  groundLoss : Option GroundLoss := none
  agreedPurpose : Option (AgreedPurpose × PurposeResult) := none
  deriving Repr

def Review.initialPerformance (r : Review) (asOf : Tick) : Guard :=
  .all [r.attribution.performance r.benefit asOf performanceSource,.deny (r.initial.effective r.benefit performanceSource)]

def Review.initialNonPerformance (r : Review) (asOf : Tick) : Guard :=
  .all [r.attribution.nonPerformance r.benefit asOf otherAcquisitionSource,
    .deny (r.initial.effective r.benefit otherAcquisitionSource)]

def Review.subsequentLoss (r : Review) (asOf : Tick) : Guard :=
  .all [.any [r.attribution.performance r.benefit asOf basisLostSource,r.attribution.nonPerformance r.benefit asOf basisLostSource],
    r.groundLoss.elim (gap basisLostSource "Tatsächlicher späterer Wegfall des zugeordneten Rechtsgrunds")
      (fun loss => loss.applies r.initial r.benefit asOf)]

def Review.failedPurpose (r : Review) (asOf : Tick) : Guard :=
  .all [r.attribution.performance r.benefit asOf purposeSource,
    match r.agreedPurpose,r.attribution.performanceEvent with
    | some (aim,outcome),some performed => aim.failed outcome r.benefit performed asOf
    | _,_ => gap purposeSource "Beiderseits bestimmter Erfolg, konkret datierte Leistung und nachgewiesener Nichteintritt"]

end GermanLegalLean.BGB.EnrichmentClaims
