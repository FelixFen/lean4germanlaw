import GermanLegalLean.Statutes.BGB.SuretyEnforcement

namespace GermanLegalLean.BGB.TimedSuretyship

open SuretyAgreement
open SuretyScopeAndDefences (Review LiabilityLedger)
open SuretyEnforcement (BenefitFacts)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open LeaseNoticeEvidence (Access)

abbrev collectionSource := "bgb.777.1.1.expiry-releases-unless-prompt-collection-continuation-and-notice"
abbrev directSource := "bgb.777.1.2.expiry-without-advance-execution-defence-requires-prompt-notice"
abbrev collectionAmountSource := "bgb.777.2.1.notice-limits-liability-to-debt-at-end-of-execution"
abbrev directAmountSource := "bgb.777.2.1.notice-limits-liability-to-debt-at-expiry"

structure FixedTerm where
  key : SuretyKey
  expiry : Occurrence
  enforceablyLimitedForThisExistingDebt : Evidence := .unknown
  endedAfterUndertakingAtSameTime : Evidence := .unknown
  deriving Repr

def FixedTerm.ended (limit : FixedTerm) (r : Review) (asOf : Tick) (source : String) : Guard := .all [
  r.active asOf,
  .check "Rechtlich festgestellter Ablauf gehört zu genau dieser Bürgschaft" (limit.key == r.key),
  limit.expiry.observed asOf "Ablauf der für die Bürgschaft bestimmten Zeit" [source],
  followedBy r.undertaking.accepted limit.expiry limit.endedAfterUndertakingAtSameTime source,
  fact source "Bürgschaft über die schon bestehende Verbindlichkeit ist auf diesen Ablauf befristet"
    limit.enforceablyLimitedForThisExistingDebt,
  match r.undertaking.atUndertaking with
  | .existing existing => fact source "Die bezeichnete Hauptforderung bestand bei Übernahme" existing
  | .future _ | .conditional .. => gap source "Schon im Übernahmezeitpunkt bestehende Schuld für die Prüfung nach § 777"
  | .unknown => gap source "Zeitliches Verhältnis zwischen Entstehung der Hauptschuld und Bürgschaft"
  | .disputed => fact source "Zeitlicher Bestand der Hauptforderung bei Übernahme ist streitig" .disputed]

structure AtExpiry where
  benefitBasis : BenefitFacts
  legallyApplicableToThisCoveredPart : Evidence := .unknown
  deriving Repr

def AtExpiry.hasBenefit (a : AtExpiry) (limit : FixedTerm) (r : Review) : Guard :=
  let b := a.benefitBasis
  let commercial := r.commercial.commercialFor r.key collectionSource
  let cutoffCommercial := b.review.commercial.commercialFor r.key collectionSource
  if b.review.key != r.key || b.asOf != limit.expiry.atTime ||
     b.review.undertaking.accepted.name != r.undertaking.accepted.name ||
     b.review.undertaking.accepted.atTime != r.undertaking.accepted.atTime then
     gap collectionSource "Einrede der Vorausklage für genau diese Bürgschaft zum rechtlich maßgeblichen Ablauf"
  else if (commercial.established && cutoffCommercial.established false) ||
          (commercial.established false && cutoffCommercial.established) then
    fact collectionSource "Widersprechende Einordnungen desselben Übernahmegeschäfts als Handelsgeschäft" .disputed
  else if !(b.liability.base b.review b.asOf).established then
    gap collectionSource "Die Einredeakte setzt eine belegte Hauptverbindlichkeit dieser Bürgschaft bei Ablauf voraus"
  else match a.legallyApplicableToThisCoveredPart with
    | .yes =>
      let (reserved, available) := b.retainedDefence
      if !b.fullDefence.established && reserved.established then
        match available, (b.liability.amount b.review b.asOf).2 with
        | some retained, some total =>
          if retained == total then reserved
          else gap collectionSource "Die Einrede besteht nur teilweise. Die rechtlich zusammengehörigen Teilbeträge bedürfen eigener Prüfakten"
        | _, _ => gap collectionSource "Betrag der teilweise fortbestehenden Einrede der Vorausklage"
      else b.persists
    | .disputed => fact collectionSource "Einredeprüfung für denselben Bürgschaftsteil ist streitig" .disputed
    | _ => gap collectionSource "Einredeprüfung für den genau betroffenen Bürgschaftsteil"

structure CollectionPath where
  debt : PrincipalKey
  proceeding : String
  firstRelevantStep : Occurrence
  completion : Occurrence
  promptPursuitUnder772ForThisExpiry : Evidence := .unknown
  continuedWithoutSubstantialDelay : Evidence := .unknown
  completionAfterFirstStepIfAtSameTime : Evidence := .unknown
  deriving Repr

def CollectionPath.proved (c : CollectionPath) (limit : FixedTerm) (r : Review) (asOf : Tick) : Guard := .all [
  .check "Einziehung gehört zum tatsächlich geltend gemachten Hauptforderungsanteil"
    (c.debt == r.key.forDebt && !c.proceeding.isEmpty),
  c.firstRelevantStep.observed asOf "Einschlägiger erster Schritt dieser Einziehung" [collectionSource],
  c.completion.observed asOf "Beendigung desselben Einziehungsverfahrens" [collectionSource],
  followedBy c.firstRelevantStep c.completion c.completionAfterFirstStepIfAtSameTime collectionSource,
  .check "Beendigung der Einziehung ist dem Zeitraum nach Ablauf der bestimmten Zeit zugeordnet"
    (limit.expiry.atTime ≤ c.completion.atTime),
  fact collectionSource "Diese Einziehung ist für die befristete Bürgschaft unverzüglich nach Maßgabe des § 772 betrieben"
    c.promptPursuitUnder772ForThisExpiry,
  fact collectionSource "Dasselbe Verfahren wurde ohne wesentliche Verzögerung fortgesetzt"
    c.continuedWithoutSubstantialDelay]

structure Notice where
  key : SuretyKey
  creditor : String
  recipient : String
  issued : Occurrence
  access : Option Access := none
  announcesDemandOfThisSurety : Evidence := .unknown
  promptAfterRelatedEvent : Evidence := .unknown
  referenceEvent : String
  receiptFollowedReferenceAtSameTime : Evidence := .unknown
  deriving Repr

private def Notice.issuedAtFromReceipt (n : Notice) : Option Tick :=
  match n.access with
  | some (.assessed receipt) => some receipt.stamp.madeAt
  | some (.fromReceipt receipt) => (receipt.toStamp? n.issued.name n.recipient).map (·.madeAt)
  | none => none

def Notice.proved (n : Notice) (basis : Occurrence) (r : Review) (asOf : Tick) (source : String) : Guard := .all [
  .check "Anzeige gehört zu genau diesem Bürgen, Gläubiger, Vertrag und Frist- oder Verfahrensereignis"
    (n.key == r.key && n.creditor == r.key.forDebt.creditor && n.recipient == r.key.surety &&
      n.referenceEvent == basis.name),
  n.issued.observed asOf "Erklärung über Inanspruchnahme aus der Bürgschaft" [source],
  fact source "Die Anzeige macht die konkrete Inanspruchnahme dieser Bürgschaft kenntlich" n.announcesDemandOfThisSurety,
  fact source "Die Anzeige ist ab dem rechtlich maßgebenden Ablauf oder Verfahrensende unverzüglich" n.promptAfterRelatedEvent,
  let (proof,received) := Access.recorded n.access n.issued.name n.recipient asOf source
  .all [proof,
    match received,n.issuedAtFromReceipt with
    | some tick,some sent =>
      if proof.established && n.issued.atTime != sent then
        fact source "Erklärung und Zugangsbeleg widersprechen sich zur Abgabe derselben Anzeige" .disputed
      else .all [.check "Abgabe liegt spätestens im zugeordneten Zugang" (n.issued.atTime ≤ tick),
        followedBy basis ⟨n.issued.name,tick,.yes⟩ n.receiptFollowedReferenceAtSameTime source]
    | _,_ => gap source "Maßgeblicher Zugang der Anzeige beim Bürgen"]]

inductive Course where
  | collection (proceeding : CollectionPath) (notice : Notice)
  | direct (notice : Notice)
  | absentAfterOrdinaryCollectionRequirement (completeNegativesAtEvaluation : Evidence)
  | absentAfterPromptDirectNoticeRequirement (completeNegativesAtEvaluation : Evidence)
  | unknown | disputed
  deriving Repr

def Course.preservedWithCollection (c : Course) (limit : FixedTerm) (r : Review) (asOf : Tick) : Guard :=
  match c with
  | .collection proceeding claimant => .all [proceeding.proved limit r asOf,
      claimant.proved proceeding.completion r asOf collectionSource]
  | .absentAfterOrdinaryCollectionRequirement complete =>
    fact collectionSource "Rechtzeitige Einziehung und Anzeige sind nach vollständiger Prüfung erfolgt" (absentEvidence complete)
  | .disputed => fact collectionSource "Einziehung und Anzeige sind streitig" .disputed
  | _ => gap collectionSource "Einziehung und Anzeige nach Verfahrensende für diese befristete Bürgschaft"

def Course.preservedWithNotice (c : Course) (limit : FixedTerm) (r : Review) (asOf : Tick) : Guard :=
  match c with
  | .direct claimant => claimant.proved limit.expiry r asOf directSource
  | .absentAfterPromptDirectNoticeRequirement complete =>
    fact directSource "Rechtzeitige Anzeige ist nach vollständiger Prüfung erfolgt" (absentEvidence complete)
  | .disputed => fact directSource "Anzeige nach Ablauf ist streitig" .disputed
  | _ => gap directSource "Unverzügliche Anzeige nach Ablauf der für die Bürgschaft bestimmten Zeit"

structure ExpiryReview where
  surety : Review
  limit : FixedTerm
  position : AtExpiry
  history : Course
  asOf : Tick
  continuationWindowClosedAtAssessment : Evidence := .unknown
  noOtherApplicablePathAfterCompleteReview : Evidence := .unknown
  deriving Repr

private def ExpiryReview.failureOf (e : ExpiryReview) (preserved : Guard) (explicitAbsence : Bool)
    (source : String) : Guard := .all [
  .deny preserved,
  if explicitAbsence then .top
  else fact source "Die vollständig geprüfte Akte enthält keine andere rechtlich maßgebliche rechtzeitige Einziehung oder Anzeige"
    e.noOtherApplicablePathAfterCompleteReview]

def ExpiryReview.collectionReleased (e : ExpiryReview) : Guard := .all [
  e.limit.ended e.surety e.asOf collectionSource,
  e.position.hasBenefit e.limit e.surety,
  fact collectionSource "Die für Einziehung, Fortgang und unverzügliche Anzeige relevante Möglichkeit ist zum Prüfpunkt abgeschlossen"
    e.continuationWindowClosedAtAssessment,
  e.failureOf (e.history.preservedWithCollection e.limit e.surety e.asOf)
    (match e.history with | .absentAfterOrdinaryCollectionRequirement _ => true | _ => false) collectionSource]

def ExpiryReview.directReleased (e : ExpiryReview) : Guard := .all [
  e.limit.ended e.surety e.asOf directSource,
  .deny (e.position.hasBenefit e.limit e.surety),
  fact directSource "Die für unverzügliche Anzeige nach Ablauf einschlägige Gelegenheit ist zum Prüfpunkt abgelaufen"
    e.continuationWindowClosedAtAssessment,
  e.failureOf (e.history.preservedWithNotice e.limit e.surety e.asOf)
    (match e.history with | .absentAfterPromptDirectNoticeRequirement _ => true | _ => false) directSource]

def ExpiryReview.maximumCollecting (e : ExpiryReview) (atEnd : LiabilityLedger) : Guard × Option Nat :=
  match e.history with
  | .collection proceeding _ =>
    let (contemporary,extent) := atEnd.amount e.surety proceeding.completion.atTime
    let g := Guard.all [e.limit.ended e.surety e.asOf collectionAmountSource,
      e.position.hasBenefit e.limit e.surety,e.history.preservedWithCollection e.limit e.surety e.asOf,contemporary]
    (g,if g.established then extent else none)
  | _ => (gap collectionAmountSource "Tatsächliche Beendigung des unverzüglich betriebenen Verfahrens und Anzeige",none)

def ExpiryReview.maximumDirect (e : ExpiryReview) (atExpiry : LiabilityLedger) : Guard × Option Nat :=
  let (contemporary,extent) := atExpiry.amount e.surety e.limit.expiry.atTime
  let g := Guard.all [e.limit.ended e.surety e.asOf directAmountSource,
    .deny (e.position.hasBenefit e.limit e.surety),e.history.preservedWithNotice e.limit e.surety e.asOf,contemporary]
  (g,if g.established then extent else none)

end GermanLegalLean.BGB.TimedSuretyship
