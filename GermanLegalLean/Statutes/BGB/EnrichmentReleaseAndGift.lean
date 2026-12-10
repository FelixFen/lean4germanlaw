import GermanLegalLean.Statutes.BGB.EnrichmentScope

namespace GermanLegalLean.BGB.EnrichmentReleaseAndGift

open EnrichmentClaims (Benefit BenefitKey Review)
open EnrichmentScope (RestitutionBasis RestitutionItem BalanceAtReview Valuation)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open SuretyAgreement (PrincipalKey fact gap followedBy)

abbrev refusalSource := "bgb.821.1.refusal-to-perform-the-undertaking-incurred-without-legal-ground"
abbrev limitationSource := "bgb.821.1.the-refusal-remains-even-if-the-release-claim-is-time-barred"
abbrev giftSource := "bgb.822.1.gratuitous-recipient-returns-to-the-extent-the-gift-excluded-the-originating-duty"
abbrev comparisonSource := "bgb.822.1.third-partys-duty-measured-as-if-the-claimant-provided-the-gratuitous-benefit-without-ground"

structure UndertakingScope where
  obligation : PrincipalKey
  benefit : BenefitKey
  atTime : Tick
  benefitIsPreciselyThisUndertaking : Evidence := .unknown
  deriving Repr

structure UndertakingWithoutBasis where
  review : Review
  obligation : PrincipalKey
  undertaking : Occurrence
  bound : UndertakingScope
  incurredThisSpecificUndertaking : Evidence := .unknown
  deriving Repr

def UndertakingWithoutBasis.refusal (record : UndertakingWithoutBasis) (asOf : Tick) : Guard :=
  let r := record.review
  let debt := record.obligation
  if !debt.identified || debt.debtor != r.benefit.key.claimant || debt.creditor != r.benefit.key.recipient ||
      record.bound.obligation != debt || record.bound.benefit != r.benefit.key ||
      record.bound.atTime != record.undertaking.atTime then
    gap refusalSource "Genau die vom Leistungspflichtigen eingegangene Verbindlichkeit gegenüber ihrem Gläubiger"
  else .all [record.undertaking.observed asOf "Tatsächlich eingegangene bezeichnete Verbindlichkeit" [refusalSource],
    r.attribution.performance r.benefit asOf refusalSource,
    if r.benefit.received.atTime != record.undertaking.atTime then
      gap refusalSource "Rechtlicher Grund muss für das wirksame Eingehen der Verbindlichkeit selbst beurteilt sein"
    else .top,
    .check "Der erfasste Vorteil besteht in einer Rechtsposition"
      (match r.benefit.kind with | .legalPosition => true | _ => false),
    match r.attribution.performanceEvent with
    | none => gap refusalSource "Konkreter zugeordneter Vorgang des Eingehens der Verbindlichkeit"
    | some happened =>
      if happened.name != record.undertaking.name then gap refusalSource "Nachweis zu genau dieser eingegangenen Verbindlichkeit"
      else if happened.atTime != record.undertaking.atTime then
        fact refusalSource "Für dieselbe eingegangene Verbindlichkeit sind verschiedene Ereigniszeitpunkte belegt" .disputed
      else .top,
    fact refusalSource "Die konkrete Verbindlichkeit wurde durch den bezeichneten Vorgang eingegangen"
      record.incurredThisSpecificUndertaking,
    fact refusalSource "Die auf ihren Rechtsgrund geprüfte Rechtsposition ist genau diese konkrete Verbindlichkeit"
      record.bound.benefitIsPreciselyThisUndertaking,
    .deny (r.initial.effective r.benefit refusalSource)]

structure ClaimToBeFreed where
  fromObligation : PrincipalKey
  releaseClaim : PrincipalKey
  examinedAt : Tick
  identityAndReleaseScope : Evidence := .unknown
  claimIsTimeBarred : Evidence := .unknown
  deriving Repr

def ClaimToBeFreed.refusalDespiteLimitation (claim : ClaimToBeFreed) (record : UndertakingWithoutBasis)
    (asOf : Tick) : Guard :=
  let debt := record.obligation
  if claim.fromObligation != debt || !claim.releaseClaim.identified || claim.examinedAt != asOf ||
      claim.releaseClaim.creditor != debt.debtor || claim.releaseClaim.debtor != debt.creditor then
    gap limitationSource "Verjährung gerade des eigenen Befreiungsanspruchs wegen dieser Verbindlichkeit am Stichtag"
  else .all [record.refusal asOf,
    fact limitationSource "Der festgestellte Anspruch betrifft die Befreiung gerade von der geprüften Verbindlichkeit"
      claim.identityAndReleaseScope,
    fact limitationSource "Der konkrete Befreiungsanspruch ist bereits verjährt" claim.claimIsTimeBarred]

structure GratuitousGift where
  original : BenefitKey
  made : Occurrence
  received : Benefit
  legallyContainsThisOriginalBenefit : Evidence := .unknown
  gratuitous : Evidence := .unknown
  distinctGiftAfterOriginalReceiptIfAtSameTime : Evidence := .unknown
  deriving Repr

def GratuitousGift.established (gift : GratuitousGift) (basis : RestitutionBasis) (asOf : Tick) : Guard :=
  let b := basis.original
  if gift.original != b.key || gift.received.key.exchange != gift.made.name ||
      gift.received.key.claimant != b.key.claimant || gift.received.key.recipient == b.key.recipient then
    gap giftSource "Konkrete Zuwendung aus dem ursprünglichen Vorteil an den bezeichneten Dritten"
  else .all [basis.established asOf,
    gift.made.observed asOf "Tatsächlich festgestellte Zuwendung des ursprünglichen Empfängers" [giftSource],
    followedBy b.received gift.made gift.distinctGiftAfterOriginalReceiptIfAtSameTime giftSource,
    gift.received.acquired asOf giftSource,
    .check "Der Dritte erhielt die Zuwendung bei oder nach ihrer Vornahme" (gift.made.atTime ≤ gift.received.received.atTime),
    fact giftSource "Zuwendender ist der ursprüngliche Empfänger und der Zuwendungsgegenstand gehört konkret zum Erlangten"
      gift.legallyContainsThisOriginalBenefit,
    fact giftSource "Diese konkrete Zuwendung an den Dritten war unentgeltlich" gift.gratuitous]

structure GiftRelief where
  original : BenefitKey
  giftEvent : String
  gifted : BenefitKey
  evaluatedAt : Tick
  withoutThisGift : BalanceAtReview
  afterThisGift : BalanceAtReview
  thisGiftCausedTheLegalReleaseInThisScope : Evidence := .unknown
  deriving Repr

def GiftRelief.applies (review : GiftRelief) (gift : GratuitousGift) (basis : RestitutionBasis) (asOf : Tick) : Guard :=
  let original := basis.original.key
  if review.original != original || review.giftEvent != gift.made.name || review.gifted != gift.received.key ||
      review.evaluatedAt != asOf then
    gap giftSource "Vergleich der Herausgabepflicht für genau diese unentgeltliche Zuwendung am Stichtag"
  else .all [gift.established basis asOf,
    (review.withoutThisGift.applicable (.original basis) asOf),
    (review.afterThisGift.applicable (.original basis) asOf),
    fact giftSource "Der Unterschied in der fortbestehenden Herausgabepflicht folgt rechtlich gerade aus dieser Zuwendung"
      review.thisGiftCausedTheLegalReleaseInThisScope]

def GiftRelief.monetaryExtent (review : GiftRelief) (gift : GratuitousGift) (basis : RestitutionBasis)
    (valuation : Valuation) (asOf : Tick) : Datum Nat :=
  if !(review.applies gift basis asOf).established then .unknown
  else
    let before := review.withoutThisGift.cappedValue (.original basis) valuation asOf
    let after := review.afterThisGift.cappedValue (.original basis) valuation asOf
    match gift.received.kind,basis.original.kind,before,after with
    | .money paidCurrency (.found given),.money originalCurrency (.found received),.found wouldOwe,.found stillOwes =>
      if paidCurrency != originalCurrency || paidCurrency != valuation.currency then .unknown
      else if received < given || wouldOwe < stillOwes then .disputed
      else .found (min given (wouldOwe - stillOwes))
    | .money _ .disputed,_,_,_ | _,.money _ .disputed,_,_ | _,_,.disputed,_ | _,_,_,.disputed => .disputed
    | _,_,_,_ => .unknown

def GiftRelief.entireItem (review : GiftRelief) (gift : GratuitousGift) (basis : RestitutionBasis)
    (asOf : Tick) (provedWholeItemTransfer : Evidence) : Guard :=
  .all [review.applies gift basis asOf,
    fact giftSource "Der Dritte hat den ganzen konkret erlangten Gegenstand erhalten" provedWholeItemTransfer,
    match review.withoutThisGift.remains,review.afterThisGift.remains with
    | .full,.exhausted => .top
    | .disputed,_ | _,.disputed => fact giftSource "Die durch die Schenkung veränderte Herausgabepflicht ist streitig" .disputed
    | .full,.full | .exhausted,.exhausted => .bottom
    | _,_ => gap giftSource "Vor und nach dieser Schenkung ermittelte Rechtslage für die vollständige Gegenstandsherausgabe"]

inductive ComparativeScope where
  | identifiedObject
  | monetaryCeiling (minorUnits : Nat)
  deriving BEq, Repr

structure GiftComparison where
  actualDonor : String
  giftRecipient : String
  claimantAsHypotheticalProviderWithoutLegalGround : String
  scopeBeforeRecipientDefences : ComparativeScope
  deriving BEq, Repr

def GiftRelief.asFromClaimant (review : GiftRelief) (gift : GratuitousGift) (basis : RestitutionBasis)
    (valuation : Valuation) (asOf : Tick) (provedWholeItemTransfer : Evidence) : List (Branch GiftComparison) :=
  let sources := [giftSource,comparisonSource]
  let outcome := fun extent : ComparativeScope =>
    GiftComparison.mk basis.original.key.recipient gift.received.key.recipient basis.original.key.claimant extent
  let object := ⟨"enrichment-third-person-return-object",sources,gift.received.key.subject,outcome .identifiedObject,
    review.entireItem gift basis asOf provedWholeItemTransfer,some gift.received.received.atTime⟩
  let (extent, guard) := match review.monetaryExtent gift basis valuation asOf with
    | .found amount => (amount,.check "Die Herausgabepflicht des ursprünglichen Empfängers ist schenkungsbedingt in einem positiven Geldumfang entfallen" (amount > 0))
    | .disputed => (0,fact giftSource "Geldbetrag oder Vergleich der Herausgabepflicht sind streitig" .disputed)
    | .unknown => (0,gap giftSource "Geldbetrag der konkreten schenkungsbedingten Begrenzung ist offen")
  match gift.received.kind with
  | .money .. => [⟨"enrichment-third-person-return-money",sources,gift.received.key.subject,
      outcome (.monetaryCeiling extent),.all [review.applies gift basis asOf,guard],some gift.received.received.atTime⟩]
  | _ => [object]

def GiftRelief.recipientMonetaryExtent (review : GiftRelief) (gift : GratuitousGift) (basis : RestitutionBasis)
    (valuation : Valuation) (recipientBalance : BalanceAtReview) (asOf : Tick) : Datum Nat :=
  match review.monetaryExtent gift basis valuation asOf with
  | .found 0 => .found 0
  | .found upper =>
    if (recipientBalance.appliesTo gift.received.key asOf).established then
      recipientBalance.remains.cap valuation.currency upper
    else .unknown
  | .unknown => .unknown
  | .disputed => .disputed

end GermanLegalLean.BGB.EnrichmentReleaseAndGift
