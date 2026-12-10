import GermanLegalLean.Statutes.BGB.PackageTravelDamages
import GermanLegalLean.Statutes.BGB.PackageTravelReduction

namespace GermanLegalLean.BGB.PackageTravelLiability

open Std.Internal (Rat)
open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking orderedAfter)
open PackageTravelDefectNotification (currentTravelLawApplies)
open PackageTravelReduction (AffectedPeriod ValueComparison NoticeReview PaymentReview cents)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev agreementSource := "bgb.651p.1.1.contracted-cap-of-three-times-travel-price"
abbrev bodilySource := "bgb.651p.1.1.1.no-bodily-injury"
abbrev faultSource := "bgb.651p.1.1.2.no-culpable-causation"
abbrev providerSource := "bgb.651p.2.1.reliance-on-international-provider-defences"
abbrev forwardSource := "bgb.651p.3.1.external-receipt-offsets-claim-against-organiser"
abbrev airSource := "bgb.651p.3.1.1.air-passengers-regulation-261-2004"
abbrev railSource := "bgb.651p.3.1.2.rail-passengers-regulation-2021-782"
abbrev seaAccidentSource := "bgb.651p.3.1.3.sea-carrier-liability-regulation-392-2009"
abbrev seaSource := "bgb.651p.3.1.4.sea-waterway-passenger-regulation-1177-2010"
abbrev busSource := "bgb.651p.3.1.5.bus-passengers-regulation-181-2011"
abbrev reverseSource := "bgb.651p.3.2.organiser-receipt-offsets-external-claim"

structure ClaimKey where
  contract : String
  traveller : String
  id : String
  deriving BEq, Repr

def ClaimKey.belongs (k : ClaimKey) (b : Booking) (t : Trip) : Guard :=
  .check "Anspruch ist für denselben Vertrag und Reisenden eindeutig bezeichnet"
    (k.contract == b.contractId && k.traveller == t.traveller && !k.id.isEmpty)

structure DamageDemand where
  key : ClaimKey
  facts : PackageTravelDamages.Case
  claim : PackageTravelDamages.Claim
  keyPreciselyIdentifiesThisClaim : Evidence := .unknown
  deriving Repr

def DamageDemand.owed (d : DamageDemand) (source : String) : Guard := .all [
  d.key.belongs d.facts.booking d.facts.trip,
  fact source "Anspruchskennung bezeichnet genau diesen Anspruch nach § 651n und den geprüften Teil"
    d.keyPreciselyIdentifiesThisClaim,
  d.claim.owed d.facts]

def DamageDemand.amount (d : DamageDemand) : Option Nat :=
  match d.claim with
  | .loss item => (item.amount d.facts).2
  | .vacation item => (item.amount d.facts).2

structure CapAgreement where
  key : ClaimKey
  organiser : String
  clause : String
  bothPartiesEffectivelyAgreedToTriplePriceLimitForThisClaim : Evidence := .unknown
  bodilyInjury : Evidence := .unknown
  culpableCausation : Evidence := .unknown
  agreedTravelPriceIsTheLegallyRelevantBasis : Evidence := .unknown
  deriving Repr

def CapAgreement.canLimit (c : CapAgreement) (d : DamageDemand) : Guard := .all [
  d.owed agreementSource,
  .check "Vereinbarung betrifft genau den Anspruch gegen den Veranstalter aus diesem Reisevertrag"
    (c.key == d.key && c.organiser == d.facts.booking.organiser && !c.clause.isEmpty),
  fact agreementSource "Veranstalter und Reisender haben die Begrenzung auf den dreifachen Reisepreis für diesen Schaden wirksam vereinbart"
    c.bothPartiesEffectivelyAgreedToTriplePriceLimitForThisClaim,
  .deny (fact bodilySource "Der bezeichnete Schaden ist ein Körperschaden" c.bodilyInjury),
  .deny (fact faultSource "Der bezeichnete Schaden wurde schuldhaft herbeigeführt" c.culpableCausation)]

def CapAgreement.withPrice (c : CapAgreement) (d : DamageDemand) (test : Nat → Guard) : Guard := .all [
  c.canLimit d,
  fact agreementSource "Der vereinbarte Gesamtpreis ist für diese Haftungsgrenze der maßgebliche Reisepreis"
    c.agreedTravelPriceIsTheLegallyRelevantBasis,
  d.facts.booking.withPrice d.facts.trip agreementSource test]

def CapAgreement.amountLimit (c : CapAgreement) (d : DamageDemand) : Option Nat :=
  if (c.withPrice d (fun _ => .top)).established then d.facts.booking.priceValue.map (3 * ·) else none

def CapAgreement.cappedAmount (c : CapAgreement) (d : DamageDemand) : Option Nat := do
  let limit ← c.amountLimit d
  let damages ← d.amount
  return min damages limit

inductive InternationalBasis where
  | treaty (title : String)
  | lawBasedOnTreaty (provision treaty : String)
  | notInternationallyBased | unknown | disputed
  deriving Repr

def InternationalBasis.identified (basis : InternationalBasis) (source : String) : Guard :=
  match basis with
  | .treaty title => .check "Das konkrete internationale Übereinkommen ist bezeichnet" !title.isEmpty
  | .lawBasedOnTreaty provision treatyTitle =>
    .check "Gesetzliche Vorschrift und zugehöriges internationales Übereinkommen sind bezeichnet"
      (!provision.isEmpty && !treatyTitle.isEmpty)
  | .notInternationallyBased => fact source "Übereinkunft oder auf ihr beruhende gesetzliche Vorschrift ist einschlägig" .no
  | .unknown => gap source "Einschlägiges internationales Übereinkommen oder darauf beruhende Vorschrift"
  | .disputed => fact source "Einordnung der internationalen Anspruchsgrundlage ist streitig" .disputed

inductive ProviderRestriction where
  | requirementForAccrual (requirement : String)
  | limitForAccrual (limitation : String)
  | requirementForEnforcement (requirement : String)
  | limitForEnforcement (limitation : String)
  | exclusion (condition : String)
  deriving Repr

def ProviderRestriction.described : ProviderRestriction → Guard
  | .requirementForAccrual text => .check "Zusätzliche Voraussetzung für die Anspruchsentstehung ist bezeichnet" !text.isEmpty
  | .limitForAccrual text => .check "Entstehungsbeschränkung des Anbieteranspruchs ist bezeichnet" !text.isEmpty
  | .requirementForEnforcement text => .check "Voraussetzung für die Geltendmachung ist bezeichnet" !text.isEmpty
  | .limitForEnforcement text => .check "Beschränkung der Geltendmachung ist bezeichnet" !text.isEmpty
  | .exclusion text => .check "Ausschlusstatbestand der Anbieterhaftung ist bezeichnet" !text.isEmpty

structure ProviderDefence where
  key : ClaimKey
  service : String
  provider : String
  basis : InternationalBasis
  restriction : ProviderRestriction
  ruleApplicableToThisProviderAndService : Evidence := .unknown
  restrictionAppliedForThisTravellersEquivalentProviderClaim : Evidence := .unknown
  legallyCoversTheCausationAtIssue : Evidence := .unknown
  deriving Repr

def ProviderDefence.invocable (p : ProviderDefence) (d : DamageDemand) : Guard := .all [
  d.owed providerSource,
  .check "Der benannte Anbieter hat dieselbe Reiseleistung erbracht, auf die der Haftungsteil bezogen ist"
    (p.key == d.key && p.service == d.claim.part.defect.service && !p.provider.isEmpty),
  p.basis.identified providerSource,p.restriction.described,
  fact providerSource "Das bezeichnete internationale Regime gilt für genau diesen Leistungserbringer und die Reiseleistung"
    p.ruleApplicableToThisProviderAndService,
  fact providerSource "Die Einschränkung für diesen Schadensersatzanspruch gegen den Leistungserbringer ist im konkreten Fall rechtlich festgestellt"
    p.restrictionAppliedForThisTravellersEquivalentProviderClaim,
  fact providerSource "Die Anspruchsbeschränkung erfasst gerade den dem Leistungserbringer zugeordneten Haftungssachverhalt"
    p.legallyCoversTheCausationAtIssue]

inductive PassengerRegulation where
  | air261 | rail782 | seaLiability392 | sea1177 | bus181
  deriving Repr

def PassengerRegulation.source : PassengerRegulation → String
  | .air261 => airSource
  | .rail782 => railSource
  | .seaLiability392 => seaAccidentSource
  | .sea1177 => seaSource
  | .bus181 => busSource

inductive ExternalBasis where
  | international (basis : InternationalBasis)
  | passenger (regulation : PassengerRegulation)
  | other | unknown | disputed
  deriving Repr

def ExternalBasis.qualifies (basis : ExternalBasis) (source : String) : Guard :=
  match basis with
  | .international rule => rule.identified source
  | .passenger regulation => fact regulation.source "Zahlung oder Anspruch ist einer in Satz 1 genannten Verordnung zugeordnet" .yes
  | .other => fact source "Anspruchsgrundlage gehört zu der gesetzlichen Aufzählung" .no
  | .unknown => gap source "Internationale oder unionsrechtliche Grundlage der Zahlung oder des Anspruchs"
  | .disputed => fact source "Maßgebliche Grundlage der Zahlung oder des Anspruchs ist streitig" .disputed

inductive ExternalCompensation where
  | compensation
  | reductionRefund
  | other
  deriving BEq, Repr

structure ExternalDemand where
  key : ClaimKey
  debtor : String
  kind : ExternalCompensation
  basis : ExternalBasis
  remunerationIsLegallyDueUnderThisExactInstrument : Evidence := .unknown
  amountForThisClaim : Datum Rat := .unknown
  deriving Repr

def ExternalDemand.qualified (d : ExternalDemand) (b : Booking) (t : Trip) (source : String) : Guard := .all [
  currentTravelLawApplies b t source,d.key.belongs b t,
  .check "Schuldner des Anspruchs aus der weiteren Rechtsgrundlage ist bezeichnet" !d.debtor.isEmpty,
  .check "Weitere Rechtsgrundlage schuldet Entschädigung oder Erstattung wegen Minderung" (d.kind != .other),
  d.basis.qualifies source]

def ExternalDemand.owed (d : ExternalDemand) (b : Booking) (t : Trip) (source : String) : Guard := .all [
  d.qualified b t source,
  fact source "Der Anspruch aus dem bezeichneten Rechtsakt ist im konkreten Fall dem Grunde nach fachlich bestätigt"
    d.remunerationIsLegallyDueUnderThisExactInstrument]

structure ReductionDemand where
  key : ClaimKey
  period : AffectedPeriod
  values : ValueComparison
  notice : NoticeReview
  payments : PaymentReview
  keyPreciselyIdentifiesThisClaim : Evidence := .unknown
  deriving Repr

inductive PackageDemand where
  | damages (demand : DamageDemand)
  | reductionRefund (demand : ReductionDemand) (booking : Booking) (trip : Trip)
  deriving Repr

def PackageDemand.key : PackageDemand → ClaimKey
  | .damages d => d.key
  | .reductionRefund d _ _ => d.key

def PackageDemand.booking : PackageDemand → Booking
  | .damages d => d.facts.booking
  | .reductionRefund _ b _ => b

def PackageDemand.trip : PackageDemand → Trip
  | .damages d => d.facts.trip
  | .reductionRefund _ _ t => t

def PackageDemand.owed (d : PackageDemand) (source : String) : Guard :=
  match d with
  | .damages item => item.owed source
  | .reductionRefund item b t => .all [
    currentTravelLawApplies b t source,item.key.belongs b t,
    fact source "Anspruchskennung bezeichnet genau den geprüften Erstattungsanspruch nach § 651m Abs. 2"
      item.keyPreciselyIdentifiesThisClaim,
    item.payments.excessOwed item.period item.values item.notice b t]

def PackageDemand.amount : PackageDemand → Option Rat
  | .damages item => item.amount.map cents
  | .reductionRefund item b t => item.payments.refund item.period item.values item.notice b t

/-- The identity of the relevant liability event is separately examined for each claim.
    Neither a later purchase nor a payment is the common event simply because it concerns this journey. -/
structure EventAllocation where
  claim : ClaimKey
  event : Occurrence
  legalGroundOfExactlyThisClaim : Evidence := .unknown
  priorEventLegallyGroundsThisLaterPackageClaim : Evidence := .unknown
  deriving Repr

def EventAllocation.bound (e : EventAllocation) (claim : ClaimKey) (t : Trip) (source : String) : Guard := .all [
  .check "Anknüpfungsereignis ist dem geprüften Anspruch eindeutig zugeordnet" (e.claim == claim && !e.event.name.isEmpty),
  e.event.observed t.asOf "Ereignis, auf dem der geprüfte Anspruch beruht" [source],
  fact source "Das konkrete Ereignis ist rechtlich der Haftungsgrund dieses Anspruchsteils"
    e.legalGroundOfExactlyThisClaim]

structure ComparedEvents where
  packageEvent : EventAllocation
  externalEvent : EventAllocation
  deriving Repr

def ComparedEvents.same (e : ComparedEvents) (p : PackageDemand) (x : ExternalDemand) (source : String) : Guard := .all [
  e.packageEvent.bound p.key p.trip source,e.externalEvent.bound x.key p.trip source,
  p.booking.withConclusion p.trip source fun concluded => .all [
    LinkedOnlineTravel.evidenceTimeline [concluded,e.packageEvent.event,e.externalEvent.event] source,
    if e.packageEvent.event.atTime < concluded.atTime then
      fact source "Das Ereignis vor Vertragsschluss ist nach eigenständiger rechtlicher Prüfung Grund gerade dieses späteren Paketanspruchs"
        e.packageEvent.priorEventLegallyGroundsThisLaterPackageClaim
    else .top],
  .check "Die abgeglichenen Anspruchsgrundlagen sind jeweils eigens bezeichnet" (p.key.id != x.key.id),
  .check "Die Leistungen gehen auf dasselbe festgestellte Haftungsereignis zurück"
    (e.packageEvent.event.name == e.externalEvent.event.name)]

structure PaymentAllocation where
  target : ClaimKey
  amountCents : Rat
  exclusivelyAllocatedToThisTargetWithoutDoubleCredit : Evidence := .unknown
  deriving Repr

structure ReceivedPayment where
  claim : ClaimKey
  payer : String
  beneficiary : String
  receipt : Occurrence
  receivedHereUnderTheDesignatedBasisForThisClaim : Evidence := .unknown
  arrivedAfterEventAtSameTime : Evidence := .unknown
  amountReceived : Datum Rat
  uncreditedForThisClaimPair : Evidence := .unknown
  allocation : Datum PaymentAllocation := .unknown
  deriving Repr

def ReceivedPayment.attributed (r : ReceivedPayment) (claim target : ClaimKey) (payer : String)
    (e : EventAllocation) (t : Trip) (source : String) : Guard := .all [
  .check "Empfangener Betrag ist für den richtigen Reisenden und als Zahlung des bezeichneten Schuldners zugeordnet"
    (r.claim == claim && r.payer == payer && r.beneficiary == t.traveller && !r.receipt.name.isEmpty),
  r.receipt.observed t.asOf "Tatsächlicher Empfang der anzurechnenden Zahlung" [source],
  orderedAfter source "Empfang findet nach dem gemeinsamen Haftungsereignis statt" e.event r.receipt
    r.arrivedAfterEventAtSameTime,
  fact source "Die Leistung ist aus genau der geprüften Grundlage tatsächlich zugeflossen" r.receivedHereUnderTheDesignatedBasisForThisClaim,
  fact source "Der bezeichnete Zahlungsanteil ist für dieses Anspruchspaar noch nicht angerechnet"
    r.uncreditedForThisClaimPair,
  r.amountReceived.checked "Tatsächlich erhaltener Betrag für diesen Anspruch" [source] fun amount =>
    .all [.check "Es ist ein positiver Betrag zugeflossen" (decide (0 < amount)),
      r.allocation.checked "Für diesen anderen Anspruch eigens zugeordneter Anteil der empfangenen Zahlung" [source] fun share => .all [
        .check "Verrechnungsanteil ist genau diesem Zielanspruch zugeordnet" (share.target == target),
        fact source "Gerade dieser Anteil wird für genau den bezeichneten Zielanspruch ohne Überschneidung angesetzt"
          share.exclusivelyAllocatedToThisTargetWithoutDoubleCredit,
        if amount < share.amountCents then
          fact source "Der angesetzte Zahlungsanteil übersteigt den tatsächlichen Zufluss" .disputed
        else .check "Der für diese Anrechnung bestimmte Anteil ist positiv" (decide (0 < share.amountCents))]]]

structure Offset where
  applies : Guard
  creditedCents : Option Rat
  remainingCents : Option Rat
  deriving Repr

private def oneOffset (guard : Guard) (amount target : Option Rat) : Offset :=
  let result := do
    if !guard.established then none else
      let paid ← amount
      let due ← target
      if 0 ≤ due then
        let credited := if paid ≤ due then paid else due
        some (credited,due - credited)
      else none
  ⟨guard,result.map Prod.fst,result.map Prod.snd⟩

def ComparedEvents.creditToPackage (e : ComparedEvents) (p : PackageDemand) (x : ExternalDemand)
    (paid : ReceivedPayment) : Offset :=
  let guard := Guard.all [p.owed forwardSource,x.qualified p.booking p.trip forwardSource,e.same p x forwardSource,
    paid.attributed x.key p.key x.debtor e.externalEvent p.trip forwardSource]
  oneOffset guard (paid.allocation.value?.map PaymentAllocation.amountCents) p.amount

def ComparedEvents.creditToExternal (e : ComparedEvents) (p : PackageDemand) (x : ExternalDemand)
    (paid : ReceivedPayment) : Offset :=
  let guard := Guard.all [p.owed reverseSource,x.owed p.booking p.trip reverseSource,e.same p x reverseSource,
    paid.attributed p.key x.key p.booking.organiser e.packageEvent p.trip reverseSource]
  oneOffset guard (paid.allocation.value?.map PaymentAllocation.amountCents) x.amountForThisClaim.value?

end GermanLegalLean.BGB.PackageTravelLiability
