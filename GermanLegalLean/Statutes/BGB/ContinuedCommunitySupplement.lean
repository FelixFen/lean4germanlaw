import GermanLegalLean.Statutes.BGB.ContinuedCommunityShares
import GermanLegalLean.Statutes.BGB.CompulsoryShareGiftSupplement

namespace GermanLegalLean.BGB.ContinuedCommunitySupplement

open FamilySupport ContinuedCommunitySuccession ContinuedCommunitySettlement
open ContinuedCommunityDistribution ContinuedCommunityShares
open KinshipAndParentage (Event)
open AvoidanceGrounds (Moment)
open Std.Internal (Rat mkRat)
open CommunityLiquidationBalances (awaitedAmount)

abbrev claimantSource := "bgb.1505.1.compulsory-share-supplement-corresponds-for-entitled-descendant"
abbrev openingSource := "bgb.1505.1.actual-end-replaces-opening-of-inheritance"
abbrev estateShareSource := "bgb.1505.1.pools-share-at-end-substitutes-legal-inheritance-share"
abbrev halfValueSource := "bgb.1505.1.half-of-that-value-is-compulsory-share"

structure LegalDate where
  act : Event
  calendar : Moment
  calendarMatchesLegallyRelevantEvent : Evidence := .unknown
  deriving Repr

def LegalDate.checked (d : LegalDate) (cutoff : Tick) (source label : String) : Guard := .all [
  d.act.byCutoff source label cutoff,
  fact source (label ++ " ist dem für die Frist gesetzlichen Kalendertag zugeordnet")
    d.calendarMatchesLegallyRelevantEvent]

structure PoolShareAtEnd where
  person : String
  pool : String
  atEnd : Tick
  fractionOfWholePool : Rat
  valueWithoutAdditions : MeasuredAmount
  exactFractionAndValueOfThatLegalShare : Evidence := .unknown
  deriving Repr

structure SupplementContext where
  settlement : SettlementPhase
  point : PhasePoint
  ending : LegalDate
  beneficiary : ContinuedInterest
  share : PoolShareAtEnd
  deriving Repr

def SupplementContext.opening (c : SupplementContext) : Guard := .all [
  c.settlement.afterEnd c.point openingSource,
  c.ending.act.byCutoff openingSource "Das rechtlich wirksame Ende dieser Fortsetzung" c.point.atTime,
  .check "Maßgeblicher Stichtag der Prüfungen ist genau das rechtlich belegte Ende dieser Gütergemeinschaft"
    (c.ending.act.time == c.settlement.ending.formal.effectsAt.time)]

def SupplementContext.eligible (c : SupplementContext) : Guard := .all [
  c.opening,
  match c.ending.act.time with
  | some ended => c.beneficiary.qualified c.settlement.original ended claimantSource
  | none => gap claimantSource "Die konkrete Anteilsberechtigung ist auf das tatsächlich wirksame Ende bezogen"]

def SupplementContext.quota (c : SupplementContext) : Guard := .all [
  c.eligible,
  .check "Anteilswert und Anteil am ganzen Gesamtgut betreffen diese Person, diese Masse und den tatsächlichen Zeitpunkt des Endes"
    (c.share.person == c.beneficiary.person && c.share.pool == c.settlement.original.continuedPool &&
      some c.share.atEnd == c.ending.act.time && 0 < c.share.fractionOfWholePool && c.share.fractionOfWholePool ≤ 1),
  fact estateShareSource "Die genaue rechtlich maßgebliche Quote des konkret beim Ende gebührenden Anteils ist bestimmt"
    c.share.exactFractionAndValueOfThatLegalShare]

def SupplementContext.compulsoryValue (c : SupplementContext) : Guard := .all [
  c.quota,
  c.share.valueWithoutAdditions.checked halfValueSource "Der Wert des beim wirklichen Ende gebührenden Anteils ist konkret beziffert"]

def SupplementContext.halfValue (c : SupplementContext) : Rat :=
  centsRat c.share.valueWithoutAdditions.cents / 2

def SupplementContext.rules (c : SupplementContext) : List (Branch String) :=
  let subject := c.settlement.original.continuedPool ++ " / " ++ c.beneficiary.person
  let time := c.ending.act.time
  [emit "ergaenzungsrecht-entsprechend-fuer-anteilsberechtigten-abkoemmling" subject
    "Für den konkret anteilsberechtigten Abkömmling gelten die Regeln der Pflichtteilsergänzung im jeweils entsprechenden Umfang."
    [claimantSource] c.eligible time,
   emit "rechtliches-ende-ist-fuer-ergaenzung-massgeblicher-zeitpunkt" subject
    "Für diese Pflichtteilsergänzung ersetzt die rechtliche Beendigung der fortgesetzten Gütergemeinschaft den Zeitpunkt des Erbfalls."
    [openingSource] c.opening time,
   emit "anteil-bei-ende-ersetzt-den-gesetzlichen-erbteil" subject
    (if c.quota.established then s!"Als gesetzlicher Erbteil gilt hier der am rechtlichen Ende gebührende Anteil von {c.share.fractionOfWholePool} der Masse."
     else "Maßgeblich ist der konkret gebührende Anteil am Gesamtgut beim rechtlichen Ende.")
    [estateShareSource] c.quota time,
   emit "pflichtteilswert-ist-haelfte-des-anteilswerts" subject
    (if c.compulsoryValue.established then s!"Der zugrunde liegende Pflichtteilswert beträgt {c.halfValue} Cent."
     else "Der zugrunde liegende Pflichtteilswert ist die Hälfte des zu ermittelnden konkreten Anteilswerts.")
    [halfValueSource] c.compulsoryValue time]

inductive OwnGiftCredit where
  | onlySupplement (separatePriorCreditExcluded : Evidence)
  | appliedToTotal (fullEarlierAppraisal : MeasuredAmount) (qualifiedPriorOrderUnder2315 : Evidence)
  | unknown | disputed
  deriving Repr

inductive GiftRecipient where
  | otherPerson (person : String)
  | beneficiary (person : String) (credit : OwnGiftCredit)
  | attributedToBeneficiary (recipient : String) (standsInPlaceOfEarlierRecipientUnder2051 : Evidence)
      (credit : OwnGiftCredit)
  deriving Repr

def GiftRecipient.person : GiftRecipient → String
  | .otherPerson p | .beneficiary p _ | .attributedToBeneficiary p _ _ => p

def GiftRecipient.creditRoute : GiftRecipient → Option OwnGiftCredit
  | .otherPerson _ => none
  | .beneficiary _ proof | .attributedToBeneficiary _ _ proof => some proof

structure GiftMarriage where
  relation : String
  donor : String
  recipient : String
  thesePersonsWereMarriedWhenTheGiftWasMade : Evidence := .unknown
  deriving Repr

inductive GiftClock where
  | ordinary (spousalDelayDoesNotApplyToThisGift : Evidence)
  | marriageDissolved (marriage : GiftMarriage) (dissolution : LegalDate)
      (thisExactMarriageEndedThroughThisAct : Evidence)
  | marriageStillExistsAtOpening (marriage : GiftMarriage) (thisMarriageContinuedUntilOpening : Evidence)
  | unknown | disputed
  deriving Repr

inductive GiftValuation where
  | consumable (valueAtGift : MeasuredAmount)
  | otherThing (valueAtGift valueAtEnd : MeasuredAmount) (comparableUnitsAndRights : Evidence)
  | unknown | disputed
  deriving Repr

structure SupplementGift where
  id : String
  pool : String
  donor : String
  recipient : GiftRecipient
  performance : LegalDate
  performedBeforeEndWithinSameTick : Evidence := .unknown
  legallyACompletedGiftAttributedToThisPool : Evidence := .unknown
  attributionFraction : Rat
  attributableFractionLegallyConfirmed : Evidence := .unknown
  fulfilledMoralDuty : Evidence := .unknown
  observedRequiredDecency : Evidence := .unknown
  clock : GiftClock
  valuation : GiftValuation
  deriving Repr

def SupplementGift.bound (g : SupplementGift) (c : SupplementContext) : Guard :=
  .all [c.eligible,
    .check "Schenkung, Empfänger und konkret abgegrenzte fortgesetzte Masse sind derselbe Prüfgegenstand"
      (!g.id.isEmpty && !g.donor.isEmpty && !g.recipient.person.isEmpty && g.donor != g.recipient.person &&
        g.pool == c.settlement.original.continuedPool),
    (match g.recipient with
     | .otherPerson person => .check "Die Schenkung betrifft im konkreten Prüfpfad eine andere Person als den Anspruchsteller"
         (person != c.beneficiary.person)
     | .beneficiary person _ => .check "Die persönlich beschenkte Person ist derselbe Anspruchsteller"
         (person == c.beneficiary.person)
     | .attributedToBeneficiary recipient replaces _ => .all [
       .check "Der frühere Empfänger war eine andere konkrete Person" (recipient != c.beneficiary.person),
       fact claimantSource "Die Schenkung ist nach entsprechendem Eintritt in die Stellung des ursprünglichen Empfängers dem Anspruchsteller zuzurechnen"
         replaces]),
    (match c.ending.act.time with
     | some ended => .all [
       c.ending.checked c.point.atTime openingSource "Der tatsächliche rechtlich einschlägige Kalendertag des Endes",
       g.performance.checked ended openingSource "Die konkrete bewirkte Schenkung",
       .check "Die wirkliche Leistung liegt dem rechtlich maßgeblichen Endkalendertag spätestens gleichauf"
         (g.performance.calendar.noLaterThan c.ending.calendar),
       (if g.performance.act.time == some ended then
         fact openingSource "Die rechtliche Erfüllung lag innerhalb derselben Zeitmarke vor dem Ende"
            g.performedBeforeEndWithinSameTick
        else .top)]
     | none => gap openingSource "Die konkrete Schenkung ist vor dem belegten Ende wirksam geleistet worden"),
    fact claimantSource "Die konkrete ausgeführte Schenkung ist nach rechtlich geprüftem Umfang für diese Masse und den entsprechenden Anspruch einschlägig"
      g.legallyACompletedGiftAttributedToThisPool,
    .check "Der zugeordnete rechnerische Anteil an der Zuwendung ist positiv und höchstens das Ganze"
      (0 < g.attributionFraction && g.attributionFraction ≤ 1),
    fact claimantSource "Der konkrete einzurechnende Anteil entspricht seiner rechtlich geprüften Zuordnung"
      g.attributableFractionLegallyConfirmed]

def GiftMarriage.forGift (m : GiftMarriage) (g : SupplementGift) : Guard :=
  let source := CompulsoryShareGiftSupplement.spouseSource
  if m.donor != g.donor || m.recipient != g.recipient.person then
    gap source "Die festgestellte Ehe gehörte genau zu zuwendender und beschenkter Person"
  else .all [
    .check "Die konkrete Ehe dieser beiden Personen ist bezeichnet" !m.relation.isEmpty,
    fact source "Beide Personen waren im rechtlich relevanten Schenkungszeitpunkt miteinander verheiratet"
      m.thesePersonsWereMarriedWhenTheGiftWasMade]

def SupplementGift.marriageChronology (g : SupplementGift) (c : SupplementContext) (dissolved : LegalDate) : Guard :=
  let source := CompulsoryShareGiftSupplement.spouseSource
  match g.performance.act.time,dissolved.act.time,c.ending.act.time with
  | some performed,some marriageEnd,some endOfPool =>
    if marriageEnd < performed || !g.performance.calendar.noLaterThan dissolved.calendar then
      fact source "Die konkret behauptete Ehe war nach den beigelegten Zeitbelegen schon vor der als ehelich bezeichneten Schenkung aufgelöst"
        .disputed
    else if (marriageEnd < endOfPool && !dissolved.calendar.noLaterThan c.ending.calendar) ||
        (endOfPool < marriageEnd && !c.ending.calendar.noLaterThan dissolved.calendar) then
      fact source "Aktmarken und attestierte Kalendertage widersprechen sich bei Beendigung der Ehe und der fortgesetzten Masse"
        .disputed
    else .top
  | _,_,_ => gap source "Konkrete Schenkung, Auflösung derselben Ehe und Ende der Gütergemeinschaft sind zeitlich geordnet"

def SupplementGift.clockChecked (g : SupplementGift) (c : SupplementContext) : Guard :=
  let source := CompulsoryShareGiftSupplement.spouseSource
  .all [g.bound c, match g.clock with
    | .ordinary valid => fact source "Die besondere Fristregel für eine Schenkung an den Ehegatten greift hierfür nicht" valid
    | .marriageDissolved marriage dissolution proved => .all [
      marriage.forGift g,
      dissolution.checked c.point.atTime source "Die konkret zugeordnete Auflösung dieser Ehe",
      fact source "Die genau der Schenkung zugeordnete Ehe wurde durch das bezeichnete Ereignis wirksam aufgelöst" proved,
      g.marriageChronology c dissolution]
    | .marriageStillExistsAtOpening marriage valid => .all [
      marriage.forGift g,
      fact source "Genau die für die Schenkung relevante Ehe bestand beim rechtlichen Ende dieser Masse weiterhin" valid]
    | .unknown => gap source "Ob und wann die frühere Ehe des zugewendeten Geschäfts rechtlich aufgelöst war, ist geklärt"
    | .disputed => fact source "Die für die Frist erhebliche Ehe- und Auflösungslage ist streitig" .disputed]

def SupplementGift.effectiveStart (g : SupplementGift) (c : SupplementContext) : Option Moment := do
  if !(g.clockChecked c).established then none else
    match g.clock with
    | .ordinary _ => some g.performance.calendar
    | .marriageDissolved _ dissolution _ =>
      some (if dissolution.calendar.noLaterThan c.ending.calendar then dissolution.calendar else c.ending.calendar)
    | .marriageStillExistsAtOpening .. => some c.ending.calendar
    | _ => none

def SupplementGift.weight (g : SupplementGift) (c : SupplementContext) : Option Rat := do
  let start ← g.effectiveStart c
  let years := CompulsoryShareGiftSupplement.completedYears start c.ending.calendar
  some (mkRat (Int.ofNat (10 - years)) 10)

def SupplementGift.baseCents (g : SupplementGift) : Option Nat :=
  match g.valuation with
  | .consumable value => if value.provedExact == .yes then some value.cents else none
  | .otherThing first second comparable =>
    if first.provedExact == .yes && second.provedExact == .yes && comparable == .yes then
      some (min first.cents second.cents) else none
  | _ => none

def SupplementGift.excluded (g : SupplementGift) : Guard := .any [
  fact "bgb.2330.1.moral-duty-gift-is-outside-sections-2325-through-2329"
    "Die konkret zugeordnete Schenkung erfüllt eine einschlägige sittliche Pflicht" g.fulfilledMoralDuty,
  fact "bgb.2330.1.gift-observing-decency-is-outside-sections-2325-through-2329"
    "Die konkret zugeordnete Schenkung entspricht einer aus Anstand zu nehmenden Rücksicht" g.observedRequiredDecency]

def SupplementGift.addition (g : SupplementGift) (c : SupplementContext) : Option Rat := do
  if !(g.bound c).established then none else
    if g.excluded.established then some 0
    else if g.excluded.established false then
      let weight ← g.weight c
      if weight == 0 then some 0 else
        let raw ← g.baseCents
        some (weight * centsRat raw * g.attributionFraction)
    else none

structure RecognizedGiftCredit where
  includedInBase : Rat
  ownAgainstSupplement : Rat
  ownAgainstCombined : Rat
  deriving Repr

def SupplementGift.credit (g : SupplementGift) (c : SupplementContext) : Option RecognizedGiftCredit := do
  let weighted ← g.addition c
  if g.excluded.established then some ⟨0,0,0⟩
  else match g.recipient.creditRoute with
  | none => some ⟨weighted,0,0⟩
  | some (.onlySupplement .yes) => some ⟨weighted,weighted,0⟩
  | some (.appliedToTotal appraisal .yes) =>
    if appraisal.provedExact == .yes then some ⟨weighted,0,centsRat appraisal.cents⟩ else none
  | _ => none

structure SupplementLedger where
  context : SupplementContext
  positions : List SupplementGift
  allGiftPositionsLegallyIdentified : Evidence := .unknown
  beneficiaryActuallyRetainedFromTheMass : MeasuredAmount
  retentionAndOffsetsFormACompleteLegallyAssessedBasis : Evidence := .unknown
  deriving Repr

def SupplementLedger.verifiedPositions (l : SupplementLedger) : Guard :=
  let ids := l.positions.map (·.id)
  .all [l.context.compulsoryValue,
    fact claimantSource "Einschlägige Schenkungspositionen sind für diese Berechnung vollständig erfasst" l.allGiftPositionsLegallyIdentified,
    (if ids.eraseDups.length == ids.length then .top
     else fact claimantSource "Dieselbe Zuwendung kann in der Gruppensumme nur einmal berücksichtigt werden" .disputed),
    .all (l.positions.map (·.bound l.context))]

structure SupplementCalculation where
  grossAdditions : Rat
  increaseBeforeOffsets : Rat
  retainedExcess : Rat
  creditToSupplement : Rat
  creditToCombinedAmount : Rat
  supplementStillDemandable : Rat
  deriving Repr, DecidableEq

def positivePart (v : Rat) : Rat := if 0 < v then v else 0

def SupplementLedger.calculate (l : SupplementLedger) : Option SupplementCalculation := do
  if !(l.verifiedPositions.established &&
      (l.beneficiaryActuallyRetainedFromTheMass.checked claimantSource "Aus der konkreten Masse bleibender Anteil ist beziffert").established &&
      l.retentionAndOffsetsFormACompleteLegallyAssessedBasis == .yes) then none
  else
    let credits ← l.positions.mapM (·.credit l.context)
    let added := credits.foldl (fun (sum : Rat) entry => sum + entry.includedInBase) 0
    let supplementsOnly := credits.foldl (fun (sum : Rat) entry => sum + entry.ownAgainstSupplement) 0
    let againstCombined := credits.foldl (fun (sum : Rat) entry => sum + entry.ownAgainstCombined) 0
    let base := l.context.halfValue
    let ordinaryQuota := l.context.share.fractionOfWholePool / 2
    let ordinaryWithPriorCredit := base + againstCombined * ordinaryQuota
    let grossIncreased := base + added * ordinaryQuota
    let increase := positivePart (grossIncreased - ordinaryWithPriorCredit)
    let remainingAfterSupplementCredits := positivePart (increase - supplementsOnly)
    let retained := centsRat l.beneficiaryActuallyRetainedFromTheMass.cents
    let ordinaryStillDue := positivePart (ordinaryWithPriorCredit - againstCombined - retained)
    let combinedStillDue := positivePart (ordinaryWithPriorCredit + remainingAfterSupplementCredits - againstCombined - retained)
    let excess := positivePart (retained - positivePart (ordinaryWithPriorCredit - againstCombined))
    some ⟨added,increase,excess,supplementsOnly,againstCombined,positivePart (combinedStillDue - ordinaryStillDue)⟩

def SupplementLedger.rule (l : SupplementLedger) : Branch String :=
  let c := l.context
  let result := l.calculate
  emit "ergaenzung-im-entsprechend-konkret-berechneten-umfang" (c.settlement.original.continuedPool ++ " / " ++ c.beneficiary.person)
    (match result with
     | some n => s!"Die gewichteten Schenkungen ergeben {n.grossAdditions} Cent. Nach den konkret belegten Anrechnungen verbleiben {n.supplementStillDemandable} Cent Ergänzung."
     | none => "Die Höhe setzt ein vollständig geklärtes eigenes und fremdes Schenkungsinventar, die zutreffende Gewichtung sowie geprüfte Anrechnungen voraus.")
    [claimantSource,CompulsoryShareGiftSupplement.additionSource,
     "bgb.2326.2.supplement-excluded-to-the-value-of-the-excess-left-to-the-heir",
     "bgb.2327.1.1.own-gift-normally-offset-only-against-gift-supplement",
     "bgb.2327.1.2.credit-under-2315-applies-to-the-sum-of-compulsory-share-and-supplement"]
    (Guard.all [l.verifiedPositions,
      match result with
      | some r => .check "Ein positiver Rest der entsprechenden Pflichtteilsergänzung besteht" (r.supplementStillDemandable > 0)
      | none => gap claimantSource "Gewichtung, Bewertung und Anrechnung der konkret zugeordneten Positionen sind geprüft"])
    c.ending.act.time

def SupplementGift.rule (g : SupplementGift) (c : SupplementContext) : Branch String :=
  let calculated := g.addition c
  emit "konkret-gewichtete-schenkung-fuer-pflichtteilsergaenzung" (g.id ++ " / " ++ g.recipient.person)
    (match calculated with
     | some value => s!"Für genau diese Schenkung werden bei der Ergänzung {value} Cent angesetzt."
     | none => "Die Hinzurechnung hängt von der zugeordneten Bewertung, der Frist und gegebenenfalls einer Ausnahme ab.")
    [claimantSource,CompulsoryShareGiftSupplement.additionSource,CompulsoryShareGiftSupplement.scaleSource,
     "bgb.2330.1.moral-duty-gift-is-outside-sections-2325-through-2329",
     "bgb.2330.1.gift-observing-decency-is-outside-sections-2325-through-2329"]
    (.all [g.bound c,match calculated with
      | some value => .check "Nach Frist, Ausnahme und Bewertung bleibt ein positiver Hinzurechnungsbetrag" (0 < value)
      | none => .all [g.clockChecked c,.deny g.excluded,gap claimantSource "Der für genau diese Schenkung anzusetzende Betrag ist beziffert"]])
    c.ending.act.time

structure ProtectedPayer where
  liabilityRecord : String
  person : String
  pool : String
  beneficiary : String
  asOf : Tick
  legallySubjectToContributionBeforeOwnDefence : Evidence := .unknown
  ownCompulsoryProtectionIsLegallyApplicable : Evidence := .unknown
  correspondingOwnMinimumIncludingSupplement : MeasuredAmount
  resourcesForThisObligation : MeasuredAmount
  bindingToThisMassAndClaim : Evidence := .unknown
  deriving Repr

def ProtectedPayer.bound (p : ProtectedPayer) (l : SupplementLedger) : Guard :=
  let c := l.context
  if p.pool != c.settlement.original.continuedPool || p.beneficiary != c.beneficiary.person ||
      p.asOf != c.point.atTime then
    gap claimantSource "Der geprüfte primäre Schuldner ist auf diese Ergänzungsforderung, die konkrete Masse und diesen Stichtag bezogen"
  else .all [
    .check "Primäre Haftungsakte und Schuldner sind für dieses Verhältnis bezeichnet"
      (!p.liabilityRecord.isEmpty && !p.person.isEmpty && p.person != c.beneficiary.person),
    fact claimantSource "Die konkret zugeordnete Primärhaftung ist für diesen Anspruch rechtlich geprüft" p.bindingToThisMassAndClaim]

def SupplementLedger.recoverableFromPayer (l : SupplementLedger) (p : ProtectedPayer) : Option Rat := do
  let total ← l.calculate
  if !(p.bound l).established then none else
    match p.legallySubjectToContributionBeforeOwnDefence with
    | .no => some 0
    | .yes =>
      if p.ownCompulsoryProtectionIsLegallyApplicable == .no then some total.supplementStillDemandable
      else if p.ownCompulsoryProtectionIsLegallyApplicable == .yes &&
          p.resourcesForThisObligation.provedExact == .yes && p.correspondingOwnMinimumIncludingSupplement.provedExact == .yes then
        let capacity := positivePart (centsRat p.resourcesForThisObligation.cents - centsRat p.correspondingOwnMinimumIncludingSupplement.cents)
        some (if capacity ≤ total.supplementStillDemandable then capacity else total.supplementStillDemandable)
      else none
    | _ => none

inductive DoneeRecoveryAccess where
  | noPayerObligationInThatAmount (liabilityRecord payer : String) (amount : MeasuredAmount)
      (legalNonLiabilityAtThisStage : Evidence)
  | soleCorrespondingSuccessor (amount : MeasuredAmount) (sameFunctionAsSoleHeirLegallyConfirmed : Evidence)
  | unknown | disputed
  deriving Repr

def DoneeRecoveryAccess.uncovered : DoneeRecoveryAccess → Option Rat
  | .noPayerObligationInThatAmount _ _ amount .yes | .soleCorrespondingSuccessor amount .yes =>
    if amount.provedExact == .yes then some (centsRat amount.cents) else none
  | _ => none

def DoneeRecoveryAccess.secondaryPriority (r : DoneeRecoveryAccess) (l : SupplementLedger) (p : ProtectedPayer) : Guard :=
  match r with
  | .noPayerObligationInThatAmount id person _ confirmed =>
    .all [
      (if id == p.liabilityRecord && person == p.person then p.bound l
       else gap claimantSource "Der behauptete Ausfall gehört in Rechtsträger und Akte zur konkret geprüften Primärverpflichtung"),
      fact claimantSource "Der konkrete fehlende Betrag wird von der vorrangig bezeichneten Partei rechtlich nicht geschuldet" confirmed,
      match l.calculate,l.recoverableFromPayer p,r.uncovered with
      | some total,some recoverable,some legallyMissing =>
        if total.supplementStillDemandable < recoverable + legallyMissing then
          fact claimantSource "Behaupteter rechtlicher Ausfall und zugleich bekannter Anspruch gegen den zugeordneten Primärschuldner übersteigen gemeinsam die Ergänzung"
            .disputed
        else .top
      | _,_,_ => gap claimantSource "Der rechtlich vorrangige Betrag und der konkret belegte Ausfall sind beziffert"]
  | .soleCorrespondingSuccessor _ confirmed =>
    .all [
      fact claimantSource "Die konkret beurteilte Partei entspricht im maßgeblichen Anspruch der Stellung des alleinigen Erben" confirmed,
      (match l.recoverableFromPayer p with
       | some amount =>
         if 0 < amount then fact claimantSource
           "Belegte vorrangige Drittverpflichtung und behauptete alleinige Stellung derselben Anspruchssituation widersprechen einander" .disputed
         else .top
       | none => .top)]
  | .unknown => gap claimantSource "Der konkret einschlägige Nachrangweg des Beschenkten ist bestimmt"
  | .disputed => fact claimantSource "Der rechtliche Nachrang gegenüber dem Beschenkten ist streitig" .disputed

structure PaymentInPlaceOfReturn where
  gift : String
  payer : String
  receiver : String
  paymentAct : Event
  amount : MeasuredAmount
  sameTickPaymentFollowedOpening : Evidence := .unknown
  paymentActuallySettledThisSpecifiedDeficiency : Evidence := .unknown
  deriving Repr

structure DoneeRecoveryFacts where
  exactGift : String
  recipient : String
  access : DoneeRecoveryAccess
  residualAvailableAfterLegallyLiableLaterRecipients : MeasuredAmount
  enrichmentAvailableInThisCase : MeasuredAmount
  lawfullyEvaluatedForPreciselyThisGiftAndRecipient : Evidence := .unknown
  priorityOfAllLaterRecipientsIsLegallyResolved : Evidence := .unknown
  payment : Option PaymentInPlaceOfReturn := none
  independentlyStillOwesThisReturnAtReview : Evidence := .unknown
  deriving Repr

def SupplementLedger.doneeRecoverable (l : SupplementLedger) (p : ProtectedPayer) (r : DoneeRecoveryFacts) : Option Rat := do
  let total ← l.calculate
  let item ← l.positions.find? (fun g => g.id == r.exactGift && g.recipient.person == r.recipient)
  let weighted ← item.addition l.context
  let shortfall ← r.access.uncovered
  if !(r.access.secondaryPriority l p).established || r.recipient == l.context.beneficiary.person || weighted == 0 ||
      r.lawfullyEvaluatedForPreciselyThisGiftAndRecipient != .yes || r.priorityOfAllLaterRecipientsIsLegallyResolved != .yes ||
      r.residualAvailableAfterLegallyLiableLaterRecipients.provedExact != .yes ||
      r.enrichmentAvailableInThisCase.provedExact != .yes then none else
    let residual := centsRat r.residualAvailableAfterLegallyLiableLaterRecipients.cents
    let enriched := centsRat r.enrichmentAvailableInThisCase.cents
    if shortfall ≤ total.supplementStillDemandable && residual ≤ shortfall then
      some (if residual ≤ enriched then residual else enriched)
    else none

def SupplementLedger.optionToPayInstead (l : SupplementLedger) (p : ProtectedPayer) (r : DoneeRecoveryFacts) : Guard :=
  .all [r.access.secondaryPriority l p,
    match l.doneeRecoverable p r with
    | some recoverable => .check "Es besteht ein konkret positiv belegter Herausgabeanspruch gegen genau diesen Beschenkten"
        (0 < recoverable)
    | none => gap claimantSource "Der konkrete auf die Abwendung bezogene Herausgabeanspruch ist geklärt"]

def SupplementLedger.paymentAvertedReturn (l : SupplementLedger) (p : ProtectedPayer) (r : DoneeRecoveryFacts) : Guard :=
  .all [l.optionToPayInstead p r,
    match r.payment with
    | some pay => .all [
      .check "Die tatsächliche Abwendungszahlung betrifft genau diese Schenkung, ihren Empfänger und den Ergänzungsberechtigten"
        (pay.gift == r.exactGift && pay.payer == r.recipient && pay.receiver == l.context.beneficiary.person),
      pay.paymentAct.byCutoff claimantSource "Die konkret zugeordnete Zahlung ist bis zur Bewertung zugegangen" l.context.point.atTime,
      (match l.context.ending.act.time,pay.paymentAct.time with
       | some ended,some paid =>
         if paid == ended then fact claimantSource "Die Zahlung zur Abwendung folgte innerhalb derselben Zeitmarke auf das maßgebliche Ende"
           pay.sameTickPaymentFollowedOpening
         else .check "Die konkrete Abwendungszahlung folgte auf das wirkliche Ende der fortgesetzten Gütergemeinschaft" (ended < paid)
       | _,_ => gap claimantSource "Rechtlich maßgebliches Ende und konkrete Abwendungszahlung sind zeitlich zugeordnet"),
      fact claimantSource "Dieser konkrete Zweck und die rechtlich wirksame Verwendung der Zahlung sind dem fehlenden Betrag zugeordnet"
        pay.paymentActuallySettledThisSpecifiedDeficiency,
      awaitedAmount (.all [
        pay.amount.checked claimantSource "Die tatsächlich zur Abwendung wirksam gewordene Zahlung ist beziffert",
        r.residualAvailableAfterLegallyLiableLaterRecipients.checked claimantSource "Der nach dem Vorrang anderer verbleibende Fehlbetrag ist bestätigt"])
        "Die zugegangene Zahlung deckt den nach Rangprüfung genau fehlenden Betrag vollständig"
        (r.residualAvailableAfterLegallyLiableLaterRecipients.cents ≤ pay.amount.cents)]
    | none => gap claimantSource "Ob diese konkrete Abwendungszahlung tatsächlich erbracht wurde, ist geprüft"]

def SupplementLedger.currentReturnObligation (l : SupplementLedger) (p : ProtectedPayer) (r : DoneeRecoveryFacts) : Guard :=
  .all [l.optionToPayInstead p r,
    if (l.paymentAvertedReturn p r).established then .bottom
    else fact claimantSource "Auch unter Berücksichtigung späterer Erfüllung oder Abwendung ist diese Herausgabe heute rechtlich noch geschuldet"
      r.independentlyStillOwesThisReturnAtReview]

def SupplementLedger.secondaryRules (l : SupplementLedger) (p : ProtectedPayer) (r : DoneeRecoveryFacts) : List (Branch String) :=
  let date := some l.context.point.atTime
  let protect := l.recoverableFromPayer p
  let recovery := l.doneeRecoverable p r
  let priority := r.access.secondaryPriority l p
  let paymentOption := l.optionToPayInstead p r
  let discharge := l.paymentAvertedReturn p r
  let paymentSource := "bgb.2329.2.1.donee-may-avert-restitution-by-paying-the-missing-amount"
  [emit "eigener-entsprechender-pflichtteil-des-belasteten-beruecksichtigt" p.person
    (match protect with
     | some cents => s!"Von der konkret zugeordneten vorrangigen Partei werden {cents} Cent im entsprechenden Umfang geschuldet."
     | none => "Die Einrede verlangt die maßgebliche eigene Mindestbeteiligung und die rechtlich verfügbare Deckung.")
    [claimantSource,"bgb.2328.1.heir-may-withhold-supplement-to-preserve-own-compulsory-share-including-supplement"]
    (.all [p.bound l,
      match protect with
      | some amount => .check "Die konkret geprüfte Primärverpflichtung ist positiv" (0 < amount)
      | none => gap claimantSource "Eigene Mindestbeteiligung, Stellung und Vermögensdaten sind für die Einrede geklärt"]) date,
   emit "urspruengliche-herausgabe-fuer-rechtlich-ungedeckten-anteil" (r.exactGift ++ " / " ++ r.recipient)
    (match recovery with
     | some cents => s!"Vor einer wirksamen Abwendung ergibt der konkret geprüfte Herausgabegrund eine Befriedigung aus dem Gegenstand bis {cents} Cent."
     | none => "Für den möglichen ursprünglichen Herausgabeanspruch sind der rechtlich ungedeckte Betrag und der Vorrang späterer Beschenkter zu prüfen.")
    [claimantSource,"bgb.2329.1.1.donee-returns-the-gift-to-satisfy-the-shortfall-not-borne-by-the-heir",
     "bgb.2329.1.2.compulsory-claimant-who-is-sole-heir-can-recover-from-donee",
     "bgb.2329.3.1.earlier-donee-only-liable-to-the-extent-the-later-donee-is-not-obliged"]
    (.all [priority,
      match recovery with
      | some amount => .check "Die anspruchsrelevante Bereicherung und Deckungslücke sind positiv" (0 < amount)
      | none => gap claimantSource "Berechtigung, Position, verbliebene Bereicherung und Haftung anderer Beschenkter sind für diese Forderung bestimmt"]) date,
   emit "beschenkter-darf-herausgabe-durch-zahlung-abwenden" (r.exactGift ++ " / " ++ r.recipient)
    (if paymentOption.established then
      s!"Die ursprüngliche Abwendungsbefugnis erlaubt die Zahlung des nach Rangprüfung fehlenden Betrags von {r.residualAvailableAfterLegallyLiableLaterRecipients.cents} Cent."
     else "Die Zahlung des für die konkrete Herausgabe noch fehlenden Betrags kann die Herausgabe abwenden.")
    [claimantSource,paymentSource] paymentOption date,
   emit "beschenkter-kann-durch-zahlung-herausgabe-abwenden" (r.exactGift ++ " / " ++ r.recipient)
    "Die konkret festgestellte tatsächlich zugegangene vollständige Zahlung wendet die Herausgabe ab."
    [claimantSource,paymentSource] discharge (r.payment.bind (·.paymentAct.time)),
   emit "herausgabe-nach-spaeterer-zahlungspruefung-noch-geschuldet" (r.exactGift ++ " / " ++ r.recipient)
    (if discharge.established then "Die wirksame vollständige Abwendungszahlung hat die aktuell geprüfte Herausgabepflicht verdrängt."
     else "Der gegenwärtige Bestand dieser ursprünglichen Herausgabepflicht wird nach den vorhandenen Belegen zu späteren Leistungen geprüft.")
    [claimantSource,paymentSource] (l.currentReturnObligation p r) date]

end GermanLegalLean.BGB.ContinuedCommunitySupplement
