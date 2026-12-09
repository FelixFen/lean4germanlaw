import GermanLegalLean.Statutes.BGB.EstatePartition

namespace GermanLegalLean.BGB.EstateEqualization

open EstatePartition (Matter Scope Review)
open EstateCommunity (Fraction)
open InheritanceAcceptance (Observed)

private def successorId := "bgb.2051.1.1.descendant-replacing-withdrawn-heir"
private def replacementId := "bgb.2051.2.1.testamentary-substitute-presumptive-ceiling"
private def willId := "bgb.2052.1.presumptive-equalization-on-equivalent-will-shares"
private def remoteGiftId := "bgb.2053.1.gifts-before-closer-heirs-withdrawal-or-to-substitutes"
private def priorStatusId := "bgb.2053.2.pre-descendant-status-gift"
private def halvesId := "bgb.2054.1.1.community-property-half-attribution"
private def exclusiveId := "bgb.2054.1.2.exclusive-attribution-to-parent-or-reimburser"
private def continuedId := "bgb.2054.2.1.continued-community-property"
private def deductId := "bgb.2055.1.1.deduct-attributable-gift-from-heir-share"
private def poolId := "bgb.2055.1.2.add-gifts-to-participants-inheritance-pool"
private def valueTimeId := "bgb.2055.2.1.gift-value-at-grant"
private def excessId := "bgb.2056.1.no-repayment-of-excess-receipt"
private def survivorsId := "bgb.2056.2.reallocate-remaining-estate-without-over-recipient"
private def statementId := "bgb.2057.1.information-on-gifts-subject-to-equalization"
private def oathRefId := "bgb.2057.2.analogous-sworn-statement"
private def contributionId := "bgb.2057a.1.1.special-contributions-allow-equalization"
private def sustainedCareId := "bgb.2057a.1.2.longer-term-care"
private def remunerationId := "bgb.2057a.2.1.remuneration-or-other-claim-precludes-equalization"
private def familyDutiesId := "bgb.2057a.2.2.family-duty-does-not-by-itself-preclude"
private def equitableAmountId := "bgb.2057a.3.1.equitable-measure-of-contribution"
private def addServiceId := "bgb.2057a.4.1.add-award-to-beneficiaries-inheritance-shares"
private def deductServiceId := "bgb.2057a.4.2.deduct-service-awards-from-participant-pool"

private def neededDescendantId := "bgb.1924.3.1.statutorily-replacing-descendant-equalization-reference"
private def substituteRefId := "bgb.2096.1.testamentary-substitute-equalization-reference"
private def exhaustedReferenceId := "bgb.1953.2.1.deemed-replacement-on-renunciation-equalization-reference"
private def dutyRefId := "bgb.1619.1.children-household-services-equalization-reference"
private def expenseRefId := "bgb.1620.1.childs-household-expenses-equalization-reference"
private def communityPropertyId := "bgb.1416.1.1.community-property-origin-equalization-reference"
private def afterCommunityId := "bgb.1483.1.2.continued-community-property-equalization-reference"
private def oathCareId := "bgb.260.2.1.incomplete-list-sworn-statement-equalization-reference"
private def minorOathId := "bgb.260.3.1.sworn-statement-triviality-reference"
private def changedOathId := "bgb.261.1.1.changed-sworn-statement-equalization-reference"
private def oathCostId := "bgb.261.2.1.sworn-statement-costs-equalization-reference"

private def branch (id subject outcome : String) (refs : List String) (g : Guard)
    (atTime : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, g, atTime⟩

private def fact (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs

private def earlier (a b : Option Tick) (label : String) (refs : List String) : Guard :=
  match a, b with
  | some a, some b => if a == b then fact (label ++ ". Reihenfolge bei gleicher Zeitmarke offen.") .unknown refs
    else .check s!"{label}, t={a} < t={b}" (a < b)
  | _, _ => fact (label ++ ". Einschlägige Zeitpunkte sind festgestellt.") .unknown refs

private def unresolvedEvidence (label : String) (e : Evidence) (refs : List String) : Guard :=
  fact label (if e == .disputed then .disputed else .unknown) refs

structure Gift where
  id : String
  decedent : String
  recipient : String
  granted : Observed := {}
  grantAndProvenanceVerified : Evidence := .unknown
  deriving Repr

def Gift.verified (g : Gift) (m : Matter) (refs : List String) : Guard := .all [
  .check "Zuwendung stammt vom bezeichneten Erblasser und hat einen bezeichneten Empfänger"
    (!g.id.isEmpty && g.decedent == m.context.decedent && !g.recipient.isEmpty && g.recipient != g.decedent),
  g.granted.byTime "Zuwendung wurde rechtlich bewirkt" m.context.asOf refs,
  earlier g.granted.time (some m.context.fallAt) "Zuwendung erfolgte noch zu Lebzeiten des Erblassers" refs,
  fact "Herkunft, Empfänger und rechtlicher Eintritt genau dieser Zuwendung sind geprüft" g.grantAndProvenanceVerified refs]

namespace Succession

inductive VacancyCause where
  | predeceased | renunciation | anotherQualifiedCause | unresolved
  deriving Repr

inductive Basis where
  | statutorilyReplacingDescendant
  | namedSubstitute
  | other | unresolved | disputed
  deriving BEq, Repr

structure Facts where
  matter : Matter
  former : String
  successor : String
  transfer : Gift
  vacancy : Observed := {}
  cause : VacancyCause := .unresolved
  vacancyOfThisCallingLegallyVerified : Evidence := .unknown
  originalWouldOweEqualization : Evidence := .unknown
  actualSuccessorBasis : Basis := .unresolved
  takesPreciselyThisHeirsPlace : Evidence := .unknown
  substitutionIntentDoubtful : Evidence := .unknown
  earlierHeirsEqualizedBenefit : Option Nat := none
  earlierBenefitLegallyCalculated : Evidence := .unknown
  deriving Repr

def Facts.base (f : Facts) : Guard :=
  let m := f.matter
  let t := m.context.asOf
  let refs := [successorId, replacementId]
  .all [m.live t refs, f.transfer.verified m refs,
    .check "Ausgleichungsfrage betrifft den ursprünglichen Empfänger und seinen bezeichneten Nachfolger"
      (f.former == f.transfer.recipient && f.successor != f.former && !f.successor.isEmpty),
    m.community.memberAt f.successor t refs,
    f.vacancy.byTime "Rechtlich erheblicher Wegfall des früheren Abkömmlings ist tatsächlich festgestellt" t refs,
    match f.cause with
    | .predeceased => earlier f.vacancy.time (some m.context.fallAt) "Tod des zunächst maßgeblichen Abkömmlings ging dem Erbfall voraus"
        [successorId, neededDescendantId]
    | .renunciation =>
        match f.vacancy.time with
        | some occurred => .check "Rechtlich wirksame Ausschlagung liegt ab dem Erbfall" (m.context.fallAt ≤ occurred)
        | none => fact "Zeit der wirksamen Ausschlagung ist festgestellt" .unknown [successorId, exhaustedReferenceId]
    | .anotherQualifiedCause => .top
    | .unresolved => fact "Rechtlich beachtlicher Grund des Wegfalls ist zugeordnet" .unknown refs,
    fact "Der frühere Abkömmling ist vor oder nach dem Erbfall gerade aus dieser Berufung weggefallen"
      f.vacancyOfThisCallingLegallyVerified refs,
    fact "Ohne Wegfall wäre dieser Abkömmling als Erbe für genau diese Zuwendung ausgleichungspflichtig"
      f.originalWouldOweEqualization refs,
    fact "Die bezeichnete Person ist gerade an die Stelle des ausgefallenen Erben getreten"
      f.takesPreciselyThisHeirsPlace refs]

def Facts.basisIs (f : Facts) (wanted : Basis) (refs : List String) : Guard :=
  fact "Rechtsgrund des bezeichneten Eintritts entspricht dem geprüften gesetzlichen Zweig" (match f.actualSuccessorBasis with
    | .unresolved => .unknown | .disputed => .disputed | actual => if actual == wanted then .yes else .no) refs

def Facts.descendantTakesBurden (f : Facts) : Guard :=
  .all [f.base, f.basisIs .statutorilyReplacingDescendant [successorId]]

def Facts.substituteCeiling (f : Facts) : Guard := .all [f.base,
  f.basisIs .namedSubstitute [replacementId, substituteRefId],
  fact "Nach Auslegung bleibt der rechtlich erhebliche Zweifel über die Stellung des Ersatzerben"
    f.substitutionIntentDoubtful [replacementId]]

def Facts.ceilingAmount (f : Facts) : Option Nat :=
  if f.substituteCeiling.established && f.earlierBenefitLegallyCalculated == .yes then f.earlierHeirsEqualizedBenefit else none

def Facts.findings (f : Facts) : List (Branch String) :=
  let causeRefs := match f.cause with
    | .predeceased => [neededDescendantId]
    | .renunciation => [exhaustedReferenceId]
    | _ => []
  [branch "replacement-descendant-equalizes-predecessors-gift" f.transfer.id
    s!"Für die Auseinandersetzung übernimmt {f.successor} die bezeichnete Ausgleichungspflicht für die Zuwendung an {f.former}."
    (successorId :: causeRefs) f.descendantTakesBurden f.vacancy.time,
   branch "named-substitute-presumed-to-have-equalized-ceiling" f.successor
    s!"Im Zweifel erhält der Ersatzerbe höchstens den ausgleichungsbereinigten Betrag des weggefallenen Abkömmlings. Bezifferter Höchstbetrag: {(f.ceilingAmount.map toString).getD "offen"}."
    [replacementId, substituteRefId] f.substituteCeiling f.vacancy.time]

structure Ratios where
  descendant : String
  underWill : Fraction
  underStatute : Fraction
  bothLegallyDetermined : Evidence := .unknown
  deriving Repr

structure WillFacts where
  matter : Matter
  shares : List Ratios
  willLegallyGovernsTheseDescendants : Evidence := .unknown
  completeCohort : Evidence := .unknown
  remainingInterpretiveDoubt : Evidence := .unknown
  deriving Repr

def Ratios.equalAbsolute (r : Ratios) : Bool :=
  r.underWill.numerator * r.underStatute.denominator == r.underStatute.numerator * r.underWill.denominator

def Ratios.sameRelativeAs (r head : Ratios) : Bool :=
  r.underWill.numerator * r.underStatute.denominator * head.underWill.denominator * head.underStatute.numerator ==
    head.underWill.numerator * head.underStatute.denominator * r.underWill.denominator * r.underStatute.numerator

def WillFacts.eligibleRatios (f : WillFacts) : Guard :=
  let refs := [willId]
  let m := f.matter
  let willSum := f.shares.foldl (fun (total : Fraction) r => total.add r.underWill) ⟨0, 1⟩
  let statuteSum := f.shares.foldl (fun (total : Fraction) r => total.add r.underStatute) ⟨0, 1⟩
  .all [m.live m.context.asOf refs,
    fact "Wirksame letztwillige Einsetzung betrifft alle so bezeichneten Abkömmlinge"
      f.willLegallyGovernsTheseDescendants refs,
    fact "Kreis der hierfür miteinander verglichenen Abkömmlinge ist vollständig erschlossen" f.completeCohort refs,
    .check "Mindestens zwei bezeichnete Abkömmlinge sind eindeutig identifiziert"
      (2 ≤ f.shares.length && (f.shares.map Ratios.descendant).eraseDups.length == f.shares.length),
    .check "Gesetzliche und gewillkürte Anteile des geprüften Kreises bleiben innerhalb des ganzen Nachlasses"
      (willSum.wellFormed && statuteSum.wellFormed),
    .all (f.shares.map fun r => .all [m.community.memberAt r.descendant m.context.asOf refs,
      .check "Gesetzlicher und gewillkürter Erbteil sind positive Bruchteile"
        (r.underWill.wellFormed && r.underStatute.wellFormed),
      fact "Gesetzlicher und gewillkürter Erbteil dieses Abkömmlings sind rechtlich ermittelt"
        r.bothLegallyDetermined refs]),
    .any [.check "Jeder Abkömmling erhält den gesetzlich entsprechenden Anteil" (f.shares.all Ratios.equalAbsolute),
      match f.shares with
      | first :: rest => .check "Gewillkürte Anteile stehen zueinander im gesetzlichen Verhältnis"
          (rest.all (·.sameRelativeAs first))
      | [] => .bottom]]

def WillFacts.presumption (f : WillFacts) : Guard := .all [f.eligibleRatios,
  fact "Auslegung lässt gerade einen Zweifel an der gewillkürten Ausgleichungsregel" f.remainingInterpretiveDoubt [willId]]

def WillFacts.finding (f : WillFacts) : Branch String :=
  branch "will-presumes-statutory-equalization-rules-for-equivalent-shares" f.matter.scope.subject
    "Im geprüften Zweifelsfall gelten unter den Abkömmlingen die Ausgleichungsregeln der §§ 2050 und 2051."
    [willId] f.presumption

end Succession

namespace GiftExceptions

inductive EarlierPosition where
  | beforeCloserDrops (closer : String) (drop : Observed) (excludedThroughCloserAtGrant : Evidence)
  | giftToDescendantNamedAsSubstitute (appointment : String) (legallyTookSubstitutedPosition : Evidence)
  | beforeGainingStatus (entryIntoStatus : Observed) (legallyAcquiredStatusLater : Evidence)
  | anotherPosition | unknown | disputed
  deriving Repr

structure Facts where
  matter : Matter
  gift : Gift
  position : EarlierPosition
  grantDirections : Review EstatePartition.Advancement.Direction := {}
  independentlyMeetsRelevantGeneralRule : Evidence := .unknown
  deriving Repr

def Facts.source (f : Facts) : String := match f.position with
  | .beforeGainingStatus .. => priorStatusId
  | _ => remoteGiftId

def Facts.base (f : Facts) : Guard :=
  let m := f.matter
  let t := m.context.asOf
  let refs := [f.source]
  .all [m.claimant t refs, f.gift.verified m refs, m.community.memberAt f.gift.recipient t refs,
    .check "Zuwendung und Teilnahme ausschließlich im geprüften Ausgleichungsverhältnis"
      (f.gift.recipient != m.applicant),
    match f.position with
    | .beforeCloserDrops closer drop excluded => .all [
        .check "Näherer Abkömmling ist als andere Person bezeichnet" (!closer.isEmpty && closer != f.gift.recipient),
        drop.byTime "Wegfall des näheren Abkömmlings ist für diese Berufung rechtlich festgestellt" t refs,
        earlier f.gift.granted.time drop.time "Zuwendung wurde vor diesem Wegfall bewirkt" refs,
        fact "Im Zeitpunkt der Zuwendung schloss genau dieser nähere Abkömmling den Empfänger von der Erbfolge aus" excluded refs]
    | .giftToDescendantNamedAsSubstitute appointment qualified => .all [
        .check "Einsetzung für einen anderen Abkömmling ist bezeichnet" !appointment.isEmpty,
        fact "Der Empfänger ist Abkömmling und rechtlich als Ersatzerbe an genau diese Stelle getreten" qualified refs]
    | .beforeGainingStatus entry qualified => .all [
        entry.byTime "Rechtlicher Erwerb der Abkömmlingsstellung ist festgestellt" t refs,
        earlier f.gift.granted.time entry.time "Die Zuwendung ging dem Erwerb der Rechtsstellung voraus" refs,
        fact "Rechtliche Abkömmlingsstellung gerade dieses Empfängers ist erst zu diesem Zeitpunkt entstanden" qualified refs]
    | .anotherPosition => .bottom
    | .unknown => fact "Gesetzlich bezeichnete Stellung des Empfängers ist offen" .unknown refs
    | .disputed => fact "Angaben zur Stellung des Empfängers widersprechen sich" .disputed refs]

def Facts.directions (f : Facts) : Guard :=
  let proxy : EstatePartition.Advancement.Facts := {
    matter := f.matter, gift := f.gift.id, grantor := f.gift.decedent, recipient := f.gift.recipient,
    actuallyGranted := f.gift.granted, directionHistory := f.grantDirections }
  proxy.direction .requireEqualization [f.source]

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [f.source]
  let ordered := f.directions
  [branch "specified-earlier-or-substitute-gift-exempt-from-equalization" f.gift.id
    "Diese im gesetzlichen Ausnahmetatbestand erfasste Zuwendung ist im geprüften Umfang von der Ausgleichung ausgenommen."
    refs (.all [f.base, .deny ordered]) f.gift.granted.time,
   branch "contemporaneous-order-overcomes-specific-gift-exemption" f.gift.id
    "Eine bei der Zuwendung wirksam getroffene Ausgleichungsanordnung beseitigt die geprüfte Ausnahme. Die zugehörige allgemeine Ausgleichungsgrundlage ist belegt."
    refs (.all [f.base, ordered, fact "Die einschlägige eigene Ausgleichungsgrundlage aus §§ 2050–2052 greift"
      f.independentlyMeetsRelevantGeneralRule refs]) f.gift.granted.time]

end GiftExceptions

namespace MatrimonialProperty

inductive Origin where
  | communityProperty | continuedCommunityProperty | anotherPool | unknown | disputed
  deriving Repr

inductive AttributionFact where
  | noException (verified : Evidence)
  | exclusively (spouse : String) (verified : Evidence)
  | unsettled | disputed
  deriving Repr

structure Facts where
  matter : Matter
  people : String × String
  gift : String
  grantee : String
  transfer : Observed := {}
  origin : Origin := .unknown
  legallyFromThisCommunityProperty : Evidence := .unknown
  continuedRolesAndAttributionVerified : Evidence := .unknown
  uniqueParent : AttributionFact := .unsettled
  reimbursingSpouse : AttributionFact := .unsettled
  deriving Repr

def Facts.base (f : Facts) : Guard :=
  let m := f.matter
  let refs := [halvesId, exclusiveId]
  .all [m.identifiedAt m.context.asOf refs,
    .check "Zuwendung, Empfänger und beide bezeichneten Ausgangspersonen sind eindeutig"
      (!f.gift.isEmpty && !f.grantee.isEmpty && !f.people.1.isEmpty && !f.people.2.isEmpty && f.people.1 != f.people.2),
    f.transfer.byTime "Rechtlich erhebliche Zuwendung aus dem bezeichneten Gesamtgut ist festgestellt" m.context.asOf refs,
    fact "Zuwendung stammt aus genau dem geprüften Gesamtgut" f.legallyFromThisCommunityProperty [communityPropertyId],
    match f.origin with
    | .communityProperty => .top
    | .continuedCommunityProperty => fact "Für den Zuwendungszeitpunkt sind Fortsetzung der Gütergemeinschaft und ihre Zurechnungspositionen geprüft"
        f.continuedRolesAndAttributionVerified [continuedId, afterCommunityId]
    | .anotherPool => .bottom
    | .unknown => fact "Güterrechtlicher Herkunftstatbestand ist geprüft" .unknown refs
    | .disputed => fact "Herkunft der zugewendeten Mittel ist widersprüchlich" .disputed refs]

def AttributionFact.names (d : AttributionFact) (couple : String × String) (who label : String) : Guard :=
  let refs := [exclusiveId]
  match d with
  | .noException e => if e == .yes then fact label .no refs else unresolvedEvidence label e refs
  | .exclusively person e =>
    if person != couple.1 && person != couple.2 then
      fact "Ausnahme wurde einer anderen als den an dieser Zurechnung beteiligten Personen zugeordnet" .disputed refs
    else if e == .yes then .check label (who == person) else unresolvedEvidence label e refs
  | .unsettled => fact label .unknown refs
  | .disputed => fact label .disputed refs

def Facts.attributedOnly (f : Facts) (who : String) : Guard :=
  let first := f.uniqueParent.names f.people who "Abkömmling stammt ausschließlich von dieser Person ab"
  let second := f.reimbursingSpouse.names f.people who "Ehegatte schuldet wegen der Zuwendung Ersatz zum Gesamtgut"
  .any [first, second]

def Facts.amountFor (f : Facts) (person : String) : Option Fraction :=
  if !f.base.established || (person != f.people.1 && person != f.people.2) then none else
  let own := f.attributedOnly person
  let other := f.attributedOnly (if person == f.people.1 then f.people.2 else f.people.1)
  if own.established && other.established false then some ⟨1, 1⟩
  else if other.established && own.established false then some ⟨0, 1⟩
  else if own.established false && other.established false then some ⟨1, 2⟩
  else none

def Facts.findings (f : Facts) : List (Branch String) :=
  let continuedRefs := match f.origin with
    | .continuedCommunityProperty => [continuedId, afterCommunityId]
    | _ => []
  let origin := f.base
  let left := f.attributedOnly f.people.1
  let right := f.attributedOnly f.people.2
  [branch "community-property-gift-split-into-half-attributions" f.gift
    "Die Zuwendung aus dem Gesamtgut gilt als von beiden Ehegatten je zur Hälfte gemacht."
    (halvesId :: communityPropertyId :: continuedRefs) (.all [origin, .deny left, .deny right]) f.transfer.time,
   branch "community-property-gift-attributed-exclusively-to-first-spouse" f.people.1
    "Die ganze Zuwendung ist im ausgewählten Ausnahmefall ausschließlich dieser Person zuzurechnen."
    (exclusiveId :: continuedRefs) (.all [origin, left, .deny right]) f.transfer.time,
   branch "community-property-gift-attributed-exclusively-to-second-spouse" f.people.2
    "Die ganze Zuwendung ist im ausgewählten Ausnahmefall ausschließlich dieser Person zuzurechnen."
    (exclusiveId :: continuedRefs) (.all [origin, .deny left, right]) f.transfer.time,
   branch "opposing-community-property-attributions-need-resolution" f.gift
    "Belegte Zurechnungstatbestände weisen auf verschiedene Ehegatten. Die Auslegung ihrer Konkurrenz bleibt offen."
    (exclusiveId :: continuedRefs) (.all [origin, left, right]) f.transfer.time]

end MatrimonialProperty

structure Amount where
  numerator : Nat
  denominator : Nat
  deriving BEq, DecidableEq, Repr

private def amount (n d : Nat) : Amount :=
  let g := max 1 (Nat.gcd n d)
  ⟨n / g, d / g⟩

def Amount.describe (v : Amount) : String :=
  if v.denominator == 1 then toString v.numerator else s!"{v.numerator}/{v.denominator}"

def Amount.ofNat (value : Nat) : Amount := ⟨value, 1⟩

def Amount.plus (a b : Amount) : Amount :=
  amount (a.numerator * b.denominator + b.numerator * a.denominator) (a.denominator * b.denominator)

def Amount.atLeast (a b : Amount) : Bool := b.numerator * a.denominator ≤ a.numerator * b.denominator

def Amount.minus (a b : Amount) : Option Amount :=
  if a.atLeast b then some (amount (a.numerator * b.denominator - b.numerator * a.denominator)
    (a.denominator * b.denominator)) else none

def Amount.timesFraction (value : Amount) (fraction : Fraction) : Amount :=
  amount (value.numerator * fraction.numerator) (value.denominator * fraction.denominator)

private def Amount.quotientShare (v : Amount) (share sum : Fraction) : Amount :=
  amount (v.numerator * share.numerator * sum.denominator) (v.denominator * share.denominator * sum.numerator)

structure Participant where
  name : String
  share : Fraction
  qualifiedForThisCohort : Evidence := .unknown
  legallyDeterminedQuota : Evidence := .unknown
  deriving Repr

structure ParticipantPool where
  matter : Matter
  people : List Participant
  netEstate : Option Nat := none
  netAfterEstateDebtsVerified : Evidence := .unknown
  completeCohortAndAssignment : Evidence := .unknown
  noUnresolvedOverlappingEqualization : Evidence := .unknown
  deriving Repr

def ParticipantPool.totalShare (p : ParticipantPool) : Fraction :=
  p.people.foldl (fun (total : Fraction) person => total.add person.share) ⟨0, 1⟩

def ParticipantPool.checked (p : ParticipantPool) (refs : List String) : Guard :=
  let m := p.matter
  let t := m.context.asOf
  .all [m.live t refs,
    .check "Mindestens zwei bezeichnete Ausgleichungsbeteiligte ohne Doppelzählung"
      (2 ≤ p.people.length && (p.people.map Participant.name).eraseDups.length == p.people.length),
    fact "Ausgleichungsbeteiligte und ihnen zufallender Anteil am Nachlass sind für dieses Verfahren vollständig"
      p.completeCohortAndAssignment refs,
    .all (p.people.map fun member => .all [m.community.memberAt member.name t refs,
      .check "Erbteil ist ein wohldefinierter positiver Bruchteil" member.share.wellFormed,
      fact "Teilnahme und konkrete gesetzliche oder gewillkürte Erbquote sind rechtlich festgestellt"
        member.qualifiedForThisCohort refs,
      fact "Die angegebene Quote ist der wirklichen Beteiligung für diesen Rechenweg zugeordnet"
        member.legallyDeterminedQuota refs]),
    .check "Die abgegrenzten Erbanteile betragen zusammen höchstens den ganzen Nachlass" p.totalShare.wellFormed,
    fact "Vergleichbare und offene Eigen-/Nachlassverbindlichkeiten sind im bereits geprüften Nettovermögen berücksichtigt"
      p.netAfterEstateDebtsVerified refs,
    fact "Der gemeinsame Rechenweg mit anderen, gleichzeitig eingreifenden Ausgleichungstatbeständen ist geklärt"
      p.noUnresolvedOverlappingEqualization refs,
    fact "Nettovermögen ist in einer einheitlichen, vorgeprüften Recheneinheit beziffert"
      (if p.netEstate.isSome then .yes else .unknown) refs]

def ParticipantPool.amount (p : ParticipantPool) (refs : List String) : Option Amount :=
  if (p.checked refs).established then p.netEstate.map (fun v => (Amount.ofNat v).timesFraction p.totalShare) else none

namespace Valuation

structure Entry where
  gift : Gift
  chargedTo : String
  valueAt : Option Tick := none
  value : Option Nat := none
  legalValueAndUnitVerified : Evidence := .unknown
  attributedAndOwedInThisGroup : Evidence := .unknown
  deriving Repr

def Entry.checked (e : Entry) (p : ParticipantPool) : Guard :=
  let refs := [deductId, valueTimeId]
  .all [e.gift.verified p.matter refs,
    .check "Empfänger des Anrechnungsbetrags gehört zur geprüften Gruppe"
      (p.people.any (·.name == e.chargedTo)),
    fact "Ausgleichungspflicht und rechtlich einschlägige Zurechnung für diese Zuwendung sind festgestellt"
      e.attributedAndOwedInThisGroup refs,
    match e.valueAt, e.gift.granted.time with
    | some valueAt, some givenAt => .check "Wert der Zuwendung ist auf die tatsächliche Zuwendung bezogen" (valueAt == givenAt)
    | _, _ => fact "Gesetzlicher Bewertungszeitpunkt und tatsächliche Zuwendung sind zugeordnet" .unknown refs,
    fact "Wert in dieser Rechnung beruht auf einer geklärten Bewertung für genau diesen Zeitpunkt und diese Einheit"
      (if e.value.isSome then e.legalValueAndUnitVerified else .unknown) refs]

structure Position where
  holder : Participant
  debit : Nat
  deriving Repr

structure Allocation where
  person : String
  beforeDeduction : Amount
  deducted : Nat
  receives : Amount
  deriving Repr

structure Removal where
  person : String
  advance : Nat
  entitlementThatRound : Amount
  deriving Repr

structure Computation where
  groupPool : Amount
  initialPoolWithAdvances : Amount
  removals : List Removal
  payouts : List Allocation
  deriving Repr

structure Facts where
  pool : ParticipantPool
  gifts : List Entry
  fullGiftLedger : Evidence := .unknown
  deriving Repr

def Facts.checked (f : Facts) : Guard := .all [f.pool.checked [poolId],
  fact "Ausgleichungspflichtige Zuwendungen der Beteiligten sind vollständig und anteilig erfasst" f.fullGiftLedger [poolId],
  .check "Jeder wirtschaftlich erfasste Zuwendungsanteil ist im Rechenbestand genau einmal bezeichnet"
    ((f.gifts.map (·.gift.id)).eraseDups.length == f.gifts.length),
  .all (f.gifts.map (·.checked f.pool))]

private def Facts.positions (f : Facts) : List Position :=
  f.pool.people.map fun person => ⟨person,
    (f.gifts.filter (·.chargedTo == person.name)).foldl (fun n e => n + e.value.getD 0) 0⟩

private def poolPlusDebits (pool : Amount) (ps : List Position) : Amount :=
  pool.plus (Amount.ofNat (ps.foldl (fun n p => n + p.debit) 0))

private def proportionalRounds (pool : Amount) : Nat → List Position → Option (List Removal × List Allocation)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, all => do
    let activeShares := all.foldl (fun (sum : Fraction) p => sum.add p.holder.share) ⟨0, 1⟩
    let augmented := poolPlusDebits pool all
    let amounts := all.map (fun p => (p, augmented.quotientShare p.holder.share activeShares))
    let over := amounts.filter (fun (p, value) => !value.atLeast (Amount.ofNat p.debit))
    if over.isEmpty then
      let final ← amounts.mapM (fun (p, value) => do
        let net ← value.minus (Amount.ofNat p.debit)
        some (Allocation.mk p.holder.name value p.debit net))
      some ([], final)
    else
      let dropped := over.map (fun (p, value) => Removal.mk p.holder.name p.debit value)
      let keep := all.filter (fun p => !(dropped.any (·.person == p.holder.name)))
      let (next, final) ← proportionalRounds pool fuel keep
      some (dropped ++ next, final)

def Facts.compute (f : Facts) : Option Computation := do
  if !f.checked.established then none else
    let pool ← f.pool.amount [poolId]
    let initial := f.positions
    let (removed, final) ← proportionalRounds pool initial.length initial
    some ⟨pool, poolPlusDebits pool initial, removed, final⟩

def Facts.findings (f : Facts) : List (Branch String) :=
  let ready := f.checked
  let computed := f.compute
  [branch "equalization-credits-added-to-bounded-participant-pool" f.pool.matter.scope.subject
    s!"Nur die Ausgleichungsgruppe teilt den auf sie entfallenden Nachlassanteil. Ihre Ausgangssumme einschließlich Zuwendungen beträgt {(computed.map (·.initialPoolWithAdvances.describe)).getD "offen"}."
    [poolId] (.all [ready, fact "Vollständiger berechenbarer Rechenlauf liegt vor"
      (if computed.isSome then .yes else .unknown) [poolId]])] ++
  f.gifts.map (fun e => branch "equalized-gift-valued-on-day-of-actual-grant" e.gift.id
      s!"Maßgeblich ist der rechtlich ermittelte Wert im Zeitpunkt der Zuwendung. Wert in der Rechnung: {(e.value.map toString).getD "offen"}."
      [valueTimeId] (e.checked f.pool) e.valueAt) ++
  computed.elim [] (fun c => c.removals.flatMap (fun entry =>
    [branch "over-recipient-owes-no-repayment-of-the-excess-gift" entry.person
      s!"Der Mehrbetrag ist nicht herauszuzahlen. Zuwendungswert {entry.advance}, Anspruch vor Anrechnung im entscheidenden Durchlauf {entry.entitlementThatRound.describe}."
      [excessId] ready,
     branch "over-recipients-share-and-gift-excluded-from-remaining-allocation" entry.person
      "Diese Quote und Zuwendung bleiben für die folgende Verteilung unter den übrigen Miterben außer Ansatz."
      [survivorsId] ready]) ++
    c.payouts.flatMap (fun entry =>
      [branch "gift-value-deducted-from-heirs-calculated-share" entry.person
        s!"Erbteil vor Anrechnung {entry.beforeDeduction.describe}. Wert der anzurechnenden Zuwendung {entry.deducted}. Verbleibender Anteil am Rechenbetrag {entry.receives.describe}."
        [deductId] ready,
       branch "gift-credit-within-share-on-final-allocation" entry.person
        "Der Vorempfang liegt höchstens beim Bruttoanteil im endgültigen Rechenschritt. Die Position bleibt in der Berechnung."
        [excessId] (.all [ready, .check "Vorempfang ist höchstens so groß wie der ausgewiesene Bruttoanteil"
          (entry.beforeDeduction.atLeast (Amount.ofNat entry.deducted))])]))

end Valuation

namespace Disclosure

inductive SourceScope where
  | originalGift | replacedDescendant | equivalentWill | exceptionOvercome | other | unsettled
  deriving Repr

structure Demand where
  matter : Matter
  fromCoheir : String
  giftGroup : String
  cause : SourceScope := .unsettled
  legallyEqualizableByThisCoheir : Evidence := .unknown
  disclosureRequested : Observed := {}
  requestConcernsThisGiftGroup : Evidence := .unknown
  deriving Repr

def Demand.requirement (d : Demand) : Guard :=
  let m := d.matter
  let t := m.context.asOf
  let refs := [statementId]
  .all [m.claimant t refs, m.community.memberAt d.fromCoheir t refs,
    .check "Ein anderer bestimmter Miterbe soll über den bezeichneten Kreis von Zuwendungen Auskunft erteilen"
      (!d.fromCoheir.isEmpty && d.fromCoheir != m.applicant && !d.giftGroup.isEmpty),
    fact "Ausgleichungsgrund für die bezeichneten Zuwendungen stammt aus §§ 2050–2053" (match d.cause with
      | .originalGift | .replacedDescendant | .equivalentWill | .exceptionOvercome => .yes
      | .other => .no | .unsettled => .unknown) refs,
    fact "Bezeichnete Zuwendungen sind von genau diesem Miterben im geprüften Umfang auszugleichen"
      d.legallyEqualizableByThisCoheir refs,
    m.context.observe d.disclosureRequested "Berechtigter Miterbe hat die hierfür erforderliche Auskunft verlangt" t refs,
    match d.disclosureRequested.time with
    | some askedAt => .all [m.claimant askedAt refs, m.community.memberAt d.fromCoheir askedAt refs]
    | none => fact "Berechtigung beim konkreten Auskunftsverlangen ist zeitlich bestimmt" .unknown refs,
    fact "Auskunftsverlangen richtet sich an den geprüften Miterben und betrifft die zugeordneten Zuwendungen"
      d.requestConcernsThisGiftGroup refs]

def Demand.finding (d : Demand) : Branch String :=
  branch "coheir-must-disclose-gifts-subject-to-equalization" d.giftGroup
    s!"{d.fromCoheir} schuldet dem verlangenden Miterben Auskunft über die rechtlich zugeordneten Zuwendungen."
    [statementId] d.requirement d.disclosureRequested.time

structure Oath where
  disclosure : Demand
  suppliedList : Observed := {}
  listCoversSameGiftGroup : Evidence := .unknown
  sufficientReasonForSuspectedCarelessness : Evidence := .unknown
  trivialMatter : Evidence := .unknown
  requestedSwornStatement : Observed := {}
  requestedForThisListAndParties : Evidence := .unknown
  recordedSwornStatement : Observed := {}
  statementLegallyBindsAndCoversRequiredContent : Evidence := .unknown
  judicialModification : Observed := {}
  modificationSuitableAndForSameStatement : Evidence := .unknown
  actualTakingCosts : Option Nat := none
  costsLegallyFromTakingStatement : Evidence := .unknown
  deriving Repr

def Oath.required (o : Oath) : Guard :=
  let m := o.disclosure.matter
  let t := m.context.asOf
  let refs := [oathRefId, oathCareId, minorOathId]
  .all [o.disclosure.requirement,
    m.context.observe o.suppliedList "Bezogenes Verzeichnis liegt für die benannten Zuwendungen vor" t refs,
    fact "Das Verzeichnis betrifft das verlangte Bestandsverzeichnis für diese Zuwendungen"
      o.listCoversSameGiftGroup refs,
    fact "Konkrete Umstände begründen die Annahme der fehlenden erforderlichen Sorgfalt"
      o.sufficientReasonForSuspectedCarelessness refs,
    .deny (fact "Geprüfte Angelegenheit ist von geringer Bedeutung" o.trivialMatter refs),
    m.context.observe o.requestedSwornStatement "Berechtigter hat die eidesstattliche Versicherung verlangt" t refs,
    earlier o.suppliedList.time o.requestedSwornStatement.time "Das Verlangen betrifft ein bereits vorgelegtes Verzeichnis" refs,
    fact "Verlangen betrifft genau dieses Verzeichnis und diese Beteiligten" o.requestedForThisListAndParties refs]

def Oath.completed (o : Oath) : Guard :=
  let m := o.disclosure.matter
  let refs := [oathRefId, oathCareId]
  .all [o.required,
    m.context.observe o.recordedSwornStatement "Rechtlich erhebliche Versicherung ist zu Protokoll erfolgt"
      m.context.asOf refs,
    earlier o.requestedSwornStatement.time o.recordedSwornStatement.time "Verlangen ging der Abnahme der Versicherung voraus" refs,
    fact "Eidesstattliche Erklärung betrifft bestmögliche Vollständigkeit des genau bezeichneten Bestands"
      o.statementLegallyBindsAndCoversRequiredContent refs]

def Oath.findings (o : Oath) : List (Branch String) :=
  let m := o.disclosure.matter
  let t := m.context.asOf
  [branch "sworn-statement-required-due-to-doubt-about-disclosure" o.disclosure.giftGroup
    "Nach dem qualifizierten Verlangen ist die Vollständigkeit der Angaben nach bestem Wissen zu Protokoll an Eides statt zu versichern."
    [oathRefId, oathCareId, minorOathId] o.required o.requestedSwornStatement.time,
   branch "required-sworn-statement-recorded" o.disclosure.giftGroup
    "Die dem Verlangen zugeordnete eidesstattliche Versicherung wurde rechtlich wirksam zu Protokoll abgegeben."
    [oathRefId, oathCareId] o.completed o.recordedSwornStatement.time,
   branch "court-may-modify-equalization-sworn-statement" o.disclosure.giftGroup
    "Das Gericht kann die geschuldete Versicherung dem geprüften Umständen entsprechend ändern."
    [changedOathId] o.required,
   branch "court-modification-of-equalization-sworn-statement-observed" o.disclosure.giftGroup
    "Eine gerichtliche Änderung genau dieser Versicherung ist wirksam festgestellt."
    [changedOathId] (.all [o.required,
      m.context.observe o.judicialModification "Das Gericht hat die Änderung beschlossen" t [changedOathId],
      earlier o.requestedSwornStatement.time o.judicialModification.time "Antrag auf Versicherung ging dem gerichtlichen Beschluss voraus" [changedOathId],
      fact "Änderung ist für dieselbe Versicherung und genau diese Umstände rechtlich bestätigt"
        o.modificationSuitableAndForSameStatement [changedOathId]]) o.judicialModification.time,
   branch "sworn-statement-costs-borne-by-demandant" m.applicant
    s!"Die Kosten der Abnahme trägt die Person, die die Abgabe verlangt hat. Bezifferte Abnahmekosten: {(o.actualTakingCosts.map toString).getD "offen"}."
    [oathCostId] (.all [o.completed, fact "Die Kosten gehören zur Abnahme der einschlägigen eidesstattlichen Versicherung"
        o.costsLegallyFromTakingStatement [oathCostId]]) o.recordedSwornStatement.time]

end Disclosure

namespace Services

inductive Contribution where
  | workInHousehold | workInProfession | workInBusiness | significantFinancialContribution
  | anotherSpecialContribution | care | other | unknown | disputed
  deriving BEq, Repr

inductive StatutoryBasis where
  | statutory (lawfullyRelatedCohort : Evidence)
  | equivalentWill (will : Succession.WillFacts)
  | another | unsettled
  deriving Repr

inductive FamilyOrigin where
  | householdDuties | householdExpenses | other | unknown
  deriving BEq, Repr

structure Facts where
  matter : Matter
  person : String
  performanceId : String
  forDecedent : String
  performanceBegins : Observed := {}
  performanceEnds : Observed := {}
  constitutedThisPerformance : Evidence := .unknown
  kind : Contribution := .unknown
  qualifiesAsLongTerm : Evidence := .unknown
  significantlyPreservedOrIncreasedEstate : Evidence := .unknown
  financialContributionSignificant : Evidence := .unknown
  cohortBasis : StatutoryBasis
  familyDuty : FamilyOrigin := .unknown
  appropriateCompensationGiven : Evidence := .unknown
  appropriateCompensationAgreed : Evidence := .unknown
  sameExtentClaimOnAnotherGround : Evidence := .unknown
  deriving Repr

def Facts.base (f : Facts) : Guard :=
  let m := f.matter
  let t := m.context.asOf
  let refs := [contributionId, sustainedCareId]
  .all [m.claimant t refs,
    .check "Leistungsberechtigter, bestätigter Leistender und Erblasser gehören zum selben Teilungsfall"
      (f.person == m.applicant && f.forDecedent == m.context.decedent && !f.performanceId.isEmpty),
    f.performanceBegins.byTime "Beginn der konkret geprüften Leistung ist festgestellt" t refs,
    f.performanceEnds.byTime "Ende der konkret geprüften lebzeitigen Leistung ist festgestellt" t refs,
    match f.performanceBegins.time, f.performanceEnds.time with
    | some start, some finish => .check "Leistungszeitraum reicht von Beginn bis spätestens zum Erbfall"
        (start ≤ finish && finish ≤ m.context.fallAt)
    | _, _ => fact "Gesamter Zeitraum der Leistung kann dem Erblasser zugeordnet werden" .unknown refs,
    fact "Diese Leistungen wurden tatsächlich für den Erblasser im bezeichneten Umfang erbracht"
      f.constitutedThisPerformance refs,
    match f.cohortBasis with
    | .statutory verified => fact "Leistender und die geprüften weiteren Abkömmlinge sind als gesetzliche Miterben berufen"
        verified refs
    | .equivalentWill will => .all [
        .check "Entsprechende §-2052-Prüfung betrifft denselben Nachlass und genau diesen beteiligten Abkömmling"
          (will.matter.context.estate == m.context.estate && will.matter.context.fallAt == m.context.fallAt &&
            will.matter.context.asOf == m.context.asOf && will.matter.scope == m.scope &&
            will.shares.any (·.descendant == f.person)), will.presumption]
    | .another => .bottom
    | .unsettled => fact "Ausgleichungskreis aus gesetzlicher Erbfolge oder entsprechendem § 2052 ist rechtlich bestimmt"
        .unknown refs]

def Facts.contribution (f : Facts) : Guard :=
  let special := fact "Besonderer Beitrag erhält oder vermehrt das Vermögen des Erblassers" f.significantlyPreservedOrIncreasedEstate [contributionId]
  let long := fact "Leistungen wurden während längerer Zeit erbracht" f.qualifiesAsLongTerm [contributionId, sustainedCareId]
  match f.kind with
  | .workInHousehold | .workInProfession | .workInBusiness => .all [long, special]
  | .significantFinancialContribution => .all [special,
      fact "Geldleistungen sind für diese Einordnung erheblich" f.financialContributionSignificant [contributionId]]
  | .anotherSpecialContribution => special
  | .care => long
  | .other => .bottom
  | .unknown => fact "Leistungsart im Sinn der Norm ist rechtlich ermittelt" .unknown [contributionId]
  | .disputed => fact "Angaben zur Leistungsart sind widersprüchlich" .disputed [contributionId]

def Facts.bar (f : Facts) : Guard := .any [
  fact "Für diese Leistung wurde ein angemessenes Entgelt gewährt" f.appropriateCompensationGiven [remunerationId],
  fact "Für diese Leistung wurde ein angemessenes Entgelt vereinbart" f.appropriateCompensationAgreed [remunerationId],
  fact "Im konkret identischen Umfang besteht für diese Leistung ein Anspruch aus einem anderen Rechtsgrund"
    f.sameExtentClaimOnAnotherGround [remunerationId]]

def Facts.entitlement (f : Facts) : Guard := .all [f.base, f.contribution, .deny f.bar]

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := if f.kind == .care then [sustainedCareId] else [contributionId]
  let protectedFamily := match f.familyDuty with
    | .householdDuties => [dutyRefId]
    | .householdExpenses => [expenseRefId]
    | _ => []
  [branch "descendant-may-demand-equalization-for-special-performance" f.performanceId
    "Der Abkömmling kann bei der Teilung Ausgleichung für die bezeichneten Leistungen im geprüften Umfang verlangen."
    refs f.entitlement,
   branch "remuneration-or-another-claim-excludes-this-performance-adjustment" f.performanceId
    "Dieser Leistungsausschnitt führt wegen angemessener Vergütung oder eines anderen Anspruchs im selben Umfang nicht zur Ausgleichung."
    [remunerationId] (.all [f.base, f.contribution, f.bar]),
   branch "proved-family-duty-alone-does-not-bar-performance-adjustment" f.performanceId
    "Die rechtlich qualifizierte Familienleistung steht einer Ausgleichung für sich genommen nicht entgegen."
    (familyDutiesId :: protectedFamily) (.all [f.base, f.contribution,
      fact "Leistung ist nach § 1619 oder § 1620 erbracht" (match f.familyDuty with
        | .householdDuties | .householdExpenses => .yes | .other => .no | .unknown => .unknown) [familyDutiesId]])]

structure Assessment where
  case : Facts
  value : Option Nat := none
  durationScopeAndEstateValueIncluded : Evidence := .unknown
  equitableAmountForThisPerformance : Evidence := .unknown
  assessedForThesePeople : List String := []
  groupAndValuationUnitLegallyMatched : Evidence := .unknown
  deriving Repr

def Assessment.checked (a : Assessment) : Guard := .all [a.case.entitlement,
  fact "Dauer und Umfang der Leistungen sowie der Wert des Nachlasses gehen in die konkrete Billigkeitsbemessung ein"
    a.durationScopeAndEstateValueIncluded [equitableAmountId],
  fact "Der Betrag für diesen Ausschnitt ist nach Billigkeit fachlich ermittelt und beziffert"
    (if a.value.isSome then a.equitableAmountForThisPerformance else .unknown) [equitableAmountId]]

def Assessment.finding (a : Assessment) : Branch String :=
  branch "special-performance-award-measured-in-equity" a.case.performanceId
    s!"Die fallbezogen geprüfte Ausgleichung unter Würdigung von Leistungsdauer, Umfang und Nachlasswert beträgt {(a.value.map toString).getD "offen"}."
    [equitableAmountId] a.checked

structure ServiceLedger where
  pool : ParticipantPool
  assessments : List Assessment
  allRelevantAwardsIncluded : Evidence := .unknown
  deriving Repr

def ServiceLedger.checked (f : ServiceLedger) : Guard :=
  let refs := [addServiceId, deductServiceId]
  let pool := f.pool
  let m := pool.matter
  let expected := pool.people.map Participant.name
  .all [pool.checked refs,
    fact "Alle für diesen Verteilungsbestand zu berücksichtigenden Ausgleichungsbeträge sind belegt und einmal erfasst"
      f.allRelevantAwardsIncluded refs,
    .check "Leistungsausschnitte sind in dieser Rechnung eindeutig gekennzeichnet"
      ((f.assessments.map (·.case.performanceId)).eraseDups.length == f.assessments.length),
    .all (f.assessments.map (fun a => .all [a.checked,
      .check "Gutachten und Rechenpool betreffen denselben Nachlass, Bewertungszeitpunkt und Beteiligtenkreis"
        (a.case.matter.context.estate == m.context.estate && a.case.matter.context.fallAt == m.context.fallAt &&
          a.case.matter.context.asOf == m.context.asOf && a.case.matter.scope == m.scope &&
          expected.contains a.case.person && expected.length == a.assessedForThesePeople.length &&
          expected.all a.assessedForThesePeople.contains),
      fact "Zugeordnete Bewertung gilt für diese abgrenzbare Gruppe und ihre einheitliche Recheneinheit"
        a.groupAndValuationUnitLegallyMatched refs]))]

structure ServiceAllocation where
  person : String
  base : Amount
  added : Nat
  total : Amount
  deriving Repr

private def ServiceLedger.adjustments (f : ServiceLedger) (person : String) : Nat :=
  (f.assessments.filter (·.case.person == person)).foldl (fun n a => n + a.value.getD 0) 0

def ServiceLedger.distribution (f : ServiceLedger) : Option (Amount × List ServiceAllocation) := do
  if !f.checked.established then none else
    let pool ← f.pool.amount [deductServiceId]
    let deductions := f.assessments.foldl (fun n a => n + a.value.getD 0) 0
    let residue ← pool.minus (Amount.ofNat deductions)
    some (residue, f.pool.people.map (fun p =>
      let base := residue.quotientShare p.share f.pool.totalShare
      let entitlement := f.adjustments p.name
      ⟨p.name, base, entitlement, base.plus (Amount.ofNat entitlement)⟩))

def ServiceLedger.findings (f : ServiceLedger) : List (Branch String) :=
  let computed := f.distribution
  [branch "service-awards-subtracted-from-bounded-participant-pool" f.pool.matter.scope.subject
    s!"Nach Abzug der Ausgleichungsbeträge verbleibt im betroffenen Nachlassteil ein Verteilungsbetrag von {(computed.map (·.1.describe)).getD "offen"}."
    [deductServiceId] (.all [f.checked, fact "Nach Abzug liegt ein nichtnegativer rechnerischer Restbetrag vor"
      (if computed.isSome then .yes else .unknown) [deductServiceId]])] ++
  computed.elim [] (fun (_, results) => results.map (fun r => branch "service-award-added-to-heirs-calculated-share" r.person
    s!"Teil aus der bereinigten Masse {r.base.describe}, Zurechnung für eigene Sonderleistungen {r.added}, gesamter Rechenbetrag {r.total.describe}."
    [addServiceId] f.checked))

end Services

namespace Examples

private def matter (id description : String) : Matter := {
  community := {
    context := ⟨id, description, "Erblasser E", "Nachlass E", 100, 180, .yes, .yes⟩
    members := [⟨"Anna", .yes, 100, 220, .yes, .no, some ⟨1, 3⟩, .yes⟩,
      ⟨"Bela", .yes, 100, 220, .yes, .no, some ⟨1, 3⟩, .yes⟩,
      ⟨"Caro", .yes, 100, 220, .yes, .no, some ⟨1, 3⟩, .yes⟩]
    rosterCompleteForFall := .yes
    rosterCompleteForCheckedWindow := .yes
    division := .undividedThrough 220 .yes }
  scope := .entireEstate
  applicant := "Anna"
  legallyIdentifiedScope := .yes
  canActAsCoheirForThisMatter := .yes }

private def gift (name recipient : String) : Gift := ⟨name, "Erblasser E", recipient, .at 51, .yes⟩
private def knownDirections (ds : List EstatePartition.Advancement.Direction) : Review EstatePartition.Advancement.Direction :=
  ⟨ds, some 180, .yes⟩

private def succession (id description : String) : Succession.Facts := {
  matter := matter id description, former := "Ausgefallener Sohn T", successor := "Bela",
  transfer := gift "Ausstattung des T" "Ausgefallener Sohn T", vacancy := .at 86, cause := .predeceased,
  vacancyOfThisCallingLegallyVerified := .yes, originalWouldOweEqualization := .yes,
  actualSuccessorBasis := .statutorilyReplacingDescendant, takesPreciselyThisHeirsPlace := .yes }
private def earlierDrop := succession "E2051-entering-descendant-takes-predeceased-heirs-burden"
  "E gewährte T eine Ausstattung. T starb vor dem Erbfall. Bela tritt als dessen Abkömmling in diese gesetzliche Erbposition ein."
private def laterDrop : Succession.Facts := { succession "E2051-successor-of-heir-who-renounced-after-fall"
    "T erhielt die Ausstattung und schlug bei t=137 wirksam aus. Bela tritt nach den Regeln über den Erbfall an seine Stelle." with
  vacancy := .at 137, cause := .renunciation }
private def unrelatedSuccessor : Succession.Facts := { succession "E2051-replacement-of-different-heir-does-not-create-burden"
    "Bela ist gesetzlicher Abkömmling und Miterbe, tritt aber in eine andere Berufungsposition ein als T." with
  takesPreciselyThisHeirsPlace := .no }
private def namedReplacement : Succession.Facts := { succession "E2051-named-substitutes-ceiling-in-interpretive-doubt"
    "Caro ist wirksam eingesetzte Ersatzerbin. Nach Auslegung bleibt der Regelungswille hinsichtlich des Mehrempfangs offen. Der ausgleichungsbereinigte Vergleichsbetrag des T ist 30." with
  successor := "Caro", actualSuccessorBasis := .namedSubstitute, substitutionIntentDoubtful := .yes,
  earlierHeirsEqualizedBenefit := some 30, earlierBenefitLegallyCalculated := .yes }
private def unknownPriorBurden : Succession.Facts := { succession "E2051-prior-equalization-obligation-unproved"
    "Der Eintritt in die Position des T ist belegt. Ob T für die bezeichnete Zuwendung ausgleichungspflichtig gewesen wäre, ist ungeklärt." with
  originalWouldOweEqualization := .unknown }

private def will (id description : String) (givenToBela : Fraction := ⟨1, 3⟩) : Succession.WillFacts := {
  matter := matter id description,
  shares := [⟨"Anna", ⟨1, 3⟩, ⟨1, 2⟩, .yes⟩, ⟨"Bela", givenToBela, ⟨1, 2⟩, .yes⟩],
  willLegallyGovernsTheseDescendants := .yes, completeCohort := .yes, remainingInterpretiveDoubt := .yes }
private def analogousWill := will "E2052-different-absolute-shares-same-relative-ratio"
  "Anna und Bela haben gewillkürt je ein Drittel, gesetzlich je eine Hälfte. Ihr Verhältnis bleibt gleich. Ein ermittelter Zweifel besteht."
private def differentRatio := will "E2052-will-modifies-relative-ratio"
  "Die gesetzlich gleich großen Anteile der beiden Abkömmlinge sind nach der wirksamen Verfügung unterschiedlich groß." ⟨1, 4⟩
private def incompleteInterpretation : Succession.WillFacts := { will "E2052-relative-shares-proved-interpretation-open"
    "Die Anteilsrelation stimmt überein. Das Auslegungsergebnis zum Willen des Erblassers bleibt offen." with
  remainingInterpretiveDoubt := .unknown }

private def giftException (id description : String) (position : GiftExceptions.EarlierPosition) : GiftExceptions.Facts := {
  matter := matter id description, gift := gift "Frühere Zuwendung" "Bela", position,
  grantDirections := knownDirections [], independentlyMeetsRelevantGeneralRule := .yes }
private def beforeCloser := giftException "E2053-earlier-gift-to-more-remote-descendant"
  "Bela erhielt die Zuwendung in einer Zeit, in der ein näherer Abkömmling ihn noch ausschloss. Dieser fällt erst später weg."
  (.beforeCloserDrops "Näherer Abkömmling D" (.at 93) .yes)
private def reAdopted := giftException "E2053-gift-before-acquiring-descendant-status"
  "Bei der Zuwendung war Bela rechtlich noch kein Abkömmling. Diese Rechtsstellung erwarb er erst bei t=85."
  (.beforeGainingStatus (.at 85) .yes)
private def substituteGift := giftException "E2053-gift-to-descendant-entering-as-named-substitute"
  "Die letztwillige Anordnung rief Bela als Ersatzerben an die Stelle eines anderen Abkömmlings. Es gibt keine Anordnung bei seiner eigenen früheren Zuwendung."
  (.giftToDescendantNamedAsSubstitute "Ersatzerbenklausel" .yes)
private def contemporary : GiftExceptions.Facts := { giftException "E2053-contemporaneous-order-overcomes-exemption"
    "Bei Bewirken der Zuwendung wurde die Ausgleichung wirksam angeordnet. Auch die einschlägige Grundregel greift."
    (.beforeGainingStatus (.at 85) .yes) with grantDirections := knownDirections [⟨.requireEqualization, .at 51, .yes⟩] }
private def subsequentDirection : GiftExceptions.Facts := { giftException "E2053-later-order-does-not-overcome-exemption"
    "Die vollständige Akte belegt nur eine erst später ausgesprochene Ausgleichungsanordnung."
    (.beforeGainingStatus (.at 85) .yes) with grantDirections := knownDirections [⟨.requireEqualization, .at 52, .yes⟩] }

private def jointProperty (id description : String) : MatrimonialProperty.Facts := {
  matter := matter id description, people := ("Erblasser E", "Gatte G"), gift := "Gabe aus Gesamtgut", grantee := "Bela",
  transfer := .at 51, origin := .communityProperty, legallyFromThisCommunityProperty := .yes,
  uniqueParent := .noException .yes, reimbursingSpouse := .noException .yes }
private def halves := jointProperty "E2054-gift-attributed-half-to-each-spouse"
  "Die Zuwendung stammt aus dem Gesamtgut. Ausschließliches Abstammen und Ersatzpflicht sind für diesen Vorgang ausgeschlossen."
private def soleParent : MatrimonialProperty.Facts := { jointProperty "E2054-gift-attributed-to-exclusive-parent"
    "Bela stammt nur von E ab. Die gesonderte Ersatzpflicht ist ausgeschlossen." with uniqueParent := .exclusively "Erblasser E" .yes }
private def payback : MatrimonialProperty.Facts := { jointProperty "E2054-gift-attributed-to-spouse-owing-reimbursement"
    "Ersatz für gerade diese Zuwendung schuldet G dem Gesamtgut. Die Abstammung begründet keine Sonderzuordnung." with
  reimbursingSpouse := .exclusively "Gatte G" .yes }
private def conflictingMatri : MatrimonialProperty.Facts := { jointProperty "E2054-exclusive-attribution-grounds-point-to-different-spouses"
    "Bela stammt nur von E ab. G schuldet aus genau dieser Zuwendung Ersatz. Beide Ausnahmetatbestände sind belegt." with
  uniqueParent := .exclusively "Erblasser E" .yes, reimbursingSpouse := .exclusively "Gatte G" .yes }
private def continued : MatrimonialProperty.Facts := { jointProperty "E2054-same-rules-for-continued-community-property"
    "Die Zuwendung stammt aus fortgesetzter Gütergemeinschaft. Beide Zurechnungspositionen sind rechtlich zugeordnet." with
  origin := .continuedCommunityProperty, continuedRolesAndAttributionVerified := .yes }

private def pool (id description : String) (people : List String := ["Anna", "Bela"]) (net : Nat := 120) : ParticipantPool := {
  matter := matter id description, people := people.map (fun person => ⟨person, ⟨1, 3⟩, .yes, .yes⟩),
  netEstate := some net, netAfterEstateDebtsVerified := .yes, completeCohortAndAssignment := .yes,
  noUnresolvedOverlappingEqualization := .yes }

private def valued (id recipient : String) (value : Nat) : Valuation.Entry :=
  ⟨gift id recipient, recipient, some 51, some value, .yes, .yes⟩

private def ordinaryAllocation : Valuation.Facts := {
  pool := pool "E2055-add-and-deduct-gifts-only-in-participating-group"
    "Anna und Bela bilden zur Ausgleichung zwei Drittel des Nachlasses von 120. Bela erhielt eine auf t=51 mit 20 bewertete Zuwendung.",
  gifts := [valued "Zuwendung an B" "Bela" 20], fullGiftLedger := .yes }
private def valuationWrongDate : Valuation.Facts := {
  pool := pool "E2055-later-value-cannot-stand-for-grant-date"
    "Die frühere Zuwendung bei t=51 wurde nur auf einen anderen Stichtag t=73 bewertet.",
  gifts := [{ (valued "Zuwendung an B" "Bela" 20) with valueAt := some 73 }], fullGiftLedger := .yes }
private def unclosedAllocation : Valuation.Facts := { ordinaryAllocation with
  pool := pool "E2055-open-gift-history-leaves-amounts-open"
    "Bekannte Zuwendungen sind bereits belegt. Weitere anrechenbare Zuwendungen lassen sich noch nicht ausschließen.",
  fullGiftLedger := .unknown }
private def cascade : Valuation.Facts := {
  pool := pool "E2056-cascading-exclusion-of-over-recipients"
    "Der verteilbare Netto-Nachlass beträgt 90. Anna erhielt 250, Bela 130, Caro nichts. Nach Ausscheiden Annas ist Bela ebenfalls Mehrempfänger."
    ["Anna", "Bela", "Caro"] 90,
  gifts := [valued "Zuwendung an A" "Anna" 250, valued "Zuwendung an B" "Bela" 130], fullGiftLedger := .yes }
private def exactly : Valuation.Facts := {
  pool := pool "E2056-exactly-matching-credit-leaves-zero-without-over-receipt"
    "Nach Abgrenzung beträgt die teilbare Masse 80. Annas Zuwendung entspricht ihrem Bruttoanteil. Sie erhält aus der Masse genau null.",
  gifts := [valued "Zuwendung an A" "Anna" 80], fullGiftLedger := .yes }

private def disclosure (id description : String) : Disclosure.Demand :=
  ⟨matter id description, "Bela", "Bekannte Zuwendungsgruppe", .originalGift, .yes, .at 126, .yes⟩
private def owedDisclosure := disclosure "E2057-coheir-demands-disclosure-of-equalization-gifts"
  "Anna verlangt von Bela Auskunft über konkret prüfbare ausgleichungspflichtige Zuwendungen."
private def noDisclosure : Disclosure.Demand := { disclosure "E2057-service-awards-not-gift-disclosure-scope"
    "Anna fragt allein nach einer Pflegeleistung gemäß § 2057a. Gegenstand sind keine Zuwendungen im Sinn des § 2057." with cause := .other }

private def oath (id description : String) : Disclosure.Oath := {
  disclosure := disclosure id description,
  suppliedList := .at 140, listCoversSameGiftGroup := .yes, sufficientReasonForSuspectedCarelessness := .yes,
  trivialMatter := .no, requestedSwornStatement := .at 147, requestedForThisListAndParties := .yes,
  recordedSwornStatement := .at 158, statementLegallyBindsAndCoversRequiredContent := .yes,
  judicialModification := .at 150, modificationSuitableAndForSameStatement := .yes,
  actualTakingCosts := some 3, costsLegallyFromTakingStatement := .yes }
private def fullOath := oath "E2057-sworn-statement-modification-and-taking-costs"
  "Zweifel an der Sorgfalt, einschlägiges Verlangen, gerichtliche Änderung und die zugeordnete Abnahme sind belegt."
private def trivialOath : Disclosure.Oath := { oath "E2057-no-sworn-statement-in-trivial-matter"
    "Beleglücken am Verzeichnis begründen einen Sorgfaltsverdacht. Die Angelegenheit ist rechtlich von geringer Bedeutung." with
  trivialMatter := .yes }
private def prematureCost : Disclosure.Oath := { oath "E2057-oath-taking-costs-need-actual-taking"
    "Die Versicherung wurde verlangt. Eine Abnahme hat ausdrücklich noch nicht stattgefunden." with
  recordedSwornStatement := .absent, actualTakingCosts := none }

private def performance (id description : String) (kind : Services.Contribution) : Services.Facts := {
  matter := matter id description, person := "Anna", performanceId := "Leistung X", forDecedent := "Erblasser E",
  performanceBegins := .at 21, performanceEnds := .at 95, constitutedThisPerformance := .yes,
  kind, qualifiesAsLongTerm := .yes, significantlyPreservedOrIncreasedEstate := .yes, financialContributionSignificant := .yes,
  cohortBasis := .statutory .yes, familyDuty := .other,
  appropriateCompensationGiven := .no, appropriateCompensationAgreed := .no, sameExtentClaimOnAnotherGround := .no }
private def care : Services.Facts := { performance "E2057a-sustained-care-independent-of-asset-growth"
    "Anna pflegte E während längerer Zeit. Ein besonderer Vermögenszuwachs ist ausgeschlossen, die Pflegeprämissen sind belegt." .care with
  significantlyPreservedOrIncreasedEstate := .no }
private def compensated : Services.Facts := { performance "E2057a-adequate-agreed-compensation-bars-performance"
    "Für die sonst einschlägige Mitarbeit war ein angemessenes Entgelt vereinbart. Es wurde tatsächlich noch nicht gezahlt." .workInBusiness with
  appropriateCompensationAgreed := .yes }
private def overlapping : Services.Facts := { performance "E2057a-other-claim-bars-only-the-matching-service-scope"
    "Für denselben bezeichneten Leistungsausschnitt besteht bereits ein Anspruch aus einem anderen Rechtsgrund." .anotherSpecialContribution with
  sameExtentClaimOnAnotherGround := .yes }
private def houseDuty : Services.Facts := { performance "E2057a-household-services-under-duty-also-count"
    "Die längerfristige Mitarbeit im Haushalt bewirkte die besondere Erhaltung des Vermögens. Sie wurde als familienrechtliche Dienstpflicht erbracht." .workInHousehold with
  familyDuty := .householdDuties }
private def houseExpenses : Services.Facts := { performance "E2057a-significant-household-expenses-under-1620"
    "Erhebliche Zahlungen erhielten das Vermögen des Erblassers. Die Aufwendungen unterfallen rechtlich § 1620." .significantFinancialContribution with
  familyDuty := .householdExpenses }
private def usingWill : Services.Facts := { performance "E2057a-work-in-profession-with-equivalent-testamentary-shares"
    "Unter den testamentarisch berufenen Abkömmlingen greift § 2052 entsprechend. Die übrigen Voraussetzungen der Mitarbeit im Beruf sind festgestellt." .workInProfession with
  cohortBasis := .equivalentWill analogousWill }
private def fairValue : Services.Assessment :=
  ⟨care, some 20, .yes, .yes, ["Anna", "Bela"], .yes⟩
private def unassessedCare := performance "E2057a-equitable-assessment-still-open"
  "Der Beitrag erfüllt die Tatbestandsvoraussetzungen. Seine Bemessung unter Berücksichtigung von Dauer, Umfang und Nachlasswert steht aus." .care
private def assessmentOpen : Services.Assessment := { fairValue with case := unassessedCare, value := none }
private def serviceLedger : Services.ServiceLedger := {
  pool := pool "E2057a-net-pool-deducts-and-individual-share-adds-care-benefit"
    "Der Nachlasswert von 120 entfällt zu zwei Dritteln auf Anna und Bela. Annas rechtlich geprüfter Pflegeausgleich von 20 wird bei ihrer Quote zugerechnet.",
  assessments := [fairValue], allRelevantAwardsIncluded := .yes }

def cases : List PackageCase :=
  [earlierDrop, laterDrop, unrelatedSuccessor, namedReplacement, unknownPriorBurden].map (fun f => f.matter.toCase f.findings []) ++
  [analogousWill, differentRatio, incompleteInterpretation].map (fun f => f.matter.toCase [f.finding] []) ++
  [beforeCloser, reAdopted, substituteGift, contemporary, subsequentDirection].map (fun f => f.matter.toCase f.findings []) ++
  [halves, soleParent, payback, conflictingMatri, continued].map (fun f => f.matter.toCase f.findings []) ++
  [ordinaryAllocation, valuationWrongDate, unclosedAllocation, cascade, exactly].map (fun f => f.pool.matter.toCase f.findings [
    "Ausgangspunkt ist die rechtsgeprüfte Netto-Masse des mit den Zuwendungen belasteten Beteiligtenkreises. Bei Mehrempfang werden nur strikt negative Rechenpositionen herausgenommen. Alle Iterationen beruhen auf der angegebenen endlichen Liste."]) ++
  [owedDisclosure, noDisclosure].map (fun f => f.matter.toCase [f.finding] []) ++
  [fullOath, trivialOath, prematureCost].map (fun f => f.disclosure.matter.toCase (f.disclosure.finding :: f.findings) []) ++
  [compensated, overlapping, houseDuty, houseExpenses, usingWill].map (fun f => f.matter.toCase f.findings []) ++
  [fairValue, assessmentOpen].map (fun a => a.case.matter.toCase (a.case.findings ++ [a.finding]) []) ++
  [serviceLedger.pool.matter.toCase serviceLedger.findings [
    "Die Billigkeitsbemessung ist rechtliche Eingabe. Im bezeichneten Kreis wird der ausgewiesene Betrag zunächst abgezogen und danach dem Erbteil der Leistenden hinzugerechnet."]]

end Examples

private def supports (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established)
private def refutes (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established false)
private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem successorBurdenAndTestamentaryRatiosChecked :
    supports earlierDrop.findings "replacement-descendant-equalizes-predecessors-gift" = true ∧
    supports laterDrop.findings "replacement-descendant-equalizes-predecessors-gift" = true ∧
    refutes unrelatedSuccessor.findings "replacement-descendant-equalizes-predecessors-gift" = true ∧
    openBy unknownPriorBurden.findings "replacement-descendant-equalizes-predecessors-gift" = true ∧
    namedReplacement.ceilingAmount = some 30 ∧
    refutes namedReplacement.findings "replacement-descendant-equalizes-predecessors-gift" = true ∧
    analogousWill.finding.supported = true ∧ differentRatio.finding.guard.established false = true ∧
    incompleteInterpretation.finding.supported = false ∧ incompleteInterpretation.finding.guard.established false = false := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1700000 in
theorem giftExceptionsAndPropertyAttributionChecked :
    supports beforeCloser.findings "specified-earlier-or-substitute-gift-exempt-from-equalization" = true ∧
    supports reAdopted.findings "specified-earlier-or-substitute-gift-exempt-from-equalization" = true ∧
    supports substituteGift.findings "specified-earlier-or-substitute-gift-exempt-from-equalization" = true ∧
    supports contemporary.findings "contemporaneous-order-overcomes-specific-gift-exemption" = true ∧
    refutes subsequentDirection.findings "contemporaneous-order-overcomes-specific-gift-exemption" = true ∧
    halves.amountFor "Erblasser E" = some ⟨1, 2⟩ ∧ soleParent.amountFor "Erblasser E" = some ⟨1, 1⟩ ∧
    payback.amountFor "Erblasser E" = some ⟨0, 1⟩ ∧ continued.amountFor "Gatte G" = some ⟨1, 2⟩ ∧
    conflictingMatri.amountFor "Erblasser E" = none ∧
    supports conflictingMatri.findings "opposing-community-property-attributions-need-resolution" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
theorem boundedGiftReallocationChecked :
    ordinaryAllocation.compute.map (·.groupPool) = some ⟨80, 1⟩ ∧
    ordinaryAllocation.compute.map (·.initialPoolWithAdvances) = some ⟨100, 1⟩ ∧
    ordinaryAllocation.compute.map (fun c => c.payouts.map (·.receives)) = some [⟨50, 1⟩, ⟨30, 1⟩] ∧
    valuationWrongDate.compute.isNone = true ∧
    valuationWrongDate.checked.established false = true ∧
    unclosedAllocation.compute.isNone = true ∧
    openBy unclosedAllocation.findings "equalization-credits-added-to-bounded-participant-pool" = true ∧
    cascade.compute.map (fun c => c.removals.map (·.person)) = some ["Anna", "Bela"] ∧
    cascade.compute.map (fun c => c.payouts.map (·.receives)) = some [⟨90, 1⟩] ∧
    exactly.compute.map (·.removals.length) = some 0 ∧
    supports exactly.findings "gift-credit-within-share-on-final-allocation" = true ∧
    exactly.compute.map (fun c => c.payouts.map (·.receives)) = some [⟨0, 1⟩, ⟨80, 1⟩] := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem disclosureAndOathChecked :
    owedDisclosure.finding.supported = true ∧ noDisclosure.finding.guard.established false = true ∧
    supports fullOath.findings "required-sworn-statement-recorded" = true ∧
    supports fullOath.findings "court-modification-of-equalization-sworn-statement-observed" = true ∧
    supports fullOath.findings "sworn-statement-costs-borne-by-demandant" = true ∧
    refutes trivialOath.findings "sworn-statement-required-due-to-doubt-about-disclosure" = true ∧
    supports prematureCost.findings "sworn-statement-required-due-to-doubt-about-disclosure" = true ∧
    refutes prematureCost.findings "sworn-statement-costs-borne-by-demandant" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem careAndSpecialServiceCalculationChecked :
    supports care.findings "descendant-may-demand-equalization-for-special-performance" = true ∧
    refutes compensated.findings "descendant-may-demand-equalization-for-special-performance" = true ∧
    supports overlapping.findings "remuneration-or-another-claim-excludes-this-performance-adjustment" = true ∧
    supports houseDuty.findings "proved-family-duty-alone-does-not-bar-performance-adjustment" = true ∧
    supports houseExpenses.findings "descendant-may-demand-equalization-for-special-performance" = true ∧
    supports usingWill.findings "descendant-may-demand-equalization-for-special-performance" = true ∧
    fairValue.finding.supported = true ∧ assessmentOpen.finding.supported = false ∧
    assessmentOpen.finding.guard.established false = false ∧
    serviceLedger.distribution.map (·.1) = some ⟨60, 1⟩ ∧
    serviceLedger.distribution.map (fun (_, payouts) => payouts.map (·.total)) = some [⟨50, 1⟩, ⟨30, 1⟩] := by decide

def package : Package :=
  ⟨"estate-equalization", "BGB §§ 2051–2057a – Ausgleichung unter Abkömmlingen", Examples.cases⟩

end GermanLegalLean.BGB.EstateEqualization
