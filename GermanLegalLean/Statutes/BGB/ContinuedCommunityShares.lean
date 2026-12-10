import GermanLegalLean.Statutes.BGB.ContinuedCommunityOffsets

namespace GermanLegalLean.BGB.ContinuedCommunityShares

open FamilySupport ContinuedCommunitySuccession ContinuedCommunitySettlement
open ContinuedCommunityDistribution ContinuedCommunityOffsets
open KinshipAndParentage (Event)
open Std.Internal (Rat mkRat)
open CommunityLiquidationBalances (awaitedAmount)

abbrev proportionsSource := "bgb.1503.1.1.descendants-divide-half-by-hypothetical-intestate-quotas-at-actual-end"
abbrev advancesSource := "bgb.1503.2.1.equalize-advances-under-descendant-rules"
abbrev earlierEqualizationSource := "bgb.1503.2.1.no-repeat-of-adjustments-in-original-inheritance"
abbrev chargedForWaiverSource := "bgb.1503.3.1.waiver-compensation-borne-by-benefiting-descendants"

def centsRat (n : Nat) : Rat := mkRat (Int.ofNat n) 1

inductive DescendantHalf where
  | fromOrdinarySurplus (confirmed : Surplus) (noAdditionalAccountingStillRequired : Evidence)
  | fromWaiverCalculation (restated : RestatedSurplus) (allOtherRelevantOffsetsAlreadyReconciled : Evidence)
  | separatelyReconciled (distribution : Distribution) (halfCentUnits : MeasuredAmount)
      (correctGroupNetAmountIncludingAllAdjustments : Evidence)
  deriving Repr

def DescendantHalf.distribution : DescendantHalf → Distribution
  | .fromOrdinarySurplus s _ => s.ledger.distribution
  | .fromWaiverCalculation r _ => r.compensation.distribution
  | .separatelyReconciled r _ _ => r

def DescendantHalf.measured (r : DescendantHalf) : Guard :=
  match r with
  | .fromOrdinarySurplus s other => .all [s.determined,
    fact proportionsSource "Die konkrete Abkömmlingshälfte erfordert keine weiteren außer Ansatz gebliebenen Abrechnungspositionen" other]
  | .fromWaiverCalculation restated others => .all [restated.statutory,
    fact proportionsSource "Die konkret berechnete Abkömmlingshälfte ist um alle übrigen notwendigen Positionen rechtlich bereinigt"
      others]
  | .separatelyReconciled distribution amount measured => .all [distribution.pending proportionsSource,
    amount.checked proportionsSource "Die verfügbare gemeinsame Abkömmlingshälfte ist in halben Cent beziffert",
    fact proportionsSource "Berechtigungen, Belastungen und rechnerische Vorstufen zur abgegrenzten Abkömmlingshälfte sind berücksichtigt"
      measured]

def DescendantHalf.amountCents (r : DescendantHalf) : Rat :=
  mkRat (Int.ofNat (match r with
    | .fromOrdinarySurplus s _ => s.halfInHalfCents
    | .fromWaiverCalculation e _ => e.reconstructedCents
    | .separatelyReconciled _ amount _ => amount.cents)) 2

structure HypotheticalInheritance where
  originalEstate : String
  facts : IntestateSuccession.Facts
  lineageAndVitalFactsReconstructedAtEnd : Evidence := .unknown
  deriving Repr

def HypotheticalInheritance.bound (h : HypotheticalInheritance) (r : Distribution) : Guard :=
  let first := r.phase.original.review.death
  let calculated := h.facts.context
  .all [
    .check "Die hypothetische Erbfolge bezeichnet denselben ursprünglichen Erblasser und einen eigenen Rechenfall"
      (calculated.decedent == first.whoDied && h.originalEstate == first.estateId && calculated.estate != first.estateId),
    (match r.phase.ending.formal.effectsAt.time with
     | some ended => .check "Für den Vergleich wird genau der wirkliche Zeitpunkt der Beendigung als hypothetischer Erbfall eingesetzt"
         (calculated.fallAt == ended)
     | none => gap proportionsSource "Das wirkliche Ende der Fortsetzung ist zeitlich bestimmt"),
    fact proportionsSource "Vollständige Rechtsbeziehungen und maßgebliche Lebensdaten zum hypothetischen späteren Erbfall sind konkret geprüft"
      h.lineageAndVitalFactsReconstructedAtEnd]

structure RelativeQuota where
  person : String
  statutoryQuota : Rat
  fractionOfDescendantHalf : Rat
  deriving Repr, DecidableEq

structure RelativeAllocation where
  half : DescendantHalf
  members : InterestRoster
  hypothetical : HypotheticalInheritance
  deriving Repr

def RelativeAllocation.actualCohort (r : RelativeAllocation) (source : String) : Guard :=
  let d := r.half.distribution
  .all [
    d.pending source,
    fact source "Der konkret anteilsberechtigte Personenkreis bei Ende ist vollständig bestimmt"
      r.members.allRemainingLegallyIdentified,
    match d.phase.ending.formal.effectsAt.time with
    | some endDate => .all (r.members.people.map fun person =>
      r.members.forPerson d.phase.original "" endDate person source)
    | none => gap source "Beteiligte und ihr Rechtsstatus sind dem tatsächlichen Ende zugeordnet"]

def RelativeAllocation.eligibility (r : RelativeAllocation) : Guard :=
  let d := r.half.distribution
  .all [r.actualCohort proportionsSource,r.hypothetical.bound d,
    if r.members.allRemainingLegallyIdentified == .yes then
      .check "Zwei oder mehr verschiedene anteilsberechtigte Abkömmlinge teilen die gemeinsame Hälfte" (2 ≤ r.members.people.length)
    else gap proportionsSource "Für die Bestimmung mehrerer Abkömmlinge ist der Kreis vollständig geklärt"]

def RelativeAllocation.statQuota (fullyComputed : List IntestateSuccession.Share) (person : String) : Rat :=
  IntestateSuccession.shareSum (fullyComputed.filter (·.person == person))

def RelativeAllocation.quotaTable (r : RelativeAllocation) : Option (List RelativeQuota) := do
  if !r.eligibility.established then none else
    let derived ← r.hypothetical.facts.shares
    let amounts := r.members.people.map fun p => (p,statQuota derived p)
    let selectedSum : Rat := amounts.foldl (fun total member => total + member.2) 0
    if selectedSum > 0 then
      some (amounts.map fun (person,raw) => ⟨person,raw,raw / selectedSum⟩)
    else none

def RelativeAllocation.quota (r : RelativeAllocation) (person : String) : Option RelativeQuota :=
  r.quotaTable.bind (fun all => all.find? (·.person == person))

def RelativeAllocation.baseEntitlement (r : RelativeAllocation) (person : String) : Option Rat := do
  if !r.half.measured.established then none else
    let fraction ← r.quota person
    some (r.half.amountCents * fraction.fractionOfDescendantHalf)

def RelativeAllocation.rules (r : RelativeAllocation) (person : String) : List (Branch String) :=
  let d := r.half.distribution
  let subject := d.subject ++ " / " ++ person
  let time := d.phase.ending.formal.effectsAt.time
  let relative := r.quota person
  let allocated := r.baseEntitlement person
  let derived := if relative.isSome then .top
    else if r.members.allRemainingLegallyIdentified == .yes && !r.members.people.contains person then .bottom
    else gap proportionsSource "Hypothetisch gesetzliche Erbquoten und deren positive Gesamtquote für die anteilsberechtigte Gruppe sind bestimmt"
  [emit "hypothetischer-erbanteil-bestimmt-verhaeltnis-der-abkoemmlinge" subject
    (match relative with
     | some p => s!"Die hypothetische gesetzliche Erbquote beträgt {p.statutoryQuota}. Der daraus berechnete Anteil an der Abkömmlingshälfte beträgt {p.fractionOfDescendantHalf}."
     | none => "Das Verhältnis der Anteile richtet sich nach der konkret ermittelten hypothetischen gesetzlichen Erbfolge im Augenblick der Beendigung.")
    [proportionsSource] (.all [r.eligibility,derived]) time,
   emit "konkreter-grundanteil-an-der-abkoemmlingshaelfte" subject
    (match allocated with
     | some v => s!"Vor der jeweils gesonderten Binnenanrechnung beträgt der konkrete rechnerische Grundanteil {v} Cent."
     | none => "Die Höhe des konkreten Anteils setzt die vollständig berechnete Abkömmlingshälfte und ihre Verhältniszahlen voraus.")
    [proportionsSource] (.all [r.eligibility,derived,r.half.measured]) time]

inductive AdvanceGround where
  | endowment | excessiveProvision | transferWithFirstDirection | subjectToEarlierPosition | otherReviewedStatutoryRoute
  deriving Repr

inductive AdvanceAttribution where
  | byOriginalDeceased (person : String) (givenBeforeOriginalDeathWithinSharedTick : Evidence)
  | otherwiseLegallyAttributed (actualDonor legalBasis : String) (qualifiesAsThisDecedentsAdvance : Evidence)
  | unknown | disputed
  deriving Repr

structure AdvanceEntry where
  economicPart : String
  advance : String
  originalEstate : String
  recipient : String
  chargedTo : String
  given : Event
  valuedAt : Tick
  legalGround : AdvanceGround
  donor : AdvanceAttribution
  attributedAndEqualizableUnderDescendantRules : Evidence := .unknown
  originalValue : MeasuredAmount
  previouslyEqualizedInThatFirstEstate : MeasuredAmount
  previouslyEqualizedForExactlyThisAdvanceAndPerson : Evidence := .unknown
  deriving Repr

def AdvanceEntry.scope (a : AdvanceEntry) (r : RelativeAllocation) : Guard :=
  let d := r.half.distribution
  let first := d.phase.original.review.death
  .all [
    .check "Vorempfang, wirtschaftlicher Posten, ursprünglicher Nachlass und heute belastete Person sind genau zugeordnet"
      (!a.advance.isEmpty && !a.economicPart.isEmpty && !a.recipient.isEmpty &&
        a.originalEstate == first.estateId && r.members.people.contains a.chargedTo),
    a.given.byCutoff advancesSource "Die frühere Zuwendung ist bis zur Prüfung tatsächlich festgestellt" d.point.atTime,
    (match a.donor with
     | .byOriginalDeceased donor withinTick => .all [
       .check "Die konkrete Zuwendung stammt vom zuerst verstorbenen Ehegatten" (donor == first.whoDied),
       (match a.given.time,first.died.time with
        | some given,some died =>
          if given == died then fact advancesSource "Die Zuwendung erfolgte innerhalb derselben Marke vor dem wirklichen Todesfall" withinTick
          else .check "Der tatsächliche Zuwendungszeitpunkt liegt vor dem wirklichen Tod des Zuwendenden" (given < died)
        | _,_ => gap advancesSource "Zuwendung und wirklicher Tod des konkreten Zuwendenden sind zeitlich zugeordnet")]
     | .otherwiseLegallyAttributed donor basis proven => .all [
       .check "Die andere zuwendende Person und der konkrete Zurechnungsgrund sind bezeichnet"
         (!donor.isEmpty && !basis.isEmpty),
       fact advancesSource "Die konkrete Zuwendung wird nach ihrer besonderen Rechtsgrundlage dem betrachteten Vorempfang zugerechnet" proven]
     | .unknown => gap advancesSource "Die zuwendende Person und die gesetzliche Zurechnung sind geprüft"
     | .disputed => fact advancesSource "Die konkrete Zurechnung der Zuwendung ist streitig" .disputed),
    fact advancesSource "Die Zuwendung fällt nach ihrer konkret zugeordneten gesetzlichen Grundlage mit genau dieser Binnenzuordnung unter die Ausgleichung"
      a.attributedAndEqualizableUnderDescendantRules,
    (match a.given.time with
     | some given => .check "Der konkret maßgebliche Wert ist auf den Zeitpunkt der tatsächlichen Zuwendung bezogen" (given == a.valuedAt)
     | none => gap advancesSource "Zuwendung und rechtlich maßgeblicher Wert sind zeitlich zugeordnet")]

def AdvanceEntry.remainingCents (a : AdvanceEntry) : Nat :=
  a.originalValue.cents - a.previouslyEqualizedInThatFirstEstate.cents

def AdvanceEntry.checked (a : AdvanceEntry) (r : RelativeAllocation) : Guard :=
  let proof := Guard.all [
    a.scope r,
    a.originalValue.checked advancesSource "Der im konkreten Zuwendungszeitpunkt rechtlich ermittelte Ausgleichungsbetrag ist beziffert",
    a.previouslyEqualizedInThatFirstEstate.checked earlierEqualizationSource "Die bereits im zuerst angefallenen Nachlass ausgeglichene konkrete Position ist beziffert",
    fact earlierEqualizationSource "Der zugeordnete Vorabgleich im ersten Nachlass bezieht sich auf dieselbe Zuwendung und denselben relevanten wirtschaftlichen Anteil"
      a.previouslyEqualizedForExactlyThisAdvanceAndPerson]
  if proof.established && a.originalValue.cents < a.previouslyEqualizedInThatFirstEstate.cents then
    fact earlierEqualizationSource "Die Altanrechnung übersteigt den belegten Wert derselben Zuwendung und ist widersprüchlich" .disputed
  else proof

structure CreditPosition where
  quota : RelativeQuota
  countedAgainCents : Nat
  deriving Repr

structure AssignedAfterAdvance where
  person : String
  grossCents : Rat
  countedAgainCents : Nat
  payoutCents : Rat
  deriving Repr, DecidableEq

structure ComputedAllocation where
  eliminated : List AssignedAfterAdvance
  payable : List AssignedAfterAdvance
  deriving Repr, DecidableEq

def mergeQuotas (rows : List CreditPosition) : Rat :=
  rows.foldl (fun total row => total + row.quota.fractionOfDescendantHalf) 0

def creditRounds (half : Rat) : Nat → List CreditPosition → Option ComputedAllocation
  | 0, _ => none
  | _, [] => none
  | fuel + 1, rows => do
    let relevantSum := mergeQuotas rows
    if relevantSum ≤ 0 then none else
      let gross := half + centsRat (rows.foldl (fun sum record => sum + record.countedAgainCents) 0)
      let amounts := rows.map fun p =>
        let before := gross * p.quota.fractionOfDescendantHalf / relevantSum
        (⟨p.quota.person,before,p.countedAgainCents,before - centsRat p.countedAgainCents⟩ : AssignedAfterAdvance)
      let excluded := amounts.filter (fun entry => entry.payoutCents < 0)
      if excluded.isEmpty then some ⟨[],amounts⟩ else
        let keep := rows.filter (fun rr => !(excluded.any (·.person == rr.quota.person)))
        let later ← creditRounds half fuel keep
        some ⟨excluded ++ later.eliminated,later.payable⟩

structure AdvanceLedger where
  distribution : RelativeAllocation
  entries : List AdvanceEntry
  allRelevantAdvancesCapturedExactlyOnce : Evidence := .unknown
  relationToOtherInternalChargesSettled : Evidence := .unknown
  deriving Repr

def AdvanceLedger.checked (l : AdvanceLedger) : Guard :=
  let distinct := l.entries.map (·.economicPart)
  .all [
    l.distribution.eligibility,l.distribution.half.measured,
    fact advancesSource "Die zu verrechnenden Vorempfänge sind vollständig erfasst und rechtlich nicht doppelt zugeordnet"
      l.allRelevantAdvancesCapturedExactlyOnce,
    (if distinct.eraseDups.length == distinct.length then .top
     else fact advancesSource "Eine wirtschaftlich identische Zuwendungsposition wird mehrfach geführt und bleibt vor Verrechnung streitig"
       .disputed),
    fact advancesSource "Die rechtlich einschlägige Reihenfolge gegenüber anderen konkret verwendeten Innenposten ist geklärt"
      l.relationToOtherInternalChargesSettled,
    .all (l.entries.map (·.checked l.distribution))]

def AdvanceLedger.allocations (l : AdvanceLedger) : Option ComputedAllocation := do
  if !l.checked.established then none else
    let rows ← l.distribution.quotaTable
    let credits := rows.map fun quota =>
      (⟨quota,(l.entries.filter (·.chargedTo == quota.person)).foldl (fun sum entry => sum + entry.remainingCents) 0⟩
        : CreditPosition)
    creditRounds l.distribution.half.amountCents credits.length credits

def AdvanceLedger.single (l : AdvanceLedger) (person : String) : Option AssignedAfterAdvance := do
  let answer ← l.allocations
  answer.payable.find? (·.person == person)

def AdvanceLedger.entryRule (l : AdvanceLedger) (entry : AdvanceEntry) : Branch String :=
  let proof := entry.checked l.distribution
  let d := l.distribution.half.distribution
  emit "vorempfang-nur-im-noch-nicht-ausgeglichenen-umfang-verrechnen" (entry.advance ++ " / " ++ entry.chargedTo)
    (if proof.established then s!"Vom früheren Bezug werden noch {entry.remainingCents} Cent in die Ausgleichung einbezogen."
     else "Die Ausgleichung des konkret bezeichneten Bezugs hängt vom bereits in der ersten Nachlassteilung ausgeglichenen Betrag ab.")
    [advancesSource,earlierEqualizationSource] (.all [d.pending advancesSource,proof]) (some d.point.atTime)

def AdvanceLedger.rule (l : AdvanceLedger) (person : String) : Branch String :=
  let d := l.distribution.half.distribution
  let result := l.single person
  let removed := l.allocations.any (fun a => a.eliminated.any (·.person == person))
  emit "abkoemmlingsanteil-nach-gesetzlich-zugeordneten-vorempfaengen" (d.subject ++ " / " ++ person)
    (match result with
     | some entry => s!"Der nach der konkret geprüften Ausgleichung verbleibende Zahlbetrag beträgt {entry.payoutCents} Cent."
     | none =>
       if removed then "Der konkrete Vorempfang übersteigt den errechneten Anteil. Die Person erhält in dieser Rechnung keinen weiteren Zahlbetrag."
       else "Ein konkreter Zahlbetrag nach Berücksichtigung der Vorempfänge ist noch zu bestimmen.")
    [advancesSource,earlierEqualizationSource]
    (.all [l.checked,
      if result.isSome || removed then .top
      else gap advancesSource "Die gesetzlich maßgebliche Einzelposition ist nach vollständiger endlicher Ausgleichsrechnung ermittelt"])
    (some d.point.atTime)

structure WaiverBenefit where
  person : String
  fromWhoseEarlierAccretion : String
  proportionOfActualBenefits : Rat
  succeedsToEarlierBeneficiaryInExactlyThisMatter : Evidence := .unknown
  allocationMatchesActualBenefitFromThisWaiver : Evidence := .unknown
  deriving Repr

structure WaiverBenefitAccount where
  compensation : WaiverCompensation
  distribution : RelativeAllocation
  affected : List WaiverBenefit
  allBeneficiariesAndTheirAmountsAreLegallyIdentified : Evidence := .unknown
  noFurtherInternalOffsetsAffectCombinedPayout : Evidence := .unknown
  deriving Repr

def WaiverBenefit.actuallyBenefited (r : WaiverBenefit) (a : WaiverBenefitAccount) : Guard :=
  let c := a.compensation
  let d := a.distribution.half.distribution
  let w := c.waiver
  let source := chargedForWaiverSource
  .all [
    .check "Der im Ergebnis belastete Begünstigte ist eine konkret anteilsberechtigte Person"
      (a.distribution.members.people.contains r.person && r.person != w.exit.previous.person &&
        !r.fromWhoseEarlierAccretion.isEmpty),
    w.exit.growsFromExit w.effective .treatedAsNoDescendantsForWaiver r.fromWhoseEarlierAccretion,
    (if r.person == r.fromWhoseEarlierAccretion then .top
     else fact source "Der konkrete gegenwärtig Berechtigte hat in genau dieser Position den aus dem bezeichneten Verzicht folgenden Vorteil übernommen"
       r.succeedsToEarlierBeneficiaryInExactlyThisMatter),
    d.pending source]

def WaiverBenefit.participation (r : WaiverBenefit) (a : WaiverBenefitAccount) : Guard := .all [
  r.actuallyBenefited a,
  .check "Die konkret belegte Beteiligung am Vorteil liegt über null und höchstens beim Ganzen"
    (0 < r.proportionOfActualBenefits && r.proportionOfActualBenefits ≤ 1),
  fact chargedForWaiverSource "Der bezifferte Vorteil stammt aus genau diesem Verzicht und ist in der angegebenen Quote rechtlich zugeordnet"
    r.allocationMatchesActualBenefitFromThisWaiver]

def WaiverBenefitAccount.commonCase (a : WaiverBenefitAccount) : Guard :=
  let d := a.compensation.distribution
  let other := a.distribution.half.distribution
  .all [a.compensation.applies,a.distribution.actualCohort chargedForWaiverSource,
    .check "Auseinandersetzung und Abfindung betreffen dieselbe normativ beendete Fortsetzung und denselben Bewertungszeitpunkt"
      (sameContinuation d.phase.original other.phase.original && d.point.atTime == other.point.atTime &&
        d.phase.ending.formal.effectsAt.time == other.phase.ending.formal.effectsAt.time)]

def WaiverBenefitAccount.scope (a : WaiverBenefitAccount) : Guard :=
  let names := a.affected.map (·.person)
  .all [a.commonCase,
    fact chargedForWaiverSource "Der durch diesen Verzicht tatsächlich begünstigte Kreis und seine konkrete Lastenzuordnung sind vollständig belegt"
      a.allBeneficiariesAndTheirAmountsAreLegallyIdentified,
    (if names.eraseDups.length == names.length then .top
     else fact chargedForWaiverSource "Mehrfacherfassung derselben begünstigten Person ist vor der Zuordnung zu prüfen" .disputed),
    .all (a.affected.map (·.participation a)),
    .check "Die konkret festgestellten Anteile am Vorteil decken die ganze Abfindung ohne Doppelzählung"
      ((a.affected.foldl (fun n p => n + p.proportionOfActualBenefits) 0) == 1)]

def WaiverBenefitAccount.debitOf (a : WaiverBenefitAccount) (person : String) : Option Rat := do
  if !(a.scope.established && (a.compensation.payment.amount.checked chargedForWaiverSource "Die tatsächlich gewährte Abfindung ist beziffert").established) then none
  else
    let shares := a.affected.find? (·.person == person)
    some (centsRat a.compensation.payment.amount.cents * ((shares.map (·.proportionOfActualBenefits)).getD 0))

def WaiverBenefitAccount.beneficiary (a : WaiverBenefitAccount) (person : String) : Guard :=
  let source := chargedForWaiverSource
  let candidates := a.affected.filter (·.person == person)
  .all [a.commonCase,
    if candidates.isEmpty then
      if a.allBeneficiariesAndTheirAmountsAreLegallyIdentified == .yes then .bottom
      else gap source "Ein konkreter Vorteil gerade dieser Person aufgrund des bezeichneten Verzichts ist geprüft"
    else SubstitutionFile.merge (candidates.map (·.actuallyBenefited a))]

structure PayoutAfterWaiver where
  person : String
  beforeIndividualDebit : Rat
  individualDebit : Rat
  cashStillAllocated : Rat
  deriving Repr, DecidableEq

def WaiverBenefitAccount.combinedPayouts (a : WaiverBenefitAccount) : Option (List PayoutAfterWaiver) := do
  if !(a.scope.established && a.noFurtherInternalOffsetsAffectCombinedPayout == .yes) then none else
    match a.distribution.half with
    | .fromWaiverCalculation restated _ =>
      if !restated.statutory.established || restated.compensation.payment.payment != a.compensation.payment.payment ||
          restated.compensation.payment.amount.cents != a.compensation.payment.amount.cents ||
          restated.compensation.waiver.identifiedDocument != a.compensation.waiver.identifiedDocument then none
      else
        let gross ← a.distribution.members.people.mapM fun person => do
          let base ← a.distribution.baseEntitlement person
          let debit ← a.debitOf person
          some (⟨person,base,debit,base - debit⟩ : PayoutAfterWaiver)
        let net := gross.foldl (fun (sum : Rat) p => sum + p.cashStillAllocated) 0
        if gross.all (fun entry => 0 ≤ entry.cashStillAllocated) && net == mkRat (Int.ofNat restated.descendantNetHalfCents) 2 then
          some gross
        else none
    | _ => none

def WaiverBenefitAccount.payoutOf (a : WaiverBenefitAccount) (person : String) : Option PayoutAfterWaiver := do
  let complete ← a.combinedPayouts
  complete.find? (·.person == person)

def WaiverBenefitAccount.rule (a : WaiverBenefitAccount) (person : String) : Branch String :=
  let d := a.compensation.distribution
  emit "abfindung-trifft-genau-durch-den-verzicht-beguenstigte-personen" (a.compensation.subject ++ " / " ++ person)
    (match a.debitOf person with
     | some amount => s!"Von der aus der Masse gewährten Abfindung trägt die konkret geprüfte Person {amount} Cent im Innenverhältnis."
     | none => "Wer aus dem konkret geprüften Anteilsverzicht einen Vorteil erlangt hat, trägt die darauf entfallende Abfindung.")
    [chargedForWaiverSource] (a.beneficiary person) (some d.point.atTime)

def WaiverBenefitAccount.payoutRule (a : WaiverBenefitAccount) (person : String) : Branch String :=
  let d := a.compensation.distribution
  let result := a.payoutOf person
  emit "auszahlung-nach-einmaliger-individueller-abfindungslast" (a.compensation.subject ++ " / " ++ person)
    (match result with
     | some p => s!"Vom Bruttoanteil von {p.beforeIndividualDebit} Cent werden einmal {p.individualDebit} Cent abgezogen. Es verbleiben {p.cashStillAllocated} Cent."
     | none => "Für die gemeinsame Schlussrechnung müssen der individuelle Abfindungsabzug und die verbleibende Gesamthälfte zusammenpassen.")
    [chargedForWaiverSource,descendentDebitSource,proportionsSource]
    (.all [a.scope,if result.isSome then .top else gap chargedForWaiverSource
      "Bruttohälfte, endgültige Binnenabzüge und Übereinstimmung der Auszahlungen mit der gesetzlichen Nettohälfte sind bestätigt"])
    (some d.point.atTime)

end GermanLegalLean.BGB.ContinuedCommunityShares
