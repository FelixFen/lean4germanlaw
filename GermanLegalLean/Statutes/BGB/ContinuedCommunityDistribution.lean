import GermanLegalLean.Statutes.BGB.ContinuedCommunitySettlement
import GermanLegalLean.Statutes.BGB.CommunityDivisionMethod
import GermanLegalLean.Statutes.BGB.CommunitySpecialDivision
import GermanLegalLean.Statutes.BGB.CommunityPostDivision

namespace GermanLegalLean.BGB.ContinuedCommunityDistribution

open FamilySupport ContinuedCommunityAssets ContinuedCommunitySuccession ContinuedCommunityJudicial ContinuedCommunitySettlement
open KinshipAndParentage (Event)
open EstatePartition.PartitionMethods (ObjectKind)
open CommunityLiquidationBalances (DebtKey awaitedAmount amountMeasured)

abbrev firstDebtSource := "bgb.1498.1.1.reference-to-section-1475"
abbrev excessSource := "bgb.1498.1.1.reference-to-section-1476"
abbrev methodSource := "bgb.1498.1.1.reference-only-to-section-1477-paragraph-1"
abbrev filingSource := "bgb.1498.1.1.reference-to-section-1479"
abbrev liabilitySource := "bgb.1498.1.1.reference-to-section-1480"
abbrev reliefOneSource := "bgb.1498.1.1.reference-to-section-1481-paragraph-1"
abbrev reliefThreeSource := "bgb.1498.1.1.reference-to-section-1481-paragraph-3"
abbrev survivorRoleSource := "bgb.1498.1.1.survivor-takes-place-of-sole-manager"
abbrev descendantRoleSource := "bgb.1498.1.1.entitled-descendants-replace-other-spouse"
abbrev remainderSource := "bgb.1498.2.only-survivor-owes-uncredited-reimbursement"

structure Distribution where
  phase : SettlementPhase
  point : PhasePoint
  deriving Repr

def Distribution.subject (r : Distribution) : String := r.phase.original.continuedPool

def Distribution.pending (r : Distribution) (source : String) : Guard := r.phase.pendingAt r.point source

def Distribution.divisionRecord (r : Distribution) : Option CompletedDivision :=
  match r.phase.progress with | .completed division => some division | _ => none

def Distribution.divided (r : Distribution) (source : String) : Guard := r.phase.completedAt r.point source

def Distribution.afterDivisionEvent (r : Distribution) (event : Event) (afterWithinSameTick : Evidence)
    (source label : String) : Guard := .all [
  r.divided source,
  event.byCutoff source label r.point.atTime,
  match r.divisionRecord.bind (·.event.time),event.time with
  | some split,some happened =>
    if split == happened then fact source (label ++ " nach der Teilung innerhalb derselben Zeitmarke") afterWithinSameTick
    else .check (label ++ " nach der Teilung") (split < happened)
  | _,_ => gap source "Der tatsächliche Teilungsvollzug und der bezeichnete folgende Vorgang sind zeitlich zugeordnet"]

def Distribution.participant (r : Distribution) (a : SettlementActor) (source : String) : Guard :=
  a.participates r.phase r.point source

def Distribution.roles (r : Distribution) (candidate : SettlementActor) : List (Branch String) :=
  let subject := r.subject ++ " / " ++ candidate.person
  let date := some r.point.atTime
  [emit "ueberlebendenseite-tritt-an-stelle-des-alleinverwalters" subject
    "Diese Partei nimmt bei den in § 1498 bezeichneten Regeln die Position des früheren Alleinverwalters ein."
    [survivorRoleSource] (.all [r.participant candidate survivorRoleSource,
      .check "Die konkrete Partei nimmt die Seite des Überlebenden wahr" candidate.survivorSide]) date,
   emit "anteilsberechtigte-treten-an-stelle-des-anderen-ehegatten" subject
    "Die hier nachgewiesene anteilsberechtigte Partei gehört bei den in § 1498 bezeichneten Regeln zur Seite des anderen Ehegatten."
    [descendantRoleSource] (.all [r.participant candidate descendantRoleSource,
      .check "Die konkrete Partei gehört zu den anteilsberechtigten Abkömmlingen" !candidate.survivorSide]) date]

structure MeasuredAmount where
  cents : Nat
  provedExact : Evidence := .unknown
  deriving Repr

def MeasuredAmount.checked (r : MeasuredAmount) (source label : String) : Guard :=
  amountMeasured source label r.provedExact

def MeasuredAmount.positive (r : MeasuredAmount) (source label : String) : Guard :=
  awaitedAmount (r.checked source label) "Ein positiver Betrag ist belegt" (0 < r.cents)

inductive InwardCharge where
  | pool (chargeToThisPool : Evidence)
  | soleSide (onSurvivorsSide : Bool) (solelyChargedToThisSide : Evidence)
  | unknown | disputed
  deriving Repr

def InwardCharge.shared (r : InwardCharge) (source : String) : Guard :=
  match r with
  | .pool e => fact source "Die konkrete Schuld fällt im Innenverhältnis dem Gesamtgut zur Last" e
  | .soleSide _ e => if e == .yes then .bottom else if e == .disputed then
      fact source "Die Innenzuordnung dieser Schuld ist streitig" .disputed
    else gap source "Die mögliche Innenzuordnung zur Masse ist gesondert geprüft"
  | .unknown => gap source "Innenlast dieser konkreten Schuld ist geprüft"
  | .disputed => fact source "Innenlast dieser konkreten Schuld ist streitig" .disputed

def InwardCharge.soleTo (r : InwardCharge) (side : Bool) (source : String) : Guard :=
  match r with
  | .soleSide held e => .all [
    .check "Die allein belastete Seite ist dieselbe konkret geprüfte Seite" (held == side),
    fact source "Diese konkrete Verbindlichkeit fällt nachweislich allein der bezeichneten Seite zur Last" e]
  | .pool .yes => .bottom
  | .pool .disputed | .disputed => fact source "Innenlast dieser konkreten Schuld ist streitig" .disputed
  | _ => gap source "Eine alleinige Innenlast ist der konkret bezeichneten Seite wirksam zugeordnet"

structure MassDebt where
  key : DebtKey
  pool : String
  observedAt : Tick
  liabilityOfExactlyThisMass : Evidence := .unknown
  outstanding : MeasuredAmount
  positiveBalanceIndependentOfExactValue : Evidence := .unknown
  alreadyDue : Evidence := .unknown
  contested : Evidence := .unknown
  disputedClaimQualifiesForReserve : Evidence := .unknown
  requiredReserve : MeasuredAmount
  reserveActuallyHeld : MeasuredAmount
  internal : InwardCharge
  deriving Repr

def MassDebt.boundAt (d : MassDebt) (r : Distribution) (time : Tick) (source : String) : Guard :=
  if d.pool != r.subject || d.observedAt != time then
    gap source "Die rechtlich geprüfte Schuldposition betrifft genau die fortgesetzte Masse und diesen Zeitpunkt"
  else .check "Die konkrete Verbindlichkeit, der Schuldner und der Gläubiger sind bezeichnet"
    (!d.key.id.isEmpty && !d.key.debtor.isEmpty && !d.key.creditor.isEmpty)

def MassDebt.belongsAt (d : MassDebt) (r : Distribution) (time : Tick) (source : String) : Guard := .all [
  d.boundAt r time source,
  fact source "Die konkrete Verbindlichkeit gehört zu dem bezeichneten Gesamtgut" d.liabilityOfExactlyThisMass]

def MassDebt.contestedReserve (d : MassDebt) (r : Distribution) (source : String) : Guard := .all [
  d.boundAt r r.point.atTime source,
  fact source "Die Verbindlichkeit ist im Bewertungszeitpunkt streitig" d.contested,
  .any [d.belongsAt r r.point.atTime source,
    fact source "Die konkret zugeordnete streitige Gesamtgutsforderung ist vor endgültiger Klärung als für eine Sicherung ausreichend festgestellt"
      d.disputedClaimQualifiesForReserve]]

def MassDebt.ledgerPosition (d : MassDebt) (r : Distribution) (source : String) : Guard :=
  .any [d.belongsAt r r.point.atTime source,d.contestedReserve r source]

def MassDebt.balanceConsistent (d : MassDebt) (source : String) : Guard :=
  let independent := d.positiveBalanceIndependentOfExactValue
  if d.outstanding.provedExact == .yes &&
      ((d.outstanding.cents == 0 && independent == .yes) || (0 < d.outstanding.cents && independent == .no) ||
        independent == .disputed) then
    fact source "Der bezifferte Schuldrest und der davon unabhängige Restbeleg widersprechen einander" .disputed
  else .top

def MassDebt.hasBalance (d : MassDebt) (source : String) : Guard :=
  let consistency := d.balanceConsistent source
  if !consistency.established then consistency
  else if d.outstanding.provedExact == .yes then
    d.outstanding.positive source "Der valutierende Betrag dieser Schuld ist konkret beziffert"
  else fact source "Der positive Rest der im Umfang noch nicht vollständig bezifferten Schuld ist unabhängig belegt"
    d.positiveBalanceIndependentOfExactValue

def MassDebt.preferred (d : MassDebt) (r : Distribution) : Guard := .all [
  r.pending firstDebtSource,d.belongsAt r r.point.atTime firstDebtSource,d.hasBalance firstDebtSource]

def MassDebt.dueAndUndisputed (d : MassDebt) : Guard := .all [
  fact firstDebtSource "Die konkret bezeichnete Schuld ist nachweislich fällig" d.alreadyDue,
  .deny (fact firstDebtSource "Die konkret bezeichnete Schuld ist streitig" d.contested)]

def MassDebt.reserveApplies (d : MassDebt) (r : Distribution) : Guard := .all [
  r.pending firstDebtSource,
  .any [d.contestedReserve r firstDebtSource,
    .all [d.preferred r,
      .deny (fact firstDebtSource "Die Verbindlichkeit ist im Bewertungszeitpunkt bereits fällig" d.alreadyDue)]]]

def MassDebt.rules (d : MassDebt) (r : Distribution) (requester : SettlementActor) : List (Branch String) :=
  let id := d.key.id ++ " / " ++ d.key.creditor
  let time := some r.point.atTime
  [emit "gesamtgutsschuld-vor-dem-ueberschuss-berichtigen" id
    "Die konkrete noch offene Gesamtgutsverbindlichkeit ist vor dem Überschuss zu behandeln."
    [firstDebtSource,CommunityLiquidationBalances.settleDebtsSource] (d.preferred r) time,
   emit "faellige-unstreitige-gesamtgutsschuld-zu-berichtigen" id
    "Der offene fällige und unstreitige Teil dieser Gesamtgutsverbindlichkeit ist in der Auseinandersetzung zu berichtigen."
    [firstDebtSource,CommunityLiquidationBalances.settleDebtsSource] (.all [d.preferred r,d.dueAndUndisputed]) time,
   emit "sicherungsbedarf-fuer-nicht-faellige-oder-streitige-schuld" id
    "Für die noch nicht fällige oder streitige Verbindlichkeit muss der benötigte Betrag zurückbehalten werden."
    [firstDebtSource,CommunityLiquidationBalances.reserveSource] (d.reserveApplies r) time,
   emit "betrag-fuer-gesamtgutsschuld-zurueckbehalten" id
    (if d.requiredReserve.provedExact == .yes then s!"Der belegte Sicherungsbetrag für diese konkrete Schuld beträgt {d.requiredReserve.cents} Cent."
      else "Der genau bezifferte Sicherungsbetrag ist zu bestimmen.")
    [firstDebtSource,CommunityLiquidationBalances.reserveSource]
    (.all [d.reserveApplies r,d.requiredReserve.positive firstDebtSource "Der erforderliche Betrag ist bestimmt"]) time,
   emit "intern-allein-belastete-seite-kann-zahlung-nicht-verlangen" (id ++ " / " ++ requester.person)
    "Die intern allein belastete Partei kann die Berichtigung der bezeichneten Verbindlichkeit aus dem Gesamtgut nicht verlangen."
    [firstDebtSource,CommunityLiquidationBalances.ownBurdenSource]
    (.all [d.preferred r,r.participant requester firstDebtSource,d.internal.soleTo requester.survivorSide firstDebtSource]) time]

structure DebtLedger where
  distribution : Distribution
  debts : List MassDebt
  completelyEnumerated : Evidence := .unknown
  liquidCash : MeasuredAmount
  deriving Repr

def DebtLedger.bound (l : DebtLedger) (source : String) : Guard :=
  let keys := l.debts.map (·.key)
  .all [l.distribution.pending source,
    fact source "Die vollständige Schuldakte umfasst sämtliche hierfür maßgeblichen Gesamtgutsverbindlichkeiten" l.completelyEnumerated,
    (if keys.eraseDups.length == keys.length then .top
     else fact source "Mehrfach verzeichnete Schuldpositionen bedürfen vor der Summenbildung der Zusammenführung" .disputed),
    .all (l.debts.map fun d => .all [d.ledgerPosition l.distribution source,d.balanceConsistent source])]

def DebtLedger.paymentAmount (l : DebtLedger) : Nat :=
  (l.debts.map fun d => if d.dueAndUndisputed.established then d.outstanding.cents else 0).foldl (· + ·) 0

def DebtLedger.paymentsMeasured (l : DebtLedger) : Guard := .all [
  l.bound firstDebtSource,
  .all (l.debts.map fun d => .any [
    .deny d.dueAndUndisputed,.all [d.dueAndUndisputed,
      d.outstanding.checked firstDebtSource "Der offene Betrag dieser konkret fälligen und unstreitigen Schuld ist bestimmt"]])]

def DebtLedger.cashDeficit (l : DebtLedger) : Nat := l.paymentAmount - l.liquidCash.cents

def DebtLedger.realization (l : DebtLedger) : Branch String :=
  let deps := Guard.all [l.paymentsMeasured,l.liquidCash.checked firstDebtSource "Liquide Mittel dieser Masse sind ermittelt"]
  emit "gesamtgut-soweit-zur-schuldendeckung-erforderlich-in-geld-umsetzen" l.distribution.subject
    (if deps.established then s!"In Höhe von {l.cashDeficit} Cent fehlen zur Schuldendeckung liquide Mittel."
     else "Umfang einer notwendigen Umsetzung des Gesamtguts in Geld hängt vom festzustellenden Fehlbetrag ab.")
    [firstDebtSource,CommunityLiquidationBalances.realizationSource]
    (awaitedAmount deps "Eine positive Deckungslücke ist belegt" (0 < l.cashDeficit)) (some l.distribution.point.atTime)

def MassDebt.settledForSurplus (d : MassDebt) (r : Distribution) : Guard := .all [
  d.ledgerPosition r excessSource,d.balanceConsistent excessSource,
  .any [
    .all [.deny (fact excessSource "Die geprüfte Schuld ist streitig" d.contested),
      awaitedAmount (d.outstanding.checked excessSource "Rest der abgewickelten Schuld ist beziffert")
        "Kein offener Betrag verbleibt" (d.outstanding.cents == 0)],
    .all [d.reserveApplies r,
      awaitedAmount (.all [
        d.requiredReserve.checked excessSource "Sicherungsbedarf gehört zu genau dieser Schuld und ist beziffert",
        d.reserveActuallyHeld.checked excessSource "Der nachweislich für diese Schuld zurückbehaltene Betrag ist beziffert"])
        "Die tatsächlich zurückbehaltenen Mittel reichen für den konkreten Sicherungsbedarf" (d.requiredReserve.cents ≤ d.reserveActuallyHeld.cents)]]]

def DebtLedger.reservedCents (l : DebtLedger) : Nat :=
  (l.debts.map (·.reserveActuallyHeld.cents)).foldl (· + ·) 0

def DebtLedger.reservesVerified (l : DebtLedger) : Guard := .all [
  l.bound excessSource,
  .all (l.debts.map fun d => .all [d.settledForSurplus l.distribution,
    d.reserveActuallyHeld.checked excessSource "Der tatsächlich zurückbehaltene Betrag zu dieser Schuld ist im Gesamtwert erfasst"])]

inductive ReplacementPosition where
  | noneOwed (comprehensivelyEstablished : Evidence)
  | owed (claim : String) (amount : MeasuredAmount) (stillOwedByThisSideToThisPool : Evidence)
  | unknown | disputed
  deriving Repr

def ReplacementPosition.amount : ReplacementPosition → Nat
  | .owed _ e _ => e.cents
  | _ => 0

def ReplacementPosition.claim : ReplacementPosition → Option String
  | .owed id _ _ => some id
  | _ => none

def ReplacementPosition.confirmed (r : ReplacementPosition) (survivorSide : Bool) : Guard :=
  let side := if survivorSide then "des Überlebenden" else "der anteilsberechtigten Abkömmlinge"
  match r with
  | .noneOwed e => fact excessSource ("Für die Seite " ++ side ++ " ist geklärt, dass kein Ersatz zum Gesamtgut aussteht") e
  | .owed id amount relation => .all [
    .check "Die konkret ausstehende Ersatzforderung ist identifiziert" !id.isEmpty,
    amount.positive excessSource "Der offene konkret zugeordnete Ersatzbetrag ist ermittelt",
    fact excessSource ("Die konkret bezifferte Ersatzforderung des Gesamtguts richtet sich gegen die Seite " ++ side) relation]
  | .unknown => gap excessSource ("Offene Ersatzforderungen gegen die Seite " ++ side ++ " sind bestimmt")
  | .disputed => fact excessSource ("Die offene Ersatzforderung gegen die Seite " ++ side ++ " ist streitig") .disputed

structure Surplus where
  ledger : DebtLedger
  remainingGrossWithoutReplacements : MeasuredAmount
  survivorReplacement : ReplacementPosition
  descendantReplacement : ReplacementPosition
  deriving Repr

def Surplus.distributableCashAndProperty (s : Surplus) : Nat :=
  s.remainingGrossWithoutReplacements.cents - s.ledger.reservedCents

def Surplus.halfInHalfCents (s : Surplus) : Nat :=
  s.distributableCashAndProperty + s.survivorReplacement.amount + s.descendantReplacement.amount

def Surplus.determined (s : Surplus) : Guard := .all [
  awaitedAmount (.all [s.ledger.reservesVerified,
    s.remainingGrossWithoutReplacements.checked excessSource "Der nach Zahlungen verbleibende Bruttobestand einschließlich tatsächlicher Sicherungsbeträge und ohne gesonderte Ersatzforderungen ist beziffert"])
    "Die bestätigten Sicherungsbeträge sind im Bruttobestand enthalten" (s.ledger.reservedCents ≤ s.remainingGrossWithoutReplacements.cents),
  s.survivorReplacement.confirmed true,s.descendantReplacement.confirmed false,
  (if s.survivorReplacement.claim.isSome && s.survivorReplacement.claim == s.descendantReplacement.claim then
    fact excessSource "Dieselbe Ersatzforderung ist beiden Seiten zugleich zugeordnet und darf nicht doppelt verrechnet werden" .disputed
   else .top)]

def Surplus.positive (s : Surplus) : Guard :=
  awaitedAmount s.determined "Ein positiver zur Verteilung stehender Überschuss einschließlich einzurechnender Ersatzforderungen ist belegt"
    (0 < s.halfInHalfCents)

def halfCentsLabel (units : Nat) : String :=
  if units % 2 == 0 then s!"{units / 2} Cent" else s!"{units} halbe Cent"

def Surplus.halves (s : Surplus) : Branch String :=
  let r := s.ledger.distribution
  emit "gesamtgutsueberschuss-je-zur-haelfte-auf-beide-seiten" r.subject
    (if s.determined.established then
      s!"Dem Überlebenden und den anteilsberechtigten Abkömmlingen zusammen gebühren jeweils {halfCentsLabel s.halfInHalfCents}."
    else "Der konkret verbleibende Überschuss wird hälftig auf die Seite des Überlebenden und die Gruppe der Anteilsberechtigten verteilt.")
    [excessSource,CommunityLiquidationBalances.equalShareSource] s.positive (some r.point.atTime)

structure ResolvedCredit where
  distribution : Distribution
  creditedHalfCents : Nat
  exactOffsetCarriedOutAtDivision : Evidence := .unknown
  stillOwedDespiteLaterPerformance : Evidence := .unknown
  deriving Repr

structure Reimbursement where
  available : Surplus
  owing : SettlementActor
  completedOffset : Option ResolvedCredit := none
  deriving Repr

def Reimbursement.claimed (e : Reimbursement) : ReplacementPosition :=
  if e.owing.survivorSide then e.available.survivorReplacement else e.available.descendantReplacement

def Reimbursement.applies (e : Reimbursement) : Guard :=
  let r := e.available.ledger.distribution
  .all [e.available.determined,
    r.participant e.owing excessSource,
    .check "Für die konkret belastete Seite steht eine Ersatzforderung zur Verrechnung fest" (e.claimed.claim.isSome)]

def Reimbursement.creditInHalfCents (e : Reimbursement) : Nat :=
  min (2 * e.claimed.amount) e.available.halfInHalfCents

def Reimbursement.residualInHalfCents (e : Reimbursement) : Nat :=
  2 * e.claimed.amount - e.creditInHalfCents

def Reimbursement.remains (e : Reimbursement) : Guard :=
  let r := e.available.ledger.distribution
  .all [.check "Die gesetzliche Restverpflichtung betrifft allein die Seite des Überlebenden" e.owing.survivorSide,
    (match e.completedOffset with
    | some checked =>
      let v := checked.distribution
      .all [
        .check "Abrechnung und endgültige Teilung betreffen dieselbe ungeteilte Ausgangsmasse und einen späteren Prüfzeitpunkt"
          (v.subject == r.subject && v.phase.ending.formal.effectsAt.time == r.phase.ending.formal.effectsAt.time &&
            v.phase.original.review.death.estateId == r.phase.original.review.death.estateId && r.point.atTime ≤ v.point.atTime),
        (match v.divisionRecord.bind (·.event.time) with
         | some dividedAt => .check "Die maßgebliche Abrechnung liegt vor oder beim tatsächlichen Teilungsvollzug"
             (r.point.atTime ≤ dividedAt)
         | none => gap remainderSource "Der tatsächlich erfolgte Teilungsvollzug ist zeitlich nachgewiesen"),
        v.divided remainderSource,
        fact remainderSource "Die konkrete Anrechnung wurde bei dieser Teilung tatsächlich vollzogen" checked.exactOffsetCarriedOutAtDivision,
        awaitedAmount e.applies "Die nachgewiesene Anrechnung entspricht dem rechtlich bestimmten Betrag"
          (checked.creditedHalfCents == e.creditInHalfCents),
        awaitedAmount e.applies "Ein positiver noch nicht angerechneter Ersatzrest ist belegt" (0 < e.residualInHalfCents),
        fact remainderSource "Der aus der Teilung hervorgegangene Rest ist trotz späterer Ereignisse noch offen" checked.stillOwedDespiteLaterPerformance]
    | none => gap remainderSource "Vollzogene Anrechnung und verbleibender Ersatzrest sind dem Teilungsvollzug zugeordnet")]

def Reimbursement.rules (e : Reimbursement) : List (Branch String) :=
  let r := e.available.ledger.distribution
  let time := some r.point.atTime
  let subject := r.subject ++ " / " ++ e.claimed.claim.getD "Ersatz" ++ " / " ++ e.owing.person
  [emit "ersatzanspruch-auf-eigene-ueberschusshaelfte-anrechnen" subject
    (if e.applies.established then s!"Auf die dieser Seite zustehende Hälfte sind {halfCentsLabel e.creditInHalfCents} anzurechnen."
     else "Der belegte Ersatz an die Masse ist auf die der konkret belasteten Seite gebührende Hälfte anzurechnen.")
    [excessSource,CommunityLiquidationBalances.creditSource]
    (awaitedAmount e.applies "Eine positive Anrechnung auf die festgestellte Hälfte ist möglich" (0 < e.creditInHalfCents)) time,
   emit "verbleibender-restanspruch-nur-gegen-die-ueberlebendenseite" subject
    (if e.remains.established then s!"Der Überlebendenseite verbleibt nach der Anrechnung eine Verpflichtung von {halfCentsLabel e.residualInHalfCents}."
     else "Nur die Seite des Überlebenden kann nach der Anrechnung aus diesem gesetzlich bezeichneten Ersatzgrund einen Rest schulden.")
    [remainderSource,CommunityLiquidationBalances.residueSource] e.remains (e.completedOffset.bind fun c => c.distribution.divisionRecord.bind (·.event.time))]

structure DivisionSubject where
  available : Surplus
  item : String
  kind : ObjectKind
  belongsToTheDivisionSurplus : Evidence := .unknown
  dividesWithoutLossIntoCorrespondingLikeParts : Evidence := .unknown
  partsOfEqualValueAndKind : Evidence := .unknown
  thirdPartySaleForbidden : Evidence := .unknown
  currentlyCollectible : Evidence := .unknown
  deriving Repr

def DivisionSubject.bound (d : DivisionSubject) : Guard := .all [
  d.available.positive,
  .check "Der konkret zu teilende Gegenstand ist bezeichnet" !d.item.isEmpty,
  fact methodSource "Die konkret bezeichnete Sache oder Forderung gehört zur ermittelten Verteilungsmasse"
    d.belongsToTheDivisionSurplus]

def DivisionSubject.natural (d : DivisionSubject) : Guard :=
  fact methodSource "Die Sache oder das Recht kann ohne Wertverlust in den Anteilen entsprechende gleichartige Teile geteilt werden"
    d.dividesWithoutLossIntoCorrespondingLikeParts

def DivisionSubject.collectible (d : DivisionSubject) : Guard :=
  match d.kind with
  | .receivable => fact methodSource "Die zur Teilung stehende Forderung ist rechtlich einziehbar" d.currentlyCollectible
  | .unknown => gap methodSource "Für die Form der Teilung ist geprüft, ob der Gegenstand eine einziehbare Forderung ist"
  | _ => .bottom

def DivisionSubject.sale (d : DivisionSubject) : Guard :=
  .all [d.bound,.deny d.natural,.deny d.collectible]

structure FailedAttempt where
  item : String
  wasAt : Event
  legallyPermissibleAndActuallyFailed : Evidence := .unknown
  afterEndAtSameTime : Evidence := .unknown
  beforePartitionAtSameTime : Evidence := .unknown
  deriving Repr

def FailedAttempt.forThisObject (a : FailedAttempt) (d : DivisionSubject) : Guard :=
  let r := d.available.ledger.distribution
  .all [
    .check "Bezeichneter Verkaufsversuch betrifft denselben Überschussgegenstand" (a.item == d.item && !a.item.isEmpty),
    a.wasAt.byCutoff methodSource "Der fehlgeschlagene Verkaufsversuch ist als tatsächliches Ereignis dokumentiert" r.phase.lastReview,
    (match a.wasAt.time with
     | some wasAt => r.phase.pendingAt ⟨wasAt,a.afterEndAtSameTime,a.beforePartitionAtSameTime⟩ methodSource
     | none => gap methodSource "Der erfolglose Verkaufsversuch ist dem Zeitraum der ungeteilten Masse zugeordnet"),
    fact methodSource "Der konkrete Verkaufsversuch war zum damaligen Zeitpunkt zulässig und ist tatsächlich fehlgeschlagen"
      a.legallyPermissibleAndActuallyFailed]

structure RetryForObject where
  requester : SettlementActor
  first : FailedAttempt
  requestedAt : Event
  repeated : Option FailedAttempt := none
  legallyRequestedRepetitionForObject : Evidence := .unknown
  repeatFollowedThisRequest : Evidence := .unknown
  requestedAfterEndAtSameTime : Evidence := .unknown
  requestedBeforePartitionAtSameTime : Evidence := .unknown
  deriving Repr

def RetryForObject.goodRequest (a : RetryForObject) (d : DivisionSubject) : Guard :=
  let r := d.available.ledger.distribution
  .all [a.first.forThisObject d,
    a.requestedAt.byCutoff methodSource "Der konkret zugeordnete Beteiligte hat die Wiederholung verlangt" r.point.atTime,
    (match a.first.wasAt.time,a.requestedAt.time with
     | some failedAt,some askedAt => .all [
       .check "Das konkrete Verlangen folgt auf den ersten gescheiterten Versuch" (failedAt < askedAt),
       r.phase.pendingAt ⟨askedAt,a.requestedAfterEndAtSameTime,a.requestedBeforePartitionAtSameTime⟩ methodSource,
       a.requester.participates r.phase ⟨askedAt,a.requestedAfterEndAtSameTime,a.requestedBeforePartitionAtSameTime⟩ methodSource]
     | _,_ => gap methodSource "Erster Verkaufsversuch und Wiederholungsverlangen sind zeitlich zugeordnet"),
    fact methodSource "Das konkrete Verlangen betrifft die Wiederholung genau dieses gescheiterten Versuchs"
      a.legallyRequestedRepetitionForObject]

def RetryForObject.costs (a : RetryForObject) (d : DivisionSubject) : Guard :=
  .all [a.goodRequest d,
    match a.repeated with
    | some repeatAttempt => .all [repeatAttempt.forThisObject d,
      (match a.requestedAt.time,repeatAttempt.wasAt.time with
       | some requested,some repeated => .check "Der zweite Verkaufsversuch folgt auf das bestimmte Wiederholungsverlangen"
           (requested < repeated)
       | _,_ => gap methodSource "Wiederholungsverlangen und zweiter erfolgloser Versuch sind zeitlich zugeordnet"),
      fact methodSource "Der fehlgeschlagene zweite Versuch folgt sachlich genau diesem Verlangen" a.repeatFollowedThisRequest]
    | none => gap methodSource "Ein zweiter erfolgloser Versuch für genau diesen Gegenstand ist festgestellt"]

def DivisionSubject.rules (d : DivisionSubject) (actor : SettlementActor) (retry : Option RetryForObject) : List (Branch String) :=
  let r := d.available.ledger.distribution
  let subject := r.subject ++ " / " ++ d.item
  let whenExamined := some r.point.atTime
  let forbidden := fact methodSource "Die Veräußerung des konkret bezeichneten Gegenstands an Dritte ist unstatthaft"
    d.thirdPartySaleForbidden
  [emit "ueberschuss-in-natur-teilen" subject
    "Der Gegenstand ist ohne Wertverlust in den Anteilen entsprechende gleichartige Teile zu teilen."
    [methodSource,CommunityDivisionMethod.generalSource,CommunityDivisionMethod.naturalSource] (.all [d.bound,d.natural,.deny d.collectible]) whenExamined,
   emit "gleichartige-gleiche-teile-durch-los-verteilen" subject
    "Die nach Art und Wert gleichen Teile sind durch Los zu verteilen."
    [methodSource,CommunityDivisionMethod.generalSource,CommunityDivisionMethod.lotsSource] (.all [d.bound,d.natural,.deny d.collectible,
      fact methodSource "Die konkreten Teile sind von gleicher Art und gleichem Wert" d.partsOfEqualValueAndKind]) whenExamined,
   emit "verkauf-und-teilung-des-erloeses" subject
    "Wegen nicht möglicher Naturalteilung ist der Gegenstand nach dem vorgesehenen Verfahren öffentlich zu verkaufen und der Erlös zu teilen."
    [methodSource,CommunityDivisionMethod.generalSource,CommunityDivisionMethod.saleSource] (.all [d.sale,.deny forbidden]) whenExamined,
   emit "versteigerung-unter-den-beteiligten" subject
    "Die nicht natürlich teilbare Position ist wegen des Drittverkaufsverbots unter den Beteiligten zu versteigern."
    [methodSource,CommunityDivisionMethod.generalSource,CommunityDivisionMethod.internalSaleSource] (.all [d.sale,forbidden]) whenExamined,
   emit "teilung-einziehbare-forderung-durch-einziehung" subject
    "Die rechtlich einziehbare Forderung ist zur Teilung einzuziehen."
    [methodSource,CommunityDivisionMethod.generalSource,CommunityDivisionMethod.collectionSource] (.all [d.bound,d.collectible]) whenExamined,
   emit "beteiligte-person-kann-gemeinsame-einziehung-verlangen" (subject ++ " / " ++ actor.person)
    "Der konkret Beteiligte darf die gemeinschaftliche Einziehung der einziehbaren Forderung verlangen."
    [methodSource,CommunityDivisionMethod.generalSource,CommunityDivisionMethod.collectionDemandSource]
    (.all [d.bound,d.collectible,r.participant actor methodSource]) whenExamined,
   emit "nach-fehlschlag-kann-verkaufswiederholung-erfolgen" subject
    "Der bezeichnete Beteiligte kann den konkret fehlgeschlagenen Verkauf wiederholen lassen."
    [methodSource,CommunityDivisionMethod.generalSource,CommunityDivisionMethod.repetitionSource]
    (.all [d.sale,match retry with
      | some checked => checked.goodRequest d
      | none => gap methodSource "Ein zugeordneter früherer Verkaufsversuch und das Verlangen des Beteiligten sind nachgewiesen"]) whenExamined,
   emit "kosten-der-erneut-erfolglosen-wiederholung" subject
    "Nach der erneut erfolglosen Wiederholung trägt der verlangende Beteiligte die Kosten."
    [methodSource,CommunityDivisionMethod.generalSource,CommunityDivisionMethod.repetitionSource]
    (match retry with
     | some checked => checked.costs d
     | none => gap methodSource "Antrag und erneut erfolgloser historischer Verkaufsversuch sind konkret zugeordnet")
    (retry.bind fun checked => checked.repeated.bind (·.wasAt.time))]

structure CourtCutoffDemand where
  invokedBy : SettlementActor
  invokedAt : Event
  expresslyDemandsCutoffAtOriginalPetition : Evidence := .unknown
  invokedAfterEndWithinSameTick : Evidence := .unknown
  deriving Repr

def CourtCutoffDemand.rule (input : CourtCutoffDemand) (r : Distribution) : Branch String :=
  let (qualified,cutoff) := match r.phase.ending with
    | .courtOrder proceedings =>
      let applicant := proceedings.filed.applicant
      let competence := Guard.all [r.pending filingSource,proceedings.ends,
        .check "Der verlangende Abkömmling ist dieselbe tatsächlich erfolgreiche antragstellende Partei"
          (input.invokedBy.person == applicant && !input.invokedBy.survivorSide),
        r.participant input.invokedBy filingSource,
        input.invokedAt.byCutoff filingSource "Das konkrete Verlangen nach dem Antragsstichtag ist festgestellt" r.point.atTime,
        (match proceedings.formal.effectsAt.time,input.invokedAt.time with
        | some ended,some demandAt =>
          if ended == demandAt then
            fact filingSource "Das Verlangen folgte der Rechtskraft innerhalb derselben Zeitmarke" input.invokedAfterEndWithinSameTick
          else .check "Das Verlangen ist dem bereits gerichtlich eröffneten Abwicklungszeitraum zugeordnet" (ended < demandAt)
        | _,_ => gap filingSource "Der rechtliche Aufhebungszeitpunkt und das Verlangen sind zeitlich zugeordnet"),
        fact filingSource "Der Antragsteller verlangt die gesetzliche Behandlung der Auseinandersetzung zum wirklich festgestellten Antragsstichtag"
          input.expresslyDemandsCutoffAtOriginalPetition]
      (competence,proceedings.filed.filed.time)
    | _ => (.bottom,none)
  emit "auseinandersetzungsstichtag-wie-am-tag-des-erfolgreichen-antrags" (r.subject ++ " / " ++ input.invokedBy.person)
    "Auf das wirksame Verlangen der erfolgreichen Partei gilt für diese Auseinandersetzung die Rechtshängigkeit als am Tag der ursprünglich konkreten Antragsstellung eingetreten."
    [filingSource,CommunitySpecialDivision.judicialSource] qualified cutoff

structure AtDivisionDebt where
  distribution : Distribution
  debt : MassDebt
  deriving Repr

def AtDivisionDebt.relevant (p : AtDivisionDebt) (source : String) : Guard :=
  let r := p.distribution
  .all [
    r.divided source,
    (match r.divisionRecord.bind (·.event.time) with
     | some date => p.debt.belongsAt r date source
     | none => gap source "Eine konkrete bei der Teilung noch offene Gesamtgutsforderung ist zeitlich zugeordnet"),
    p.debt.hasBalance source]

structure AdditionalDebtor where
  matter : AtDivisionDebt
  party : SettlementActor
  alreadyLiableAtDivision : Evidence := .unknown
  deriving Repr

def AdditionalDebtor.applies (r : AdditionalDebtor) : Guard :=
  let record := r.matter
  let dist := record.distribution
  .all [record.relevant liabilitySource,
    (match dist.divisionRecord with
     | some ⟨⟨_,some date⟩,_,after⟩ =>
       r.party.participates dist.phase ⟨date,after,.no⟩ liabilitySource
     | _ => gap liabilitySource "Die Rolle der neu haftenden Partei ist zum tatsächlichen Teilungsstichtag festgestellt"),
    .deny (fact liabilitySource "Die Partei haftete gerade diesem Gläubiger für diese Schuld zum Teilungszeitpunkt bereits persönlich"
      r.alreadyLiableAtDivision)]

structure AllocatedAsset where
  item : String
  pool : String
  recipient : String
  atDivision : Tick
  preciselyThisItemAllocatedToThisParty : Evidence := .unknown
  deriving Repr

def AllocatedAsset.within (a : AllocatedAsset) (r : AdditionalDebtor) : Guard :=
  let dist := r.matter.distribution
  if a.pool != dist.subject || a.recipient != r.party.person || some a.atDivision != dist.divisionRecord.bind (·.event.time) then
    gap liabilitySource "Zuteilungsnachweis betrifft dieselbe Teilung und genau die bezeichnete haftende Partei"
  else .all [
    r.applies,.check "Der konkret betroffene zugeteilte Gegenstand ist bezeichnet" !a.item.isEmpty,
    fact liabilitySource "Der konkrete Gegenstand wurde dieser Partei aus der Masse zugewiesen"
      a.preciselyThisItemAllocatedToThisParty]

def AdditionalDebtor.rules (r : AdditionalDebtor) (a : AllocatedAsset) : List (Branch String) :=
  let dist := r.matter.distribution
  let time := dist.divisionRecord.bind (·.event.time)
  let subject := r.matter.debt.key.id ++ " / " ++ r.matter.debt.key.creditor ++ " / " ++ r.party.person
  [emit "zusaetzliche-persoenliche-gesamtschuldnerhaftung-nach-teilung" subject
    "Die bisher für diese Gesamtgutsschuld nicht persönlich haftende Partei haftet ab der Teilung zusätzlich als Gesamtschuldner."
    [liabilitySource,CommunityPostDivision.newDebtorSource] r.applies time,
   emit "zusaetzliche-haftung-erfasst-nur-zugeteilte-gegenstaende" (subject ++ " / " ++ a.item)
    "Der konkret zugeteilte Gegenstand gehört zu dieser auf zugewiesene Gegenstände begrenzten zusätzlichen Haftung."
    [liabilitySource,CommunityPostDivision.allottedSource] (a.within r) time,
   emit "zugewiesene-gegenstaende-unterliegen-entsprechend-1990-und-1991" subject
    "Bei der konkret begrenzten zusätzlichen Außenhaftung sind die jeweils einschlägigen Rechtsfolgen der §§ 1990 und 1991 entsprechend zu prüfen."
    [liabilitySource,CommunityPostDivision.analogySource] r.applies time]

structure InsufficiencyReview where
  liability : AdditionalDebtor
  insufficiencyReason : CommunityPostDivision.InsufficientAssetsGround
  exactReasonAppliesToThisLimitedMass : Evidence := .unknown
  outstandingNow : MeasuredAmount
  availableFromAllocation : MeasuredAmount
  exercisedAt : Event := {}
  exercisedPreciselyThisDefenceAndStillInForce : Evidence := .unknown
  exercisedAfterDivisionWithinSameTick : Evidence := .unknown
  deriving Repr

def InsufficiencyReview.limit (r : InsufficiencyReview) : Guard := .all [
  r.liability.applies,
  fact liabilitySource (r.insufficiencyReason.label ++ " wegen der Kosten ist für diese beschränkte Haftung rechtlich entsprechend geprüft")
    r.exactReasonAppliesToThisLimitedMass,
  awaitedAmount (.all [
    r.outstandingNow.checked liabilitySource "Der aktuell noch offene Anspruch des bezeichneten Gläubigers ist beziffert",
    r.availableFromAllocation.checked liabilitySource "Die für diesen Anspruch rechtlich verfügbaren zugeteilten Gegenstände sind bewertet"])
    "Der offene Anspruch übersteigt die rechtlich verfügbaren zugeteilten Werte"
    (r.availableFromAllocation.cents < r.outstandingNow.cents)]

def InsufficiencyReview.exercised (r : InsufficiencyReview) : Guard :=
  let d := r.liability.matter.distribution
  .all [r.liability.applies,
    d.afterDivisionEvent r.exercisedAt r.exercisedAfterDivisionWithinSameTick liabilitySource
      "Geltendmachung der konkreten Einrede",
    fact liabilitySource "Die konkret zugeordnete Dürftigkeitseinrede wurde gesetzlich zulässig erhoben und ist rechtlich weiter wirksam"
      r.exercisedPreciselyThisDefenceAndStillInForce]

inductive ConsequenceOfDefence where
  | releaseForExecution (item : AllocatedAsset)
  | responsibilityAndExpenses
  | unionOfRights (relation : String) (ceasedOnlyThroughMerger : Evidence)
  | otherFinalJudgment (judgment : String) (otherCreditor : String) (becameFinal : Event)
      (qualifiesAsSatisfactionFromSameAssets : Evidence) (finalityAfterDivisionWithinSameTick : Evidence)
  | statutoryOrder (obligation : CommunityPostDivision.SpecialObligation) (preciseApplicableRanking : Evidence)
  | laterSecurity (item : AllocatedAsset) (security : String) (whenObtained : Event)
      (specificPostPartitionStatutoryType : Evidence) (obtainedAfterDivisionWithinSameTick : Evidence)
  deriving Repr

def InsufficiencyReview.rules (r : InsufficiencyReview) (consequence : ConsequenceOfDefence) : List (Branch String) :=
  let d := r.liability.matter.distribution
  let subject := r.liability.matter.debt.key.id ++ " / " ++ r.liability.party.person
  let (basis,condition,outcome,date) := match consequence with
    | .releaseForExecution item => ("§ 1990 Absatz 1", Guard.all [r.exercised,item.within r.liability],
        "Der zugeteilte Gegenstand ist zur Befriedigung durch Zwangsvollstreckung herauszugeben.",r.exercisedAt.time)
    | .responsibilityAndExpenses => ("§ 1991 Absatz 1",r.exercised,
        "Verantwortlichkeit und Aufwendungsersatz bestimmen sich entsprechend nach §§ 1978 und 1979.",r.exercisedAt.time)
    | .unionOfRights relation valid => ("§ 1991 Absatz 2",Guard.all [r.exercised,
        .check "Das konkret durch Vereinigung erloschene Rechtsverhältnis ist bezeichnet" !relation.isEmpty,
        fact liabilitySource "Dieses Rechtsverhältnis erlosch nur aufgrund der konkret beurteilten Vereinigung" valid],
        "Das konkret zugeordnete Rechtsverhältnis gilt im Verhältnis zu diesem Gläubiger als fortbestehend.",r.exercisedAt.time)
    | .otherFinalJudgment judgment creditor finished valid afterSameTick => ("§ 1991 Absatz 3",Guard.all [r.exercised,
        .check "Rechtskräftige Entscheidung und ein bestimmter anderer Gläubiger sind bezeichnet"
          (!judgment.isEmpty && !creditor.isEmpty && creditor != r.liability.matter.debt.key.creditor),
        d.afterDivisionEvent finished afterSameTick liabilitySource "Rechtskraft der konkret zugeordneten Entscheidung",
        fact liabilitySource "Der konkret zugeordnete Ausspruch verpflichtet zur Befriedigung aus derselben beschränkten Masse" valid],
        "Die konkret zugeordnete rechtskräftige Verurteilung gegenüber dem anderen Gläubiger wirkt wie Befriedigung.",finished.time)
    | .statutoryOrder _ valid => ("§ 1991 Absatz 4",Guard.all [r.exercised,
        fact liabilitySource "Die konkret geprüfte Sonderverbindlichkeit gehört in der entsprechenden Rangordnung zu diesem Anspruch"
          valid],
        "Die konkret entsprechend behandelte Sonderverbindlichkeit richtet sich nach der hierfür vorgesehenen Rangordnung.",r.exercisedAt.time)
    | .laterSecurity item security obtained valid afterSameTick => ("§ 1990 Absatz 2",Guard.all [r.limit,item.within r.liability,
        .check "Die konkret im gesetzlichen Anwendungsbereich erlangte Sicherheit ist bezeichnet" !security.isEmpty,
        d.afterDivisionEvent obtained afterSameTick liabilitySource "Konkreter Erwerb der Sicherheit",
        fact liabilitySource "Die konkret nach Teilung erlangte Sicherheit fällt unter eine gesetzlich erfasste Sicherungsart" valid],
        "Die konkret später erlangte Sicherheit sperrt die nachgewiesene Dürftigkeitseinrede nicht.",obtained.time)
  [emit "entsprechende-duerftigkeitseinrede-begrenzt-den-anspruch" subject
    (if r.limit.established then s!"Der durch die zugeteilten Gegenstände ungedeckte Betrag beträgt {r.outstandingNow.cents - r.availableFromAllocation.cents} Cent."
     else "Der Umfang der Dürftigkeitseinrede richtet sich nach dem konkret geprüften ungedeckten Betrag.")
    [liabilitySource,CommunityPostDivision.analogySource] r.limit (some d.point.atTime),
   emit "konkrete-anschlussfolge-der-begrenzten-haftung" (subject ++ " / " ++ basis)
    outcome [liabilitySource,CommunityPostDivision.analogySource] condition date]

structure DebtDemand where
  key : DebtKey
  pursued : String
  demandedAt : Event
  amount : MeasuredAmount
  legallyClaimedAgainstGivenParty : Evidence := .unknown
  demandAfterDivisionWithinSameTick : Evidence := .unknown
  deriving Repr

structure Indemnity where
  matter : AtDivisionDebt
  responsible : SettlementActor
  protectedParty : SettlementActor
  totalValueReceivedByProtectedParty : MeasuredAmount
  demand : Option DebtDemand := none
  deriving Repr

def Indemnity.atDivisionParties (i : Indemnity) (source : String) : Guard :=
  let d := i.matter.distribution
  .all [i.matter.relevant source,
    .check "Verpflichtete und geschützte Person vertreten verschiedene Seiten der konkreten Teilung"
      (i.responsible.survivorSide != i.protectedParty.survivorSide && i.responsible.person != i.protectedParty.person),
    match d.divisionRecord with
    | some ⟨⟨_,some date⟩,_,after⟩ =>
      .all [i.responsible.participates d.phase ⟨date,after,.no⟩ source,
        i.protectedParty.participates d.phase ⟨date,after,.no⟩ source]
    | _ => gap source "Beteiligte und Zeitraum der entsprechenden Innenhaftung sind der Teilung zugeordnet"]

def Indemnity.protection (i : Indemnity) : Guard := .all [
  i.atDivisionParties reliefOneSource,
  .check "Der Überlebende nimmt die gesetzliche Stellung des früheren Alleinverwalters ein" i.responsible.survivorSide,
  i.matter.debt.internal.shared reliefOneSource]

def Indemnity.concreteExcess (i : Indemnity) : Guard :=
  let d := i.matter.distribution
  .all [i.protection,
    match i.demand with
    | some input =>
      if input.key != i.matter.debt.key || input.pursued != i.protectedParty.person then
        gap reliefOneSource "Die Gläubigerinanspruchnahme betrifft die konkrete Forderung und geschützte Partei"
      else .all [
        d.afterDivisionEvent input.demandedAt input.demandAfterDivisionWithinSameTick reliefOneSource "Konkrete Gläubigerinanspruchnahme",
        fact reliefOneSource "Die bezeichnete geschützte Partei wurde für genau diese Schuld rechtlich in Anspruch genommen"
          input.legallyClaimedAgainstGivenParty,
        input.amount.checked reliefOneSource "Der Betrag der konkreten Gläubigerinanspruchnahme ist beziffert",
        .any [
          awaitedAmount (i.matter.debt.outstanding.checked reliefOneSource "Die halbe einschlägige Verbindlichkeit an der Teilung ist bestimmbar")
            "Die Inanspruchnahme überschreitet die Hälfte der einschlägigen Verbindlichkeit"
            (i.matter.debt.outstanding.cents < 2 * input.amount.cents),
          awaitedAmount (i.totalValueReceivedByProtectedParty.checked reliefOneSource "Der aus dieser Teilung konkret erlangte Wert ist festgestellt")
            "Die Inanspruchnahme überschreitet den konkret erlangten Wert"
            (i.totalValueReceivedByProtectedParty.cents < input.amount.cents)]]
    | none => gap reliefOneSource "Eine konkrete Gläubigerinanspruchnahme über eine der beiden Grenzen ist geprüft"]

def Indemnity.rules (i : Indemnity) : List (Branch String) :=
  let subject := i.matter.debt.key.id ++ " / " ++ i.responsible.person ++ " / " ++ i.protectedParty.person
  let r := i.matter.distribution
  let date := r.divisionRecord.bind (·.event.time)
  [emit "ueberlebender-steht-fuer-beide-inanspruchnahmegrenzen-ein" subject
    "Der Überlebende muss der anteilsberechtigten Seite dafür einstehen, dass sie vom Gläubiger weder über die Hälfte noch über das Erlangte hinaus in Anspruch genommen wird."
    [reliefOneSource,CommunityPostDivision.soleHalfSource,CommunityPostDivision.soleAllocationSource] i.protection date,
   emit "konkrete-inanspruchnahme-ueberschreitet-eine-einstandsgrenze" subject
    "Die konkret bewiesene Inanspruchnahme überschreitet wenigstens eine der getrennt geprüften Grenzen."
    [reliefOneSource,CommunityPostDivision.soleHalfSource,CommunityPostDivision.soleAllocationSource]
    i.concreteExcess (i.demand.bind (·.demandedAt.time)),
   emit "allein-belastete-seite-hat-andere-seite-voll-freizuhalten" subject
    "Bei nachgewiesener alleiniger Innenlast muss die allein belastete Seite gegenüber der anderen dafür einstehen, dass diese vom Gläubiger nicht in Anspruch genommen wird."
    [reliefThreeSource,CommunityPostDivision.onlyDebtSource] (.all [i.atDivisionParties reliefThreeSource,
      i.matter.debt.internal.soleTo i.responsible.survivorSide reliefThreeSource]) date]

end GermanLegalLean.BGB.ContinuedCommunityDistribution
