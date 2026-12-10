import GermanLegalLean.Statutes.BGB.ContinuedCommunityDescendantExclusion
import GermanLegalLean.Statutes.BGB.ContinuedCommunityShares
import GermanLegalLean.Statutes.BGB.CompulsoryShareProtection

namespace GermanLegalLean.BGB.ContinuedCommunityShareOrders

open FamilySupport ContinuedCommunityDescendantExclusion ContinuedCommunityTestamentaryConsent ContinuedCommunityEntry
open ContinuedCommunitySuccession (ContinuedInterest)
open ContinuedCommunityDistribution (Distribution)
open ContinuedCommunityOffsets (sameContinuation)
open KinshipAndParentage (Event)
open Std.Internal (Rat mkRat)

abbrev reductionSource := "bgb.1512.1.testamentary-reduction-of-the-later-share-to-no-less-than-half"
abbrev deprivationSource := "bgb.1513.1.1.withdrawal-of-share-when-compulsory-share-could-be-withdrawn"
abbrev correspondingSource := "bgb.1513.1.2.corresponding-application-of-section-2336-second-and-third-paragraphs"
abbrev limitationSource := "bgb.1513.2.1.protective-limitation-of-the-share-corresponding-to-section-2338"
abbrev giftSource := "bgb.1514.1.testamentary-gift-to-third-party-from-lawfully-removed-amount"

structure ShareTarget where
  matter : TestamentaryMatter
  interest : ContinuedInterest
  settlement : Distribution
  thisIsTheShareLegallyAffectedAtEndUnderTheExactClause : Evidence := .unknown

def ShareTarget.identifiedOrder (r : ShareTarget) (kind : WillKind) (source : String) : Guard := .all [
  r.matter.clauseEffective source,
  .check "Die testamentarische Anordnung betrifft in der gesetzlich vorgesehenen Art genau das ausgewiesene Anteilsrecht"
    (r.matter.clause.kind == kind && r.matter.clause.subject == r.interest.share)]

def ShareTarget.scope (r : ShareTarget) (kind : WillKind) (source : String) : Guard :=
  let c := r.matter.continuation
  let d := r.settlement
  if !sameContinuation c d.phase.original then gap source "Betroffener Anteil und Auseinandersetzung gehören zu genau dieser fortgesetzten Gütergemeinschaft"
  else .all [r.identifiedOrder kind source,
    fact source "Die Anordnung erfasst gerade dieses Anteilsrecht des bezeichneten bei Beendigung Berechtigten"
      r.thisIsTheShareLegallyAffectedAtEndUnderTheExactClause,
    d.pending source,
    match d.phase.ending.formal.effectsAt.time with
    | some stopped => r.interest.qualified c stopped source
    | none => gap source "Anteilsberechtigung des konkreten Abkömmlings beim rechtlichen Ende der Gemeinschaft ist zugeordnet"]

structure AssessedUnreducedShare where
  pool : String
  share : String
  owner : String
  atSettlement : Tick
  cents : Rat
  extentLegallyVerifiedBeforeThisSpecificOrder : Evidence := .unknown
  deriving Repr

inductive OriginalShareValue where
  | relative (calculation : ContinuedCommunityShares.RelativeAllocation)
      (adjustmentsRequiredBeforeThisOrderAlreadyReflected : Evidence)
  | assessed (amount : AssessedUnreducedShare)
  | unknown | disputed

def OriginalShareValue.checked (r : OriginalShareValue) (s : ShareTarget) (source : String) : Guard :=
  match r with
  | .relative c reflections =>
    let d := c.half.distribution
    if !sameContinuation d.phase.original s.settlement.phase.original || d.point.atTime != s.settlement.point.atTime ||
        d.phase.ending.formal.effectsAt.time != s.settlement.phase.ending.formal.effectsAt.time then
      gap source "Anteilsrechnung und konkrete Verfügung betreffen dieselbe Gemeinschaft und ihren rechtlichen Abrechnungszeitpunkt"
    else .all [c.half.measured,c.eligibility,
      fact source "Alle für den tatsächlich vor dieser Anordnung gebührenden Anteil erforderlichen Vorpositionen sind berücksichtigt"
        reflections,
      match c.baseEntitlement s.interest.person with
      | some value => .check "Vor Anwendung dieser Verfügung gebührt dem bezeichneten Beteiligten ein positiver Betrag" (0 < value)
      | none => gap source "Der berechtigten Person ist eine berechenbare Ausgangsquote im Anteilsbestand zugeordnet"]
  | .assessed amount =>
    if amount.pool != s.matter.continuation.continuedPool || amount.share != s.interest.share ||
        amount.owner != s.interest.person || amount.atSettlement != s.settlement.point.atTime then
      gap source "Der eigenständige Wertbefund betrifft denselben ursprünglichen Anteil und maßgeblichen Zeitpunkt"
    else .all [fact source "Der vor genau dieser Verfügung im Zeitpunkt der Auseinandersetzung rechtlich gebührende Anteil wurde nach allen einschlägigen Positionen bestimmt"
        amount.extentLegallyVerifiedBeforeThisSpecificOrder,
      if amount.extentLegallyVerifiedBeforeThisSpecificOrder == .yes then
        .check "Der vor Anwendung der Anordnung gebührende Betrag ist positiv" (0 < amount.cents)
      else gap source "Der einschlägig bezifferte Ausgangsbetrag ist festgestellt"]
  | .unknown => gap source "Der vor dieser Verfügung gebührende anfängliche Anteilswert ist für die genaue Bezifferung ermittelt"
  | .disputed => fact source "Der bei Auseinandersetzung vor der Verfügungswirkung gebührende Anteil ist streitig" .disputed

def OriginalShareValue.cents (r : OriginalShareValue) (s : ShareTarget) (source : String) : Option Rat :=
  if !(r.checked s source).established then none else
    match r with
    | .relative c _ => c.baseEntitlement s.interest.person
    | .assessed amount => some amount.cents
    | _ => none

inductive Retained where
  | fraction (ofOriginalShare : Rat)
  | fixedCents (amount : Rat)
  | unknown | disputed
  deriving Repr

structure Reduction where
  target : ShareTarget
  original : OriginalShareValue
  retained : Retained

def Reduction.withinHalf (r : Reduction) : Guard :=
  match r.retained with
  | .fraction fraction => .check "Der verbleibende Anteil liegt zwischen der Hälfte und dem unveränderten Ausgangsanteil"
      (mkRat 1 2 ≤ fraction && fraction < 1)
  | .fixedCents keep => .all [r.original.checked r.target reductionSource,
    (match r.original.cents r.target reductionSource with
     | some baseline => .check "Der verbleibende Betrag ist kleiner als der ursprüngliche Betrag und erreicht mindestens dessen Hälfte"
       (baseline * mkRat 1 2 ≤ keep && keep < baseline)
     | none => gap reductionSource "Die Mindestgrenze einer betragsmäßigen Kürzung kann erst mit bestimmtem Ausgangsanteil geprüft werden")]
  | .unknown => gap reductionSource "Die in der Verfügung maßgebliche Herabsetzungsquote oder der verbleibende Betrag ist rechtlich bestimmt"
  | .disputed => fact reductionSource "Das Ausmaß der konkret verfügten Herabsetzung ist streitig" .disputed

def Reduction.applies (r : Reduction) : Guard := .all [r.target.scope .reduceShare reductionSource,r.withinHalf]

def Reduction.allowedFormOfReduction (r : Reduction) : Guard := .all [
  r.target.identifiedOrder .reduceShare reductionSource,r.withinHalf]

def Reduction.retainedCents (r : Reduction) : Option Rat := do
  if !(r.applies.established) then none else
    let baseline ← r.original.cents r.target reductionSource
    match r.retained with
    | .fraction f => some (baseline * f)
    | .fixedCents amount => some amount
    | _ => none

def Reduction.removedCents (r : Reduction) : Option Rat := do
  let original ← r.original.cents r.target reductionSource
  let keep ← r.retainedCents
  pure (original - keep)

def Reduction.rules (r : Reduction) : List (Branch String) :=
  let date := r.target.settlement.phase.ending.formal.effectsAt.time
  let label := r.target.interest.person ++ " / " ++ r.target.interest.share
  [emit "gewaehlte-verfuegung-erhaelt-den-gesetzlichen-mindestanteil" label
     "Die für diesen Anteil gewählte Herabsetzung hält die gesetzliche Grenze ein. Die spätere Zuordnung zum Recht des beteiligten Abkömmlings wird eigenständig geprüft."
     [reductionSource,requiredSource] r.allowedFormOfReduction r.target.matter.death.died.time,
   emit "konkrete-herabsetzung-erhaelt-mindestens-die-haelfte" label
     "Die wirksame Herabsetzung des konkreten Anteils erhält dem davon betroffenen Abkömmling mindestens die gesetzlich genannte Hälfte."
     [reductionSource,requiredSource] r.applies date,
   emit "verbleibender-anteil-nach-gesetzlich-zulaessiger-herabsetzung" label
     (r.retainedCents.elim "Der konkrete verbleibende und entzogene Wert setzt den originären Anteilswert voraus."
       (fun remaining => s!"Dem Abkömmling verbleiben {remaining} Cent. Der entzogene Wert beträgt {r.removedCents.getD 0} Cent."))
     [reductionSource] (.all [r.applies,r.original.checked r.target reductionSource]) date]

private def sameCompulsoryFile (s : ShareTarget) (m : CompulsoryShareDeprivation.Matter)
    (w : CompulsoryShareDeprivation.Disposition) (source : String) : Guard :=
  let c := s.matter.clause.will
  let d := s.matter.death
  if w.document != c.document || w.clause != c.clause || w.testator != c.maker || w.executed.name != c.execution.name ||
      w.executed.atTime != c.execution.atTime || m.claimant.estate.id != c.probateCase || m.claimant.estate.estate != d.estateId ||
      m.claimant.estate.decedent != d.whoDied || m.claimant.estate.asOf != d.assessedAt ||
      d.died.time != some m.opening.atTime || m.claimant.beneficiary.id != s.interest.person then
    gap source "Der entsprechende Pflichtteilsbefund gehört zu genau diesem Abkömmling, Erbfall und der konkret bezeichneten Klausel"
  else match m.claimant.relation with
    | .descendant .. => .top
    | .unknown => gap source "Rechtliche Abstammung im ausdrücklich herangezogenen Pflichtteilsverhältnis ist geprüft"
    | .disputed => fact source "Abstammung im konkret betroffenen Pflichtteilsverhältnis ist streitig" .disputed
    | _ => .bottom

inductive DeprivedExtent where
  | whole
  | fixedPart (cents : Rat) (thisExtentLegallyAllowedAsPartialDeprivation : Evidence)
  | unknown | disputed
  deriving Repr

structure Deprivation where
  target : ShareTarget
  original : OriginalShareValue
  file : CompulsoryShareForgiveness.Review
  extent : DeprivedExtent
  groundIndependentlyLegallyEstablished : Evidence := .unknown

def Deprivation.concreteGround (r : Deprivation) : Guard :=
  let f := r.file.claimed
  .all [sameCompulsoryFile r.target f.matter f.disposition deprivationSource,
    f.ground.materiallyAvailable f.matter,f.statement.sufficient f.disposition f.matter f.ground,
    (match r.file.file with
     | .noForgiveness checked => checked.applies f.ground f.matter
     | .forgiveness _ => if r.file.forgivenessOfThisGround.established then .bottom
       else gap deprivationSource "Der Entziehungsgrund ist unter Berücksichtigung einer möglichen rechtlich erheblichen Verzeihung geprüft"
     | .unknown => gap deprivationSource "Die Befugnis zur Pflichtteilsentziehung besteht auch nach Prüfung einer möglichen Verzeihung"
     | .disputed => fact deprivationSource "Der Fortbestand dieses Entziehungsgrundes ist in der Akte streitig" .disputed),
    .any [fact correspondingSource "Der konkret angegebene Sachgrund ist unabhängig von einer Geltendmachung rechtlich festgestellt"
       r.groundIndependentlyLegallyEstablished,f.reliesOnEstablishedGround]]

def Deprivation.extentFits (r : Deprivation) : Guard :=
  match r.extent with
  | .whole => .top
  | .fixedPart amount assessed => .all [
    fact deprivationSource "Der exakt bezeichnete Teilbetrag kann nach rechtlicher Beurteilung in diesem Umfang entzogen werden" assessed,
    r.original.checked r.target deprivationSource,
    match r.original.cents r.target deprivationSource with
    | some all => .check "Der konkret entzogene positive Teilwert übersteigt den ursprünglichen Anteil nicht" (0 < amount && amount ≤ all)
    | none => gap deprivationSource "Für die Prüfung eines abzubuchenden Teilwerts ist der Ausgangsanteil beziffert"]
  | .unknown => gap deprivationSource "Der rechtlich angeordnete Umfang der Entziehung ist bestimmt"
  | .disputed => fact deprivationSource "Der Umfang der in der konkreten Verfügung angeordneten Entziehung ist streitig" .disputed

def Deprivation.applies (r : Deprivation) : Guard := .all [r.target.scope .depriveShare deprivationSource,r.concreteGround,r.extentFits]

def Deprivation.removedCents (r : Deprivation) : Option Rat :=
  if !r.applies.established then none else
    match r.extent with
    | .whole => r.original.cents r.target deprivationSource
    | .fixedPart amount _ => some amount
    | _ => none

def Deprivation.rules (r : Deprivation) : List (Branch String) :=
  let date := r.target.settlement.phase.ending.formal.effectsAt.time
  let s := r.target.interest.person ++ " / " ++ r.target.interest.share
  let f := r.file.claimed
  [emit "konkret-berechtigte-pflichtteilsentziehung-traegt-anteilsentziehung" s
     (r.removedCents.elim "Der konkrete gesetzliche Entziehungsgrund und der angeordnete Umfang sind für diesen Anteil geprüft."
       (fun amount => s!"Die geprüfte Verfügung entzieht {amount} Cent aus genau diesem Anteilsrecht."))
     [deprivationSource,correspondingSource] r.applies date,
   emit "geltendmachender-traegt-beweislast-fuer-diesen-grund" s
     "Wer den konkret angeführten Entziehungsgrund geltend macht, trägt nach der Verweisung die Beweislast."
     [correspondingSource] (.all [sameCompulsoryFile r.target f.matter f.disposition correspondingSource,
       f.proof.elim (gap correspondingSource "Wer den konkret bezeichneten Grund geltend macht, ist ermittelt")
         (·.applies f.disposition f.matter f.ground.conduct.event.name)]) (f.proof.map (·.asserted.atTime))]

inductive ProtectedParticipation where
  | uponEntry (heldAtOriginalOpening : Evidence)
  | uponLaterLegallyBoundEvent (acquired : Event) (heldAtThisEvent : Evidence)
      (protectiveOrderAppliesToThisLaterEvent : Evidence) (afterEntryWithinSameTick : Evidence)
  | unknown | disputed

structure Protection where
  target : ShareTarget
  file : CompulsoryShareProtection.Review
  groundOtherwiseLegallyEstablished : Evidence := .unknown
  historicalParticipation : ProtectedParticipation := .unknown

def Protection.participationAtStart (r : Protection) : Guard :=
  let c := r.target.matter.continuation
  let interest := r.target.interest
  match r.historicalParticipation with
  | .uponEntry held =>
    match c.review.death.died.time with
    | some begun =>
      ({interest with heldThisShareAtTime := held}).qualified c begun limitationSource
    | none => gap limitationSource "Der konkret geschützte Anteil und sein ursprünglich maßgeblicher Erwerbszeitpunkt sind zugeordnet"
  | .uponLaterLegallyBoundEvent gained held applies after => .all [
    c.acquisition gained after true limitationSource,
    fact limitationSource "Die bezeichnete Schutzanordnung erfasst dieses Anteilsrecht auch bei dem konkret zugeordneten späteren Erwerbsereignis" applies,
    match gained.time with
    | some entry => ({interest with heldThisShareAtTime := held}).qualified c entry limitationSource
    | none => gap limitationSource "Historischer Anteilserwerb und konkreter Beginn der Schutzwirkung sind bestimmt"]
  | .unknown => gap limitationSource "Die Anteilsberechtigung des geschützten Abkömmlings zum Beginn der konkret geprüften Schutzwirkung ist festgestellt"
  | .disputed => fact limitationSource "Der historische Erwerb des konkret geschützten Anteils ist streitig" .disputed

/-- Die entsprechende Testamentsform wird durch die nach § 1516 geprüfte konkrete Verfügung bereitgestellt. -/
def Protection.asCorrespondingFile (r : Protection) : CompulsoryShareProtection.Review :=
  let w := r.file.disposition
  let form := r.target.matter.route.formAndConsent r.target.matter.clause r.target.matter.death
  let checked := if form.established then Evidence.yes else if form.established false then .no
    else if form.gaps.any (·.evidence == .disputed) then .disputed else .unknown
  let verifiedForm := CompulsoryShareDeprivation.Form.anotherTestamentaryForm
    "Form der konkret geprüften Anteilsbeschränkung" w.document w.testator w.executed.name w.executed.atTime checked
  {r.file with disposition.form := verifiedForm}

def Protection.ground (r : Protection) : Guard :=
  let f := r.asCorrespondingFile
  .all [r.target.identifiedOrder .restrictShare limitationSource,
    r.participationAtStart,
    sameCompulsoryFile r.target f.matter f.disposition limitationSource,
    f.atOpening,
    .any [fact limitationSource "Der rechtzeitig angegebene Gefährdungsgrund ist unabhängig von einer Geltendmachung rechtlich festgestellt"
      r.groundOtherwiseLegallyEstablished,
      f.proof.elim (gap limitationSource "Der zu diesem Schutzgrund beweisbelastete Beteiligte hat den ihm zugeordneten Nachweis erbracht")
        (·.establishedFor f.disposition f.matter f.risk.cause)]]

def Protection.transferApplies (r : Protection) : Guard :=
  let f := r.asCorrespondingFile
  .all [r.ground,
    (match f.transfer with
     | some plan => .all [f.transferRule plan,
       .check "Die Anordnung der Nacherbfolge oder des Nachvermächtnisses bezieht sich auf den konkreten Anteil"
         (plan.property.subject == r.target.interest.share)]
     | none => gap limitationSource "Eine Nacherbfolge oder ein Nachvermächtnis gerade wegen dieses Anteils ist angeordnet")]

def Protection.annualRight (r : Protection) : Guard :=
  let f := r.asCorrespondingFile
  .all [r.ground,
    (match f.management with
     | some plan => .all [f.annualRight plan,
       .check "Das verwaltete Vermögen ist das gegenständlich bezeichnete konkrete Anteilsrecht"
         (plan.property.subject == r.target.interest.share)]
     | none => gap limitationSource "Eine lebenszeitige Testamentsvollstreckung ist gerade für diesen Anteil angeordnet")]

def Protection.startTime (r : Protection) : Option Tick :=
  match r.historicalParticipation with
  | .uponEntry _ => r.target.matter.death.died.time
  | .uponLaterLegallyBoundEvent gained .. => gained.time
  | .unknown | .disputed => none

def Protection.successors (r : Protection) (s : CompulsoryShareProtection.SuccessorMatter) : Option (List IntestateSuccession.Share) :=
  if r.transferApplies.established && r.startTime.any (· < s.laterDeath.atTime) then
    r.asCorrespondingFile.successors s
  else none

def Protection.annualAmount (r : Protection) (a : CompulsoryShareProtection.AnnualAccount)
    (later : Option CompulsoryShareProtection.SuccessorMatter := none) : Option Rat :=
  if r.annualRight.established && r.startTime.any (· ≤ a.fromTime) then r.asCorrespondingFile.amountFor a later else none

def Protection.rules (r : Protection) (successors : Option CompulsoryShareProtection.SuccessorMatter := none)
    (annual : Option CompulsoryShareProtection.AnnualAccount := none) : List (Branch String) :=
  let subject := r.target.interest.person ++ " / " ++ r.target.interest.share
  let d := r.target.matter.death
  let f := r.asCorrespondingFile
  let transfer := match f.transfer with
    | some p => p.mode.source
    | none => CompulsoryShareProtection.successorSource
  let finalYear := annual.bind fun a => r.annualAmount a successors
  let actualHeirs := successors.bind r.successors
  [emit "gefaehrdeter-anteil-unterliegt-entsprechender-schutzanordnung" subject
     "Eine auf fortbestehender erheblicher Gefährdung beruhende Beschränkung des konkreten Anteils ist gesetzlich geprüft."
     [limitationSource,CompulsoryShareProtection.riskSource,CompulsoryShareProtection.correspondingSource] r.ground d.died.time,
   emit "entsprechender-uebergang-auf-gesetzliche-erben-des-abkoemmlings" subject
     (actualHeirs.elim "Der Anteil geht bei belegter wirksamer Anordnung mit dem Tod des Abkömmlings im entsprechenden Umfang an seine gesetzlichen Erben."
       (fun heirs => s!"Die nach dem späteren Tod ermittelten Personen und Quoten sind {repr heirs}."))
     [limitationSource,transfer] r.transferApplies d.died.time,
   emit "verwaltung-auf-lebenszeit-mit-recht-auf-jaehrlichen-reinertrag" subject
     (finalYear.elim "Der konkrete Anteil unterliegt der angeordneten lebenszeitigen Verwaltung. Dem Abkömmling gebührt der jährliche Reinertrag."
       (fun amount => s!"Der ermittelte Jahresreinertrag für den Abkömmling beträgt {amount} in der belegten Währung."))
     [limitationSource,CompulsoryShareProtection.administrationSource,CompulsoryShareProtection.returnSource]
     r.annualRight d.died.time]

inductive RemovedBy where
  | reduction (actual : Reduction)
  | deprivation (actual : Deprivation)

def RemovedBy.target : RemovedBy → ShareTarget
  | .reduction r => r.target
  | .deprivation r => r.target

def RemovedBy.act : RemovedBy → Guard
  | .reduction r => r.applies
  | .deprivation r => r.applies

def RemovedBy.amount : RemovedBy → Option Rat
  | .reduction r => r.removedCents
  | .deprivation r => r.removedCents

def RemovedBy.source : RemovedBy → String
  | .reduction _ => reductionSource
  | .deprivation _ => deprivationSource

structure GiftFromRemovedShare where
  matter : TestamentaryMatter
  earlier : RemovedBy
  sourceClause : ClauseKey
  recipient : String
  recipientIsThirdPersonForThisAssignment : Evidence := .unknown
  actualAssignedCents : Rat
  extentInThisClauseIsLegallyEstablished : Evidence := .unknown

def GiftFromRemovedShare.bound (r : GiftFromRemovedShare) : Guard :=
  let t := r.earlier.target
  let w := r.matter.clause.will
  if r.sourceClause != t.matter.clause.key || !sameContinuation r.matter.continuation t.matter.continuation then
    gap giftSource "Die Zuwendung ist an den konkret wirksam entzogenen Anteil derselben Gütergemeinschaft gebunden"
  else .all [r.matter.clauseEffective giftSource,r.earlier.act,
    .check "Die konkret bezogene Zuwendung stammt vom verfügenden Ehegatten und betrifft den benannten Dritten"
      (w.maker == t.matter.clause.will.maker && r.recipient != t.interest.person && r.recipient != w.maker &&
        r.matter.clause.kind == .transferDeprivedAmount && r.matter.clause.subject == r.recipient),
    fact giftSource "Die konkret bezeichnete begünstigte Person ist für diese Zuweisung Dritter" r.recipientIsThirdPersonForThisAssignment,
    fact giftSource "Diese Klausel wendet dem konkret bezeichneten Dritten genau den bezeichneten Betrag zu"
      r.extentInThisClauseIsLegallyEstablished]

def GiftFromRemovedShare.applies (r : GiftFromRemovedShare) : Guard := .all [r.bound,
  match r.earlier.amount with
  | some amount => .check "Der positive zugewandte Betrag liegt höchstens beim wirksam entzogenen Wert"
      (0 < r.actualAssignedCents && r.actualAssignedCents ≤ amount)
  | none => gap giftSource "Eine Bezifferung des tatsächlich entzogenen Betrags ist für die Prüfung der Zuwendung erforderlich"]

def GiftFromRemovedShare.rule (r : GiftFromRemovedShare) : Branch String :=
  emit "drittem-kann-nur-tatsaechlich-entzogener-betrag-zugewandt-werden" r.recipient
    (s!"Die Zuwendung von {r.actualAssignedCents} Cent liegt einzeln innerhalb des tatsächlich entzogenen Betrags. Die gemeinsame Deckung mehrerer Zuwendungen wird anhand aller zugeordneten Klauseln geprüft.")
    [giftSource,r.earlier.source,requiredSource] r.applies r.earlier.target.settlement.phase.ending.formal.effectsAt.time

structure GiftLedger where
  origin : RemovedBy
  rows : List GiftFromRemovedShare
  completeForThisPreciselyIdentifiedRemovedShare : Evidence := .unknown

def GiftLedger.sameBasis (r : GiftLedger) (g : GiftFromRemovedShare) : Guard :=
  if g.sourceClause != r.origin.target.matter.clause.key ||
      !sameContinuation g.earlier.target.matter.continuation r.origin.target.matter.continuation then
    gap giftSource "Die Buchung gehört zu derselben einzelnen Ausgangsklausel und fortgesetzten Masse"
  else match r.origin.amount,g.earlier.amount with
  | some actual,some recorded =>
    if actual == recorded then .top
    else fact giftSource "Dieselbe Ausgangsklausel wird in den Zuwendungsakten mit unterschiedlichen Entziehungsbeträgen geführt" .disputed
  | _,_ => gap giftSource "Der nachgewiesene Ausgangsbetrag der genau bezeichneten Entziehung ist in allen Buchungen zugeordnet"

private def GiftLedger.group (r : GiftLedger) (key : ClauseKey) : List GiftFromRemovedShare :=
  r.rows.filter (·.matter.clause.key == key)

private def GiftLedger.keys (r : GiftLedger) : List ClauseKey := (r.rows.map (·.matter.clause.key)).eraseDups

private def GiftLedger.consistentEntry (r : GiftLedger) (key : ClauseKey) : Guard :=
  let rows := r.group key
  let yesRows := rows.filter (·.applies.established)
  let distinct := (yesRows.map (·.actualAssignedCents)).eraseDups
  if distinct.length > 1 || (!yesRows.isEmpty && rows.any (·.applies.established false)) then
    fact giftSource "Für dieselbe konkret zugeordnete Zuwendungsklausel liegen inhaltlich gegenläufige Buchungen vor" .disputed
  else .all (rows.map fun row => .all [r.sameBasis row,.any [row.applies,.deny row.applies]])

def GiftLedger.totalClaims (r : GiftLedger) : Rat :=
  r.keys.foldl (fun total key =>
    let line := (r.group key).find? (·.applies.established)
    total + (line.map (·.actualAssignedCents)).getD 0) 0

def GiftLedger.covered (r : GiftLedger) : Guard :=
  let checked := Guard.all [r.origin.act,
    fact giftSource "Die zusammenhängenden Zuwendungen aus genau diesem entzogenen Betrag sind vollständig festgestellt"
      r.completeForThisPreciselyIdentifiedRemovedShare,
    .all (r.keys.map r.consistentEntry)]
  .all [checked,
    match r.origin.amount with
    | some budget => if !checked.established then gap giftSource "Die Höhe aller zugleich wirksamen Zuwendungen steht fest"
      else if r.totalClaims ≤ budget then .top
      else fact giftSource s!"Die bezeichneten Zuwendungen beanspruchen zusammen {r.totalClaims} Cent aus den tatsächlich entzogenen {budget} Cent. Die Aufteilung oder der rechtliche Vorrang bleibt streitig" .disputed
    | none => gap giftSource "Der zur gemeinsamen Deckung der Zuwendungen verfügbare Entziehungsbetrag ist bestimmt"]

def GiftLedger.allocationFor (r : GiftLedger) (g : GiftFromRemovedShare) : Guard := .all [r.covered,r.sameBasis g,g.applies,
  if r.rows.any (fun row => row.matter.clause.key == g.matter.clause.key && row.recipient == g.recipient &&
      row.actualAssignedCents == g.actualAssignedCents) then .top
  else gap giftSource "Die konkrete Zuwendung ist in genau diesem gemeinsam geprüften Zuwendungstopf enthalten"]

def GiftLedger.rule (r : GiftLedger) (g : GiftFromRemovedShare) : Branch String :=
  emit "konkrete-zuwendung-in-der-gemeinsamen-deckung-abgesichert" g.recipient
    "Die Zuwendung hält die Grenze des entzogenen Betrags zusammen mit den weiteren daraus verfügten Zuwendungen ein."
    [giftSource,r.origin.source] (r.allocationFor g) r.origin.target.settlement.phase.ending.formal.effectsAt.time

end GermanLegalLean.BGB.ContinuedCommunityShareOrders
