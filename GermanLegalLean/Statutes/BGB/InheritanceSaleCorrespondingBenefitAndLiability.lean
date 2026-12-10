import GermanLegalLean.Statutes.BGB.InheritanceSaleCorrespondingEffects

namespace GermanLegalLean.BGB.InheritanceSaleCorrespondingBenefitAndLiability

open CompulsoryShareBasics (fact gap)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat)
open InheritanceSaleAgreement
open InheritanceSaleDelivery
open InheritanceSaleInternalAccounts (Transfer)
open InheritanceSaleCorrespondingEffects (EffectKey)

abbrev TransferEffectReview := InheritanceSaleCorrespondingEffects.Basis

abbrev advantagesSource := "bgb.2385.1.1.corresponding-allocation-of-estate-advantage"
abbrev retainedSource := "bgb.2385.1.1.corresponding-presumption-for-retained-later-share-or-family-item"
abbrev replacementSource := "bgb.2385.1.1.corresponding-replacement-and-exclusions-for-prior-depletion"
abbrev defectsSource := "bgb.2385.1.1.corresponding-title-and-quality-warranty"
abbrev relationsSource := "bgb.2385.1.1.corresponding-continuation-and-restoration-of-merged-relations"

def report (b : TransferEffectReview) (id subject text : String) (sources : List String) (proof : Guard)
    (effectAt : Option Tick) : Branch String :=
  ⟨"2385-corresponding-" ++ id,b.source :: sources,b.subject ++ " · " ++ subject,text,proof,
    if proof.established then effectAt else none⟩

def differentConfirmedTimes (a b : Occurrence) : Bool :=
  a.name == b.name && !a.name.isEmpty && a.established == .yes && b.established == .yes && a.atTime != b.atTime

structure EarlierBenefit where
  transfer : EffectKey
  portion : String
  eventId : String
  aroseAt : Tick
  previousDeed : String
  acquiredAt : Tick
  passedWithTheVerifiedEarlierContractInThisExtent : Evidence := .unknown
  deriving Repr

def EarlierBenefit.proven (x : EarlierBenefit) (b : TransferEffectReview) (v : Benefit) (s : String) : Guard :=
  match b.context.review.contract.title with
  | .acquiredUnderEarlierAgreement prior deed _ =>
    if x.transfer != b.key || x.portion != v.affectedPortion || x.eventId != v.event.name ||
        x.aroseAt != v.event.atTime || x.previousDeed != deed || x.acquiredAt != prior.atTime then
      gap s "Beleg betrifft Übergang genau dieses Vorteils durch die für den jetzigen Veräußerer maßgebliche frühere Vereinbarung"
    else fact s "Genau dieser bereits entstandene Vorteil ging durch den früheren Vertrag in diesem Umfang auf den jetzigen Veräußerer über"
      x.passedWithTheVerifiedEarlierContractInThisExtent
  | _ => gap s "Ein gesonderter vertraglicher Vorerwerb des Vorteils ist nicht eingeordnet"

def advantageChain (b : TransferEffectReview) (v : Benefit) (earlier : Option EarlierBenefit) : Guard :=
  match b.context.review.contract.title with
  | .acquiredUnderEarlierAgreement acquisition _ _ =>
    if differentConfirmedTimes acquisition v.event then
      fact advantagesSource "Vorerwerb und Vorteil tragen dieselbe bestätigte Ereigniskennung mit verschiedenen Zeitpunkten" .disputed
    else if acquisition.atTime < v.event.atTime then .top
    else earlier.elim
      (gap advantagesSource "Übergang des bereits oder gleichzeitig entstandenen Vorteils im Umfang des früheren Nachlasserwerbs")
      (fun review => review.proven b v advantagesSource)
  | _ => .top

structure ConcurrentCoheir where
  transfer : EffectKey
  advantage : String
  debtor : String
  equalizationGround : String
  eventId : String
  atTime : Tick
  inheritedPortion : String
  inheritedFraction : Rat
  inheritanceTitle : Title
  dutyBelongsToTheSeparatelyInheritedShareAndBenefitsTheSoldShare : Evidence := .unknown

def ConcurrentCoheir.qualified (c : ConcurrentCoheir) (b : TransferEffectReview) (v : Benefit)
    (coheir ground : String) : Guard :=
  let a := b.context.review.contract
  let s := InheritanceSaleAgreement.equalizationBenefitSource
  if c.transfer != b.key || c.advantage != v.affectedPortion || c.debtor != coheir || coheir != a.seller ||
      c.equalizationGround != ground || c.eventId != v.event.name || c.atTime != v.event.atTime then
    gap s "Gleichzeitige eigene Miterbenstellung ist diesem Vorteil, dieser Ausgleichung und diesem veräußerten Anteil zuzuordnen"
  else
    let own := c.inheritanceTitle.inheritedAt a.estate coheir (.shareInTheEstate c.inheritedFraction) s
    .all [
      .check "Der getrennt geerbte Anteil ist benannt und als konkreter Anteil der Erbschaft bestimmt"
        (!c.inheritedPortion.isEmpty && 0 < c.inheritedFraction && c.inheritedFraction < 1),
      own,
      (match a.subject.quota with
       | some sold =>
         if c.inheritedFraction + sold ≤ 1 then .top
         else if own.established && c.dutyBelongsToTheSeparatelyInheritedShareAndBenefitsTheSoldShare == .yes then
           fact s "Der angeblich getrennte eigene Erbteil und der veräußerte Anteil überschreiten zusammen den ganzen Nachlass" .disputed
         else gap s "Getrenntheit und Umfang der beiden Nachlassanteile müssen geklärt werden"
       | none => gap s "Der veräußerte Anteil ist für die getrennte Zuordnung bestimmt"),
      fact s "Die festgestellte Ausgleichungspflicht betrifft den separat selbst geerbten Anteil und kommt gerade dem konkret weitergegebenen Anteil zugute"
        c.dutyBelongsToTheSeparatelyInheritedShareAndBenefitsTheSoldShare]

def concurrentPosition (b : TransferEffectReview) (v : Benefit) (proof : Option ConcurrentCoheir) : Guard :=
  match v.kind with
  | .coheirEqualization coheir ground _ =>
    if coheir != b.key.agreement.seller then .top
    else proof.elim (gap equalizationBenefitSource
      "Eigene Miterbenstellung des Veräußerers in einem vom weitergegebenen Ausschnitt verschiedenen Anteil")
      (fun recorded => recorded.qualified b v coheir ground)
  | _ => .top

def advantageOwed (b : TransferEffectReview) (v : Benefit) (earlier : Option EarlierBenefit := none)
    (concurrent : Option ConcurrentCoheir := none) : Guard := .all [
  b.applies .estateAdvantage,
  v.withinTransfer b.context.review.contract b.context.event (concurrentPosition b v concurrent),
  advantageChain b v earlier]

def advantageFinding (b : TransferEffectReview) (v : Benefit) (earlier : Option EarlierBenefit := none)
    (concurrent : Option ConcurrentCoheir := none) : Branch String :=
  report b "specified-estate-advantage" v.affectedPortion
    "Der nachgewiesene Vorteil aus dem konkreten Wegfall oder der Ausgleichung gebührt dem Erwerber im bezeichneten Umfang."
    [advantagesSource,v.kind.source] (advantageOwed b v earlier concurrent) (some (max b.key.effectiveAt v.event.atTime))

def retainedPart (b : TransferEffectReview) (p : Part) : Guard := .all [
  b.applies .retainedPart,p.withinTransfer b.context.review.contract b.context.event,p.remainingDoubt,
  (match p.basis,p.occurred with
   | .laterSubsequentSuccession ..,some event | .laterCoheirLapse ..,some event =>
     b.context.agreementAlias event retainedSource "Der spätere Anfall trägt dieselbe Kennung wie Erwerb oder Vertragsereignis"
   | _,_ => .top)]

def retainedFinding (b : TransferEffectReview) (p : Part) : Branch String :=
  let effectAt := match p.basis with
    | .laterSubsequentSuccession .. | .laterCoheirLapse .. => p.occurred.map (·.atTime)
    | _ => some b.key.effectiveAt
  report b "presumptively-retained-part" p.assetOrLaterShare
    "Der konkret bezeichnete Ausschnitt ist im belegten Auslegungszweifel von dieser Nachlassveräußerung ausgenommen."
    [retainedSource,p.basis.source] (retainedPart b p) effectAt

structure EarlierDepletionPosition where
  transfer : EffectKey
  depletion : DepletionKey
  earlierDeed : String
  acquiredAt : Tick
  earlierLegalGround : String
  independentLegalPositionWithWhichTransferorWasAffectedInThisExtent : Evidence := .unknown
  deriving Repr

def EarlierDepletionPosition.proven (x : EarlierDepletionPosition) (b : TransferEffectReview) (d : Depletion) (s : String) : Guard :=
  match b.context.review.contract.title with
  | .acquiredUnderEarlierAgreement e deed _ =>
    if x.transfer != b.key || x.depletion != d.key || x.earlierDeed != deed || x.acquiredAt != e.atTime ||
        x.earlierLegalGround.isEmpty then
      gap s "Der eigenständige Rechtsgrund betrifft diesen Ausschnitt und den tatsächlichen älteren Erwerb"
    else fact s ("Der Veräußerer war aus diesem eigenständigen rechtlichen Grund schon bei der Vermögensveränderung in genau dieser Position: " ++ x.earlierLegalGround)
      x.independentLegalPositionWithWhichTransferorWasAffectedInThisExtent
  | _ => gap s "Ein eigenständiger vorvertraglicher Erwerbsumfang ist zu prüfen"

def relevantDepletion (b : TransferEffectReview) (d : Depletion) (prior : Option EarlierDepletionPosition) : Guard :=
  let s := d.kind.legalSource
  .all [
    b.context.agreementAlias d.happened s "Vertragsereignis und Verlust tragen dieselbe Kennung",
    match b.context.review.contract.title with
    | .acquiredUnderEarlierAgreement e _ _ =>
      if e.atTime < d.happened.atTime then .top
      else prior.elim (gap s "Auswirkung der Vermögensveränderung aus der Zeit vor oder bei eigenem Erwerb auf diese Veräußererposition")
        (fun linked => linked.proven b d s)
    | _ => .top]

def specificReplacementBasis (b : TransferEffectReview) (e : Replacement) (prior : Option EarlierDepletionPosition) : Guard :=
  .all [b.applies .replacement,
    .deny b.assessment.gift,
    e.loss.specialBeforeEffect b.context.review b.context.event,
    relevantDepletion b e.loss prior]

def replacementOwed (b : TransferEffectReview) (e : Replacement) (prior : Option EarlierDepletionPosition := none) : Guard := .all [
  specificReplacementBasis b e prior,
  .deny (e.awareness.knownAt e.loss b.context.review b.context.event),
  e.positiveValue b.context.review]

def replacementAmount (b : TransferEffectReview) (e : Replacement) (prior : Option EarlierDepletionPosition := none) : Option Money :=
  if (replacementOwed b e prior).established then e.valuation.bind (·.amount e.loss) else none

def replacementExcludedByAwareness (b : TransferEffectReview) (e : Replacement)
    (prior : Option EarlierDepletionPosition := none) : Guard := .all [
  specificReplacementBasis b e prior,e.awareness.knownAt e.loss b.context.review b.context.event]

def residualLossExclusion (b : TransferEffectReview) (d : Depletion) (prior : Option EarlierDepletionPosition := none) : Guard :=
  .all [b.applies .replacement,d.otherBeforeEffect b.context.review b.context.event,relevantDepletion b d prior]

def replacementFindings (b : TransferEffectReview) (e : Replacement) (prior : Option EarlierDepletionPosition := none) : List (Branch String) :=
  let subject := e.loss.parcel.asset ++ " · " ++ e.loss.parcel.extent
  let moment := some b.key.effectiveAt
  let result := (replacementAmount b e prior).elim
    "Der Wert des bezeichneten vor der Veräußerung verbrauchten oder unentgeltlich weggegebenen Gegenstands beziehungsweise die Wertminderung wird geprüft."
    (fun total => "Der konkret ermittelte Wertersatz beträgt " ++ total.text ++ ".")
  [report b "payment-for-specific-depletion" subject result [replacementSource,e.loss.kind.legalSource]
    (replacementOwed b e prior) moment,
   report b "knowledge-excludes-payment" subject
     "Die am maßgeblichen Ereignis belegte Kenntnis dieses Erwerbers schließt den Ersatz nach § 2375 Abs. 1 aus."
     [replacementSource,awareSource] (replacementExcludedByAwareness b e prior) moment,
   report b "no-payment-for-proved-residual-loss" subject
     "Für diese andere bereits erfasste Verschlechterung, den Untergang oder einen anderen Herausgabeausfall besteht nach § 2375 Abs. 2 kein Ersatz."
     [replacementSource,otherLossSource] (residualLossExclusion b e.loss prior) moment,
   InheritanceSaleAnalogies.GiftLoss.finding e.loss b.assessment]

structure WarrantyPartScope where
  transfer : EffectKey
  scope : AssetKey
  part : Part
  denotesExactlyTheDefectivePositionInThisExtent : Evidence := .unknown
  deriving Repr

def retainedAgainstWarranty (b : TransferEffectReview) (d : QualityDefect)
    (part : Option WarrantyPartScope) : Guard :=
  part.elim .top fun q =>
    let p := q.part
    if q.transfer != b.key || q.scope != d.review.affected || p.contract != q.scope.sale ||
        p.assetOrLaterShare != q.scope.asset then .top
    else
      let chosen := if p.interpretation matches .explicitlyExcluded then
        b.applies .retainedPart
      else retainedPart b p
      let outside := .all [chosen,
        fact qualitySource "Ermittelte Vertragsausnahme und Sachmangel betreffen genau denselben Gegenstand und Umfang"
          q.denotesExactlyTheDefectivePositionInThisExtent]
      if outside.established && d.includedInTheSaleAfterConsideringSection2373 == .yes then
        fact qualitySource "Derselbe Gegenstand ist ausdrücklich vom Vertrag erfasst und zugleich nach § 2373 ausgenommen" .disputed
      else .deny outside

def qualityBasis (b : TransferEffectReview) (m : QualityDefect) (p : Option WarrantyPartScope := none) : Guard :=
  .all [b.applies .defectWarranty,m.withinTransfer b.context.review b.context.event,retainedAgainstWarranty b m p]

def qualityFindings (b : TransferEffectReview) (m : QualityDefect) (p : Option WarrantyPartScope := none) : List (Branch String) :=
  let r := b.context.review
  let subject := m.review.affected.asset ++ " · " ++ m.review.affected.extent ++ " · " ++ m.review.fault
  let base := qualityBasis b m p
  let liability := m.exceptionPath r false
  let guaranteed := m.exceptionPath r true
  let time := some b.key.effectiveAt
  [report b "no-ordinary-quality-warranty" subject
    "Für den genau bezeichneten Sachmangel greift ohne Garantie und ohne Arglist die allgemeine Beschränkung der Sachmängelhaftung."
    [defectsSource,qualitySource] (.all [base,.deny liability,.deny guaranteed]) time,
   report b "quality-warranty-for-concealed-defect" subject
    "Die für diesen konkreten Sachmangel festgestellte Arglist eröffnet die Ausnahme von der Beschränkung."
    [defectsSource,fraudSource] (.all [base,liability]) time,
   report b "quality-warranty-under-specific-guarantee" subject
    "Für den haftungsrechtlich erfassten Sachmangel greift die genau zugeordnete Beschaffenheitsgarantie."
    [defectsSource,guaranteeSource] (.all [base,guaranteed]) time]

def applicableTitle (b : TransferEffectReview) : Guard :=
  let a := b.context.review.contract
  match a.title with
  | .acquiredUnderEarlierAgreement .. => a.previouslyAcquired legalSource
  | _ => a.vestedInheritance legalSource

def limitedTitleWarranty (b : TransferEffectReview) (d : LegalDefect) : Guard := .all [
  b.applies .defectWarranty,.deny b.assessment.gift,
  d.withinTransfer b.context.review b.context.event (applicableTitle b)]

def titleFindings (b : TransferEffectReview) (d : LegalDefect) : List (Branch String) :=
  [report b "limited-title-warranty" d.scope
    "Der überprüfte Rechtsmangel fällt in die entsprechend begrenzte Rechtsmängelhaftung dieser Veräußerung."
    [defectsSource,legalSource] (limitedTitleWarranty b d) (some b.key.effectiveAt),
   InheritanceSaleAnalogies.GiftTitleDefect.finding d b.assessment]

structure EarlierMerger where
  transfer : EffectKey
  relation : String
  property : String
  earlierTransfer : Transfer
  rightsAndBurdensRetainedThroughEarlierTransfer : Evidence := .unknown

def EarlierMerger.originalHeir (m : EarlierMerger) : String := m.earlierTransfer.review.contract.seller

def EarlierMerger.matches (m : EarlierMerger) (b : TransferEffectReview) (ex : MergedRelation) : Guard :=
  let s := relationsSource
  let a := b.context.review.contract
  let earlier := m.earlierTransfer
  let origin := earlier.review.contract
  match a.title with
  | .acquiredUnderEarlierAgreement transfer deed _ =>
    if m.transfer != b.key || m.relation != ex.relation || m.property != ex.assetOrClaim || origin.deed != deed then
      gap s "Übergangsakte zur genau bezeichneten Forderung, Belastung oder Sache im tatsächlich vorausgegangenen Vertrag"
    else .all [
      earlier.valid,
      .check "Ursprünglicher Berechtigter und heutiger Veräußerer sind durch denselben erfassten Vorerwerb verbunden"
        (origin.buyer == a.seller && origin.estate.estate == a.estate.estate &&
          origin.estate.decedent == a.estate.decedent && origin.opening.name == a.opening.name &&
          origin.opening.atTime == a.opening.atTime),
      (match origin.subject.quota,a.subject.quota with
       | some old,some new => .check "Vorerwerb deckt den jetzigen entsprechend untersuchten Nachlassausschnitt" (new ≤ old)
       | _,_ => gap s "Erfasste Anteile der tatsächlich identischen Erbschaft sind zu bestimmen"),
      (if differentConfirmedTimes earlier.event transfer then
         fact s "Vorerwerb und seine Wirksamkeit sind unter derselben Kennung mit verschiedenen Zeiten überliefert" .disputed
       else .check "Früherer rechtlich wirksamer Vertrag liegt beim oder vor seinem vollzogenen Erwerb"
         (earlier.event.atTime ≤ transfer.atTime)),
      (match origin.title with
       | .acquiredUnderEarlierAgreement .. =>
         gap s "Für einen weiteren Zwischenerwerb ist die rechtliche Verbindung zum ursprünglichen Erben zu belegen"
       | _ => origin.vestedInheritance s),
      fact s "Die Stellung für die konkrete durch Vereinigung weggefallene Rechtsbeziehung ging im beurteilten Ausschnitt tatsächlich auf den jetzigen Veräußerer über"
        m.rightsAndBurdensRetainedThroughEarlierTransfer]
  | _ => gap s "Vertraglicher Vorerwerb für die konkret bezeichnete erloschene Rechtsbeziehung"

def mergerContinuation (b : TransferEffectReview) (d : MergedRelation) (prior : Option EarlierMerger := none) : Guard :=
  let a := b.context.review.contract
  let opening := d.legalMergerOnTheConfirmedDeath
  let valid := match a.title with
    | .acquiredUnderEarlierAgreement .. =>
      prior.elim (gap relationsSource "Berechtigung aus Vorerwerb für dieses konkret infolge Erbfalls erloschene Rechtsverhältnis")
        (fun old => .all [old.matches b d,d.extinctionAtOpening b.context.review old.originalHeir])
    | _ =>
      let actual := a.vestedInheritance revivesSource
      let heir := if actual.established false && d.hadActuallyExistedUntilMergerAndTerminatedPreciselyForThisReason == .yes then
        fact revivesSource "Die behauptete Vereinigung für den Veräußerer widerspricht seiner nachgewiesenen fehlenden Erbenstellung" .disputed
      else actual
      .all [heir,d.extinctionAtOpening b.context.review a.seller]
  .all [b.applies .mergedRelation,valid,
    b.context.agreementAlias opening relationsSource "Erlöschen beim Erbfall darf nicht als späteres Erwerbs- oder Vertragsereignis wiederverwendet werden"]

def mergerRestoration (b : TransferEffectReview) (d : MergedRelation) (prior : Option EarlierMerger := none) : Guard := .all [
  mergerContinuation b d prior,
  fact restoreSource "Gerade im Verhältnis der Parteien dieser späteren Veräußerung erfordert die konkrete Rechtslage eine Wiederherstellung"
    d.separatelyNecessaryToRestoreBetweenTheseParties]

def mergerFindings (b : TransferEffectReview) (d : MergedRelation) (prior : Option EarlierMerger := none) : List (Branch String) :=
  let subject := d.relation ++ " · " ++ d.assetOrClaim
  let time := some b.key.effectiveAt
  [report b "continuing-relationship-after-merger" subject
    "Das konkret nachgewiesene beim Erbfall erloschene Verhältnis gilt zwischen den Parteien der entsprechend erfassten Veräußerung als fortbestehend."
    [relationsSource,revivesSource] (mergerContinuation b d prior) time,
   report b "required-restoration-of-merged-relationship" subject
    "Die konkret erfasste Rechtsbeziehung ist zwischen diesen Parteien im festgestellten Umfang wiederherzustellen."
    [relationsSource,restoreSource] (mergerRestoration b d prior) time]

end GermanLegalLean.BGB.InheritanceSaleCorrespondingBenefitAndLiability
