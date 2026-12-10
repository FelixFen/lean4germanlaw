import GermanLegalLean.Statutes.BGB.PostDivorceCare

namespace GermanLegalLean.BGB.PostDivorceNeed

open FamilySupport
open PostDivorceCare (ClaimKey Review Child)
open KinshipAndParentage (Event)

abbrev needSource := "bgb.1577.1.1.support-excluded-to-extent-of-own-income-and-assets"
abbrev protectionSource := "bgb.1577.2.1.income-not-credited-to-extent-full-maintenance-not-provided"
abbrev excessSource := "bgb.1577.2.2.credit-excess-income-to-extent-equitable"
abbrev principalSource := "bgb.1577.3.1.excuse-capital-realization-if-uneconomic-or-unfair"
abbrev lostSource := "bgb.1577.4.1.no-maintenance-after-loss-of-capital-expected-to-provide-sustainable-maintenance"
abbrev childSource := "bgb.1577.4.2.exception-when-childcare-prevents-employment-at-asset-loss"

structure AmountContext where
  subject : ClaimKey
  atTime : Tick
  deriving BEq, Repr

def AmountContext.equalsCase (c : AmountContext) (r : Review) : Bool :=
  c.subject == r.key && c.atTime == r.claimedAt

def trueOrOpen : Evidence → Evidence
  | .no => .unknown
  | e => e

structure PaymentCover where
  context : AmountContext
  fullCents : Nat
  performedCents : Nat
  applicableFullMaintenanceDeterminedUnder1578And1578b : Evidence := .unknown
  performanceInThisPeriodLegallyQuantified : Evidence := .unknown
  deriving Repr

def PaymentCover.measured (p : PaymentCover) (r : Review) : Guard :=
  if !p.context.equalsCase r then gap protectionSource "Vollunterhalt und Erfüllung betreffen dieselbe Unterhaltsbeziehung und den geprüften Zeitraum"
  else .all [
    fact protectionSource "Der volle Unterhalt ist unter Berücksichtigung der §§ 1578 und 1578b für genau diesen Zeitraum rechtlich beziffert"
      (trueOrOpen p.applicableFullMaintenanceDeterminedUnder1578And1578b),
    fact protectionSource "Tatsächlich geleisteter Unterhalt für diesen Zeitraum ist der Höhe nach rechtlich festgestellt"
      (trueOrOpen p.performanceInThisPeriodLegallyQuantified)]

structure ExcessEquity where
  context : AmountContext
  incomeOrigin : String
  relevantTotalEarningsCents : Nat
  fullMaintenanceCents : Nat
  equitableCreditCents : Nat
  comparisonLegallyQuantified : Evidence := .unknown
  bothEconomicRelationshipsConsidered : Evidence := .unknown
  extentEquitableUnderTheseCircumstances : Evidence := .unknown
  deriving Repr

inductive IncomeTreatment where
  | ordinarilyCredited (legallyThisPartIsOrdinarilyCredited : Evidence)
  | uncreditedWhilePayorHasNotProvidedFull (cover : PaymentCover) (thisSliceIsSubjectTo1577_2_1 : Evidence)
  | excess (distribution : ExcessEquity) (thisSliceIsSubjectTo1577_2_2 : Evidence)
  | unknown | disputed
  deriving Repr

structure IncomeSlice where
  context : AmountContext
  position : String
  origin : String
  cents : Nat
  availableAsIncomeForThisPeriodAndPortion : Evidence := .unknown
  treatment : IncomeTreatment := .unknown
  deriving Repr

def IncomeSlice.scope (i : IncomeSlice) (r : Review) (source : String) : Guard :=
  if !i.context.equalsCase r then gap source "Einkünfte sind für denselben Unterhaltsteil des geschiedenen Ehegatten im betrachteten Zeitraum festgestellt"
  else .all [r.scope source,
    .check "Die Einkommensquelle und ihr konkret untersuchter abgrenzbarer Teilbetrag sind bezeichnet"
      (!i.position.isEmpty && !i.origin.isEmpty),
    fact source "Der bezifferte Teilbetrag ist dem Ehegatten als Einkommen in diesem Zeitraum rechtlich zugewiesen"
      i.availableAsIncomeForThisPeriodAndPortion]

def IncomeSlice.protected (i : IncomeSlice) (r : Review) (cover : PaymentCover) (qualifies : Evidence) : Guard := .all [
  i.scope r protectionSource,cover.measured r,
  fact protectionSource "Gerade dieser Teil der Einkünfte fällt unter die auf fehlende Unterhaltsleistung bezogene Nichtanrechnung"
    qualifies,
  if (cover.measured r).established then .all [
    .check "Der volle Unterhalt wird im konkret geschuldeten Zeitraum nicht erreicht" (cover.performedCents < cover.fullCents),
    .check "Der nicht anrechenbare Teil bleibt in der Höhe innerhalb des nachweislich nicht erfüllten Unterhalts"
      (i.cents ≤ cover.fullCents - cover.performedCents)]
  else gap protectionSource "Die fehlende Erfüllung des konkret geschuldeten vollen Unterhalts ist beziffert"]

def IncomeSlice.equitableExcess (i : IncomeSlice) (r : Review) (e : ExcessEquity) (qualifies : Evidence) : Guard :=
  if !e.context.equalsCase r || e.incomeOrigin != i.origin then
    gap excessSource "Der Einkommensüberschuss und die Billigkeitsbeurteilung betreffen genau diese Einkommensquelle und Unterhaltsfrage"
  else .all [i.scope r excessSource,
    fact excessSource "Der konkret bezeichnete Teil ist für die Billigkeitsprüfung nach Absatz 2 Satz 2 rechtlich einschlägig" qualifies,
    fact excessSource "Relevante Gesamteinkünfte aus der Quelle und voller Unterhalt sind für die konkrete Vergleichsrechnung belegt"
      (trueOrOpen e.comparisonLegallyQuantified),
    (if e.comparisonLegallyQuantified == .yes then .all [
      .check "Die konkret herangezogenen Einkünfte übersteigen den bezifferten vollen Unterhalt" (e.fullMaintenanceCents < e.relevantTotalEarningsCents),
      .check "Dieser Einkünfteanteil liegt innerhalb des rechtsbezogen bestimmten Überschusses"
        (i.cents ≤ e.relevantTotalEarningsCents - e.fullMaintenanceCents)]
     else gap excessSource "Der von § 1577 Absatz 2 Satz 2 erfasste Überschuss ist der Höhe nach belegt"),
    fact excessSource "Die wirtschaftlichen Verhältnisse beider Ehegatten wurden berücksichtigt" e.bothEconomicRelationshipsConsidered,
    fact excessSource "Die Anrechnung gerade dieses Betrags aus dem Teil der überschießenden Einkünfte ist konkret als billig bestimmt"
      e.extentEquitableUnderTheseCircumstances,
    if i.cents < e.equitableCreditCents then
      fact excessSource "Der ausgewiesene billige Anrechnungsbetrag übersteigt den bezeichneten Teil des Einkommens" .disputed
    else .top]

def IncomeSlice.assess (i : IncomeSlice) (r : Review) : Guard × Nat :=
  match i.treatment with
  | .ordinarilyCredited assessed => ( .all [i.scope r needSource,
      fact needSource "Gerade dieser Betrag ist nach der konkret geprüften Regelung für den eigenen Unterhalt anrechenbar" assessed],i.cents)
  | .uncreditedWhilePayorHasNotProvidedFull cover assessed => (i.protected r cover assessed,0)
  | .excess equity assessed => (i.equitableExcess r equity assessed,equity.equitableCreditCents)
  | .unknown => (gap needSource "Die rechtliche Zuordnung des konkreten Einkünfteanteils zu den Anrechnungsregeln ist bestimmt",0)
  | .disputed => (fact needSource "Die Anrechenbarkeit desselben Einkünfteanteils ist streitig" .disputed,0)

def IncomeSlice.credited (i : IncomeSlice) (r : Review) : Option Nat :=
  let (g,n) := i.assess r
  if g.established then some n else none

def IncomeSlice.rules (i : IncomeSlice) (r : Review) : List (Branch String) :=
  let name := i.position
  let when := some r.claimedAt
  let (guard,value) := i.assess r
  match i.treatment with
  | .uncreditedWhilePayorHasNotProvidedFull .. =>
    [emit "post-divorce-income-slice-protected-because-full-maintenance-not-performed" name
      s!"Der Einkommensteil von {i.cents} Cent bleibt wegen der bezeichneten fehlenden Unterhaltsleistung außer Ansatz."
      [protectionSource] guard when]
  | .excess .. =>
    [emit "post-divorce-equitable-credit-of-excess-income-slice" name
      s!"Die konkrete Billigkeitsprüfung rechnet {value} Cent dieses überschießenden Einkommens an."
      [excessSource] guard when]
  | _ =>
    [emit "post-divorce-own-income-slice-classified-for-maintenance" name
      s!"Für die Bedürftigkeitsprüfung sind {value} Cent aus diesem konkret bezeichneten Einkommensteil anrechenbar."
      [needSource] guard when]

inductive AssetHolding where
  | currentlyAvailable (legallyUsableForCurrentSupport : Evidence)
  | requiresRealization
    (exactValueAvailableUponRealizationLegallyConfirmed : Evidence)
    (realizationWouldBeUneconomic : Evidence)
    (economicRelationshipOfBothSpousesExamined : Evidence)
    (realizationWouldBeInequitable : Evidence)
  | notAvailable (legallyUnavailableOrNoncreditable : Evidence)
  | unknown | disputed
  deriving Repr

structure AssetSlice where
  context : AmountContext
  position : String
  asset : String
  actualPrincipalOfClaimingSpouse : Evidence := .unknown
  availableCents : Nat
  holding : AssetHolding := .unknown
  deriving Repr

def AssetSlice.scope (a : AssetSlice) (r : Review) : Guard :=
  if !a.context.equalsCase r then gap principalSource "Vermögensstamm und Inhaber sind für genau diesen Unterhaltsteil und Zeitraum belegt"
  else .all [r.scope principalSource,
    .check "Vermögensgegenstand und die betroffene Vermögensposition sind konkret bezeichnet" (!a.position.isEmpty && !a.asset.isEmpty),
    fact principalSource "Der bezeichnete Wert ist in diesem Umfang tatsächlich Vermögensstamm des Berechtigten" a.actualPrincipalOfClaimingSpouse]

def AssetSlice.excused (a : AssetSlice) (r : Review) : Guard := .all [a.scope r,
  match a.holding with
  | .requiresRealization _ uneconomic weighed unfair => .any [
    fact principalSource "Die konkrete Verwertung dieses Vermögensstamms wäre unwirtschaftlich" uneconomic,
    .all [fact principalSource "Die wirtschaftlichen Verhältnisse beider Ehegatten sind berücksichtigt" weighed,
      fact principalSource "Die konkret beurteilte Verwertung dieses Vermögensstamms wäre unbillig" unfair]]
  | .currentlyAvailable .yes => .bottom
  | .disputed => fact principalSource "Erforderlichkeit und Wirtschaftlichkeit der Verwertung sind streitig" .disputed
  | _ => gap principalSource "Verwertungsbedarf und rechtliche Entbehrlichkeit der konkret vorgesehenen Verwertung sind geprüft"]

def AssetSlice.accounted (a : AssetSlice) (r : Review) : Guard × Nat :=
  if (a.excused r).established then (a.excused r,0)
  else
    let assessed := match a.holding with
      | .currentlyAvailable qualified =>
        (fact needSource "Die Vermögensmittel sind für diesen Unterhaltsteil aktuell rechtlich verfügbar" qualified,a.availableCents)
      | .requiresRealization positive .. =>
        ( .all [.deny (a.excused r),
          fact needSource "Der bei zumutbarer Verwertung rechtlich zur Verfügung stehende Betrag ist ermittelt" positive],a.availableCents)
      | .notAvailable negative =>
        (fact needSource "Die bezeichneten Vermögensmittel sind für den konkreten Unterhaltsteil rechtlich nicht verfügbar" negative,0)
      | .unknown => (gap needSource "Einsatzbarkeit dieser konkret zugeordneten Position des Vermögensstamms",0)
      | .disputed => (fact needSource "Einsatzbarkeit desselben Teils des Vermögensstamms ist streitig" .disputed,0)
    (.all [a.scope r,assessed.1],assessed.2)

def AssetSlice.credited (a : AssetSlice) (r : Review) : Option Nat :=
  let (test,num) := a.accounted r
  if test.established then some num else none

def AssetSlice.rules (a : AssetSlice) (r : Review) : List (Branch String) :=
  let (test,num) := a.accounted r
  [emit "post-divorce-asset-principal-need-not-be-realized" a.position
      "Die Verwertung des bezeichneten Vermögensstamms ist im geprüften Umfang wegen Unwirtschaftlichkeit oder Unbilligkeit nicht erforderlich."
      [principalSource] (a.excused r) (some r.claimedAt),
   emit "post-divorce-accounted-available-asset-principal" a.position
      s!"Die bezeichnete Vermögensposition wird bei der Bedürftigkeitsprüfung mit {num} Cent berücksichtigt."
      [needSource,principalSource] test (some r.claimedAt)]

inductive Resource where
  | income (part : IncomeSlice)
  | asset (part : AssetSlice)
  deriving Repr

inductive ResourcePosition where
  | income (origin : String) (portion : String)
  | asset (asset : String) (portion : String)
  deriving BEq, DecidableEq, Repr

def ResourcePosition.label : ResourcePosition → String
  | .income origin portion => s!"{portion} aus {origin}"
  | .asset property portion => s!"{portion} des Vermögensgegenstands {property}"

def Resource.id : Resource → ResourcePosition
  | .income i => .income i.origin i.position
  | .asset a => .asset a.asset a.position

def Resource.accounting : Resource → Review → Guard × Nat
  | .income i => i.assess
  | .asset a => a.accounted

inductive IncomePool where
  | unpaidMaintenance
  | surplusForOrigin (origin : String)
  deriving BEq, Repr

def IncomePool.source : IncomePool → String
  | .unpaidMaintenance => protectionSource
  | .surplusForOrigin _ => excessSource

structure PoolSlice where
  pool : IncomePool
  position : ResourcePosition
  cents : Nat
  fullMaintenance : Nat
  comparedAmount : Nat
  applied : Bool
  deriving BEq, Repr

def Resource.poolSlice (e : Resource) (r : Review) : Option PoolSlice :=
  match e with
  | .income i =>
    if !i.context.equalsCase r then none
    else match i.treatment with
      | .uncreditedWhilePayorHasNotProvidedFull cover .yes =>
        if (cover.measured r).established then
          some ⟨.unpaidMaintenance,e.id,i.cents,cover.fullCents,cover.performedCents,(i.assess r).1.established⟩
        else none
      | .excess surplus .yes =>
        if surplus.context.equalsCase r && surplus.incomeOrigin == i.origin && surplus.comparisonLegallyQuantified == .yes then
          some ⟨.surplusForOrigin i.origin,e.id,i.cents,surplus.fullMaintenanceCents,surplus.relevantTotalEarningsCents,(i.assess r).1.established⟩
        else none
      | _ => none
  | .asset _ => none

def PoolSlice.limit (a : PoolSlice) : Nat :=
  match a.pool with
  | .unpaidMaintenance => a.fullMaintenance - a.comparedAmount
  | .surplusForOrigin _ => a.comparedAmount - a.fullMaintenance

structure Ledger where
  context : AmountContext
  fullMaintenanceCents : Nat
  fullLegallyAssessed : Evidence := .unknown
  positions : List Resource := []
  supportGroundUnderOneOfTheEnumeratedSections : Evidence := .unknown
  confirmedDistinctPartAmountsDoNotOverlap : Evidence := .unknown
  allResourcesAndApplicableAdjustmentsReviewed : Evidence := .unknown
  deriving Repr

def Ledger.positionIds (l : Ledger) : List ResourcePosition := (l.positions.map Resource.id).eraseDups

def Ledger.poolSlices (l : Ledger) (r : Review) : List PoolSlice :=
  (l.positions.filterMap (·.poolSlice r)).eraseDups

def Ledger.poolCheck (l : Ledger) (r : Review) (pool : IncomePool) : Guard :=
  let portions := l.poolSlices r
  let items := portions.filter (·.pool == pool)
  let allocated := items.filter (·.applied)
  match items with
  | [] => .top
  | first :: _ =>
    let source := pool.source
    if portions.any (·.fullMaintenance != first.fullMaintenance) ||
        (l.fullLegallyAssessed == .yes && l.fullMaintenanceCents != first.fullMaintenance) ||
        items.any (·.comparedAmount != first.comparedAmount) then
      fact source "Gegenläufige bestätigte Vergleichswerte betreffen dieselbe Einkommensanrechnung im konkreten Zeitraum" .disputed
    else if !(allocated.map (·.position)).Nodup then
      fact source "Dieselbe Einkommensposition wurde mit widersprüchlichen Beträgen in die gemeinsame Grenze eingestellt" .disputed
    else
      let aggregate := (allocated.map (·.cents)).sum
      if first.limit < aggregate then
        fact source s!"Die zugeordneten Einkommensteile von insgesamt {aggregate} Cent übersteigen die gemeinsame Grenze von {first.limit} Cent" .disputed
      else .check s!"Die zugeordneten Einkommensteile von {aggregate} Cent liegen innerhalb der gemeinsamen Grenze von {first.limit} Cent" true

def Ledger.forPosition (l : Ledger) (r : Review) (id : ResourcePosition) : Guard × Nat :=
  let data := (l.positions.filter (·.id == id)).map (·.accounting r)
  let supported := (data.filterMap fun (g,n) => if g.established then some n else none).eraseDups
  let pools := ((l.poolSlices r).filter (·.position == id)).map (·.pool) |>.eraseDups
  let conditions := .all (pools.map (l.poolCheck r))
  if data.any (fun (g,_) => g.gaps.any (·.evidence == .disputed)) then
    (fact needSource ("Die Anrechenbarkeit dieser Position ist streitig. " ++ id.label) .disputed,0)
  else match supported with
  | [amount] =>
    (.all [conditions,.any ((data.filter (fun (g,n) => g.established && n == amount)).map (·.1))],amount)
  | [] => (gap needSource ("Die Anrechnung für die konkret identifizierte Position bleibt offen. " ++ id.label),0)
  | _ => (fact needSource ("Zwei verschiedene Anrechnungswerte betreffen dieselbe Position. " ++ id.label) .disputed,0)

def Ledger.knownCredit (l : Ledger) (r : Review) : Nat :=
  (l.positionIds.map fun id => let (g,n) := l.forPosition r id; if g.established then n else 0).sum

def Ledger.confirmedSources (l : Ledger) (r : Review) : Guard :=
  .all ((l.positionIds.map (fun id => (l.forPosition r id).1)).filter (·.established))

def Ledger.completelyMeasured (l : Ledger) (r : Review) : Guard := .all [
  fact needSource "Alle für diesen Teil erheblichen Einkommens- und Vermögenspositionen sind vollständig geprüft"
    (trueOrOpen l.allResourcesAndApplicableAdjustmentsReviewed),
  .all (l.positionIds.map fun id => (l.forPosition r id).1)]

def Ledger.scope (l : Ledger) (r : Review) : Guard :=
  if !l.context.equalsCase r then gap needSource "Unterhaltsbedarf und Eigenmittel sind für genau denselben Teil und Zeitraum bestimmt"
  else .all [r.scope needSource,
    fact needSource "Das konkrete Begehren betrifft einen in § 1577 Absatz 1 aufgeführten gesetzlichen Unterhaltstatbestand"
      l.supportGroundUnderOneOfTheEnumeratedSections,
    fact needSource "Der für diesen Teil maßgebliche Bedarf ist rechtlich beziffert" (trueOrOpen l.fullLegallyAssessed),
    fact needSource "Die eigens bezeichneten Einkommens- und Vermögensteile überlappen sich bei der Betragsanrechnung nicht"
      (trueOrOpen l.confirmedDistinctPartAmountsDoNotOverlap)]

def Ledger.ableToSupportSelf (l : Ledger) (r : Review) : Guard :=
  let base := l.scope r
  let measured := l.knownCredit r
  let positive := l.fullMaintenanceCents ≤ measured
  if !base.established then base
  else if positive then
    if r.notAbleToSupportSelfInThisPortion == .yes || r.notAbleToSupportSelfInThisPortion == .disputed then
      fact needSource "Die bestätigte Deckung widerspricht dem eigenständig behaupteten Mangel an Selbstversorgung" .disputed
    else .all [base,l.confirmedSources r,
      .check s!"Die konkret bestätigten {measured} Cent decken den Lebensbedarf von {l.fullMaintenanceCents} Cent" true]
  else if (l.completelyMeasured r).established then
    if r.notAbleToSupportSelfInThisPortion == .no || r.notAbleToSupportSelfInThisPortion == .disputed then
      fact needSource "Die vollständige Rechnung widerspricht der eingegebenen Deckungsbeurteilung" .disputed
    else .all [base,l.completelyMeasured r,
      .check s!"Die vollständig bestätigten {measured} Cent decken den Lebensbedarf von {l.fullMaintenanceCents} Cent" false]
  else .all [base,l.completelyMeasured r]

def Ledger.residualCents (l : Ledger) (r : Review) : Option Nat :=
  if (l.ableToSupportSelf r).established then some 0
  else if (l.ableToSupportSelf r).established false && (l.scope r).established && (l.completelyMeasured r).established then
    some (l.fullMaintenanceCents - l.knownCredit r)
  else none

def Ledger.rules (l : Ledger) (r : Review) : List (Branch String) :=
  let k := r.key.portion
  let result := match l.residualCents r with
    | some cents => s!"Nach den bestätigten Einkünften und Vermögenswerten verbleiben {cents} Cent ungedeckter Unterhalt."
    | none => "Ein ungedeckter Teil des Unterhalts ist in der geprüften Höhe berechenbar."
  [emit "post-divorce-own-resources-cover-maintenance" k
    "Der Berechtigte kann sich im betrachteten Umfang selbst unterhalten. Insoweit ist der gesetzliche Unterhalt wegen der vorhandenen Eigenmittel ausgeschlossen."
    [needSource,protectionSource,excessSource,principalSource] (l.ableToSupportSelf r) (some r.claimedAt),
   emit "post-divorce-own-resource-shortfall" k result
     [needSource,protectionSource,excessSource,principalSource] (.all [l.scope r,.deny (l.ableToSupportSelf r)]) (some r.claimedAt)] ++
  (((l.poolSlices r).map (·.pool)).eraseDups).map fun pool =>
    let place := match pool with
      | .unpaidMaintenance => "Nicht geleisteter Vollunterhalt"
      | .surplusForOrigin origin => "Überschüssige Einkünfte aus " ++ origin
    emit "post-divorce-income-parts-respect-the-joint-limit" place
      "Die zugeordneten Einkommensteile bleiben innerhalb der für sie gemeinsam beanspruchten Anrechnungsgrenze."
      [pool.source] (.all [r.scope pool.source,l.poolCheck r pool]) (some r.claimedAt)

structure CareAtLoss where
  child : Child
  situationAt : Tick
  employmentNotToBeExpectedBecauseOfCareForThisChild : Evidence := .unknown
  deriving Repr

structure LossOfExpectedAssets where
  subject : ClaimKey
  asset : String
  divorceEffectAt : Tick
  lost : Event
  previouslyExpectedToEnsureMaintenanceSustainably : Evidence := .unknown
  evidenceActuallyLostSameSourceOfSupport : Evidence := .unknown
  lossAfterDivorceWithinSameTick : Evidence := .unknown
  care : List CareAtLoss := []
  allRemainingCareExceptionsLegallyReviewed : Evidence := .unknown
  deriving Repr

def LossOfExpectedAssets.history (a : LossOfExpectedAssets) (r : Review) : Guard :=
  if a.subject != r.key || r.ruling.legallyEffectiveFinality.time != some a.divorceEffectAt then
    gap lostSource "Vermögensprognose bei Scheidung, späterer Wegfall und Unterhaltsbegehren gehören zur selben Sache"
  else .all [r.scope lostSource,
    .check "Der damals als Unterhaltssicherung berücksichtigte Vermögensbestand ist bezeichnet" !a.asset.isEmpty,
    a.lost.byCutoff lostSource "Der bezeichnete Vermögensbestand ist tatsächlich weggefallen" r.claimedAt,
    fact lostSource "Bei Rechtskraft der Scheidung war für den untersuchten Umfang der Unterhalt voraussichtlich nachhaltig aus diesem Vermögen gesichert"
      a.previouslyExpectedToEnsureMaintenanceSustainably,
    fact lostSource "Der tatsächlich eingetretene Vermögenswegfall betrifft genau die damals als nachhaltig eingeschätzte Grundlage"
      a.evidenceActuallyLostSameSourceOfSupport,
    match a.lost.time with
    | some t =>
      if t == a.divorceEffectAt then
        fact lostSource "Der Vermögenswegfall folgte innerhalb derselben Zeitmarke auf die Rechtskraft der Scheidung"
          a.lossAfterDivorceWithinSameTick
      else .check "Der Wegfall des Vermögens liegt nach Rechtskraft der Scheidung" (a.divorceEffectAt < t)
    | none => gap lostSource "Das konkrete Vermögensereignis ist zeitlich zugeordnet"]

def LossOfExpectedAssets.exceptionFor (a : LossOfExpectedAssets) (r : Review) (c : CareAtLoss) : Guard :=
  if a.lost.time != some c.situationAt then
    gap childSource "Betreuung und Erwerbserwartung sind exakt zum Zeitpunkt dieses Vermögenswegfalls geprüft"
  else .all [
    c.child.inCase r c.situationAt childSource,
    fact childSource "Gerade die Pflege oder Erziehung dieses gemeinschaftlichen Kindes macht die Erwerbstätigkeit bei Vermögenswegfall rechtlich nicht erwartbar"
      c.employmentNotToBeExpectedBecauseOfCareForThisChild]

def LossOfExpectedAssets.assessChild (a : LossOfExpectedAssets) (r : Review) (item : CareAtLoss) : Guard :=
  let related := a.care.filter fun c => c.child.child == item.child.child &&
    c.child.subject == item.child.subject && c.situationAt == item.situationAt
  let guards := related.map (a.exceptionFor r)
  if guards.any (·.established) && guards.any (·.established false) then
    fact childSource "Gegenläufige Betreuungstatbestände betreffen dasselbe Kind zum konkreten Vermögenswegfall" .disputed
  else a.exceptionFor r item

def LossOfExpectedAssets.childException (a : LossOfExpectedAssets) (r : Review) : Guard :=
  match a.lost.time with
  | some t =>
    let relevant := a.care.filter fun c => c.situationAt == t && c.child.subject == r.key
    .any ((relevant.map (a.assessChild r)) ++
      [fact childSource "Weitere einschlägige Betreuungsumstände beim konkreten Wegfall können noch vorliegen"
        (absentEvidence a.allRemainingCareExceptionsLegallyReviewed)])
  | none => gap childSource "Die Prüfung der Betreuungslage ist dem Zeitpunkt des tatsächlichen Vermögenswegfalls zugeordnet"

def LossOfExpectedAssets.excludes (a : LossOfExpectedAssets) (r : Review) : Guard :=
  .all [a.history r,.deny (a.childException r)]

def LossOfExpectedAssets.rules (a : LossOfExpectedAssets) (r : Review) : List (Branch String) :=
  [emit "post-divorce-support-excluded-after-loss-of-previously-sustaining-assets" a.asset
      "Der konkrete spätere Vermögenswegfall führt beim bezeichneten Unterhaltsteil zum gesetzlichen Anspruchsausschluss."
      [lostSource,childSource] (a.excludes r) a.lost.time,
   emit "post-divorce-childcare-exception-to-loss-of-expected-assets" a.asset
      "Die beim Vermögenswegfall konkret bestehende Betreuungslage verhindert den besonderen Anspruchsausschluss wegen Vermögenswegfalls."
      [lostSource,childSource] (.all [a.history r,a.childException r]) a.lost.time]

end GermanLegalLean.BGB.PostDivorceNeed
