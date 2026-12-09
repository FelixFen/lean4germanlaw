import GermanLegalLean.Statutes.BGB.TestamentaryLegacyDeferredRecipient
import GermanLegalLean.Statutes.BGB.SpecialPurchaseSubjects
import GermanLegalLean.Statutes.BGB.PurchaseObligationsAndLegalDefects

namespace GermanLegalLean.BGB.TestamentaryLegacyDefects

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy ScopeKey)
open TestamentaryLegacyDeferredRecipient (AccrualBasis)
open TestamentaryLegacyObjectExtent (Interpretation)
open TestamentaryLegacyProcurement (Procurement observedThrough)
open MortgageEstablishmentAndScope (Money)
open PurchaseObligationsAndLegalDefects (LevyKind assessmentsSource publicChargesSource thirdPartySource registrySource)

abbrev sellerDutySource := "bgb.2182.1.1.seller-obligations-for-generic-legacy"
abbrev legalQualitySource := "bgb.2182.1.2.supply-free-from-legal-defects-under-section-435"
abbrev limitationSource := "bgb.2182.1.3.corresponding-section-444"
abbrev foreignSource := "bgb.2182.2.1.foreign-specific-legacy-in-doubt-subject-to-section-2170"
abbrev landExceptionSource := "bgb.2182.3.1.land-burden-liability-excluded-in-doubt"
abbrev replacementSource := "bgb.2183.1.replace-defective-generic-thing"
abbrev damagesSource := "bgb.2183.2.fraudulent-concealment-damages-instead-without-cure-period"
abbrev correspondenceSource := "bgb.2183.3.corresponding-purchase-material-defect-rules"

private abbrev deliverySource := "bgb.433.1.1.seller-delivery"
private abbrev titleSource := "bgb.433.1.1.seller-procurement-of-title"
private abbrev vesselSource := "bgb.452.1.land-sale-rules-for-registered-vessels"
private abbrev purchaseRightSource := "bgb.453.1.1.rules-for-things-apply-correspondingly"
private abbrev creationCostSource := "bgb.453.2.1.seller-pays-establishment-costs"
private abbrev transferCostSource := "bgb.453.2.1.seller-pays-transfer-costs"
private abbrev possessionSource := "bgb.453.3.1.deliver-thing-free-of-defects-when-right-confers-possession"
private abbrev clauseSource := "bgb.444.1.seller-cannot-rely-on-exclusion"
private abbrev materialSource := "bgb.434.1.1.cumulative-requirements-at-risk-transfer"
private abbrev cureCostsSource := "bgb.439.2.1.necessary-cure-costs"
private abbrev bearerSource := "bgb.2147.1.eligible-legacy-burden"

private def premise (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def missing (label : String) (refs : List String) : Guard := premise label .unknown refs
private def controversial (label : String) (refs : List String) : Guard := premise label .disputed refs

private def report (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, g, if g.established then time else none⟩

private def doubt (result : Interpretation) (refs : List String) : Guard :=
  match result with
  | .statutoryDoubt => premise "Nach konkreter Auslegung verbleibt von der Zweifelsregel erfasster Zweifel" .yes refs
  | .sameOutcome => premise "Festgestellter Wille führt im bezeichneten Umfang zur selben Folge" .yes refs
  | .differentOutcome => premise "Festgestellter Wille führt im bezeichneten Umfang zu dieser Folge" .no refs
  | .unknown => missing "Wille für die bezeichnete Pflicht oder Ausnahme ist geprüft" refs
  | .disputed => controversial "Wille für die bezeichnete Pflicht oder Ausnahme ist streitig" refs

structure MatterKey where
  scope : ScopeKey
  beneficiary : String
  bearer : String
  obligation : String
  deriving BEq, Repr

inductive SubjectKind where
  | movable | land | registeredVessel | registeredVesselUnderConstruction | right | otherObject
  | unknown | disputed
  deriving BEq, Repr

inductive Choice where
  | byKind (coversThisExtent : Evidence)
  | particularEstateSubject
  | particularSubjectOutsideEstate (procurement : Procurement) (interpretation : Interpretation)
  | unknown | disputed

structure Context where
  legacy : Legacy
  beneficiary : String
  bearer : String
  obligation : String
  selection : Choice
  kind : SubjectKind
  objectKindLegallyEstablished : Evidence := .unknown
  accrual : AccrualBasis
  burden : Option TestamentaryLegacyAllocation.Burden.Facts := none

def Context.key (c : Context) : MatterKey := ⟨c.legacy.scope.key, c.beneficiary, c.bearer, c.obligation⟩

def Context.scope (c : Context) (refs : List String) : Guard :=
  if !c.accrual.inScope c.legacy || c.accrual.person != some c.beneficiary then
    missing "Anfall und bedachte Person gehören zum bezeichneten Umfang der Zuwendung" refs
  else .all [c.legacy.guard refs, c.accrual.accrues,
    .check "Beschwerter, Bedachter und konkrete Leistung sind bezeichnet"
      (!c.bearer.isEmpty && !c.beneficiary.isEmpty && c.bearer != c.beneficiary && !c.obligation.isEmpty),
    premise "Art des bezeichneten Leistungsgegenstands ist rechtlich bestimmt" c.objectKindLegallyEstablished refs,
    match c.burden, c.accrual.time with
    | some b, some t =>
      if b.legacy.scope.key != c.key.scope || b.legacy.scope.asOf != t || b.holder != c.bearer then
        missing "Beschwerter ist für dasselbe Vermächtnis zum festgestellten Anfall bestimmt" (bearerSource :: refs)
      else b.burdened
    | _, _ => missing "Rechtsstellung des konkret Beschwerten bei Anfall" (bearerSource :: refs)]

private def Context.objectTest (c : Context) (test : SubjectKind → Bool) (label : String)
    (refs : List String) : Guard :=
  match c.kind with
  | .unknown => missing label refs
  | .disputed => controversial label refs
  | k => .check label (test k)

private def Context.thing (c : Context) (refs : List String) : Guard :=
  c.objectTest (fun k => k == .movable || k == .land || k == .registeredVessel || k == .registeredVesselUnderConstruction)
    "Der vermachte Leistungsgegenstand ist eine Sache" refs

def Context.byKind (c : Context) (refs : List String) : Guard :=
  match c.selection with
  | .byKind e => premise "Der Gegenstand ist in dieser Verfügung nur der Gattung nach bestimmt" e refs
  | .particularEstateSubject | .particularSubjectOutsideEstate .. => .bottom
  | .unknown => missing "Gattungsbestimmung oder Einzelgegenstand ist für diesen Umfang geklärt" refs
  | .disputed => controversial "Gattungsbestimmung oder Einzelgegenstand ist streitig" refs

private def Context.foreignGuard (c : Context) (p : Procurement) (r : Interpretation) : Guard :=
  let refs := [foreignSource, TestamentaryLegacyProcurement.procurementSource]
  if p.key.clause != c.key.scope || p.key.beneficiary != c.beneficiary || p.key.obliged != c.bearer ||
      p.object.item.s.asOf != c.legacy.scope.asOf then
    missing "Verschaffungsakte betrifft exakt denselben Gegenstand, dieselben Beteiligten und Bewertungszeit" refs
  else .all [p.initialDuty, doubt r refs]

def Context.foreignCorrespondence (c : Context) : Guard := .all [c.scope [foreignSource],
  match c.selection with
  | .particularSubjectOutsideEstate p r => c.foreignGuard p r
  | .byKind _ | .particularEstateSubject => .bottom
  | .unknown => missing "Bestimmter fremder Gegenstand und angeordnete Verschaffung sind geprüft" [foreignSource]
  | .disputed => controversial "Konkrete Fremdheit oder Reichweite der Verschaffungsanordnung ist streitig" [foreignSource]]

def Context.naturalPerformance (c : Context) : Guard :=
  let refs := [sellerDutySource, foreignSource]
  .all [c.scope refs,
    match c.selection with
    | .particularSubjectOutsideEstate p r => .all [c.foreignGuard p r, .deny p.mustPayValue, .deny p.dischargedByValue]
    | _ => c.byKind refs]

def Context.vesselCorrespondence (c : Context) : Guard :=
  .all [c.naturalPerformance, c.objectTest (fun k => k == .registeredVessel || k == .registeredVesselUnderConstruction)
    "Gegenstand ist ein eingetragenes Schiff oder eingetragenes Schiffsbauwerk" [vesselSource]]

def Context.sellerDelivery (c : Context) : Guard := .all [c.naturalPerformance, c.thing [deliverySource]]

def Context.titleDelivery (c : Context) : Guard := .all [c.naturalPerformance, c.thing [titleSource]]

def Context.rightsCorrespondence (c : Context) : Guard := .all [c.naturalPerformance,
  c.objectTest (fun k => k == .right || k == .otherObject) "Vermacht ist ein Recht oder sonstiger Gegenstand" [purchaseRightSource]]

structure LevyReview where
  key : MatterKey
  levy : String
  kind : LevyKind
  assessedAt : Tick
  measure : String := ""
  technicalStart : Observed := {}
  technicalStartDay : Option Nat := none
  legallyRelevantComparisonDay : Option Nat := none
  measureAndDatesLegallyMatched : Evidence := .unknown
  statutoryAllocationUnchanged : Evidence := .unknown
  unsuitableForLandRegistration : Evidence := .unknown
  vesselRuleCorresponds : Evidence := .unknown
  deriving Repr

private def LevyReview.context (r : LevyReview) (c : Context) (refs : List String) : Guard :=
  if r.key != c.key || r.assessedAt != c.legacy.scope.asOf || r.levy.isEmpty then
    missing "Abgabe gehört zur konkreten Leistung und zum rechtlich maßgeblichen Fallstand" refs
  else .all [c.naturalPerformance,
    match c.kind with
    | .land => .top
    | .registeredVessel | .registeredVesselUnderConstruction =>
      premise "Die konkret bezeichnete Grundstücksregelung ist auf den Registergegenstand entsprechend anwendbar"
        r.vesselRuleCorresponds (vesselSource :: refs)
    | .unknown => missing "Grundstück oder entsprechender Registergegenstand ist eingeordnet" refs
    | .disputed => controversial "Grundstück oder entsprechender Registergegenstand ist streitig" refs
    | _ => .bottom]

def LevyReview.assessmentBorne (r : LevyReview) (c : Context) : Guard :=
  let refs := [sellerDutySource, assessmentsSource]
  .all [r.context c refs, premise "Die konkrete Abgabe ist ein Erschließungs- oder sonstiger Anliegerbeitrag" (r.kind.inBranch true) refs,
    premise "Eine abweichende Lastenzuweisung ist für diese konkrete Abgabe ausgeschlossen" r.statutoryAllocationUnchanged refs,
    match r.technicalStartDay, r.legallyRelevantComparisonDay with
    | some actual, some limit => .all [
        .check "Die von diesem Beitrag erfasste Maßnahme ist bezeichnet" !r.measure.isEmpty,
        observedThrough r.technicalStart "Tatsächlicher bautechnischer Beginn dieser Maßnahme" c.legacy.scope.asOf refs,
        premise "Maßnahme, Beginn und der entsprechend maßgebliche Vergleichstag sind rechtlich und kalendarisch zugeordnet"
          r.measureAndDatesLegallyMatched refs,
        .check "Bautechnischer Beginn liegt spätestens am entsprechend maßgeblichen Tag" (actual ≤ limit)]
    | _, _ => missing "Bautechnischer Beginn und entsprechend maßgeblicher Tag" refs]

def LevyReview.otherPublicChargeExcluded (r : LevyReview) (c : Context) : Guard :=
  let refs := [sellerDutySource, publicChargesSource]
  .all [r.context c refs,
    premise "Die konkrete Abgabe gehört zu den sonstigen öffentlichen Abgaben oder Lasten" (r.kind.inBranch false) refs,
    premise "Diese andere öffentliche Abgabe oder Last ist zur Grundbucheintragung ungeeignet" r.unsuitableForLandRegistration refs]

inductive RightCostKind where
  | creation | transfer
  deriving BEq, Repr

structure RightCost where
  key : MatterKey
  item : String
  kind : RightCostKind
  assessedAt : Tick
  legallyAttributableExpense : Evidence := .unknown
  deriving Repr

def RightCost.borne (r : RightCost) (c : Context) : Guard :=
  let source := if r.kind == .creation then creationCostSource else transferCostSource
  let refs := [sellerDutySource, source]
  if r.key != c.key || r.assessedAt != c.legacy.scope.asOf || r.item.isEmpty then
    missing "Kosten gehören zum bezeichneten Recht, Umfang und Fallstand" refs
  else .all [c.naturalPerformance, c.objectTest (· == .right) "Leistungsgegenstand ist ein Recht" refs,
    premise "Genau diese Kosten sind der Begründung oder Übertragung des vermachten Rechts rechtlich zugeordnet"
      r.legallyAttributableExpense refs]

structure PossessionRight where
  key : MatterKey
  possessableThing : String
  assessedAt : Tick
  legalRightToPossessThisThing : Evidence := .unknown
  deriving Repr

def PossessionRight.conformingDelivery (f : PossessionRight) (c : Context) : Guard :=
  let refs := [sellerDutySource, possessionSource]
  if f.key != c.key || f.assessedAt != c.legacy.scope.asOf || f.possessableThing.isEmpty then
    missing "Besitzrecht ist derselben Zuwendung und der bezeichneten Sache zugeordnet" refs
  else .all [c.naturalPerformance, c.objectTest (· == .right) "Leistungsgegenstand ist ein Recht" refs,
    premise "Das vermachte Recht berechtigt zum Besitz gerade dieser Sache" f.legalRightToPossessThisThing refs]

inductive PrivateBurden where
  | easement | restrictedPersonalEasement | realCharge | other | unresolved | disputed
  deriving BEq, Repr

inductive RegisterKind where
  | landRegister | vesselRegister | unknown | disputed
  deriving BEq, Repr

structure RegistryReview where
  kind : RegisterKind
  register : String
  registeredObject : String
  recorded : Evidence := .unknown
  materiallyExists : Evidence := .unknown
  legallyCorrespondsForVessel : Evidence := .unknown
  deriving Repr

inductive RightEvidence where
  | adverseThirdParty (party : String) (exercisableAgainstBeneficiary assumed : Evidence) (kind : PrivateBurden)
  | registration (entry : RegistryReview)
  | unknown | disputed
  deriving Repr

structure RightReview where
  key : MatterKey
  suppliedObject : String
  right : String
  reference : Tick
  legallyMaterialTime : Evidence := .unknown
  evidence : RightEvidence := .unknown
  selectedConcreteObjectBelongsToGenericPerformance : Evidence := .unknown
  deriving Repr

private def RightReview.bound (r : RightReview) (c : Context) : Bool :=
  r.key == c.key && !r.right.isEmpty && !r.suppliedObject.isEmpty &&
    c.accrual.time.any (· ≤ r.reference) && r.reference ≤ c.legacy.scope.asOf

def RightReview.objectAssigned (r : RightReview) (c : Context) (refs : List String) : Guard :=
  if r.suppliedObject == c.legacy.scope.benefit then .top
  else match c.selection with
    | .byKind _ =>
      let e := r.selectedConcreteObjectBelongsToGenericPerformance
      if e == .yes then premise "Die bezeichnete Einzelsache ist dieser Gattungsleistung rechtlich zugeordnet" .yes refs
      else if e == .disputed then controversial "Zuordnung der Einzelsache zur Gattungsleistung ist streitig" refs
      else missing "Die bezeichnete Einzelsache muss der konkret vermachten Gattungsleistung zugeordnet sein" refs
    | _ => missing "Rechtsmangel betrifft den konkret vermachten Einzelgegenstand" refs

def RegistryReview.adverseEntry (r : RegistryReview) (object : String) (kind : SubjectKind) : Guard :=
  let refs := [registrySource]
  if r.registeredObject != object || r.register.isEmpty then
    missing "Die konkrete Eintragung ist dem einschlägigen Register und dieser Sache zugeordnet" refs
  else
    let applicable := match r.kind, kind with
      | .landRegister, .land => .top
      | .vesselRegister, .registeredVessel | .vesselRegister, .registeredVesselUnderConstruction =>
        if r.legallyCorrespondsForVessel == .yes then premise "Grundbucheintragungsregel gilt für dieses Schiffsregister entsprechend" .yes
          (vesselSource :: refs)
        else if r.legallyCorrespondsForVessel == .disputed then controversial "Entsprechende Registerqualifikation ist streitig" refs
        else missing "Entsprechende Geltung der Eintragungsregel für dieses Schiffsregister" refs
      | .disputed, _ | _, .disputed => controversial "Rechtsart des einschlägigen Registers oder des Gegenstands ist streitig" refs
      | _, _ => missing "Für die konkret vermachte Sache einschlägige Grundbuch- oder Registerstellung" refs
    if applicable.established then .all [applicable,
      premise "Das bezeichnete Recht ist im einschlägigen Register tatsächlich eingetragen" r.recorded refs,
      .deny (premise "Das bezeichnete Recht besteht materiell" r.materiallyExists refs)]
    else applicable

def RightReview.adverse (r : RightReview) (c : Context) : Guard :=
  let refs := [legalQualitySource, thirdPartySource, registrySource]
  if !r.bound c then missing "Geprüftes Recht betrifft den konkreten Leistungsgegenstand, Umfang und Bezugspunkt" refs
  else if !(r.objectAssigned c refs).established then r.objectAssigned c refs
  else .all [c.naturalPerformance, r.objectAssigned c refs,
    premise "Die Zeit des Rechtsmangels ist für die beurteilte Leistung rechtlich maßgeblich"
    r.legallyMaterialTime refs,
    match r.evidence with
    | .adverseThirdParty party exercisable assumed _ => .all [
        .check "Das konkret bezeichnete Recht steht einem Dritten zu" (!party.isEmpty && party != c.bearer && party != c.beneficiary),
        premise "Der Dritte kann genau dieses Recht gegenüber dem Bedachten geltend machen" exercisable [thirdPartySource],
        .deny (premise "Das konkrete Recht ist nach der maßgeblichen Auslegung für diese Leistung übernommen" assumed [thirdPartySource])]
    | .registration entry => entry.adverseEntry r.suppliedObject c.kind
    | .unknown => missing "Ausübbares Drittrecht oder nicht bestehendes eingetragenes Recht ist geprüft" refs
    | .disputed => controversial "Konkretes Drittrecht oder Inhalt der Grundbuchstellung ist streitig" refs]

structure BurdenDirection where
  key : MatterKey
  right : String
  reference : Tick
  targetIsThisLand : Evidence := .unknown
  interpretation : Interpretation := .unknown
  deriving Repr

def RightReview.excludedLandBurden (r : RightReview) (c : Context) (d : Option BurdenDirection) : Guard :=
  let refs := [landExceptionSource]
  if !r.bound c then missing "Haftungsausschluss bezieht sich auf dasselbe Recht und dieselbe Leistung" refs
  else if !(r.objectAssigned c refs).established then r.objectAssigned c refs
  else .all [c.scope refs, r.objectAssigned c refs, c.objectTest (· == .land) "Das vermachte Grundstück ist bezeichnet" refs,
    match r.evidence with
    | .adverseThirdParty _ exercisable _ kind =>
      match kind with
      | .easement | .restrictedPersonalEasement | .realCharge => .all [
          premise "Das bezeichnete Recht belastet dieses Grundstück" exercisable refs,
          match d with
          | some reading =>
            if reading.key != c.key || reading.right != r.right || reading.reference != r.reference then
              missing "Auslegung betrifft dieses konkrete Recht am vermachten Grundstück" refs
            else .all [premise "Die Belastung betrifft gerade das vermachte Grundstück" reading.targetIsThisLand refs,
                doubt reading.interpretation refs]
          | none => missing "Einzelfallauslegung zur Haftung für die bezeichnete Grundstücksbelastung" refs]
      | .other => .bottom
      | .unresolved => missing "Rechtsart der Grundstücksbelastung ist rechtlich bestimmt" refs
      | .disputed => controversial "Rechtsart der Grundstücksbelastung ist streitig" refs
    | .registration .. => .bottom
    | .unknown => missing "Rechtsart der Grundstücksbelastung ist rechtlich bestimmt" refs
    | .disputed => controversial "Rechtsart der Grundstücksbelastung ist streitig" refs]

def RightReview.withinDefectDuty (r : RightReview) (c : Context) (d : Option BurdenDirection) : Guard :=
  .all [r.adverse c, .deny (r.excludedLandBurden c d)]

structure Delivery where
  key : MatterKey
  act : String
  item : String
  performed : Observed := {}
  legallyAllocatedToThisPromise : Evidence := .unknown
  deriving Repr

structure MaterialDefect where
  key : MatterKey
  act : String
  item : String
  defect : String
  assessedAt : Tick
  legallyEstablishedMaterialDefect : Evidence := .unknown
  deriving Repr

def MaterialDefect.belongsToDelivery (m : MaterialDefect) (delivery : Delivery) (c : Context) : Guard :=
  let refs := [replacementSource, materialSource]
  if m.key != c.key || delivery.key != c.key || m.act != delivery.act || m.item != delivery.item || m.defect.isEmpty ||
      m.item.isEmpty || delivery.act.isEmpty || delivery.performed.time != some m.assessedAt then
    missing "Sachmangel ist rechtlich derselben geleisteten Sache und dem maßgeblichen Zeitpunkt zugeordnet" refs
  else .all [c.scope refs, c.thing refs,
    observedThrough delivery.performed "Die bezeichnete Sache ist auf das Vermächtnis geleistet worden" c.legacy.scope.asOf refs,
    premise "Diese konkrete Lieferung ist in Erfüllung gerade dieser Gattungszuwendung erfolgt"
      delivery.legallyAllocatedToThisPromise refs,
    premise "Sachmangel der geleisteten Sache ist für den rechtlich maßgeblichen Zeitpunkt festgestellt"
      m.legallyEstablishedMaterialDefect refs]

def MaterialDefect.qualified (m : MaterialDefect) (delivery : Delivery) (c : Context) : Guard :=
  .all [c.byKind [replacementSource], m.belongsToDelivery delivery c]

inductive LimitedDefect where
  | material (finding : MaterialDefect) (delivery : Delivery)
  | legal (finding : RightReview) (landDirection : Option BurdenDirection)

private def LimitedDefect.id : LimitedDefect → String
  | .material m _ => m.defect
  | .legal r _ => r.right

private def LimitedDefect.qualified (f : LimitedDefect) (c : Context) : Guard :=
  match f with
  | .material m d => m.belongsToDelivery d c
  | .legal r d => r.withinDefectDuty c d

structure ClauseReview where
  key : MatterKey
  asserted : String
  defect : String
  assessedAt : Tick
  defectsRightsLimitation : Evidence := .unknown
  fraudulentlyConcealedThisDefect : Evidence := .unknown
  guaranteedThisCondition : Evidence := .unknown
  deriving Repr

def ClauseReview.relianceBarred (r : ClauseReview) (c : Context) (defect : LimitedDefect) : Guard :=
  let refs := [limitationSource, clauseSource]
  if r.key != c.key || r.defect != defect.id || r.assessedAt != c.legacy.scope.asOf || r.asserted.isEmpty then
    missing "Berufung auf eine Beschränkung ist zu demselben Mangel und Umfang geprüft" refs
  else .all [c.naturalPerformance, defect.qualified c,
    premise "Der konkret Beschwerte beruft sich auf eine vereinbarte Beschränkung oder einen Ausschluss der Rechte wegen dieses Mangels"
      r.defectsRightsLimitation refs,
    .any [premise "Der genau bezeichnete Mangel wurde arglistig verschwiegen" r.fraudulentlyConcealedThisDefect refs,
      premise "Der Beschwerte hat gerade die betroffene Beschaffenheit garantiert" r.guaranteedThisCondition refs]]

structure Concealment where
  key : MatterKey
  defect : String
  delivery : String
  culprit : String
  occurred : Observed := {}
  concealedInBadFaith : Evidence := .unknown
  legallyTimelyWhenSameMark : Evidence := .unknown
  deriving Repr

def Concealment.establishedFor (a : Concealment) (m : MaterialDefect) (c : Context) : Guard :=
  let refs := [damagesSource]
  if a.key != c.key || a.defect != m.defect || a.delivery != m.act || a.culprit != c.bearer then
    missing "Verschweigen betrifft diesen Sachmangel, diese Leistung und den gleichen Beschwerten" refs
  else .all [observedThrough a.occurred "Tatsächliches Verschweigen des konkreten Mangels ist belegt" c.legacy.scope.asOf refs,
    (match a.occurred.occurred, a.occurred.time with
     | .yes, some atTime => if atTime == m.assessedAt then
         premise "Bei derselben Zeitmarke fällt das Verschweigen nach der rechtlichen Einordnung in den Offenlegungszeitraum"
           a.legallyTimelyWhenSameMark refs
       else .check "Verschweigen liegt vor dem maßgeblichen Zeitpunkt der Leistung" (atTime < m.assessedAt)
     | _, _ => missing "Zeitpunkt des Verschweigens für diese Leistung" refs),
    premise "Der Beschwerte hat gerade diesen Mangel arglistig verschwiegen" a.concealedInBadFaith refs]

structure RemedyFacts where
  context : Context
  delivery : Delivery
  defect : MaterialDefect
  concealment : Option Concealment := none
  clause : Option ClauseReview := none

def RemedyFacts.replacementBasis (f : RemedyFacts) : Guard := f.defect.qualified f.delivery f.context

def RemedyFacts.damagesWithoutPeriod (f : RemedyFacts) : Guard := .all [f.replacementBasis,
  match f.concealment with
  | some a => a.establishedFor f.defect f.context
  | none => missing "Arglistiges Verschweigen gerade dieses Sachmangels ist geklärt" [damagesSource]]

inductive LinkKind where
  | replacementExpenses | damagesInsteadOfPerformance | otherIdentifiedMaterialDefectRule (citation : String)
  deriving Repr

structure RemedyLink where
  key : MatterKey
  defect : String
  checkedAt : Tick
  kind : LinkKind
  correspondingConditionsEstablished : Evidence := .unknown
  deriving Repr

def RemedyLink.applies (r : RemedyLink) (f : RemedyFacts) : Guard :=
  let refs := [correspondenceSource]
  if r.key != f.context.key || r.defect != f.defect.defect || r.checkedAt != f.context.legacy.scope.asOf then
    missing "Kaufrechtsanschluss muss gerade den bezeichneten Mangel und Anspruch betreffen" refs
  else match r.kind with
    | .replacementExpenses => .all [f.replacementBasis,
        premise "Konkrete Aufwendungen sind für diese Ersatzlieferung erforderlich und rechtlich zugeordnet"
          r.correspondingConditionsEstablished [correspondenceSource, cureCostsSource]]
    | .damagesInsteadOfPerformance => .all [f.damagesWithoutPeriod,
        premise "Erforderliche weitere Gesichtspunkte des Schadensersatzanspruchs sind im konkreten Umfang belegt"
          r.correspondingConditionsEstablished refs]
    | .otherIdentifiedMaterialDefectRule citation =>
      if citation.isEmpty then missing "Konkrete entsprechende kaufrechtliche Sachmängelregel ist bezeichnet" refs
      else .all [f.replacementBasis,
        premise s!"Voraussetzungen und Umfang der entsprechenden Anwendung von {citation} sind rechtlich zugeordnet"
          r.correspondingConditionsEstablished refs]

def RemedyFacts.rules (f : RemedyFacts) (link : Option RemedyLink := none) : List (Branch String) :=
  let subject := f.context.legacy.scope.subject
  let asOf := some f.context.legacy.scope.asOf
  [report "2183-replacement-for-defectively-delivered-generic-thing" subject
     "Für die mangelhafte gelieferte Sache ist der gesetzliche Anspruch auf Ersatzlieferung eröffnet."
     [replacementSource] f.replacementBasis asOf,
   report "2183-fraud-enables-damages-instead-without-prior-deadline" subject
     "Für Schadensersatz statt Ersatzlieferung entfällt wegen des arglistig verschwiegenen Mangels die Fristsetzung."
     [damagesSource] f.damagesWithoutPeriod asOf] ++
  (f.clause.toList.map fun r => report "2182-corresponding-section-444-blocks-defect-limitation" subject
     "Der Beschwerte kann die konkrete Beschränkung der Mängelrechte nach § 444 nicht geltend machen."
     [limitationSource, clauseSource] (r.relianceBarred f.context (.material f.defect f.delivery)) asOf) ++
  (link.toList.map fun r => report "2183-corresponding-material-defect-rule" subject
    (match r.kind with
      | .replacementExpenses => "Die konkret erforderlichen Aufwendungen der Ersatzlieferung trägt der Beschwerte."
      | .damagesInsteadOfPerformance => "Für den Schadensersatz statt Leistung sind auch die bezeichneten entsprechend anwendbaren Voraussetzungen belegt."
      | .otherIdentifiedMaterialDefectRule citation => s!"Die bezeichnete Sachmängelregel {citation} gilt im belegten Umfang entsprechend.")
    (match r.kind with | .replacementExpenses => [correspondenceSource, cureCostsSource] | _ => [correspondenceSource])
    (r.applies f) asOf)

structure DutyFacts where
  context : Context
  levy : Option LevyReview := none
  rightCost : Option RightCost := none
  possession : Option PossessionRight := none
  legalDefect : Option RightReview := none
  landDirection : Option BurdenDirection := none
  legalClause : Option ClauseReview := none

def DutyFacts.rules (f : DutyFacts) : List (Branch String) :=
  let c := f.context
  let subject := c.legacy.scope.subject
  let asOf := some c.legacy.scope.asOf
  [report "2182-delivery-of-the-thing" subject "Der Beschwerte schuldet dem Bedachten die Übergabe der bezeichneten Sache."
     [sellerDutySource, deliverySource] c.sellerDelivery asOf,
   report "2182-procurement-of-title-to-the-thing" subject "Der Beschwerte schuldet dem Bedachten die Verschaffung des Eigentums."
     [sellerDutySource, titleSource] c.titleDelivery asOf,
   report "2182-corresponding-land-rules-for-registered-vessel" subject "Für den Registergegenstand sind die einschlägigen Grundstücksvorschriften entsprechend zu prüfen."
     [sellerDutySource, vesselSource] c.vesselCorrespondence asOf,
   report "2182-corresponding-rules-for-rights-and-other-objects" subject "Für das Recht oder den sonstigen Gegenstand gelten die dargestellten Regeln für Sachen entsprechend."
     [sellerDutySource, purchaseRightSource] c.rightsCorrespondence asOf,
   report "2182-duty-to-supply-free-of-legal-defects" subject "Der Beschwerte schuldet eine von Rechtsmängeln freie Leistung im bezeichneten gesetzlichen Umfang."
     [legalQualitySource] c.naturalPerformance asOf,
   report "2182-qualified-foreign-specific-legacy-under-2170" subject
     "Für den bestimmten fremden Gegenstand gilt der bezeichnete Haftungsmaßstab im Umfang der nach § 2170 geschuldeten Verschaffung."
     [foreignSource] c.foreignCorrespondence asOf] ++
  (f.levy.toList.flatMap fun r => [report "2182-corresponding-development-assessment" subject
      "Der Beschwerte trägt den geprüften Erschließungs- oder Anliegerbeitrag."
      [sellerDutySource, assessmentsSource] (r.assessmentBorne c) asOf,
    report "2182-corresponding-liability-exclusion-for-other-public-charge" subject
      "Die gesetzliche Haftung für die Freiheit von der bezeichneten sonstigen öffentlichen Last ist im geprüften Ausschnitt ausgeschlossen."
      [sellerDutySource, publicChargesSource] (r.otherPublicChargeExcluded c) asOf]) ++
  (f.rightCost.toList.map fun r => report "2182-corresponding-right-creation-or-transfer-cost" subject
    "Der Beschwerte trägt die konkret zugeordneten Kosten der Begründung oder Übertragung des Rechts."
    [sellerDutySource, if r.kind == .creation then creationCostSource else transferCostSource] (r.borne c) asOf) ++
  (f.possession.toList.map fun r => report "2182-corresponding-delivery-where-right-confers-possession" subject
    "Der Beschwerte muss die vom Besitzrecht erfasste Sache frei von Sach- und Rechtsmängeln übergeben."
    [sellerDutySource, possessionSource] (r.conformingDelivery c) asOf) ++
  (f.legalDefect.toList.flatMap fun r => [report "2182-legal-defect-within-supply-duty" subject
      s!"Das bezeichnete Recht {r.right} trägt den Rechtsmangel im geprüften Haftungsumfang."
      [legalQualitySource, thirdPartySource, registrySource] (r.withinDefectDuty c f.landDirection) (some r.reference),
    report "2182-specific-land-burden-excluded-from-liability" subject
      s!"Die Zweifelsregel schließt die Haftung für die Freiheit des Grundstücks von {r.right} aus."
      [landExceptionSource] (r.excludedLandBurden c f.landDirection) (some r.reference)] ++
    (f.legalClause.toList.map fun clause => report "2182-corresponding-section-444-blocks-legal-defect-limitation" subject
      "Die Befugnis zur Berufung auf die konkret geltend gemachte Beschränkung wegen des Rechtsmangels ist ausgeschlossen."
      [limitationSource, clauseSource] (clause.relianceBarred c (.legal r f.landDirection)) asOf))

namespace Examples

open TestamentaryLegacyClaimsAndSubstitution.Examples (legacy)
open TestamentaryLegacyAllocation.Burden (DirectionCheck RoleAt)
open TestamentaryLegacyProcurement (ObjectReview ForeignDirection AbilityReview ValuePayment)
open TestamentaryLegacyObjectExtent (Item)

private def generic (id : String) (kind : SubjectKind := .movable) : Context :=
  let l := legacy id "Bezeichneter Vermächtnisgegenstand"
  let s := l.scope
  let recipient : TestamentaryLegacyClaimAccrual.Recipient := ⟨s.key, "Pia", s.asOf, .determinedAtOpening .yes⟩
  let clock : TestamentaryLegacyClaimAccrual.TimingReview := ⟨s.key, s.asOf, .withoutRelevantDeferral .yes, .yes⟩
  let base : TestamentaryLegacyClaimAccrual.Facts := ⟨l, .direct .yes, recipient, clock, .yes, none⟩
  let will := s.gift.will
  let timed := {l with scope := {s with gift := {s.gift with will := {will with review := {will.review with asOf := 30}}}}}
  let d : DirectionCheck := ⟨s.key, "Keine andere Bestimmung für den konkret Beschwerten", .yes⟩
  let role : TestamentaryLegacyAllocation.Burden.Facts := ⟨timed, "Jan", ⟨s.key, "Jan", .heir, 30, .yes⟩,
    .noOtherInstruction d⟩
  ⟨l, "Pia", "Jan", "Verschaffung V5", .byKind .yes, kind, .yes, .initial base .opening, some role⟩

private def foreign (c : Context) (ability : Evidence := .yes) : Context :=
  let s := c.legacy.scope
  let item : Item := ⟨c.legacy, .movableThing, .yes, .no⟩
  let order : ForeignDirection := ⟨s.key, c.beneficiary, s.asOf, .yes⟩
  let g : ObjectReview := {item, beneficiary := c.beneficiary, specificallyIdentifiedObject := .yes, instruction := some order}
  let d : DirectionCheck := ⟨s.key, "Keine andere Bestimmung für den konkret Beschwerten", .yes⟩
  let role : TestamentaryLegacyAllocation.Burden.Facts := ⟨c.legacy, c.bearer, ⟨s.key, c.bearer, .heir, s.asOf, .yes⟩,
    .noOtherInstruction d⟩
  let p : Procurement := ⟨g, c.obligation, role, ⟨s.key, c.beneficiary, .legatee, s.asOf, .yes⟩,
    .no, none, none, none, none⟩
  let costs : AbilityReview := ⟨p.key, s.asOf, ability, .no⟩
  let absence : ValuePayment := ⟨p.key, "Geprüft kein Zahlungsvorgang", c.bearer, c.beneficiary, .absent, ⟨650, "Cent"⟩, .no⟩
  { c with selection := .particularSubjectOutsideEstate {p with ability := some costs, payment := some absence} .statutoryDoubt }

private def rights (c : Context) (kind : PrivateBurden := .easement) : RightReview :=
  ⟨c.key, c.legacy.scope.benefit, "Grunddienstbarkeit D1", 39, .yes, .adverseThirdParty "Tara" .yes .no kind, .unknown⟩

private def registered (c : Context) : RightReview :=
  let r := rights c
  { r with evidence := .registration ⟨.landRegister, "Grundbuch G8", r.suppliedObject, .yes, .no, .unknown⟩ }

private def landReading (r : RightReview) : BurdenDirection := ⟨r.key, r.right, r.reference, .yes, .statutoryDoubt⟩

private def levy (c : Context) (day : Nat := 27) : LevyReview :=
  ⟨c.key, "Beitrag F8", .development, c.legacy.scope.asOf, "Straße S1", Observed.at 32,
    some day, some 30, .yes, .yes, .no, .yes⟩

private def defective (c : Context) : RemedyFacts :=
  let delivery : Delivery := ⟨c.key, "Überlassung U3", "Geliefertes Gerät G4", Observed.at 40, .yes⟩
  let material : MaterialDefect := ⟨c.key, delivery.act, delivery.item, "Defekter Anschluss A7", 40, .yes⟩
  ⟨c, delivery, material, none, none⟩

private def fraudulent (f : RemedyFacts) : RemedyFacts :=
  { f with
    concealment := some ⟨f.context.key, f.defect.defect, f.delivery.act, f.context.bearer, Observed.at 37, .yes, .unknown⟩
    clause := some ⟨f.context.key, "Ausschluss der Ersatzlieferung S4", f.defect.defect, f.context.legacy.scope.asOf, .yes, .yes, .no⟩ }

private def expenses (f : RemedyFacts) : RemedyLink :=
  ⟨f.context.key, f.defect.defect, f.context.legacy.scope.asOf, .replacementExpenses, .yes⟩

private def openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (openGuard g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem natural_delivery_differs_from_the_foreign_object_or_value_replacement_framework :
    let direct := generic "1"
    let actual := foreign direct
    let impossible := foreign direct .no
    direct.sellerDelivery.established = true ∧ direct.titleDelivery.established = true ∧
    actual.foreignCorrespondence.established = true ∧ actual.naturalPerformance.established = true ∧
    impossible.foreignCorrespondence.established = true ∧ impossible.naturalPerformance.established false = true := by decide

theorem parcel_levies_and_registered_vessel_status_use_separate_requirements :
    let plot := generic "2" .land
    let vessel := generic "3" .registeredVessel
    let r := levy vessel
    let unresolved := { r with vesselRuleCorresponds := .unknown }
    let late := levy plot 31
    let other := { levy plot with kind := .otherPublicBurden, unsuitableForLandRegistration := .yes }
    ((levy plot).assessmentBorne plot).established = true ∧ (late.assessmentBorne plot).established false = true ∧
    vessel.vesselCorrespondence.established = true ∧ (r.assessmentBorne vessel).established = true ∧
    openGuard (unresolved.assessmentBorne vessel) ∧ (other.otherPublicChargeExcluded plot).established = true := by decide

theorem an_actual_land_burden_does_not_exclude_a_false_registry_defect :
    let plot := generic "4" .land
    let r := rights plot
    let reading := landReading r
    let falseEntry := registered plot
    let outside := { reading with interpretation := .differentOutcome }
    (r.adverse plot).established = true ∧ (r.excludedLandBurden plot (some reading)).established = true ∧
    (r.withinDefectDuty plot (some reading)).established false = true ∧
    (r.withinDefectDuty plot (some outside)).established = true ∧
    (falseEntry.withinDefectDuty plot (some reading)).established = true := by decide

theorem distinct_defect_and_concealment_are_necessary_for_the_no_period_route :
    let actual := defective (generic "5")
    let fraud := fraudulent actual
    let wrong := { fraud with concealment := fraud.concealment.map fun (a : Concealment) => { a with defect := "Fremder Mangel" } }
    let no := { actual with defect := { actual.defect with legallyEstablishedMaterialDefect := .no } }
    actual.replacementBasis.established = true ∧ openGuard actual.damagesWithoutPeriod ∧
    fraud.damagesWithoutPeriod.established = true ∧ openGuard wrong.damagesWithoutPeriod ∧
    no.replacementBasis.established false = true ∧ ((expenses actual).applies actual).established = true := by decide

theorem a_guaranteed_condition_can_bar_a_clause_for_a_confirmed_legal_defect :
    let c := generic "6" .land
    let defect := registered c
    let guaranteed := ClauseReview.mk c.key "Haftungsbeschränkung B4" defect.right c.legacy.scope.asOf .yes .no .yes
    let neither := { guaranteed with guaranteedThisCondition := .no }
    (guaranteed.relianceBarred c (.legal defect none)).established = true ∧
    (neither.relianceBarred c (.legal defect none)).established false = true := by decide

theorem a_record_in_another_register_does_not_establish_a_defect_in_this_thing :
    let land := generic "7" .land
    let movable := generic "8" .movable
    let wrongPlot := { rights land with
      evidence := .registration ⟨.landRegister, "Grundbuch des Nachbarn", "Flurstück des Nachbarn", .yes, .no, .unknown⟩ }
    let wronglyNamed := { registered land with suppliedObject := "Andere Sache" }
    ((registered land).adverse land).established = true ∧ openGuard ((registered movable).withinDefectDuty movable none) ∧
    openGuard (wrongPlot.withinDefectDuty land none) ∧ openGuard (wronglyNamed.withinDefectDuty land none) := by decide

private def dutyCase (f : DutyFacts) (description : String) : PackageCase :=
  ⟨f.context.key.scope.caseId, description, f.rules, some f.context.legacy.scope.asOf, [], []⟩

private def remedyCase (f : RemedyFacts) (description : String) (link : Option RemedyLink := none) : PackageCase :=
  ⟨f.context.key.scope.caseId, description, f.rules link, some f.context.legacy.scope.asOf, [], []⟩

def cases : List PackageCase := [
  dutyCase ⟨generic "V2182-gattungsgegenstand-uebergabe-und-eigentum", none, none, none, none, none, none⟩
    "Der Gattungsgegenstand ist eine bewegliche Sache. Übergabe, Eigentumsverschaffung und Rechtsmangelfreiheit werden geprüft.",
  dutyCase ⟨foreign (generic "V2182-fremder-einzelgegenstand-verschaffbar"), none, none, none, none, none, none⟩
    "Der fremde Einzelgegenstand ist wirksam auch für diesen Fall vermacht. Die konkrete Verschaffung ist möglich und eine befreiende Wertzahlung ist ausgeschlossen.",
  dutyCase ⟨foreign (generic "V2182-fremder-einzelgegenstand-nicht-verschaffbar") .no, none, none, none, none, none, none⟩
    "Der Beschwerte kann den wirksam vermachten fremden Gegenstand nicht verschaffen. Die Beschränkung nach § 2170 sperrt die konkrete Übergabefolge.",
  (let c := generic "V2182-ringstrasse-erschliessungsbeitrag" .land
   dutyCase ⟨c, some (levy c), none, none, none, none, none⟩
    "Die dem Beitrag zugeordnete Maßnahme war vor dem entsprechend maßgeblichen Kalendertag bautechnisch begonnen."),
  (let c := generic "V2182-sonstige-oeffentliche-nicht-grundbuchfaehige-last" .land
   let r := { levy c with kind := .otherPublicBurden, unsuitableForLandRegistration := .yes }
   dutyCase ⟨c, some r, none, none, none, none, none⟩
    "Die andere öffentliche Last betreffend das Grundstück ist rechtlich zur Grundbucheintragung ungeeignet."),
  (let c := generic "V2182-registerschiff-entsprechende-norm" .registeredVessel
   dutyCase ⟨c, some (levy c), none, none, none, none, none⟩
    "Das Schiff ist eingetragen. Die Fallakte bestätigt die konkrete entsprechende Grundstücksregel."),
  (let c := generic "V2182-recht-mit-besitzbefugnis-und-uebertragungskosten" .right
   dutyCase ⟨c, none, some ⟨c.key, "Kosten der Übertragung R7", .transfer, c.legacy.scope.asOf, .yes⟩,
      some ⟨c.key, "Gerät zum Besitz B6", c.legacy.scope.asOf, .yes⟩, none, none, none⟩
    "Das vermachte Recht berechtigt zum Besitz einer bezeichneten Sache. Die Kosten der Rechtsübertragung sind zugeordnet."),
  (let c := generic "V2182-grunddienstbarkeit-im-zweifel-ausgenommen" .land
   let r := rights c
   dutyCase ⟨c, none, none, none, some r, some (landReading r), none⟩ "Eine tatsächliche Grunddienstbarkeit und die entsprechende Zweifelsauslegung sind festgestellt."),
  (let c := generic "V2182-nicht-bestehendes-eingetragenes-recht" .land
   let r := registered c
   let clause : ClauseReview := ⟨c.key, "Ausschluss der Rechte wegen Grundbuchabweichung", r.right,
     c.legacy.scope.asOf, .yes, .no, .yes⟩
   dutyCase ⟨c, none, none, none, some r, some (landReading r), some clause⟩
     "Ein eingetragenes Recht besteht materiell nicht. Jan hat die Übereinstimmung der Grundbuchlage garantiert."),
  (let c := generic "V2182-fremder-eintrag-ueber-bewegliche-sache"
   let r := registered c
   dutyCase ⟨c, none, none, none, some r, none, none⟩
     "Eine Grundbuchakte ist vorgelegt. Für die bezeichnete bewegliche Sache ist diese Registerstellung nicht einschlägig."),
  (let f := defective (generic "V2183-ersatzlieferung-und-erforderliche-kosten")
   remedyCase f "Ein Sachmangel der geleisteten Gattungssache und die notwendigen Kosten der Ersatzlieferung sind belegt." (some (expenses f))),
  (let f := fraudulent (defective (generic "V2183-arglist-frist-und-haftungsklausel"))
   let link : RemedyLink := ⟨f.context.key, f.defect.defect, f.context.legacy.scope.asOf, .damagesInsteadOfPerformance, .yes⟩
   remedyCase f "Der Beschwerte verschweigt den konkreten Sachmangel arglistig und beruft sich auf den Ausschluss der Mängelrechte."
     (some link)),
  (let f := defective (generic "V2183-beleg-betrifft-andere-sache")
   remedyCase {f with defect := {f.defect with item := "Anderes Gerät"}}
    "Der Sachmangel ist für ein anderes Gerät beurteilt. Die Voraussetzungen für Ersatzlieferung bleiben offen."),
  (let f := defective (generic "V2183-kein-sachmangel")
   remedyCase {f with defect := {f.defect with legallyEstablishedMaterialDefect := .no}}
    "Ein Sachmangel der geleisteten Sache ist ausdrücklich ausgeschlossen.")
]

end Examples

def package : Package := ⟨"testamentary-legacy-defects",
  "Rechts- und Sachmängel beim Vermächtnis (§§ 2182–2183 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyDefects
