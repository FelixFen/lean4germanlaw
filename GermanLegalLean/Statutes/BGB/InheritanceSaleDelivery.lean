import GermanLegalLean.Statutes.BGB.InheritanceSaleAgreement

namespace GermanLegalLean.BGB.InheritanceSaleDelivery

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open InheritanceSaleAgreement (Key Review)

abbrev presentSource := "bgb.2374.1.seller-must-deliver-estate-items-existing-at-sale"
abbrev substituteSource := "bgb.2374.1.seller-must-deliver-the-listed-pre-sale-substitutes"
abbrev retainValueSource := "bgb.2375.1.1.seller-must-replace-value-for-pre-sale-consumption-or-gratuitous-alienation"
abbrev diminishedValueSource := "bgb.2375.1.1.seller-must-replace-diminution-from-pre-sale-gratuitous-encumbrance"
abbrev awareSource := "bgb.2375.1.2.buyers-knowledge-at-conclusion-excludes-the-replacement"
abbrev otherLossSource := "bgb.2375.2.1.other-deterioration-destruction-or-inability-to-deliver-gives-no-replacement"
abbrev legalSource := "bgb.2376.1.1.sellers-legal-defect-liability-is-limited-to-the-listed-estate-defects"
abbrev qualitySource := "bgb.2376.2.1.seller-generally-does-not-answer-for-defective-estate-item-quality"
abbrev fraudSource := "bgb.2376.2.1.malicious-concealment-supports-quality-liability"
abbrev guaranteeSource := "bgb.2376.2.1.quality-guarantee-supports-quality-liability"
abbrev revivesSource := "bgb.2377.1.relationship-extinguished-by-merger-is-treated-as-continuing-between-seller-and-buyer"
abbrev restoreSource := "bgb.2377.2.the-specifically-affected-relationship-must-be-restored-if-required"

structure AssetKey where
  sale : Key
  asset : String
  extent : String
  deriving BEq, Repr

def AssetKey.bound (p : AssetKey) (r : Review) : Bool :=
  p.sale == r.contract.key && !p.asset.isEmpty && !p.extent.isEmpty

inductive AssetKind where
  | tangible | claim | right
  deriving BEq, Repr

inductive LossEvent where
  | destruction | damage | removal
  deriving BEq, Repr

inductive DeliveryOrigin where
  | existingEstateItem (belongedToEstateInThisExtent : Evidence)
  | exerciseOfAnEstateRight (originalRight : String) (received : Occurrence) (basedOnThisEstateRight : Evidence)
  | substituteForLoss (originalItem : String) (kind : LossEvent) (loss received : Occurrence)
      (sufferedAsToThisEstateItemAndObtainedPreciselyThisSubstitute : Evidence)
  | transactionAboutThisEstate (priorDeal : String) (made received : Occurrence) (acquiredPreciselyThroughThisDealRelatedToEstate : Evidence)
  | unrelated | unknown | disputed
  deriving Repr

def DeliveryOrigin.source : DeliveryOrigin → String
  | .existingEstateItem .. => presentSource
  | _ => substituteSource

structure Delivery where
  parcel : AssetKey
  kind : AssetKind
  origin : DeliveryOrigin
  measuredAt : Tick
  actuallyAvailableForTheSellerAtConclusion : Evidence := .unknown
  includedInTheContractAfterAnyRelevant2373Construction : Evidence := .unknown
  deriving Repr

def Delivery.acquiredBefore (d : Delivery) (r : Review) (rec : Occurrence) (effect : Occurrence := r.contract.agreedAt) : Guard :=
  let a := r.contract
  let s := d.origin.source
  .all [.check "Der tatsächlich erlangte Gegenstand oder das Recht ist mit konkretem Erwerbsereignis belegt" !rec.name.isEmpty,
    rec.observed a.estate.asOf "Erwerb dieser Sache oder Rechtsposition im geprüften Nachlass" [s],
    (if a.opening.name == rec.name && a.opening.established == .yes && rec.established == .yes && a.opening.atTime != rec.atTime then
      fact s "Erbfall und späterer Erwerb tragen dieselbe Ereigniskennung mit verschiedenen Zeiten" .disputed
     else .check "Der bezeichnete Erwerb fällt beim oder nach dem konkreten Erbfall an" (a.estate.fallAt ≤ rec.atTime)),
    strictlyBefore rec effect s "Für diesen Tatbestand hat der Veräußerer gerade diese Position vor dem maßgeblichen Vertragserwerb erlangt"]

def Delivery.withinTheTransfer (d : Delivery) (r : Review) (effect : Occurrence := r.contract.agreedAt) : Guard :=
  let a := r.contract
  let s := d.origin.source
  .all [.check "Bezeichneter Gegenstand, Ausschnitt und maßgeblicher Zeitpunkt sind genau diesem Erbschaftsvertrag zugeordnet"
    (d.parcel.bound r && d.measuredAt == effect.atTime),
    fact s "Der ausgewertete Gegenstand ist beim Verkauf in der rechtlich geprüften Stellung des Verkäufers vorhanden"
      d.actuallyAvailableForTheSellerAtConclusion,
    fact s "Diese Position gehört im konkreten Auslegungsergebnis zur gekauften Erbschaft"
      d.includedInTheContractAfterAnyRelevant2373Construction,
    match d.origin with
    | .existingEstateItem belonging => fact s "Der konkret bezeichnete Gegenstand gehört im geprüften Umfang zum Nachlass" belonging
    | .exerciseOfAnEstateRight right received linked => .all [
      .check "Das vor dem Erwerb bestehende Recht und die erlangte Ersatzposition sind einzeln bezeichnet"
        (!right.isEmpty && right != d.parcel.asset),
      d.acquiredBefore r received effect,
      fact s "Der Verkäufer erlangte diese Position in diesem Umfang tatsächlich aufgrund des bezeichneten Nachlassrechts" linked]
    | .substituteForLoss original _ loss received linked => .all [
      .check "Der konkrete ursprüngliche Gegenstand, sein Schaden und die erlangte Position sind einzeln bezeichnet"
        (!original.isEmpty && original != d.parcel.asset && !loss.name.isEmpty),
      loss.observed a.estate.asOf "Tatsächliche Zerstörung, Beschädigung oder Entziehung des bezeichneten Gegenstands" [s],
      strictlyBefore a.opening loss s "Der bezeichnete Gegenstand erleidet den konkret beurteilten Verlust im bereits angefallenen Nachlass",
      strictlyBefore loss effect s "Der konkrete Verlust und das spätere maßgebliche Ereignis des Vertragserwerbs sind eigene Vorgänge",
      (if loss.atTime == received.atTime && loss.name != received.name then
        gap s "Schadensereignis und Erwerb des Ersatzes sind bei gleicher Zeitmarke rechtlich geordnet"
       else strictlyBefore loss received s "Ersatz tritt auf den konkret vorher eingetretenen Verlust des Gegenstands ein"),
      d.acquiredBefore r received effect,
      fact s "Der konkret erlangte Ersatz ist dem ausgewerteten Schaden am bezeichneten Nachlassgegenstand kausal zugeordnet" linked]
    | .transactionAboutThisEstate agreement made received linked => .all [
      .check "Eigenständiges mit dem Nachlass verbundenes früheres Rechtsgeschäft ist konkret bezeichnet"
        (!agreement.isEmpty && agreement != a.deed && !made.name.isEmpty),
      made.observed a.estate.asOf "Früheres auf die Erbschaft bezogenes Rechtsgeschäft" [s],
      strictlyBefore made effect s "Das frühere bezogene Rechtsgeschäft ist vom beurteilten Vertragserwerb unterschieden",
      (if made.name == received.name && made.atTime == received.atTime then .top
       else strictlyBefore made received s "Die konkret erlangte Position folgt dem zugehörigen Rechtsgeschäft"),
      d.acquiredBefore r received effect,
      fact s "Der belegte Erwerb ist Folge des bezeichneten in diesem Umfang rechtlich auf die Erbschaft bezogenen Geschäfts" linked]
    | .unrelated => .bottom
    | .unknown => gap s "Herkunft des konkret ausgewerteten Gegenstands oder Rechts ist ermittelt"
    | .disputed => fact s "Herkunft der genau bezeichneten Position ist streitig" .disputed]

def Delivery.constructedScope (d : Delivery) (r : Review) : Guard := .all [r.valid,d.withinTheTransfer r]

def AssetKind.description : AssetKind → String
  | .tangible => "Sache herausgeben"
  | .claim => "Forderung übertragen"
  | .right => "Recht übertragen"

def Delivery.finding (d : Delivery) (r : Review) : Branch String :=
  let a := r.contract
  emit "2374-delivery-of-the-exact-existing-or-substitute-asset" (a.deed ++ " · " ++ a.seller ++ " · " ++ a.buyer ++ " · " ++ d.parcel.asset ++ " · " ++ d.parcel.extent)
    ("Der Verkäufer muss die genau bezeichnete Position dem Käufer zuordnen. Konkret geschuldet: " ++ d.kind.description ++ ".")
    d.origin.source (d.constructedScope r) (some a.agreedAt.atTime)

structure Money where
  units : Nat
  currency : String
  deriving BEq, Repr

def Money.text (q : Money) : String := s!"{q.units} kleinste Währungseinheiten {q.currency}"

inductive DepletionKind where
  | consumed | givenAwayWithoutConsideration | gratuitouslyEncumbered
  | otherwiseDeteriorated | otherwiseDestroyed | otherInabilityToDeliver
  | unknown | disputed
  deriving BEq, Repr

def DepletionKind.legalSource : DepletionKind → String
  | .gratuitouslyEncumbered => diminishedValueSource
  | .consumed | .givenAwayWithoutConsideration => retainValueSource
  | _ => otherLossSource

structure DepletionKey where
  parcel : AssetKey
  kind : DepletionKind
  operation : String
  atTime : Tick
  deriving BEq, Repr

structure Depletion where
  parcel : AssetKey
  happened : Occurrence
  kind : DepletionKind
  estateItemInSoldExtent : Evidence := .unknown
  concreteActOrOtherLossIsActuallyDetermined : Evidence := .unknown
  attributedToTheSellerWhenRequired : Evidence := .unknown
  deriving Repr

def Depletion.key (d : Depletion) : DepletionKey := ⟨d.parcel,d.kind,d.happened.name,d.happened.atTime⟩

def Depletion.withinTransfer (d : Depletion) (r : Review) (s : String)
    (effect : Occurrence := r.contract.agreedAt) : Guard := .all [
  .check "Die erfasste Vermögensposition und der konkrete Verlustvorgang sind dem genau geprüften Vertrag zugeordnet"
    (d.parcel.bound r && !d.happened.name.isEmpty),
  d.happened.observed r.contract.estate.asOf "Konkreter Verbrauch, Verfügung oder anderer Verlust der bezeichneten Nachlassposition" [s],
  (if [r.contract.agreedAt,effect].any (fun a => a.name == d.happened.name && a.established == .yes &&
      d.happened.established == .yes && a.atTime != d.happened.atTime) then
     fact s "Vertrag oder Wirksamkeitsereignis und Verlust tragen dieselbe Kennung mit verschiedenen bestätigten Zeiten" .disputed
   else .top),
  fact s "Genau dieser Gegenstand gehörte im beigebrachten Umfang zur veräußerten Erbschaft" d.estateItemInSoldExtent,
  fact s "Die Art des Vorgangs oder Schadens an diesem Gegenstand ist rechtlich bestimmt" d.concreteActOrOtherLossIsActuallyDetermined]

def Depletion.bound (d : Depletion) (r : Review) (s : String) : Guard :=
  .all [r.valid,d.withinTransfer r s]

def Depletion.specialBeforeEffect (d : Depletion) (r : Review) (effect : Occurrence := r.contract.agreedAt) : Guard :=
  let s := d.kind.legalSource
  let a := r.contract
  .all [d.withinTransfer r s effect,
    strictlyBefore a.opening d.happened s "Der konkret beurteilte Vermögensvorgang liegt nach dem Erbfall",
    strictlyBefore d.happened effect s "Der konkret beurteilte Vermögensvorgang liegt vor dem maßgeblichen Vertragsereignis",
    fact s "Der Verkäufer hat den konkret erfassten Verbrauch oder die unentgeltliche Verfügung vorgenommen" d.attributedToTheSellerWhenRequired,
    match d.kind with
    | .consumed | .givenAwayWithoutConsideration | .gratuitouslyEncumbered => .top
    | .unknown => gap s "Die für § 2375 Absatz 1 genau erfasste Vorgangsart ist festgestellt"
    | .disputed => fact s "Die Art des konkret bezeichneten Vermögensvorgangs ist streitig" .disputed
    | _ => .bottom]

def Depletion.specialBeforeSale (d : Depletion) (r : Review) : Guard :=
  .all [r.valid,d.specialBeforeEffect r]

def Depletion.otherBeforeEffect (d : Depletion) (r : Review) (effect : Occurrence := r.contract.agreedAt) : Guard :=
  let s := otherLossSource
  let a := r.contract
  .all [d.withinTransfer r s effect,
    strictlyBefore a.opening d.happened s "Die andere konkret geprüfte Verschlechterung, Entziehung oder Unmöglichkeit betrifft die Position im bereits angefallenen Nachlass",
    (if effect.atTime < d.happened.atTime then
      gap s "Das Ereignis nach dem maßgeblichen Vertragsereignis ist anhand der Regeln zu Gefahr und nachträglichen Pflichtverletzungen eigenständig zu beurteilen"
     else strictlyBefore d.happened effect s "Die andere Beeinträchtigung der Herausgabe bestand bereits vor dem maßgeblichen Vertragsereignis"),
    match d.kind with
    | .otherwiseDeteriorated | .otherwiseDestroyed | .otherInabilityToDeliver => .top
    | .unknown => gap s "Andere Verschlechterung, Untergang oder Unmöglichkeit für die konkret geschuldete Herausgabe ist ermittelt"
    | .disputed => fact s "Die rechtliche Zuordnung dieser Unmöglichkeit ist streitig" .disputed
    | _ => .bottom]

def Depletion.other (d : Depletion) (r : Review) : Guard :=
  .all [r.valid,d.otherBeforeEffect r]

structure KnowledgeAtPurchase where
  affected : DepletionKey
  buyer : String
  atPurchase : Tick
  knewTheActualConsumptionOrGratuitousDisposition : Evidence := .unknown
  deriving Repr

def KnowledgeAtPurchase.knownAt (k : KnowledgeAtPurchase) (d : Depletion) (r : Review) (effect : Occurrence) : Guard :=
  if k.affected != d.key || k.buyer != r.contract.buyer || k.atPurchase != effect.atTime then
    gap awareSource "Kenntnisfrage gehört genau dem Erwerber, Vorgang und maßgeblichen Zeitpunkt"
  else fact awareSource "Der konkret bezeichnete Erwerber kannte diesen Verbrauch oder die unentgeltliche Verfügung am maßgeblichen Zeitpunkt"
    k.knewTheActualConsumptionOrGratuitousDisposition

def KnowledgeAtPurchase.known (k : KnowledgeAtPurchase) (d : Depletion) (r : Review) : Guard :=
  k.knownAt d r r.contract.agreedAt

structure Valuation where
  affected : DepletionKey
  valuedAt : Tick
  legalValuationReferenceIsDeterminedForThisKindOfLoss : Evidence := .unknown
  unaffected : Money
  remainingAfterEncumbrance : Option Money := none
  confirmedAmounts : Evidence := .unknown
  deriving Repr

def Valuation.check (v : Valuation) (r : Review) (d : Depletion) : Guard :=
  let s := d.kind.legalSource
  .all [.check "Die Bewertung erfasst genau den bezeichneten Gegenstand und die tatsächlich konkrete Verfügung"
      (v.affected == d.key && !v.unaffected.currency.isEmpty && v.valuedAt ≤ r.contract.estate.asOf),
    fact s "Der rechtlich maßgebliche Bewertungszeitpunkt ist für diese Verlustart und diesen Umfang geprüft"
      v.legalValuationReferenceIsDeterminedForThisKindOfLoss,
    fact s "Die angesetzten Beträge sind bei der rechtlich passenden Währung und für die konkrete Position nachgewiesen"
      v.confirmedAmounts,
    match d.kind with
    | .gratuitouslyEncumbered =>
      v.remainingAfterEncumbrance.elim (gap s "Der verbleibende Wert der konkret belasteten Position ist festgestellt") (fun q => .all [
        .check "Beide Werte sind in derselben Währung und mit einer nicht negativen Wertdifferenz zugeordnet"
          (q.currency == v.unaffected.currency && q.units ≤ v.unaffected.units)])
    | .consumed | .givenAwayWithoutConsideration => .top
    | _ => .bottom]

def Valuation.amount (v : Valuation) (d : Depletion) : Option Money :=
  match d.kind with
  | .gratuitouslyEncumbered => v.remainingAfterEncumbrance.map fun q => ⟨v.unaffected.units - q.units,v.unaffected.currency⟩
  | .consumed | .givenAwayWithoutConsideration => some v.unaffected
  | _ => none

structure Replacement where
  loss : Depletion
  awareness : KnowledgeAtPurchase
  valuation : Option Valuation := none
  deriving Repr

def Replacement.ground (e : Replacement) (r : Review) : Guard :=
  .all [e.loss.specialBeforeSale r,.deny (e.awareness.known e.loss r)]

def Replacement.positiveValue (e : Replacement) (r : Review) : Guard :=
  let source := e.loss.kind.legalSource
  e.valuation.elim (gap source "Für die konkrete Zahlungspflicht ist eine positive Wertdifferenz oder ein positiver Wert ausgewiesen") (fun v =>
    .all [v.check r e.loss,
      .check "Der konkret ermittelte Wert oder die berechnete Wertminderung ergibt einen positiven Betrag"
        ((v.amount e.loss).any (fun q => q.units > 0))])

def Replacement.obligation (e : Replacement) (r : Review) : Guard :=
  .all [e.ground r,e.positiveValue r]

def Replacement.amount (e : Replacement) (r : Review) : Option Money :=
  if (e.obligation r).established then
    e.valuation.bind fun v => if (v.check r e.loss).established then v.amount e.loss else none
  else none

def Replacement.findings (e : Replacement) (r : Review) : List (Branch String) :=
  let a := r.contract
  let subject := a.deed ++ " · " ++ a.seller ++ " · " ++ a.buyer ++ " · " ++ e.loss.parcel.asset ++ " · " ++ e.loss.parcel.extent
  let source := e.loss.kind.legalSource
  let time := some a.agreedAt.atTime
  [emit "2375-sellers-specific-replacement-obligation" subject
    (match e.loss.kind with
     | .gratuitouslyEncumbered => "Der konkret beweisbare Aufwand folgt der durch die unentgeltliche Belastung eingetretenen Wertminderung."
     | _ => "Der Verkäufer muss für den bezeichneten vor dem Verkauf verbrauchten oder unentgeltlich veräußerten Gegenstand den geschuldeten Wert ersetzen.")
    source (e.ground r) time,
   emit "2375-determined-value-of-the-required-replacement" subject
    ((e.amount r).elim "Der konkret geschuldete Ersatzbetrag wird im Ausgangsansatz noch geprüft."
      (fun value => "Der im exakt bezeichneten Umfang geschuldete Ersatz beträgt " ++ value.text ++ "."))
    source (e.obligation r) time,
   emit "2375-buyers-knowledge-on-conclusion-excludes-replacement" subject
    "Der konkret bekannte Verbrauch oder die unentgeltliche Verfügung schließt den Ersatzanspruch aus dieser Vorschrift aus."
    awareSource (.all [e.loss.specialBeforeSale r,e.awareness.known e.loss r]) time,
   emit "2375-no-replacement-under-this-rule-for-the-specified-residual-loss" subject
    "Für diese andere konkret eingeordnete Verschlechterung, den Untergang oder die Unmöglichkeit ist der Ersatz nach § 2375 Absatz 2 ausgeschlossen."
    otherLossSource (e.loss.other r) (some (max a.agreedAt.atTime e.loss.happened.atTime))]

inductive EstateBurden where
  | subsequentHeirsRight | executorAppointment | legacy | charge | compulsoryShareBurden
  | equalizationDuty | partitionOrder | unlimitedLiabilityToEstateCreditors
  deriving BEq, Repr

def EstateBurden.description : EstateBurden → String
  | .subsequentHeirsRight => "Recht eines Nacherben"
  | .executorAppointment => "Ernennung eines Testamentsvollstreckers"
  | .legacy => "Vermächtnis"
  | .charge => "Auflage"
  | .compulsoryShareBurden => "Pflichtteilslast"
  | .equalizationDuty => "Ausgleichungspflicht"
  | .partitionOrder => "Teilungsanordnung"
  | .unlimitedLiabilityToEstateCreditors => "unbeschränkte Haftung gegenüber Nachlassgläubigern"

inductive LegalDefectKind where
  | sellersLackOfInheritanceTitle
  | coveredBurden (kind : EstateBurden) (basis : String) (affectsTheWholePurchasedPositionInTheSpecifiedExtent : Evidence)
  | otherRight (right : String) | unknown | disputed
  deriving Repr

structure LegalDefect where
  contract : Key
  scope : String
  measuredAt : Tick
  kind : LegalDefectKind
  deriving Repr

def LegalDefect.withinTransfer (d : LegalDefect) (r : Review) (effect : Occurrence) (title : Guard) : Guard := .all [
  .check "Beschränkung und ihr konkreter Umfang sind der veräußerten Erbschaft bei Abschluss zugeordnet"
    (d.contract == r.contract.key && !d.scope.isEmpty && d.measuredAt == effect.atTime),
  match d.kind with
  | .sellersLackOfInheritanceTitle => .deny title
  | .coveredBurden _ basis actuallyApplies => .all [.check "Rechtsgrund oder einzelner betroffener Nachlassgläubiger ist bestimmt" !basis.isEmpty,
      fact legalSource "Die eingetragene rechtliche Belastung betrifft gerade im bezeichneten Umfang die erworbene Erbschaft"
        actuallyApplies]
  | .otherRight _ => .bottom
  | .unknown => gap legalSource "Art des belegten Rechtsmangels ist in diesem Erbschaftskauf rechtlich eingeordnet"
  | .disputed => fact legalSource "Art oder Umfang der Belastung dieses Erbschaftskaufs ist streitig" .disputed]

def LegalDefect.ground (d : LegalDefect) (r : Review) : Guard :=
  .all [r.valid,d.withinTransfer r r.contract.agreedAt (r.contract.vestedInheritance legalSource)]

def LegalDefect.finding (d : LegalDefect) (r : Review) : Branch String :=
  let a := r.contract
  let issue := match d.kind with
    | .sellersLackOfInheritanceTitle => "tatsächliches Erbrecht des Verkäufers"
    | .coveredBurden k basis _ => k.description ++ " · " ++ basis
    | .otherRight right => right
    | _ => "noch zu bestimmender Rechtsmangel"
  emit "2376-specified-legal-defect-is-within-sellers-limited-estate-liability" (a.deed ++ " · " ++ a.seller ++ " · " ++ issue ++ " · " ++ d.scope)
    "Der konkret beurteilte Rechtsmangel gehört zur gesetzlichen Rechtsmängelhaftung des Verkäufers des Nachlasses. Die weitere Anspruchsfolge braucht die ihr zugeordneten Feststellungen."
    legalSource (d.ground r) (some a.agreedAt.atTime)

structure QualityKey where
  affected : AssetKey
  fault : String
  measuredAt : Tick
  deriving BEq, Repr

structure QualityException where
  complaint : QualityKey
  seller : String
  withheldRelevantDefectFraudulently : Evidence := .unknown
  specificGuaranteeCoversThisQuality : Evidence := .unknown
  deriving Repr

structure QualityDefect where
  review : QualityKey
  estateAssetAndSpecifiedPhysicalDefectEstablished : Evidence := .unknown
  exception : Option QualityException := none
  includedInTheSaleAfterConsideringSection2373 : Evidence := .unknown
  deriving Repr

def QualityDefect.withinTransfer (d : QualityDefect) (r : Review) (effect : Occurrence) : Guard := .all [
  .check "Sachmangel und betroffener Gegenstand sind diesem konkret veräußerten Nachlass und Abschluss zugeordnet"
    (d.review.affected.bound r && !d.review.fault.isEmpty && d.review.measuredAt == effect.atTime),
  fact qualitySource "Der beurteilte Gegenstand gehört zur Erbschaft und weist den konkret bezeichneten Sachmangel auf"
    d.estateAssetAndSpecifiedPhysicalDefectEstablished,
  fact qualitySource "Der beurteilte Gegenstand ist im einschlägig ausgelegten Vertragsumfang tatsächlich vom Kauf erfasst"
    d.includedInTheSaleAfterConsideringSection2373]

def QualityDefect.establishedIn (d : QualityDefect) (r : Review) : Guard :=
  .all [r.valid,d.withinTransfer r r.contract.agreedAt]

def QualityDefect.exceptionPath (d : QualityDefect) (r : Review) (guarantee : Bool) : Guard :=
  let s := if guarantee then guaranteeSource else fraudSource
  d.exception.elim (gap s "Ausnahme für diesen konkreten Sachmangel und diese Verkäuferperson ist geprüft") (fun x =>
    if x.complaint != d.review || x.seller != r.contract.seller then
      gap s "Die geprüfte Ausnahme gehört genau zum Sachmangel dieses Gegenstands und zu dieser verkaufenden Person"
    else if guarantee then fact s "Der Verkäufer hat eine Garantie gerade für diese Beschaffenheit übernommen" x.specificGuaranteeCoversThisQuality
    else fact s "Der Verkäufer hat diesen konkret festgestellten Sachmangel arglistig verschwiegen" x.withheldRelevantDefectFraudulently)

def QualityDefect.noOrdinaryLiability (d : QualityDefect) (r : Review) : Guard := .all [d.establishedIn r,
  .deny (d.exceptionPath r true),.deny (d.exceptionPath r false)]

def QualityDefect.findings (d : QualityDefect) (r : Review) : List (Branch String) :=
  let a := r.contract
  let subject := a.deed ++ " · " ++ a.seller ++ " · " ++ d.review.affected.asset ++ " · " ++ d.review.fault
  let time := some a.agreedAt.atTime
  [emit "2376-ordinary-sellers-liability-for-this-estate-asset-defect-is-excluded" subject
    "Die Sachmängelhaftung des Verkäufers ist bei diesem geprüften Gegenstand mangels Arglist und Garantie nach § 2376 ausgeschlossen."
    qualitySource (d.noOrdinaryLiability r) time,
   emit "2376-sellers-malicious-nondisclosure-exception-for-the-identified-defect" subject
    "Für den konkret geprüften Sachmangel greift die Haftungsausnahme wegen arglistigen Verschweigens."
    fraudSource (.all [d.establishedIn r,d.exceptionPath r false]) time,
   emit "2376-sellers-specific-quality-guarantee-exception-for-the-identified-defect" subject
    "Für den konkret geprüften Sachmangel greift die Haftungsausnahme wegen der dafür übernommenen Beschaffenheitsgarantie."
    guaranteeSource (.all [d.establishedIn r,d.exceptionPath r true]) time]

inductive MergerKind where
  | rightAndDebt | rightAndEncumbrance | otherCause | unknown | disputed
  deriving Repr

structure MergedRelation where
  contract : Key
  relation : String
  assetOrClaim : String
  creditorOrRightHolderBeforeFall : String
  debtorOrBurdenHolderBeforeFall : String
  legalMergerOnTheConfirmedDeath : Occurrence
  kind : MergerKind
  hadActuallyExistedUntilMergerAndTerminatedPreciselyForThisReason : Evidence := .unknown
  separatelyNecessaryToRestoreBetweenTheseParties : Evidence := .unknown
  deriving Repr

def MergedRelation.extinctionAtOpening (d : MergedRelation) (r : Review) (originalHeir : String) : Guard :=
  let a := r.contract
  let s := revivesSource
  .all [.check "Konkretes Rechtsverhältnis und dessen beide Rollen betreffen genau diesen Erbfall und Erbschaftsvertrag"
      (d.contract == a.key && !d.relation.isEmpty && !d.assetOrClaim.isEmpty &&
        !originalHeir.isEmpty && originalHeir != a.estate.decedent &&
        ((d.creditorOrRightHolderBeforeFall == originalHeir && d.debtorOrBurdenHolderBeforeFall == a.estate.decedent) ||
         (d.creditorOrRightHolderBeforeFall == a.estate.decedent && d.debtorOrBurdenHolderBeforeFall == originalHeir))),
    d.legalMergerOnTheConfirmedDeath.observed a.estate.asOf "Erlöschen gerade durch Vereinigung bei dem konkret erfassten Erbfall" [s],
    (if d.legalMergerOnTheConfirmedDeath.established == .yes && a.opening.established == .yes &&
        d.legalMergerOnTheConfirmedDeath.name == a.opening.name && d.legalMergerOnTheConfirmedDeath.atTime != a.opening.atTime then
      fact s "Zuordnung von Erlöschen und Erbfall trägt dieselbe Kennung mit widersprechenden Zeitpunkten" .disputed
     else .check "Rechtlicher Eintritt des Erlöschens ist zeitlich an den konkret belegten Erbfall gebunden"
       (d.legalMergerOnTheConfirmedDeath.atTime == a.opening.atTime)),
    (match d.kind with
     | .rightAndDebt | .rightAndEncumbrance => .top
     | .otherCause => .bottom
     | .unknown => gap s "Das maßgebliche Erlöschen durch Zusammenfallen von Recht und Verbindlichkeit oder Belastung ist bestimmt"
     | .disputed => fact s "Maßgeblicher rechtlicher Grund dieses Erlöschens ist streitig" .disputed),
    fact s "Das Rechtsverhältnis bestand bis zum Erbfall und ist gerade wegen der beim Erbfall eingetretenen konkreten Vereinigung erloschen"
      d.hadActuallyExistedUntilMergerAndTerminatedPreciselyForThisReason]

def MergedRelation.revivesBetweenTheParties (d : MergedRelation) (r : Review) : Guard :=
  let a := r.contract
  let s := revivesSource
  let inheritance := a.vestedInheritance s
  .all [r.valid,d.extinctionAtOpening r a.seller,
    if inheritance.established false && d.hadActuallyExistedUntilMergerAndTerminatedPreciselyForThisReason == .yes then
      fact s "Die behauptete Vereinigung beim Erbfall widerspricht der für diesen Verkäufer festgestellten fehlenden Erbenstellung" .disputed
    else inheritance]

def MergedRelation.restoration (d : MergedRelation) (r : Review) : Guard := .all [d.revivesBetweenTheParties r,
  fact restoreSource "Das bezeichnete Rechtsverhältnis ist zur konkreten Durchführung der Wirkungen zwischen Verkäufer und Käufer wiederherzustellen"
    d.separatelyNecessaryToRestoreBetweenTheseParties]

def MergedRelation.findings (d : MergedRelation) (r : Review) : List (Branch String) :=
  let a := r.contract
  let subject := a.deed ++ " · " ++ a.buyer ++ " · " ++ a.seller ++ " · " ++ d.relation ++ " · " ++ d.assetOrClaim
  let time := some a.agreedAt.atTime
  [emit "2377-relationship-is-treated-as-continuing-between-the-parties" subject
    "Das konkret durch Vereinigung beim Erbfall erloschene Rechtsverhältnis gilt im Verhältnis der beiden Vertragsparteien als fortbestehend."
    revivesSource (d.revivesBetweenTheParties r) time,
   emit "2377-restore-the-relationship-if-independently-required" subject
    "Das genau bezeichnete Rechtsverhältnis ist im Verhältnis der Vertragsparteien nach dem konkret geprüften Erfordernis wiederherzustellen."
    restoreSource (d.restoration r) time]

namespace Examples

open InheritanceSaleAgreement.Examples (estate happening sale reviewed base)

def original : AssetKey := ⟨sale.key,"Boot im Nachlass", "gesamter geprüfter Vermögensumfang"⟩
def replacementClaim : AssetKey := ⟨sale.key,"Anspruch aus der Ersatzversicherung", "ausgewiesener Ausschnitt der Versicherungsforderung"⟩
private def boat : Delivery := ⟨original,.tangible,.existingEstateItem .yes,sale.agreedAt.atTime,.yes,.yes⟩
private def byClaim : Delivery := ⟨replacementClaim,.claim,.exerciseOfAnEstateRight "Separat identifizierte vierte Nachlassforderung N47"
  (happening "Rechtserwerb aus der Nachlassforderung für die Erbschaft" 250) .yes,sale.agreedAt.atTime,.yes,.yes⟩
private def byDamage : Delivery := ⟨replacementClaim,.claim,.substituteForLoss original.asset .destruction
  (happening "Untergang dieses Boots" 221) (happening "Rechtlicher Erwerb der Ersatzforderung vor Zahlung" 292) .yes,sale.agreedAt.atTime,.yes,.yes⟩
private def byAnotherDeal : Delivery := ⟨⟨sale.key,"Eigentum am zur Abwicklung erworbenen Ersatzboot", "bezeichneter Anteil"⟩,.tangible,
  .transactionAboutThisEstate "Vorausgegangenes Abwicklungsgeschäft über die konkrete Erbschaft" (happening "Abschluss anderes Geschäft" 204)
    (happening "Erwerb Ersatzboot" 302) .yes,sale.agreedAt.atTime,.yes,.yes⟩
private def lossBeforeOpening : Delivery :=
  let origin := DeliveryOrigin.substituteForLoss original.asset .destruction (happening "Vor dem Erbfall zerstörtes Boot" 45)
    (happening "Erwerb der Nachlassforderung" 282) .yes
  {byDamage with origin := origin}
private def aliasLoss : Delivery :=
  let origin := DeliveryOrigin.substituteForLoss original.asset .destruction (happening sale.agreedAt.name 220)
    (happening "Erwerb der Ersatzforderung" 282) .yes
  {byDamage with origin := origin}
private def afterContract : Delivery :=
  let origin := DeliveryOrigin.substituteForLoss original.asset .destruction (happening "Zerstörung des bezeichneten Boots" 241)
    (happening "Erst nach Verkauf erworbener Gegenstand" 423) .yes
  {byDamage with origin := origin}
private def unknownOrigin : Delivery := {byDamage with origin := .unknown}

def lost (kind : DepletionKind) (when : Tick := 243) : Depletion := ⟨original,happening "Vermögensvorgang 243" when,kind,.yes,.yes,.yes⟩
def evaluated (d : Depletion) (known : Evidence := .no) (remaining : Option Money := none) : Replacement :=
  ⟨d,⟨d.key,sale.buyer,sale.agreedAt.atTime,known⟩,some ⟨d.key,350,.yes,⟨200000,"EUR"⟩,remaining,.yes⟩⟩
def encumbered : Replacement := evaluated (lost .gratuitouslyEncumbered) .no (some ⟨130000,"EUR"⟩)
private def swallowed : Replacement := evaluated (lost .consumed)
private def gifted : Replacement := evaluated (lost .givenAwayWithoutConsideration)
private def knownLoss : Replacement := evaluated (lost .gratuitouslyEncumbered) .yes (some ⟨130000,"EUR"⟩)
private def noDifference : Replacement := evaluated (lost .gratuitouslyEncumbered) .no (some ⟨200000,"EUR"⟩)
private def foreignValuation : Replacement := evaluated (lost .gratuitouslyEncumbered) .no (some ⟨130000,"USD"⟩)
private def knownOnlyLater : Replacement := {knownLoss with awareness.atPurchase := 423}
private def otherBefore : Replacement := evaluated (lost .otherwiseDestroyed 266)
private def otherAfter : Replacement := evaluated (lost .otherwiseDestroyed 530)
private def otherBeforeDeath : Replacement := evaluated (lost .otherwiseDeteriorated 47)

def liability : LegalDefect := ⟨sale.key,"Konkret bezeichnete Pflichtteilslast",sale.agreedAt.atTime,
  .coveredBurden .compulsoryShareBurden "Geldpflichtteil der Berechtigten Sara" .yes⟩
private def unrelatedRight : LegalDefect := {liability with kind := .otherRight "Ein nur am fremden Gegenstand bestehendes Vorkaufsrecht"}
private def titleFails : Review := reviewed {sale with title := .inheritedByDisposition "Behauptete Erbeinsetzung im Testament M96" "Klausel R37" .no}
private def missingTitle : LegalDefect := ⟨titleFails.contract.key,"Behauptetes Erbrecht erfasst den bezeichneten Nachlass nicht",
  titleFails.contract.agreedAt.atTime,.sellersLackOfInheritanceTitle⟩
def qualityKey : QualityKey := ⟨original,"Festgestelltes Leck am Rumpf",sale.agreedAt.atTime⟩
private def ordinaryQuality : QualityDefect := ⟨qualityKey,.yes,some ⟨qualityKey,sale.seller,.no,.no⟩,.yes⟩
private def fraudulent : QualityDefect := ⟨qualityKey,.yes,some ⟨qualityKey,sale.seller,.yes,.no⟩,.yes⟩
private def guaranteed : QualityDefect := ⟨qualityKey,.yes,some ⟨qualityKey,sale.seller,.no,.yes⟩,.yes⟩
private def uncertain : QualityDefect := {ordinaryQuality with exception := none}
private def otherGuarantee : QualityDefect := {guaranteed with exception := some ⟨{qualityKey with fault := "Andere Beschaffenheit"},sale.seller,.no,.yes⟩}
private def excludedObject : QualityDefect := {guaranteed with includedInTheSaleAfterConsideringSection2373 := .no}

private def debt : MergedRelation := ⟨sale.key,"Auf den konkreten Nachlass bezogene Forderung F19","Darlehensschuld F19",
  estate.decedent,sale.seller,sale.opening,.rightAndDebt,.yes,.yes⟩
private def burden : MergedRelation := {debt with kind := .rightAndEncumbrance,relation := "Mit der Last zusammengefallenes Recht L38",assetOrClaim := "Konkrete Belastung L38"}
private def noRestoration : MergedRelation := {debt with separatelyNecessaryToRestoreBetweenTheseParties := .no}
private def otherCause : MergedRelation := {debt with kind := .otherCause}
private def outsider : MergedRelation := {debt with debtorOrBurdenHolderBeforeFall := "Fremde Person"}
private def untrueMerger : MergedRelation := {debt with contract := titleFails.contract.key}

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem only_existing_items_or_the_identified_prior_substitutes_are_due_for_delivery :
    (boat.constructedScope base).established && (byClaim.constructedScope base).established &&
    (byDamage.constructedScope base).established && (byAnotherDeal.constructedScope base).established &&
    (afterContract.constructedScope base).established false && (lossBeforeOpening.constructedScope base).established false &&
    (aliasLoss.constructedScope base).gaps.any (·.evidence == .disputed) := by decide +kernel

theorem use_of_a_distinct_amount_assessment_preserves_the_specific_pre_sale_replacement :
    encumbered.amount base == some ⟨70000,"EUR"⟩ && swallowed.amount base == some ⟨200000,"EUR"⟩ &&
    gifted.amount base == some ⟨200000,"EUR"⟩ && (knownLoss.obligation base).established false &&
    (noDifference.ground base).established && (noDifference.obligation base).established false && (noDifference.amount base).isNone &&
    (foreignValuation.amount base).isNone && !(knownOnlyLater.obligation base).established := by decide +kernel

theorem residual_purchase_loss_does_not_erase_later_risk_rules :
    (otherBefore.loss.other base).established && !(otherAfter.loss.other base).established &&
    !(otherAfter.loss.other base).established false && (otherBeforeDeath.loss.other base).established false := by decide +kernel

theorem legal_defect_and_independent_quality_exceptions_are_scoped :
    (liability.ground base).established && (unrelatedRight.ground base).established false && (missingTitle.ground titleFails).established &&
    (ordinaryQuality.noOrdinaryLiability base).established && (fraudulent.exceptionPath base false).established &&
    (guaranteed.exceptionPath base true).established && !(otherGuarantee.exceptionPath base true).established &&
    !(uncertain.noOrdinaryLiability base).established && (excludedObject.establishedIn base).established false := by decide +kernel

theorem only_extinction_by_merger_revives_between_the_particular_seller_and_buyer :
    (debt.revivesBetweenTheParties base).established && (burden.revivesBetweenTheParties base).established &&
    (debt.restoration base).established && (noRestoration.restoration base).established false &&
    (otherCause.revivesBetweenTheParties base).established false && (outsider.revivesBetweenTheParties base).established false &&
    (untrueMerger.restoration titleFails).gaps.any (·.evidence == .disputed) := by decide +kernel

private def row (id description : String) (result : List (Branch String)) : PackageCase :=
  ⟨"ISDE-" ++ id,description,result,some estate.asOf,[],
    ["Vertragsumfang, Herkunft des Gegenstands, Zeitpunkt eines Verlusts oder rechtlichen Erwerbs und der tatsächlich geprüfte Ersatz sind einzeln bezeichnet."]⟩

def cases : List PackageCase := [
  row "ORIGINAL-ESTATE-ITEM-AT-SALE" "Das im veräußerten Nachlass enthaltene Boot ist beim Kauf tatsächlich vorhanden." [boat.finding base],
  row "SURROGATE-THROUGH-EXERCISE-OF-ESTATE-RIGHT" "Eine konkret abgegrenzte Forderung wurde vor dem Verkauf aus dem bezeichneten Nachlassrecht erlangt." [byClaim.finding base],
  row "INSURANCE-SUBSTITUTE-ACQUIRED-BEFORE-SALE" "Nach Zerstörung des Nachlassboots entsteht die Ersatzforderung vor dem Kauf. Eine möglicherweise spätere Auszahlung ist ein anderer Vorgang." [byDamage.finding base],
  row "EARLIER-NON-SALE-TRANSACTION-ABOUT-THE-ESTATE" "In einem konkret auf die Erbschaft bezogenen früheren Geschäft hat die Verkäuferin vor dem Kauf ein Ersatzboot erlangt." [byAnotherDeal.finding base],
  row "SUBSTITUTE-ONLY-ACQUIRED-AFTER-SALE" "Eine behauptete Ersatzposition für einen konkreten Verlust wird positiv erst nach dem Kauf erworben." [afterContract.finding base],
  row "PRE-OPENING-LOSS-CANNOT-BE-POST-OPENING-LOSS" "Das Boot ging vor dem Erbfall unter. Der eigene Erwerb eines etwaigen Nachlassrechts ist hiervon zu trennen." [lossBeforeOpening.finding base],
  row "ALIAS-OF-LOSS-WITH-CLOSING" "Schadensfall und späterer Kaufabschluss benutzen widersprüchlich dieselbe Ereigniskennung." [aliasLoss.finding base],
  row "SURROGATE-PROVENANCE-OPEN" "Die Forderung ist konkret bestimmt, die Verbindung mit dem Nachlass wurde aber noch nicht bestätigt." [unknownOrigin.finding base],
  row "FULL-VALUE-OF-CONSUMED-ITEM" "Die Verkäuferin hat den Nachlassgegenstand vor dem Kauf verbraucht. Der Käufer kannte den konkreten Vorgang beim Kauf nicht." (swallowed.findings base),
  row "FULL-VALUE-OF-GRATUITOUSLY-GIVEN-ITEM" "Der Gegenstand wurde von der Verkäuferin vor Vertragsschluss unentgeltlich veräußert. Sein Wert ist belegt." (gifted.findings base),
  row "GRATUITOUS-ENCUMBRANCE-REDUCED-VALUE" "Die vor dem Kauf unentgeltliche Belastung senkt den Wert des konkreten Gegenstands nachweislich von 2.000 auf 1.300 Euro." (encumbered.findings base),
  row "BUYER-KNOWS-ABOUT-ENCUMBRANCE-AT-CLOSING" "Beim Abschluss kennt der Käufer die konkret bezeichnete Belastung." (knownLoss.findings base),
  row "LATER-KNOWLEDGE-ONLY" "Für den Käufer ist erst nach dem Kauf eine Kenntnisakte vorhanden. Kenntnis am maßgeblichen Zeitpunkt ist offen." (knownOnlyLater.findings base),
  row "ENCUMBRANCE-DOES-NOT-REDUCE-ASSET-VALUE" "Die konkret belegte Belastung verursacht laut Bewertung keine Wertminderung. Aus diesem Befund ergibt sich keine Wertzahlung." (noDifference.findings base),
  row "INCOMPATIBLE-CURRENCIES-FOR-LOSS-VALUATION" "Die Währung der beiden Bewertungsbeträge weicht voneinander ab. Der positive Grund bleibt für eine rechtlich passend ermittelte Wertdifferenz erhalten." (foreignValuation.findings base),
  row "OTHER-PRE-SALE-LOSS" "Der Gegenstand geht vor dem Kauf auf andere als die in § 2375 Absatz 1 genannten Arten unter." (otherBefore.findings base),
  row "LOSS-AFTER-CONCLUSION-REQUIRES-SEPARATE-RISK-ASSESSMENT" "Der Untergang tritt erst nach dem Kauf ein und benötigt eine rechtlich eigenständige Gerichts- oder Risikoprüfung." (otherAfter.findings base),
  row "LEGAL-DEFECT-COMPULSORY-SHARE-BURDEN" "Eine genau zugeordnete Pflichtteilslast betrifft den bezeichneten verkauften Nachlass." [liability.finding base],
  row "MISSING-NOT-MERELY-UNPROVED-INHERITANCE-TITLE" "Der auf die zugeschriebene Erbschaft bezogene Vertrag ist wirksam. Das tatsächliche Erbrecht der Verkäuferin ist aber ausdrücklich widerlegt." [missingTitle.finding titleFails],
  row "OTHER-LEGAL-DEFECT-OUTSIDE-LIST" "Das belegte Rechtsverhältnis gehört nicht zu den enumerierten Rechtsmängeln dieses Erbschaftskaufs." [unrelatedRight.finding base],
  row "QUALITY-DEFECT-NO-FRAUD-OR-GUARANTEE" "Der sichtbare Sachmangel der Sache ist belegt. Arglist und Garantie sind nach konkreter Prüfung verneint." (ordinaryQuality.findings base),
  row "EXACT-QUALITY-DEFECT-FRAUDULENTLY-CONCEALED" "Die Verkäuferin verschweigt das konkrete Leck des Boots arglistig." (fraudulent.findings base),
  row "SPECIFIC-QUALITY-GUARANTEE" "Die Garantie betrifft nachweislich das fehlende Leck am genau erfassten Boot." (guaranteed.findings base),
  row "GUARANTEE-SCOPED-TO-SOMETHING-ELSE" "Die positive Garantie betrifft eine andere Beschaffenheit desselben Boots." (otherGuarantee.findings base),
  row "GUARANTEED-ITEM-EXCLUDED-FROM-SALE" "Die Garantie betrifft den Gegenstand, der nach dem feststehenden Vertragsumfang vom Kauf ausgenommen wurde." (excludedObject.findings base),
  row "DEBT-MERGED-AT-DEATH" "Der beim Erbfall nachweislich erloschene Anspruch gilt zwischen Verkäufer und Käufer als fortbestehend. Die Wiederherstellung ist für dieses Rechtsverhältnis konkret erforderlich." (debt.findings base),
  row "RIGHT-AND-ENCUMBRANCE-MERGED-AT-DEATH" "Das konkrete Recht und die Belastung fallen beim Erbfall zusammen." (burden.findings base),
  row "DEBT-EXPIRED-FOR-A-DIFFERENT-REASON" "Die Forderung ist schon aufgrund einer vor dem Erbfall bewirkten Leistung erloschen." (otherCause.findings base),
  row "FALSE-TITLE-CANNOT-CAUSE-INHERITANCE-MERGER" "Ein Berufungsnachweis schließt die Erbenstellung der Verkäuferin ausdrücklich aus. Eine positive Vereinigung durch diesen Erbfall ist gleichzeitig noch in der Akte behauptet." (untrueMerger.findings titleFails),
  row "RESTORATION-UNNECESSARY-FOR-THIS-RELATION" "Die Fiktion trägt, für die Parteien bedarf dieser konkret geprüfte Fall keiner Wiederherstellung." (noRestoration.findings base)]

end Examples

def package : Package := ⟨"inheritance-sale-delivery","Herausgabe, vorvertraglicher Wertverlust und besondere Haftung beim Erbschaftskauf",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceSaleDelivery
