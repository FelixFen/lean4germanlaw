import GermanLegalLean.Statutes.BGB.ConsumerRepairEntitlement

namespace GermanLegalLean.BGB.ConsumerRepairDuties

open ConsumerRepairEntitlement (Facts GoodsRef RepairRef)
open PerformanceBreach (Occurrence Record)

abbrev partsToolsSource := "bgb.479c.1.affordable-availability-of-parts-and-tools"
abbrev serviceInfoSource := "bgb.479d.1.1.free-accessible-clear-repair-service-information"
abbrev guidePriceSource := "bgb.479d.2.1.open-website-with-guide-prices"
abbrev priceRulesSource := "bgb.479d.2.2.price-disclosure-regulation-unaffected"
abbrev techniqueSource := "bgb.479e.1.no-hardware-or-software-barriers-without-justification"
abbrev compatiblePartsSource := "bgb.479e.2.no-obstruction-of-lawful-parts-used-by-independent-repairer"
abbrev agentSource := "bgb.479f.1.eu-representative-duties"
abbrev importerSource := "bgb.479f.2.importer-duties"
abbrev distributorSource := "bgb.479f.3.distributor-duties"
abbrev mandatorySource := "bgb.479g.1.cannot-rely-on-detrimental-derogation"
abbrev circumventionSource := "bgb.479g.2.application-preserved-against-circumvention"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def question (src label : String) : Guard := fact src label .unknown
private def found (id : String) (srcs : List String) (subject outcome : String) (guard : Guard)
    (event : Option Tick := none) : Branch String :=
  ⟨"consumer-repair-duties-" ++ id,srcs,subject,outcome,guard,if guard.established then event else none⟩

inductive Seat where
  | memberState (state : String) (legallyEU : Evidence)
  | otherState (state : String) (legallyOutsideEU : Evidence)
  | unknown | disputed
  deriving Repr

structure ManufacturerSeat where
  manufacturer : String
  goods : GoodsRef
  relevant : ConsumerRepairEntitlement.ProofTimes
  legalSeat : Seat
  deriving Repr

def ManufacturerSeat.scope (d : ManufacturerSeat) (f : Facts) (t : Tick) (src : String) : Guard := .all [
  .check "Sitzprüfung betrifft den bezeichneten Hersteller genau dieser Ware"
    (d.manufacturer == f.manufacturer.id && d.goods == f.matter.goods),
  d.relevant.includes t f.asOf src]

def ManufacturerSeat.matches (d : ManufacturerSeat) (f : Facts) (t : Tick) (src : String)
    (outside : Bool) : Guard := .all [
  d.scope f t src,
  match d.legalSeat with
  | .memberState state .yes => .all [.check "Sitzstaat ist bezeichnet" !state.isEmpty,
      .check "Rechtlich bestätigter Herstellersitz liegt in der EU" !outside]
  | .otherState state .yes => .all [.check "Sitzstaat ist bezeichnet" !state.isEmpty,
      .check "Rechtlich bestätigter Herstellersitz liegt außerhalb der EU" outside]
  | .memberState _ .disputed | .otherState _ .disputed | .disputed =>
    fact src "Rechtlich erheblicher Sitz dieses Herstellers ist streitig" .disputed
  | _ => question src "Rechtlich erheblicher Sitz dieses Herstellers"]

inductive Role where
  | manufacturer | representative | importer | distributor
  deriving BEq, Repr

def Role.source : Role → String
  | .manufacturer | .representative => agentSource
  | .importer => importerSource
  | .distributor => distributorSource

def Role.id : Role → String
  | .manufacturer => "manufacturer"
  | .representative => "authorised-representative"
  | .importer => "importer"
  | .distributor => "distributor"

def Role.label : Role → String
  | .manufacturer => "Hersteller"
  | .representative => "Beauftragter in der Europäischen Union"
  | .importer => "Importeur der betreffenden Ware"
  | .distributor => "Vertreiber der betreffenden Ware"

structure MarketOperator where
  designation : String
  manufacturer : String
  goods : GoodsRef
  legalRole : Role
  relevant : ConsumerRepairEntitlement.ProofTimes
  occupiesRoleForThisGood : Evidence := .unknown
  establishedInEUWhereRequired : Evidence := .unknown
  deriving Repr

def MarketOperator.scope (o : MarketOperator) (f : Facts) (t : Tick) (legallyKind : Role) : Guard :=
  let src := legallyKind.source
  .all [.check "Person, Rolle, Hersteller und betreffende Ware sind derselben Lieferkette zugeordnet"
      (!o.designation.isEmpty && o.manufacturer == f.manufacturer.id && o.goods == f.matter.goods && o.legalRole == legallyKind),
    o.relevant.includes t f.asOf src,
    fact src ("Rechtsstellung für genau diese Ware ist festgestellt. " ++ legallyKind.label) o.occupiesRoleForThisGood,
    if legallyKind == .representative then
      fact src "Der konkret zugeordnete Beauftragte hat seinen rechtlich bestimmten Sitz in der Europäischen Union"
        o.establishedInEUWhereRequired
    else .top]

structure OperatorRecords where
  candidates : List MarketOperator := []
  completeForThisGood : Evidence := .unknown
  deriving Repr

def OperatorRecords.qualified (r : OperatorRecords) (f : Facts) (t : Tick) (role : Role) : List MarketOperator :=
  r.candidates.filter fun o => !(o.scope f t role).established false

def OperatorRecords.absent (r : OperatorRecords) (f : Facts) (t : Tick) (role : Role) : Guard :=
  let aux := r.qualified f t role
  .all [.deny (.any (aux.map (·.scope f t role))),
    fact role.source ("Alle einschlägigen Personen dieser Stufe für diese Ware sind vollständig geprüft. " ++ role.label)
      (if r.completeForThisGood == .no then .unknown else r.completeForThisGood)]

def OperatorRecords.selected (r : OperatorRecords) (f : Facts) (t : Tick) (role : Role) (actor : String) : Guard :=
  let candidates := r.qualified f t role
  match candidates with
  | [] => .deny (r.absent f t role)
  | [single] => .all [.check "Prüfung betrifft den rechtlich bezeichneten Adressaten dieser Stufe" (single.designation == actor),
      single.scope f t role]
  | _ => fact role.source ("Zuständiger Adressat auf dieser Stufe ist noch nicht eindeutig bestimmt. " ++ role.label)
      (if candidates.all (fun o => (o.scope f t role).established) then .disputed else .unknown)

structure Chain where
  seat : ManufacturerSeat
  representatives : OperatorRecords := {}
  importers : OperatorRecords := {}
  distributors : OperatorRecords := {}
  deriving Repr

def Chain.transfer (c : Chain) (f : Facts) (t : Tick) (src : String) : Guard :=
  .all [c.seat.matches f t src true,f.obligationAt t]

def Chain.bearer (c : Chain) (f : Facts) (t : Tick) (role : Role) (actor : String) : Guard :=
  let src := role.source
  match role with
  | .manufacturer => .all [f.scopeFacts.applies t,f.manufacturer.scope f.matter src,
    .check "Adressat ist der Hersteller der konkret bezeichneten Ware" (actor == f.manufacturer.id),
    .any [c.seat.matches f t src false,
      .all [c.seat.matches f t src true,
        .check "Die Reparaturpflichtprüfung zum gesetzlichen Übergang gehört zu dieser Ware und Arbeit"
          (f.reparable.ref == f.ref && f.impediments.ref == f.ref),
        .deny (f.obligationAt t)]]]
  | .representative => .all [c.transfer f t src,c.representatives.selected f t .representative actor]
  | .importer => .all [c.transfer f t src,c.representatives.absent f t .representative,c.importers.selected f t .importer actor]
  | .distributor => .all [c.transfer f t src,c.representatives.absent f t .representative,c.importers.absent f t .importer,
      c.distributors.selected f t .distributor actor]

structure Assignment where
  role : Role
  actor : String
  deriving Repr

def Assignment.applies (a : Assignment) (c : Chain) (f : Facts) (t : Tick) : Guard :=
  .all [.check "Für die geprüfte Pflicht ist eine konkrete Person benannt" !a.actor.isEmpty,c.bearer f t a.role a.actor]

def Chain.rules (c : Chain) (f : Facts) (requests : List Assignment) : List (Branch String) :=
  requests.flatMap fun a =>
    let src := a.role.source
    let subject := f.matter.subject ++ ", " ++ a.actor
    let legal := a.applies c f f.asOf
    let sourceIds := if a.role == .manufacturer then [ConsumerRepairEntitlement.requestSource] else [src]
    [found ("assigned-" ++ a.role.id) sourceIds subject
      ("Für die konkret bezeichnete Ware ist diese Person als Adressat der Herstellerpflichten festgestellt. " ++ a.role.label) legal,
     found ("actual-demand-to-" ++ a.role.id) (sourceIds ++ [ConsumerRepairEntitlement.requestSource]) subject
      "Das zugeordnete Verbraucher-Verlangen trägt für den gesetzlich bezeichneten Adressaten die konkrete Reparaturpflicht"
      (.all [legal,f.obligationAt f.asOf,f.request.guard "Wirksames Verlangen nach Reparatur bei diesem Adressaten" sourceIds
        (fun request => .all [request.scope f.matter f.ref a.actor,f.obligationAt request.demand.atTime,
          a.applies c f request.demand.atTime])])]

inductive PartOrTool where
  | sparePart | repairTool
  deriving BEq, Repr

def PartOrTool.label : PartOrTool → String
  | .sparePart => "Ein konkret zugeordnetes Ersatzteil"
  | .repairTool => "Ein konkret zugeordnetes reparaturbezogenes Werkzeug"

structure PartOffer where
  goods : GoodsRef
  actor : String
  item : String
  kind : PartOrTool
  offeredAt : Occurrence
  actuallyOffered : Evidence := .unknown
  relatedToRepairOfThisProduct : Evidence := .unknown
  appropriate : Evidence := .unknown
  detersRepair : Evidence := .unknown
  deriving Repr

def PartOffer.scope (s : PartOffer) (a : Assignment) (c : Chain) (f : Facts) : Guard := .all [
  .check "Ersatzteil oder Werkzeug und dieser verpflichtete Anbieter gehören zur konkreten Ware"
    (s.goods == f.matter.goods && s.actor == a.actor && !s.item.isEmpty),
  s.offeredAt.observed f.asOf "Angebotsvorgang für Ersatzteil oder Werkzeug" [partsToolsSource],
  a.applies c f s.offeredAt.atTime,
  fact partsToolsSource ("Reparaturbezug des Angebots zur Ware ist festgestellt. " ++ s.kind.label) s.relatedToRepairOfThisProduct]

def PartOffer.rules (s : PartOffer) (a : Assignment) (c : Chain) (f : Facts) : List (Branch String) :=
  let label := f.matter.subject ++ ", " ++ s.item
  let src := partsToolsSource
  let g := s.scope a c f
  let actual := fact src "Ersatzteil oder Werkzeug wird für die Reparatur tatsächlich angeboten" s.actuallyOffered
  let goodPrice := fact src "Preis für den bezeichneten Gegenstand ist angemessen" s.appropriate
  let discouraging := fact src "Preis für den bezeichneten Gegenstand schreckt von der Reparatur ab" s.detersRepair
  [found "must-offer-parts-or-tools-at-repair-enabling-price" [src] label
    "Benanntes Ersatzteil oder reparaturbezogenes Werkzeug muss zu einem angemessenen, nicht von der Reparatur abschreckenden Preis angeboten werden" g,
   found "part-or-tool-actually-offered-with-compliant-price" [src] label
    "Benannter Ersatzteil- oder Werkzeugpreis ist bei tatsächlichem Angebot angemessen und schreckt nicht von der Reparatur ab"
    (.all [g,actual,goodPrice,.deny discouraging]) (some s.offeredAt.atTime),
   found "offered-part-price-is-inappropriate-or-discouraging" [src] label
    "Der konkret verlangte Preis erfüllt das Angemessenheits- oder das Abschreckungsverbot des Angebots nicht"
    (.all [g,actual,.any [.deny goodPrice,discouraging]]) (some s.offeredAt.atTime),
   found "required-part-or-tool-not-offered" [src] label
    "Der konkret bezeichnete reparaturbezogene Gegenstand wird nach ausdrücklichem Befund nicht angeboten"
    (.all [g,.deny actual]) (some s.offeredAt.atTime)]

structure ServiceInformation where
  ref : RepairRef
  operator : String
  document : String
  currentAt : Tick
  offeredForTheseRepairs : Evidence := .unknown
  freeOfCharge : Evidence := .unknown
  easilyAccessible : Evidence := .unknown
  clear : Evidence := .unknown
  understandable : Evidence := .unknown
  deriving Repr

def ServiceInformation.scope (i : ServiceInformation) (a : Assignment) (c : Chain) (f : Facts) : Guard := .all [
  .check "Informationsprüfung betrifft dieselbe Reparaturpflicht und ihren Adressaten"
    (i.ref == f.ref && i.operator == a.actor && i.currentAt == f.asOf),
  f.obligationAt i.currentAt,a.applies c f i.currentAt]

def ServiceInformation.compliance (i : ServiceInformation) (a : Assignment) (c : Chain) (f : Facts) : Guard := .all [
  i.scope a c f,.check "Informationsdokument ist bestimmt" !i.document.isEmpty,
  fact serviceInfoSource "Informationen zu genau diesen Reparaturleistungen sind tatsächlich bereitgestellt" i.offeredForTheseRepairs,
  fact serviceInfoSource "Informationen sind kostenlos bereitgestellt" i.freeOfCharge,
  fact serviceInfoSource "Informationen sind leicht zugänglich" i.easilyAccessible,
  fact serviceInfoSource "Informationen sind klar" i.clear,
  fact serviceInfoSource "Informationen sind verständlich" i.understandable]

def ServiceInformation.rules (i : ServiceInformation) (a : Assignment) (c : Chain) (f : Facts) : List (Branch String) :=
  let subject := f.matter.subject ++ ", " ++ a.actor
  [found "must-inform-about-current-statutory-repair-services" [serviceInfoSource] subject
    "Solange die konkrete gesetzliche Reparaturpflicht besteht, sind Angaben zu ihr kostenlos, leicht zugänglich, klar und verständlich bereitzustellen"
    (i.scope a c f),
   found "repair-service-information-complies" [serviceInfoSource] subject
    "Die zugeordneten Reparaturinformationen wurden kostenlos, leicht zugänglich, klar und verständlich bereitgestellt"
    (i.compliance a c f) (some i.currentAt)]

structure GuidePrices where
  goods : GoodsRef
  operator : String
  website : String
  currentAt : Tick
  freelyAccessibleWebsite : Evidence := .unknown
  publishedForConsumers : Evidence := .unknown
  areCalculatedGuidePricesForTypicalRepairsOfTheseGoods : Evidence := .unknown
  priceDisclosureLawAppliesToThisDisplay : Evidence := .unknown
  deriving Repr

def GuidePrices.scope (i : GuidePrices) (a : Assignment) (c : Chain) (f : Facts) : Guard := .all [
  .check "Richtpreisprüfung betrifft dieselbe Ware und den ausgewiesenen Verpflichteten"
    (i.goods == f.matter.goods && i.operator == a.actor && i.currentAt == f.asOf),
  a.applies c f i.currentAt]

def GuidePrices.compliance (i : GuidePrices) (a : Assignment) (c : Chain) (f : Facts) : Guard := .all [
  i.scope a c f,.check "Konkrete Webseite ist bezeichnet" !i.website.isEmpty,
  fact guidePriceSource "Die Webseite mit den geprüften Richtpreisen ist frei zugänglich" i.freelyAccessibleWebsite,
  fact guidePriceSource "Die konkreten Angaben sind den Verbrauchern zur Verfügung gestellt" i.publishedForConsumers,
  fact guidePriceSource "Die Angaben sind die für typische Reparaturen der konkret erfassten Waren kalkulierten Richtpreise"
    i.areCalculatedGuidePricesForTypicalRepairsOfTheseGoods]

def GuidePrices.rules (i : GuidePrices) (a : Assignment) (c : Chain) (f : Facts) : List (Branch String) :=
  let subject := f.matter.subject ++ ", " ++ a.actor
  [found "must-publish-guide-prices-for-typical-repairs" [guidePriceSource] subject
    "Richtpreise für typische Reparaturen dieser Waren sind auf einer frei zugänglichen Webseite zur Verfügung zu stellen" (i.scope a c f),
   found "typical-repair-guide-prices-published-in-scope" [guidePriceSource] subject
    "Die für die bezeichneten Waren kalkulierten Richtpreise stehen Verbrauchern auf der bezeichneten frei zugänglichen Webseite zur Verfügung"
    (i.compliance a c f) (some i.currentAt),
   found "guide-price-publication-keeps-price-disclosure-law-separate" [priceRulesSource] subject
    "Die Richtpreispflicht lässt die Geltung der Preisangabenverordnung als eigenständige Prüfung unberührt" (i.scope a c f),
   found "price-disclosure-law-applies-under-its-own-conditions" [priceRulesSource] subject
    "Die Preisangabenverordnung ist nach ihrem eigenen festgestellten Anwendungsbereich auf die konkrete Darstellung anzuwenden"
    (.all [i.scope a c f,.check "Konkrete Webseite mit der Preisaussage ist bestimmt" !i.website.isEmpty,
      fact priceRulesSource "Die Preisangabenverordnung ist für genau diese Preisdarstellung eigenständig anwendbar"
        i.priceDisclosureLawAppliesToThisDisplay])]

inductive Technique where
  | hardware | software
  deriving BEq, Repr

def Technique.label : Technique → String
  | .hardware => "Hardwaretechnik"
  | .software => "Softwaretechnik"

structure ObstructionRef where
  repair : RepairRef
  operator : String
  barrier : String
  deriving BEq, Repr

structure Justification where
  restriction : ObstructionRef
  relevant : ConsumerRepairEntitlement.ProofTimes
  factors : String
  legitimateInThisSituation : Evidence := .unknown
  objectivelyRequiredForThisObstruction : Evidence := .unknown
  deriving Repr

def Justification.applies (j : Justification) (r : ObstructionRef) (t asOf : Tick) (src : String) : Guard := .all [
  .check "Rechtfertigung wird für genau die bezeichnete Behinderung geltend gemacht"
    (j.restriction == r && !j.factors.isEmpty),
  j.relevant.includes t asOf src,
  fact src "Der bezeichnete Faktor ist für diese konkrete Behinderung legitim" j.legitimateInThisSituation,
  fact src "Die Behinderung ist durch diesen Faktor für genau diesen Umfang objektiv gerechtfertigt"
    j.objectivelyRequiredForThisObstruction]

inductive JustificationRecord where
  | considered (reason : Justification) (otherReasonsRuledOutAtEvent : Evidence)
  | none (completeExamination : Evidence)
  | unknown | disputed
  deriving Repr

def JustificationRecord.excluded (j : JustificationRecord) (r : ObstructionRef) (t asOf : Tick)
    (src : String) : Guard :=
  match j with
  | .considered reason complete => .all [
    .check "Geprüfte Rechtfertigungsakte ist für genau diese Behinderung maßgeblich" (reason.restriction == r),
    .deny (reason.applies r t asOf src),
    fact src "Andere objektiv legitime Gründe dafür sind ausgeschlossen" (if complete == .no then .unknown else complete)]
  | .none complete => fact src "Vollständige Prüfung schließt eine objektive und legitime Rechtfertigung aus"
      (if complete == .no then .unknown else complete)
  | .unknown => question src "Objektive und legitime Rechtfertigung für diese konkrete Reparaturbehinderung"
  | .disputed => fact src "Rechtfertigung für die konkrete Behinderung ist streitig" .disputed

structure TechnicalBarrier where
  restriction : ObstructionRef
  kind : Technique
  usedAt : Occurrence
  usedByObligatedOperator : Evidence := .unknown
  impedesThisRepair : Evidence := .unknown
  legalGround : JustificationRecord := .unknown
  deriving Repr

def ObstructionRef.scope (r : ObstructionRef) (a : Assignment) (f : Facts) : Guard :=
  .check "Art und Inhaber der geprüften Behinderung sind mit der bezeichneten Reparatur verbunden"
    (r.repair == f.ref && r.operator == a.actor && !r.barrier.isEmpty)

def TechnicalBarrier.scope (b : TechnicalBarrier) (a : Assignment) (c : Chain) (f : Facts) : Guard := .all [
  b.restriction.scope a f, a.applies c f b.usedAt.atTime,
  b.usedAt.observed f.asOf ("Einsatz einer untersuchten " ++ b.kind.label) [techniqueSource],
  fact techniqueSource "Der für die Ware zuständige Verpflichtete setzt gerade diese Technik ein" b.usedByObligatedOperator,
  fact techniqueSource "Gerade diese Technik behindert die konkret zugeordnete Reparatur dieser Ware" b.impedesThisRepair]

def TechnicalBarrier.rule (b : TechnicalBarrier) (a : Assignment) (c : Chain) (f : Facts) : Branch String :=
  let src := techniqueSource
  found "technical-obstruction-prohibited" [src] (f.matter.subject ++ ", " ++ b.restriction.barrier)
    "Die eingesetzte Hardware- oder Softwaretechnik behindert genau diese Reparatur ohne rechtlich einschlägige objektive Rechtfertigung"
    (.all [b.scope a c f,b.legalGround.excluded b.restriction b.usedAt.atTime f.asOf src]) (some b.usedAt.atTime)

inductive SparePartKind where
  | genuine | used | compatible | printed3D
  deriving BEq, Repr

def SparePartKind.label : SparePartKind → String
  | .genuine => "Originalersatzteil"
  | .used => "gebrauchtes Ersatzteil"
  | .compatible => "kompatibles Ersatzteil"
  | .printed3D => "mittels 3-D-Druck hergestelltes Ersatzteil"

structure PartsBarrier where
  restriction : ObstructionRef
  blockedAt : Occurrence
  workshop : String
  part : String
  kind : SparePartKind
  independentRepairBusiness : Evidence := .unknown
  kindLegallyEstablishedForPart : Evidence := .unknown
  useBelongsToThisRepair : Evidence := .unknown
  actuallyImpactedUse : Evidence := .unknown
  compatibleWithApplicableProductSafety : Evidence := .unknown
  compatibleWithRelevantIntellectualProperty : Evidence := .unknown
  otherApplicableLegalConditionsFulfilled : Evidence := .unknown
  deriving Repr

def PartsBarrier.scope (b : PartsBarrier) (a : Assignment) (c : Chain) (f : Facts) : Guard :=
  let src := compatiblePartsSource
  .all [b.restriction.scope a f, a.applies c f b.blockedAt.atTime,
    .check "Betroffener Reparaturbetrieb und getypter Ersatzteilgegenstand sind bestimmt"
      (!b.workshop.isEmpty && !b.part.isEmpty),
    b.blockedAt.observed f.asOf "Verwendung dieses Ersatzteils durch den Reparaturbetrieb wird behindert" [src],
    fact src "Der konkret betroffene Reparaturbetrieb ist unabhängig" b.independentRepairBusiness,
    fact src ("Art des Ersatzteils ist für diesen Gegenstand festgestellt. " ++ b.kind.label) b.kindLegallyEstablishedForPart,
    fact src "Verwendung genau dieses Ersatzteils gehört zu dieser Reparatur" b.useBelongsToThisRepair,
    fact src "Der Verpflichtete behindert die Verwendung tatsächlich" b.actuallyImpactedUse,
    fact src "Das Teil genügt den in diesem Fall anwendbaren Anforderungen an Produktsicherheit" b.compatibleWithApplicableProductSafety,
    fact src "Das Teil genügt den in diesem Fall anwendbaren Anforderungen zum geistigen Eigentum" b.compatibleWithRelevantIntellectualProperty,
    fact src "Die Verwendung des Teils genügt den übrigen konkret anwendbaren Rechtsanforderungen" b.otherApplicableLegalConditionsFulfilled]

def PartsBarrier.rule (b : PartsBarrier) (a : Assignment) (c : Chain) (f : Facts) : Branch String :=
  let src := compatiblePartsSource
  found "obstruction-of-lawful-parts-at-independent-repairer-prohibited" [src] (f.matter.subject ++ ", " ++ b.part)
    "Der Verpflichtete darf die Verwendung dieses rechtmäßig verwendbaren Ersatzteils durch den bezeichneten unabhängigen Reparaturbetrieb nicht behindern"
    (b.scope a c f) (some b.blockedAt.atTime)

inductive ProtectedPosition where
  | scopeOfSubtitle | repair | sparePartsAndTools | information | obstruction | responsibility | prohibitionOnDerogation
  | outside | unknown | disputed
  deriving Repr

def ProtectedPosition.scope (position : ProtectedPosition) (source : String) : Guard :=
  match position with
  | .outside => .bottom
  | .unknown => question source "Bezeichnete Vorschrift gehört zum geschützten Reparaturuntertitel"
  | .disputed => fact source "Zuordnung zum Schutzbereich des Reparaturuntertitels ist streitig" .disputed
  | _ => .top

structure AntiEvasion where
  ref : RepairRef
  design : String
  consumer : String
  invokingOperator : String
  relatesTo : ProtectedPosition
  occurred : Occurrence
  adverseAgreementForConsumerEstablished : Evidence := .unknown
  neverthelessCircumventsThisProtectedPosition : Evidence := .unknown
  deriving Repr

def AntiEvasion.scope (g : AntiEvasion) (f : Facts) (source : String) : Guard := .all [
  .check "Abrede oder Gestaltung ist derselben konkret bezeichneten Ware und Reparatur zugeordnet"
    (g.ref == f.ref && g.consumer == f.matter.sale.buyer && !g.design.isEmpty),
  g.occurred.observed f.asOf "Bezeichnete Abrede oder anderweitige Gestaltung" [source],
  f.scopeFacts.applies g.occurred.atTime,
  g.relatesTo.scope source]

def AntiEvasion.rules (g : AntiEvasion) (a : Assignment) (c : Chain) (f : Facts) : List (Branch String) :=
  let subject := f.matter.subject ++ ", " ++ g.design
  [found "operator-cannot-rely-on-detrimental-derogation" [mandatorySource] subject
    "Der bezeichnete Hersteller oder nach § 479f Verpflichtete kann sich für die konkret bezeichnete Schutzfrage nicht auf die nachteilige Abrede berufen"
    (.all [g.scope f mandatorySource,a.applies c f g.occurred.atTime,
      .check "Die bezeichnete nachteilige Abrede wird im selben abgegrenzten Adressatenkreis beurteilt"
        (g.invokingOperator == a.actor),
      fact mandatorySource "Es besteht die konkret bezeichnete Vereinbarung, die zum Nachteil des Verbrauchers abweicht"
        g.adverseAgreementForConsumerEstablished]),
   found "statutory-protection-applies-despite-circumvention" [circumventionSource] subject
    "Die konkrete Schutzvorschrift gilt für den Fall der nachgewiesenen Umgehung durch eine anderweitige Gestaltung"
    (.all [g.scope f circumventionSource,
      fact circumventionSource "Die anderweitige Gestaltung umgeht gerade die bezeichnete gesetzliche Verbraucherposition"
        g.neverthelessCircumventsThisProtectedPosition])]


namespace Examples

open ConsumerRepairEntitlement (AnnexMembership Impediments Maker Matter ProofTimes PurchaseRights
  ReparabilityObligation RepairRequest ScopeFacts)

set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

private def seller := "Technikmarkt L"
private def buyer := "Frieda"
private def producer := "Herstellung H"
private def agent := "Inländische Vertretung V"
private def importer := "Einfuhr I"
private def distributor := "Vertrieb D"
private def asOf : Tick := 90
private def episode (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def times : ProofTimes := ⟨10,asOf,.yes⟩
private def good : Matter := ⟨⟨"Individueller Kauf Z",seller,buyer,"Elektronisches Gerät A",episode "Verbraucherkauf" 10,asOf,.yes,.no⟩,
  .given .yes,"Bezeichnetes Bauteil kann nicht angesprochen werden",.yes,.yes,none⟩
private def group : AnnexMembership :=
  ⟨good.goods,"Nach Sachprüfung belegte Gerätegruppe","Hier als Fallprämisse bestimmter Anhang II",times,.yes⟩
private def noOldRight : PurchaseRights := ⟨good.issue,times,.no,.no,.no,.no,.no⟩
private def title : ScopeFacts := ⟨good,group,noOldRight⟩
private def job := "Reparatur des zugeordneten gesperrten Bauteils"
private def ref : RepairRef := ⟨good.issue,job,producer⟩
private def maker : Maker := ⟨producer,good.goods,.yes⟩
private def withinRepairs : ReparabilityObligation :=
  ⟨ref,"Im Fall bestimmter EU-Rechtsakt zum Warenmodell","Einsatz des bezeichneten Bauteils",times,.yes⟩
private def notImpossible : Impediments := ⟨ref,times,.no,.no⟩
private def record (value : α) : Record α := ⟨some value,.yes⟩
private def noRecord : Record α := ⟨none,.yes⟩
private def base : Facts := ⟨title,maker,job,withinRepairs,notImpossible,noRecord⟩
private def unable : Facts := { base with impediments := { notImpossible with physicallyImpossible := .yes } }
private def wrongScope : Facts := { base with scopeFacts := { title with membership := { group with listedInApplicableAnnexII := .no } } }
private def called (actor : String) : Facts :=
  { base with request := record ⟨ref,episode "Fristgerecht der Rolle zugeordnetes Reparaturverlangen" 50,buyer,actor,.yes⟩ }
private def seat : ManufacturerSeat := ⟨producer,good.goods,times,.memberState "DE" .yes⟩
private def noOperator : OperatorRecords := ⟨[],.yes⟩
private def domestic : Chain := ⟨seat,noOperator,noOperator,noOperator⟩
private def further (person : String) (role : Role) : MarketOperator :=
  ⟨person,producer,good.goods,role,times,.yes,.yes⟩
private def validRepresentative := further agent .representative
private def validImporter := further importer .importer
private def validDistributor := further distributor .distributor
private def global : Chain := ⟨{ seat with legalSeat := .otherState "CA" .yes },
  ⟨[validRepresentative],.yes⟩,⟨[validImporter],.yes⟩,⟨[validDistributor],.yes⟩⟩
private def viaImporter : Chain := { global with representatives := noOperator }
private def viaDistributor : Chain := { viaImporter with importers := noOperator }
private def agentOpen : Chain := { global with representatives := {} }
private def openRepresentativeCandidate : Chain := { global with representatives := ⟨[
  { validRepresentative with establishedInEUWhereRequired := .unknown }],.yes⟩ }
private def importerOpen : Chain := { viaImporter with importers := {} }
private def wrongAgent : Chain := { global with representatives := ⟨[
  { validRepresentative with goods := { good.goods with product := "Fremdes Gerät" } }],.yes⟩ }
private def nonEURepresentative : Chain := { global with representatives := ⟨[
  { validRepresentative with establishedInEUWhereRequired := .no }],.yes⟩ }
private def twoRepresentatives : Chain := { global with representatives :=
  ⟨[validRepresentative,{ validRepresentative with designation := "Andere inländische Vertretung" }],.yes⟩ }
private def disputedSeat : Chain := { global with seat := { global.seat with legalSeat := .disputed } }
private def disprovedSeat : Chain := { global with seat := { global.seat with legalSeat := .memberState "DE" .no } }
private def assignsManufacturer : Assignment := ⟨.manufacturer,producer⟩
private def assignsAgent : Assignment := ⟨.representative,agent⟩
private def assignsImporter : Assignment := ⟨.importer,importer⟩
private def assignsDistributor : Assignment := ⟨.distributor,distributor⟩

private def observation (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

private def outcome (rules : List (Branch String)) (id : String) (status : Evidence) : Bool :=
  ((rules.find? (·.id == "consumer-repair-duties-" ++ id)).map (fun b => observation b.guard)) == some status

theorem responsibility_follows_the_eu_seat_and_the_order_of_proved_operator_levels :
    (assignsManufacturer.applies domestic base asOf).established = true ∧
    (assignsAgent.applies domestic base asOf).established false = true ∧
    (assignsAgent.applies global base asOf).established = true ∧
    (assignsImporter.applies global base asOf).established false = true ∧
    (assignsDistributor.applies global base asOf).established false = true ∧
    (assignsImporter.applies viaImporter base asOf).established = true ∧
    (assignsDistributor.applies viaImporter base asOf).established false = true ∧
    (assignsDistributor.applies viaDistributor base asOf).established = true ∧
    (assignsAgent.applies global unable asOf).established false = true := by decide

theorem open_or_contradictory_evidence_does_not_authorise_a_lower_role :
    observation (assignsImporter.applies agentOpen base asOf) = .unknown ∧
    observation (assignsImporter.applies openRepresentativeCandidate base asOf) = .unknown ∧
    observation (assignsDistributor.applies importerOpen base asOf) = .unknown ∧
    observation (assignsAgent.applies twoRepresentatives base asOf) = .disputed ∧
    (assignsImporter.applies twoRepresentatives base asOf).established false = true ∧
    observation (assignsAgent.applies disputedSeat base asOf) = .disputed ∧
    observation (assignsAgent.applies disprovedSeat base asOf) = .unknown ∧
    (assignsImporter.applies wrongAgent base asOf).established = true ∧
    (assignsImporter.applies nonEURepresentative base asOf).established = true := by decide

theorem importer_requires_proved_absence_of_this_goods_eu_representative
    (c : Chain) (f : Facts) (t : Tick) (actor : String) :
    (c.bearer f t .importer actor).established = true →
      (c.representatives.absent f t .representative).established = true := by
  intro effective
  unfold Chain.bearer Guard.established at effective
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp effective).2).1

theorem a_precedence_record_does_not_itself_make_an_unrequested_repair_due :
    (outcome (global.rules base [assignsAgent]) "assigned-authorised-representative" .yes &&
      outcome (global.rules base [assignsAgent]) "actual-demand-to-authorised-representative" .no &&
      outcome (global.rules (called agent) [assignsAgent]) "actual-demand-to-authorised-representative" .yes &&
      outcome (global.rules (called producer) [assignsAgent]) "actual-demand-to-authorised-representative" .no &&
      outcome (viaImporter.rules (called importer) [assignsImporter]) "actual-demand-to-importer" .yes &&
      outcome (viaDistributor.rules (called distributor) [assignsDistributor]) "actual-demand-to-distributor" .yes) = true := by decide

private def spare : PartOffer := ⟨good.goods,producer,"Genau bezeichnetes Ersatzteil E",.sparePart,
  episode "Tatsächliches Teileangebot" 62,.yes,.yes,.yes,.no⟩
private def tool : PartOffer := { spare with item := "Konkret benötigtes Werkzeug W", kind := .repairTool }
private def noOffer := { spare with actuallyOffered := .no }
private def inappropriate := { spare with appropriate := .no }
private def discouraging := { tool with detersRepair := .yes }
private def adequacyOpen := { spare with detersRepair := .unknown }
private def foreignPart := { spare with goods := { good.goods with product := "Völlig anderes Gerät" } }

theorem price_must_be_reasonable_and_must_not_discourage_this_repair :
    (outcome (spare.rules assignsManufacturer domestic base) "part-or-tool-actually-offered-with-compliant-price" .yes &&
      outcome (tool.rules assignsManufacturer domestic base) "part-or-tool-actually-offered-with-compliant-price" .yes &&
      outcome (noOffer.rules assignsManufacturer domestic base) "required-part-or-tool-not-offered" .yes &&
      outcome (inappropriate.rules assignsManufacturer domestic base) "offered-part-price-is-inappropriate-or-discouraging" .yes &&
      outcome (discouraging.rules assignsManufacturer domestic base) "offered-part-price-is-inappropriate-or-discouraging" .yes &&
      outcome (adequacyOpen.rules assignsManufacturer domestic base) "part-or-tool-actually-offered-with-compliant-price" .unknown &&
      outcome (foreignPart.rules assignsManufacturer domestic base) "must-offer-parts-or-tools-at-repair-enabling-price" .no) = true := by decide

private def service : ServiceInformation := ⟨ref,producer,"Aktuelle Reparaturleistungsübersicht S",asOf,.yes,.yes,.yes,.yes,.yes⟩
private def paidService := { service with freeOfCharge := .no }
private def clearOpen := { service with clear := .unknown }
private def guide : GuidePrices := ⟨good.goods,producer,"Frei zugängliche Herstellerseite",asOf,.yes,.yes,.yes,.unknown⟩
private def closedGuide := { guide with freelyAccessibleWebsite := .no }
private def wrongGuide := { guide with areCalculatedGuidePricesForTypicalRepairsOfTheseGoods := .no }
private def separatePanGV := { guide with priceDisclosureLawAppliesToThisDisplay := .yes }

theorem service_information_and_typical_repair_prices_have_different_conditions :
    (outcome (service.rules assignsManufacturer domestic base) "repair-service-information-complies" .yes &&
      outcome (paidService.rules assignsManufacturer domestic base) "repair-service-information-complies" .no &&
      outcome (clearOpen.rules assignsManufacturer domestic base) "repair-service-information-complies" .unknown &&
      outcome (service.rules assignsManufacturer domestic unable) "must-inform-about-current-statutory-repair-services" .no &&
      outcome (guide.rules assignsManufacturer domestic unable) "must-publish-guide-prices-for-typical-repairs" .yes &&
      outcome (guide.rules assignsManufacturer domestic wrongScope) "must-publish-guide-prices-for-typical-repairs" .no &&
      outcome (closedGuide.rules assignsManufacturer domestic base) "typical-repair-guide-prices-published-in-scope" .no &&
      outcome (wrongGuide.rules assignsManufacturer domestic base) "typical-repair-guide-prices-published-in-scope" .no &&
      outcome (guide.rules assignsManufacturer domestic base) "price-disclosure-law-applies-under-its-own-conditions" .unknown &&
      outcome (separatePanGV.rules assignsManufacturer domestic base) "price-disclosure-law-applies-under-its-own-conditions" .yes) = true := by decide

private def brake : ObstructionRef := ⟨ref,producer,"Sperre des Bauteils"⟩
private def hardware : TechnicalBarrier := ⟨brake,.hardware,episode "Reparaturtechnisch unangemessen verriegelt" 67,
  .yes,.yes,.none .yes⟩
private def software := { hardware with kind := .software }
private def proofOfGround : Justification :=
  ⟨brake,times,"Geprüfter immaterialgüterrechtlicher Schutz im konkreten Umfang",.yes,.yes⟩
private def justified := { software with legalGround := .considered proofOfGround .yes }
private def claimedIPButNotObjective : TechnicalBarrier :=
  { software with legalGround := .considered { proofOfGround with objectivelyRequiredForThisObstruction := .no } .yes }
private def justificationOpen := { software with legalGround := .unknown }
private def otherGround : TechnicalBarrier :=
  { software with legalGround := .considered { proofOfGround with restriction := { brake with barrier := "Andere Technik" } } .yes }
private def compatible : PartsBarrier := ⟨brake,episode "Versperrt rechtmäßiges Ersatzteil" 68,"Unabhängige Werkstatt X",
  "Bauelement zugelassener Spezifikation",.compatible,.yes,.yes,.yes,.yes,.yes,.yes,.yes⟩
private def printing := { compatible with kind := .printed3D }
private def original := { compatible with kind := .genuine }
private def used := { compatible with kind := .used }
private def unsafePart := { compatible with compatibleWithApplicableProductSafety := .no }
private def patentOpen := { compatible with compatibleWithRelevantIntellectualProperty := .unknown }
private def dependentShop := { compatible with independentRepairBusiness := .no }

theorem technical_limits_use_objective_legitimacy_and_the_same_obstruction :
    ((hardware.rule assignsManufacturer domestic base).supported &&
      (software.rule assignsManufacturer domestic base).supported &&
      (justified.rule assignsManufacturer domestic base).guard.established false &&
      (claimedIPButNotObjective.rule assignsManufacturer domestic base).supported &&
      observation (justificationOpen.rule assignsManufacturer domestic base).guard == .unknown &&
      (otherGround.rule assignsManufacturer domestic base).guard.established false) = true := by decide

theorem each_statutory_kind_of_spare_part_needs_lawfulness_and_an_independent_workshop :
    ((compatible.rule assignsManufacturer domestic base).supported &&
      (printing.rule assignsManufacturer domestic base).supported &&
      (original.rule assignsManufacturer domestic base).supported &&
      (used.rule assignsManufacturer domestic base).supported &&
      (unsafePart.rule assignsManufacturer domestic base).guard.established false &&
      observation (patentOpen.rule assignsManufacturer domestic base).guard == .unknown &&
      (dependentShop.rule assignsManufacturer domestic base).guard.established false) = true := by decide

private def adverse : AntiEvasion := ⟨ref,"Ausschluss der gesetzlich zugewiesenen Reparatur",buyer,producer,.repair,
  episode "Unterschriebene nachteilige Abrede" 40,.yes,.no⟩
private def noDisadvantage := { adverse with adverseAgreementForConsumerEstablished := .no }
private def circumvents := { adverse with
  design := "Getrennt vermarktete Entgeltkonstruktion zum Umgehen der Schutzposition"
  adverseAgreementForConsumerEstablished := .no
  neverthelessCircumventsThisProtectedPosition := .yes }
private def circumventionOpen := { circumvents with neverthelessCircumventsThisProtectedPosition := .unknown }
private def outsideSubject := { circumvents with relatesTo := .outside }
private def unrelatedActor := { adverse with invokingOperator := "Nicht zugeordnete weitere Gesellschaft" }
private def adverseImporter := { adverse with invokingOperator := importer }

theorem no_reliance_on_detrimental_agreement_and_no_circumvention_are_distinct_rules :
    (outcome (adverse.rules assignsManufacturer domestic base) "operator-cannot-rely-on-detrimental-derogation" .yes &&
      outcome (adverse.rules assignsManufacturer domestic base) "statutory-protection-applies-despite-circumvention" .no &&
      outcome (noDisadvantage.rules assignsManufacturer domestic base) "operator-cannot-rely-on-detrimental-derogation" .no &&
      outcome (unrelatedActor.rules assignsManufacturer domestic base) "operator-cannot-rely-on-detrimental-derogation" .no &&
      outcome (adverseImporter.rules assignsImporter viaImporter base) "operator-cannot-rely-on-detrimental-derogation" .yes &&
      outcome (circumvents.rules assignsManufacturer domestic base) "statutory-protection-applies-despite-circumvention" .yes &&
      outcome (circumventionOpen.rules assignsManufacturer domestic base) "statutory-protection-applies-despite-circumvention" .unknown &&
      outcome (outsideSubject.rules assignsManufacturer domestic base) "statutory-protection-applies-despite-circumvention" .no) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "REPARATURSCHUTZ-" ++ id, description, findings, asOf := some asOf,
    issues := ["Fallbezogene Zugehörigkeit zu §§ 479a–479b und unionsrechtliche Voraussetzungen aus dem vorgelagerten Paket."] }

private def chainCase (id description : String) (chain : Chain) (f : Facts := base) : PackageCase :=
  demo id description (chain.rules f [assignsManufacturer,assignsAgent,assignsImporter,assignsDistributor])

def cases : List PackageCase := [
  chainCase "HERSTELLER-IN-EU" "Herstellersitz in der EU ist festgestellt. Keine zugeordnete Übernahme der Pflichten nach § 479f." domestic,
  chainCase "EU-BEAUFTRAGTER-VOR-IMPORTEUR" "Sitz außerhalb der EU. Beauftragter, Importeur und Vertreiber existieren für dieselbe Ware. Der EU-Beauftragte ist vorrangig." global,
  chainCase "IMPORTEUR-OHNE-BEAUFTRAGTEN" "Kein EU-Beauftragter für diese Ware nach vollständiger Prüfung. Der hierzu zugeordnete Importeur ist Adressat." viaImporter,
  chainCase "VERTREIBER-NUR-OHNE-HOEHERE-STUFEN" "Kein Beauftragter und kein Importeur dieser Ware sind nach vollständiger Prüfung vorhanden." viaDistributor,
  chainCase "BEAUFTRAGTENAKTE-OFFEN" "Die Existenz eines EU-Beauftragten ist offen. Der belegte Importeur wird dadurch allein noch nicht zuständig." agentOpen,
  chainCase "EU-SITZ-DES-BEAUFTRAGTEN-OFFEN" "Konkreter Beauftragter als Kandidat, seine erforderliche EU-Niederlassung ist offen." openRepresentativeCandidate,
  chainCase "IMPORTEURSAKTE-OFFEN" "Kein Beauftragter, aktenmäßig aber offener Importeur. Der bekannte Vertreiber ist allein kein Ersatz." importerOpen,
  chainCase "FREMDER-BEAUFTRAGTER" "Der genannte Beauftragte gehört einer anderen Ware an. Die vollständige Akte für diese Ware trägt den Importeur." wrongAgent,
  chainCase "BEAUFTRAGTER-AUSSERHALB-EU" "Der Vertreter hat ausdrücklich keinen EU-Sitz. Importeur dieser Ware ist belegt." nonEURepresentative,
  chainCase "KONKURRIERENDE-BEAUFTRAGTE" "Zwei unterschiedliche EU-Beauftragte sind als zuständig angegeben. Die Zuordnung bleibt streitig." twoRepresentatives,
  chainCase "SITZ-STREITIG" "Widersprechende Angaben zum Herstellersitz." disputedSeat,
  chainCase "SITZ-IN-DE-WIDERLEGT-AKTUELLER-SITZ-OFFEN" "Der bezeichnete deutsche Sitz ist nicht belegt. Ein Auslandsitz wird daraus nicht hergeleitet." disprovedSeat,
  chainCase "KEINE-479B-REPARATURPFLICHT" "Die konkrete Reparatur ist aufgrund ausdrücklichen Befunds nicht möglich. Der Stellvertretungstatbestand der betrachteten Pflicht ist nicht erfüllt." global unable,
  chainCase "VERLANGEN-BEI-BEAUFTRAGTEM" "Der Verbraucher verlangt Reparatur bei der EU-Beauftragten für genau diese Pflicht." global (called agent),
  chainCase "VERLANGEN-NUR-BEI-AUSLANDSHERSTELLER" "Die Erklärungsakte richtet sich ausschließlich an den Hersteller, der im geprüften Modell nicht der zuständige EU-Beauftragte ist." global (called producer),
  chainCase "VERLANGEN-BEI-IMPORTEUR" "Eine vollständig geprüfte Akte schließt den Beauftragten aus. Das Reparaturverlangen geht an den Importeur." viaImporter (called importer),
  chainCase "VERLANGEN-BEI-VERTREIBER" "Verlangen richtet sich an die zuständige dritte Stufe, nachdem beide höheren Stufen belegt fehlen." viaDistributor (called distributor),
  demo "ERSATZTEIL-ANGEMESSEN" "Das identifizierte Ersatzteil wird zu einem angemessenen und nicht abschreckenden Preis angeboten." (spare.rules assignsManufacturer domestic base),
  demo "WERKZEUG-ANGEMESSEN" "Das konkret reparaturbezogene Werkzeug wird zu einem angemessenen und nicht abschreckenden Preis angeboten." (tool.rules assignsManufacturer domestic base),
  demo "TEIL-OHNE-ANGEBOT" "Das reparaturbezogene Ersatzteil wird nach belegtem Befund nicht angeboten." (noOffer.rules assignsManufacturer domestic base),
  demo "PREIS-UNANGEMESSEN" "Tatsächlich verlangter Preis ist im konkret bezeichneten Fall nicht angemessen." (inappropriate.rules assignsManufacturer domestic base),
  demo "WERKZEUGPREIS-ABSCHRECKEND" "Der Preis wird als abschreckend beurteilt. Angemessenheit ist als eigenständige Frage erfasst." (discouraging.rules assignsManufacturer domestic base),
  demo "ABSCHRECKUNG-OFFEN" "Preisangemessenheit ist belegt, ob der Preis die Reparatur abschreckt, bleibt offen." (adequacyOpen.rules assignsManufacturer domestic base),
  demo "FREMDES-ERSATZTEIL" "Bezeichnetes Angebot gehört einer anderen Ware an." (foreignPart.rules assignsManufacturer domestic base),
  demo "LEISTUNGSINFORMATION-VOLLSTAENDIG" "Die kostenlose, auffindbare, klare und verständliche Leistungsinformation ist für genau diese Reparatur belegt." (service.rules assignsManufacturer domestic base),
  demo "INFORMATION-NUR-GEGEN-ENTGELT" "Die Information ist gebührenpflichtig. Die Pflicht zur kostenlosen Bereitstellung besteht." (paidService.rules assignsManufacturer domestic base),
  demo "KLARHEIT-OFFEN" "Die Klarheit der angebotenen Reparaturinformationen ist ungeklärt." (clearOpen.rules assignsManufacturer domestic base),
  demo "RICHTPREIS-UNABHAENGIG-VOM-GERAETEBEFUND" "Die Preiswebsite betrifft typisch reparierbare Geräte dieser Gruppe. Aktuell untersuchter individueller Reparaturvorgang ist unmöglich." (service.rules assignsManufacturer domestic unable ++ guide.rules assignsManufacturer domestic unable),
  demo "RICHTPREIS-ANDERE-GRUPPE" "Das konkret geprüfte Gerät liegt außerhalb der Produktgruppe in § 479a." (guide.rules assignsManufacturer domestic wrongScope),
  demo "RICHTPREIS-WEBSITE-GESPERRT" "Zugeordnete Preisseite ist für Verbraucher nicht frei zugänglich." (closedGuide.rules assignsManufacturer domestic base),
  demo "RICHTPREIS-NICHT-TYPISCH" "Preise beziehen sich nicht auf typische Reparaturen dieser Waren." (wrongGuide.rules assignsManufacturer domestic base),
  demo "PANGV-EIGENE-VORAUSSETZUNGEN" "Für die konkret dargestellten Preise wurde auch der eigene Anwendungsbereich der Preisangabenverordnung festgestellt." (separatePanGV.rules assignsManufacturer domestic base),
  demo "HARDWARE-SPERRE" "Diese Hardware behindert die identifizierte Reparatur. Rechtlich legitime und objektive Faktoren sind ausdrücklich ausgeschlossen." [hardware.rule assignsManufacturer domestic base],
  demo "SOFTWARE-SPERRE" "Belegte Softwaresperre mit identischer rechtlicher Lage." [software.rule assignsManufacturer domestic base],
  demo "TECHNIK-OBJEKTIV-GERECHTFERTIGT" "Eine konkret einschlägige, legitime und objektive Rechtfertigung ist bestätigt." [justified.rule assignsManufacturer domestic base],
  demo "IP-BLOSS-ANGEFUEHRT" "Geistiges Eigentum ist als Begründung angeführt, die Behinderung ist dadurch objektiv nicht gerechtfertigt und weitere Gründe sind ausgeschlossen." [claimedIPButNotObjective.rule assignsManufacturer domestic base],
  demo "RECHTFERTIGUNG-OFFEN" "Ob eine konkret einschlägige Rechtfertigung besteht, bleibt ungeklärt." [justificationOpen.rule assignsManufacturer domestic base],
  demo "RECHTFERTIGUNG-FUER-FREMDE-SPERRE" "Der eingereichte Rechtfertigungsbeleg betrifft einen anderen technischen Eingriff." [otherGround.rule assignsManufacturer domestic base],
  demo "ORIGINALTEIL-BEHINDERT" "Rechtmäßiges Originalersatzteil. Verwendung durch unabhängige Werkstatt behindert." [original.rule assignsManufacturer domestic base],
  demo "GEBRAUCHTTEIL-BEHINDERT" "Rechtmäßig verwendbares gebrauchtes Ersatzteil wird bei einer unabhängigen Werkstatt behindert." [used.rule assignsManufacturer domestic base],
  demo "KOMPATIBLES-TEIL-BEHINDERT" "Mit Produktsicherheit und IP-Recht vereinbares kompatibles Ersatzteil." [compatible.rule assignsManufacturer domestic base],
  demo "GEDRUCKTES-TEIL-BEHINDERT" "Rechtmäßig verwendbares mittels 3-D-Druck hergestelltes Ersatzteil einer unabhängigen Werkstatt." [printing.rule assignsManufacturer domestic base],
  demo "PRODUKTSICHERHEIT-FEHLT" "Der konkret bezeichnete Teil erfüllt die einschlägige Produktsicherheitsanforderung nicht." [unsafePart.rule assignsManufacturer domestic base],
  demo "IP-KONFORMITAET-OFFEN" "Rechtmäßigkeit des Ersatzteils im einschlägigen Schutzbereich des geistigen Eigentums bleibt offen." [patentOpen.rule assignsManufacturer domestic base],
  demo "NICHT-UNABHAENGIGE-WERKSTATT" "Die ausdrücklich nicht unabhängige Werkstatt erfüllt den speziellen Tatbestand in Satz 2 nicht." [dependentShop.rule assignsManufacturer domestic base],
  demo "BENACHTEILIGENDE-ABREDE" "Hersteller beruft sich auf eine konkret benachteiligende Abrede." (adverse.rules assignsManufacturer domestic base),
  demo "IMPORTEUR-BENACHTEILIGENDE-ABREDE" "Der zugewiesene Importeur beruft sich auf dieselbe konkret benachteiligende Abrede." (adverseImporter.rules assignsImporter viaImporter base),
  demo "KEIN-VERBRAUCHERNACHTEIL" "Konkrete Abweichung ist für den Verbraucher nach dem bezeichneten Befund nicht nachteilig." (noDisadvantage.rules assignsManufacturer domestic base),
  demo "ABREDE-BERUFUNG-FREMDER-AKTEUR" "Der Akteur, der sich auf die Vereinbarung beruft, ist dem konkret bezeichneten Verpflichteten nicht zugeordnet." (unrelatedActor.rules assignsManufacturer domestic base),
  demo "UMGEHUNG" "Die konkret bezeichnete wirtschaftliche Gestaltung umgeht eine Schutzposition dieses Untertitels." (circumvents.rules assignsManufacturer domestic base),
  demo "UMGEHUNG-OFFEN" "Rechtliche Einordnung der vermeintlichen Umgehung bleibt offen." (circumventionOpen.rules assignsManufacturer domestic base),
  demo "UMGEHUNG-AUSSERHALB-UNTERTITELS" "Die bezeichnete Vorschrift liegt außerhalb des Reparaturuntertitels." (outsideSubject.rules assignsManufacturer domestic base)]

end Examples

def package : Package where
  id := "consumer-repair-duties"
  title := "Ersatzteile, Informationen, Reparaturhindernisse, Zuständigkeit und Umgehungsschutz (§§ 479c–479g BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.ConsumerRepairDuties
