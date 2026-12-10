import GermanLegalLean.Statutes.BGB.ChildAdvancementFunding
import GermanLegalLean.Statutes.BGB.GiftDefectLiability

namespace GermanLegalLean.BGB.ChildAdvancementDefects

open ChildAdvancementFunding
open PaidBusinessManagement (fact gap)
open AvoidanceGrounds (Moment Observation)
open GiftDefectLiability (DefectKind DefectEvidence DamageCause ItemSpecification LegalSaleProvision PhysicalClaim WarrantyTarget compareEvents sameTime)

structure WarrantyReview where
  ownership : OwnershipReview
  personallyOwesWarrantyIfChildFunded : Evidence := .unknown
  deriving Repr

def WarrantyReview.advance (r : WarrantyReview) : Advance := r.ownership.advance

def WarrantyReview.applies (r : WarrantyReview) : Guard := .all [
  r.advance.qualifies defectsSource,
  .any [r.ownership.documented .parentsOwn defectsSource,
    .all [
      .any [r.ownership.documented .childsOwn defectsSource,
        r.ownership.presumedChildFunding .father,r.ownership.presumedChildFunding .mother],
      fact defectsSource "Der Ausstattende haftet für diesen Vorgang auch im konkret geprüften Kindesvermögenszweig persönlich"
        r.personallyOwesWarrantyIfChildFunded]]]

structure Act where
  id : String
  observation : Observation
  deriving Repr

def Act.seen (a : Act) (r : WarrantyReview) (source description : String) : Guard := .all [
  .check "Der amtlich oder privat belegte Vorgang ist identifiziert" !a.id.isEmpty,
  a.observation.seen r.advance.asOf description [source]]

def chronology (source : String) (events : List Act) : Guard :=
  if events.any (fun x => events.any (fun y =>
    x.id == y.id && !x.id.isEmpty &&
      (match x.observation.when?,y.observation.when? with
       | some a,some b => !sameTime a b
       | _,_ => false))) then
    fact source "Dieselbe bestätigte Ereigniskennung hat verschiedene maßgebliche Zeiten" .disputed
  else .top

def advancementAct (a : Advance) : Act := ⟨a.eventId,a.occurred⟩

structure DefectKey where
  advance : AdvanceKey
  defect : String
  kind : DefectKind
  deriving BEq, Repr

structure Defect where
  binding : AdvanceBinding
  key : DefectKey
  materialAt : Observation
  evidence : DefectEvidence
  objectBelongsToTheExactScope: Evidence := .unknown
  deriving Repr

/-- Das Format der bereits geprüften Mangelklassifikation benennt die Anspruchsrollen.
    Die Haftungsgrundlage für diese Rollen ist hier § 1624 Abs. 2. -/
def Defect.classification (d : Defect) (r : WarrantyReview) (source : String) : Guard :=
  let roles : GiftAgreementAndForm.GiftRef :=
    ⟨d.key.advance.transaction,d.key.advance.pair.parent,d.key.advance.pair.child,d.key.advance.object⟩
  let material : GiftDefectLiability.DefectFile :=
    ⟨⟨roles,d.key.advance.object,d.key.defect,d.key.kind⟩,d.materialAt,d.evidence,none⟩
  material.classified ⟨roles,r.advance.asOf,r.advance.applicableText⟩ source

def Defect.qualifies (d : Defect) (r : WarrantyReview) (expected : DefectKind) (source : String) : Guard := .all [
  d.binding.applies r.advance source,
  .check "Der Mangel ist derselben Ausstattung, genau diesem Ausschnitt und der einschlägigen Mangelart zugeordnet"
    (d.key.advance == r.advance.key && !d.key.defect.isEmpty && d.key.kind == expected),
  d.materialAt.seen r.advance.asOf "Rechtlich maßgeblicher Zustand des Ausstattungsgegenstands" [source],
  d.classification r source,
  fact source "Der betroffene Gegenstand fällt in den Gewährleistungsumfang gerade dieses Vorgangs"
    d.objectBelongsToTheExactScope]

structure Concealment where
  defect : DefectKey
  concealedAt : Act
  exactlyThisDefectWasFraudulentlyKeptFromChild : Evidence := .unknown
  deriving Repr

def Concealment.proves (h : Concealment) (d : Defect) (r : WarrantyReview) (source : String) : Guard :=
  if h.defect != d.key then gap source "Verschweigen derselben Rechts- oder Sachmangelposition"
  else .all [
    h.concealedAt.seen r source "Verschweigen des konkreten Mangels",
    compareEvents d.materialAt h.concealedAt.observation Moment.noLaterThan source
      "Der rechtlich erhebliche Mangel bestand spätestens beim Verschweigen",
    fact source "Ausgestatteter Person wurde genau dieser Mangel arglistig verschwiegen"
      h.exactlyThisDefectWasFraudulentlyKeptFromChild]

structure Loss where
  defect : DefectKey
  kind : DamageCause
  event : Act
  legallyCausedThisLoss : Evidence := .unknown
  deriving Repr

def Loss.proves (l : Loss) (d : Defect) (r : WarrantyReview) (kind : DamageCause)
    (before : Act) (source : String) : Guard :=
  let rightCause := match l.kind,kind with
    | .concealment,.concealment | .nonperformance,.nonperformance => true
    | _,_ => false
  if l.defect != d.key || !rightCause then
    gap source "Eigenständiger Schadensbeleg für denselben Mangel und die konkrete Anspruchsgrundlage"
  else .all [
    l.event.seen r source "Der zugeordnete Vermögensschaden ist eingetreten",
    chronology source [advancementAct r.advance,before,l.event],
    compareEvents before.observation l.event.observation Moment.noLaterThan source
      "Schaden entstand nicht vor der dafür maßgeblichen Ursache",
    fact source "Gerade diese Grundlage hat den nachgewiesenen Schaden rechtlich verursacht" l.legallyCausedThisLoss]

def concealmentDamages (r : WarrantyReview) (d : Defect) (h : Concealment) (l : Loss) (kind : DefectKind) : Guard :=
  let source := if kind == .legal then GiftDefectLiability.hiddenLegalSource else GiftDefectLiability.hiddenPhysicalSource
  .all [r.applies,d.qualifies r kind source,h.proves d r source,l.proves d r .concealment h.concealedAt source]

structure Acquisition where
  binding : AdvanceBinding
  promise : Act
  validPromiseOfTheSameSubject : Evidence := .unknown
  shouldAcquireThePromisedObjectAfterThePromise : Evidence := .unknown
  acquired : Act
  acquiredThePromisedObject : Evidence := .unknown
  specificationAtPromise : ItemSpecification := .unresolved
  deriving Repr

def Acquisition.later (a : Acquisition) (r : WarrantyReview) (source : String) : Guard := .all [
  a.binding.applies r.advance source,
  a.promise.seen r source "Verbindliches Ausstattungsversprechen für diesen Gegenstand",
  a.acquired.seen r source "Tatsächlicher späterer Erwerb dieses Gegenstands durch den Ausstattenden",
  chronology source [advancementAct r.advance,a.promise,a.acquired],
  (if a.promise.id == a.acquired.id then
    fact source "Versprechen und erforderlicher späterer Erwerb sind unter identischer Kennung belegt" .disputed
   else compareEvents a.promise.observation a.acquired.observation
     (fun p t => p.noLaterThan t && !t.noLaterThan p)
     source "Der Erwerb folgte dem konkreten Versprechen"),
  (match r.advance.stage with
   | .bindingPromise _ => .check "Bewertetes Versprechen und Mangelakte betreffen denselben Vorgang" (r.advance.eventId == a.promise.id)
   | .conferred _ => compareEvents a.acquired.observation r.advance.occurred Moment.noLaterThan source
       "Erwerb des Ausstattenden liegt spätestens bei der Übertragung auf das Kind"
   | _ => .top),
  fact source "Versprechen galt verbindlich für den bezeichneten Ausstattungsgegenstand" a.validPromiseOfTheSameSubject,
  fact source "Der Ausstattende sollte den versprochenen Gegenstand erst erwerben" a.shouldAcquireThePromisedObjectAfterThePromise,
  fact source "Er hat danach den konkret versprochenen Gegenstand erworben" a.acquiredThePromisedObject]

def Acquisition.onlyGeneric (a : Acquisition) : Guard :=
  fact GiftDefectLiability.replacementSource "Die versprochene Sache war im Zeitpunkt des Versprechens nur ihrer Gattung nach bestimmt"
    (match a.specificationAtPromise with
     | .generic => .yes | .individual => .no | .unresolved => .unknown | .disputed => .disputed)

structure Knowledge where
  defect : DefectKey
  acquiredId : String
  testedAt : Moment
  knewOfTheDefect : Evidence := .unknown
  grosslyNegligentIgnorance : Evidence := .unknown
  deriving Repr

def Knowledge.atAcquisition (k : Knowledge) (a : Acquisition) (d : Defect) (source : String) : Guard :=
  if k.defect != d.key || k.acquiredId != a.acquired.id then
    gap source "Kenntnisstand oder grob fahrlässige Unkenntnis für diesen Mangel bei genau diesem Erwerb"
  else match a.acquired.observation.when? with
    | none => gap source "Maßgeblicher Zeitpunkt des späteren Erwerbs"
    | some t =>
      if !sameTime k.testedAt t then
        gap source "Kenntnisstand am maßgeblichen Erwerbszeitpunkt ist nicht durch eine abweichend datierte Prüfung belegt"
      else if k.knewOfTheDefect == .yes && k.grosslyNegligentIgnorance == .yes then
        fact source "Kenntnis und grob fahrlässige Unkenntnis desselben Mangels sind zugleich bestätigt" .disputed
      else .any [
        fact source "Ausstattender kannte den Mangel am Erwerbszeitpunkt" k.knewOfTheDefect,
        fact source "Ausstattender kannte den Mangel wegen grober Fahrlässigkeit nicht" k.grosslyNegligentIgnorance]

def laterPromiseBasis (r : WarrantyReview) (a : Acquisition) (d : Defect) (k : Knowledge)
    (kind : DefectKind) (source : String) : Guard :=
  .all [r.applies,a.later r source,d.qualifies r kind source,k.atAcquisition a d source]

def laterLegalDamages (r : WarrantyReview) (a : Acquisition) (d : Defect) (k : Knowledge) (l : Loss) : Guard :=
  let source := GiftDefectLiability.acquiredLegalSource
  .all [
    laterPromiseBasis r a d k .legal source,
    compareEvents d.materialAt a.acquired.observation Moment.noLaterThan source
      "Der geltend gemachte Rechtsmangel bestand schon beim konkreten Erwerb",
    l.proves d r .nonperformance a.acquired source,
    chronology source [advancementAct r.advance,a.promise,a.acquired,l.event]]

structure Delivery where
  binding : AdvanceBinding
  delivered : Act
  dischargedThisPromiseWithThisObject : Evidence := .unknown
  deriving Repr

def replacementClaim (r : WarrantyReview) (d : Defect) (a : Acquisition) (k : Knowledge) (v : Delivery) : Guard :=
  let source := GiftDefectLiability.replacementSource
  .all [
    laterPromiseBasis r a d k .physical source,
    a.onlyGeneric,v.binding.applies r.advance source,
    v.delivered.seen r source "Die beim Erwerb bezeichnete Sache wurde tatsächlich auf das Gattungsversprechen geleistet",
    chronology source [advancementAct r.advance,a.acquired,a.promise,v.delivered],
    compareEvents a.acquired.observation v.delivered.observation Moment.noLaterThan source
      "Leistung durch den Ausstattenden folgte seinem Erwerb",
    compareEvents d.materialAt v.delivered.observation sameTime source
      "Mangelbeurteilung betrifft den tatsächlich geleisteten Zustand",
    fact source "Der Ausstattende leistete den bezeichneten Gegenstand genau auf dieses Gattungsversprechen"
      v.dischargedThisPromiseWithThisObject]

def damagesInPlaceOfReplacement (r : WarrantyReview) (d : Defect) (a : Acquisition) (k : Knowledge) (v : Delivery)
    (h : Concealment) (l : Loss) : Guard :=
  let source := GiftDefectLiability.alternativeDamagesSource
  .all [
    replacementClaim r d a k v,
    h.proves d r source,
    l.proves d r .nonperformance v.delivered source,
    chronology source [advancementAct r.advance,a.promise,a.acquired,v.delivered,h.concealedAt,l.event],
    compareEvents h.concealedAt.observation l.event.observation Moment.noLaterThan source "Verschweigen ereignete sich nicht nach dem Schaden"]

structure LegalSaleRule where
  binding : AdvanceBinding
  target : LegalSaleProvision
  scopeLegallyCorrespondsHere : Evidence := .unknown
  deriving Repr

def LegalSaleRule.applies (q : LegalSaleRule) (r : WarrantyReview) (a : Acquisition) : Guard :=
  let source := GiftDefectLiability.legalCorrespondenceSource
  .all [r.applies,q.binding.applies r.advance source,a.later r source,
    .check "Anschlussnorm ist im Verweis des § 523 Abs. 2 Satz 2 ausdrücklich bezeichnet" q.target.listed,
    fact source ("Die Verweisung trägt " ++ q.target.label ++ " für den konkreten Rechtsmangel in entsprechender Reichweite")
      q.scopeLegallyCorrespondsHere]

structure PhysicalSaleRule where
  defect : DefectKey
  assessedAt : Moment
  target : WarrantyTarget
  claim : PhysicalClaim
  scopeLegallyCorrespondsHere : Evidence := .unknown
  deriving Repr

def PhysicalSaleRule.applies (q : PhysicalSaleRule) (r : WarrantyReview) (d : Defect) (a : Acquisition)
    (k : Knowledge) (v : Delivery) (h : Concealment) (l : Loss) : Guard :=
  let source := GiftDefectLiability.physicalCorrespondenceSource
  if q.defect != d.key || !sameTime q.assessedAt r.advance.asOf then
    gap source "Kaufgewährleistung für exakt diesen Sachmangelanspruch am Bewertungszeitpunkt"
  else .all [q.target.candidate,
    fact source ("Anschlussvorschrift " ++ q.target.label ++ " ist für den bezeichneten Anspruch entsprechend anwendbar")
      q.scopeLegallyCorrespondsHere,
    match q.claim with
    | .replacement => replacementClaim r d a k v
    | .damagesInsteadOfReplacement => damagesInPlaceOfReplacement r d a k v h l]

def report (r : WarrantyReview) (id text : String) (sources : List String) (guard : Guard)
    (when : Option Moment := none) : Branch String :=
  ⟨"child-advancement-warranty-" ++ id,defectsSource :: sources,r.advance.key.label,text,guard,
    if guard.established then (when.getD r.advance.asOf).tick? else none⟩

def basisFinding (r : WarrantyReview) : Branch String :=
  report r "1624-corresponding-donor-liability"
    "Die Gewährleistung für diese Ausstattung richtet sich nach den Schenkungsvorschriften, gegebenenfalls auch für den Teil innerhalb des angemessenen Maßes."
    [] r.applies

def concealmentFinding (r : WarrantyReview) (d : Defect) (h : Concealment) (l : Loss) (kind : DefectKind) : Branch String :=
  let (id,source) := if kind == .legal then ("fraud-legal-defect",GiftDefectLiability.hiddenLegalSource)
    else ("fraud-physical-defect",GiftDefectLiability.hiddenPhysicalSource)
  report r id (s!"Der Ausstattende schuldet Ersatz des durch das arglistige Verschweigen von {d.key.defect} entstandenen Schadens.")
    [source] (concealmentDamages r d h l kind) l.event.observation.when?

def legalDamagesFinding (r : WarrantyReview) (d : Defect) (a : Acquisition) (k : Knowledge) (l : Loss) : Branch String :=
  report r "later-object-legal-defect"
    (s!"Das Kind kann wegen {d.key.defect} Schadensersatz wegen Nichterfüllung verlangen.")
    [GiftDefectLiability.acquiredLegalSource] (laterLegalDamages r a d k l) l.event.observation.when?

def replacementFinding (r : WarrantyReview) (d : Defect) (a : Acquisition) (k : Knowledge) (v : Delivery) : Branch String :=
  report r "replacement-after-defective-generic-performance"
    (s!"Das Kind kann wegen {d.key.defect} Lieferung einer fehlerfreien Sache anstelle der tatsächlich geleisteten Sache verlangen.")
    [GiftDefectLiability.replacementSource] (replacementClaim r d a k v) v.delivered.observation.when?

def alternateFinding (r : WarrantyReview) (d : Defect) (a : Acquisition) (k : Knowledge) (v : Delivery)
    (h : Concealment) (l : Loss) : Branch String :=
  report r "damages-instead-of-replacement"
    (s!"Das Kind kann wegen {d.key.defect} bei Wahl dieses Wegs Schadensersatz wegen Nichterfüllung statt Ersatzlieferung verlangen.")
    [GiftDefectLiability.replacementSource,GiftDefectLiability.alternativeDamagesSource]
    (damagesInPlaceOfReplacement r d a k v h l) l.event.observation.when?

def legalSaleFinding (r : WarrantyReview) (a : Acquisition) (q : LegalSaleRule) : Branch String :=
  report r "specific-corresponding-legal-sale-rule"
    (s!"Die bezeichnete Kaufvorschrift {q.target.label} kann im hier überprüften Gewährleistungsumfang entsprechend herangezogen werden.")
    [GiftDefectLiability.legalCorrespondenceSource] (q.applies r a)

def physicalSaleFinding (r : WarrantyReview) (d : Defect) (a : Acquisition) (k : Knowledge) (v : Delivery)
    (h : Concealment) (l : Loss) (q : PhysicalSaleRule) : Branch String :=
  report r "specific-corresponding-physical-sale-rule"
    (s!"Die bezeichnete Kaufvorschrift {q.target.label} kann auf den konkret festgestellten Sachmangelanspruch entsprechend angewandt werden.")
    [GiftDefectLiability.physicalCorrespondenceSource] (q.applies r d a k v h l)

end GermanLegalLean.BGB.ChildAdvancementDefects
