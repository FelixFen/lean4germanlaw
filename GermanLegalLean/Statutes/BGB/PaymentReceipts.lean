import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.PerformanceAndSubstitution

namespace GermanLegalLean.BGB.PaymentReceipts

open PerformanceBreach (Occurrence Record)
open PerformanceAndSubstitution (Delivery Fulfilment ThirdReception)

abbrev writtenSource := "bgb.368.1.written-acknowledgment-against-receipt"
abbrev alternateFormSource := "bgb.368.2.other-form-on-legal-interest"
abbrev ordinaryCostSource := "bgb.369.1.1.debtor-bears-ordinary-costs"
abbrev advanceSource := "bgb.369.1.1.debtor-advances-ordinary-costs"
abbrev variantCostSource := "bgb.369.1.1.exception-from-particular-relationship"
abbrev extraCostSource := "bgb.369.2.1.successor-creditors-bear-added-costs"
abbrev bearerSource := "bgb.370.1.bearer-assumed-authorized-to-receive"
abbrev obstaclesSource := "bgb.370.1.known-circumstances-preclude-assumed-authority"
abbrev returnSource := "bgb.371.1.return-of-debt-instrument"
abbrev publicAdmissionSource := "bgb.371.2.publicly-authenticated-acknowledgment-of-discharge"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def finding (id : String) (sources : List String) (subject outcome : String) (condition : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, condition, if condition.established then time else none⟩

structure PaymentTarget where
  debt : CreditorDefault.Performance
  performanceId : String
  object : String
  deriving BEq, Repr

def PaymentTarget.identified (p : PaymentTarget) : Guard := .all [p.debt.scope,
  .check "Leistungsakt und sein konkreter Gegenstand sind bezeichnet" (!p.performanceId.isEmpty && !p.object.isEmpty)]

def PaymentTarget.ofDelivery (a : Delivery) : PaymentTarget := ⟨a.key, a.id, a.object⟩

inductive DesiredReceiptForm where
  | written | different (description : String)
  deriving BEq, Repr

structure ReceiptDemand where
  target : PaymentTarget
  id : String
  debtor : String
  creditor : String
  request : Occurrence
  form : DesiredReceiptForm
  madeEffectivelyForThisPerformance : Evidence := .unknown
  legalInterestInThisDifferentForm : Evidence := .unknown
  alsoIncludesOrdinaryWriting : Evidence := .unknown
  deriving Repr

def ReceiptDemand.applies (r : ReceiptDemand) (target : PaymentTarget) (asOf : Tick) (source : String) : Guard := .all [
  .check "Verlangen betrifft denselben Leistungsakt, den Schuldner und den Gläubiger der Forderung"
    (r.target == target && !r.id.isEmpty && r.debtor == target.debt.debtor && r.creditor == target.debt.creditor),
  r.request.observed asOf "Wirksames Verlangen nach Quittung ist zugeordnet" [source],
  premise source "Quittung ist vom Schuldner für diese konkrete Leistung rechtlich wirksam verlangt"
    r.madeEffectivelyForThisPerformance]

def ReceiptDemand.alternateForm (r : ReceiptDemand) (target : PaymentTarget) (asOf : Tick) : Guard := .all [
  r.applies target asOf alternateFormSource,
  match r.form with
  | .written => .check "Verlangen bezeichnet eine andere als die gesetzliche Regelform" false
  | .different description => .all [.check "Andere Form ist konkret bezeichnet" !description.isEmpty,
      premise alternateFormSource "Schuldner hat ein rechtliches Interesse gerade an der bezeichneten anderen Form"
        r.legalInterestInThisDifferentForm]]

def ReceiptDemand.regularForm (r : ReceiptDemand) (target : PaymentTarget) (asOf : Tick) : Guard := .all [
  r.applies target asOf writtenSource,
  match r.form with
  | .written => .top
  | .different _ => premise writtenSource "Das Verlangen umfasst auch die schriftliche Regelform" r.alsoIncludesOrdinaryWriting]

inductive SettlementStage where
  | received (event : Occurrence) | concurrentlyOffered (event : Occurrence)
  | unknown | disputed
  deriving Repr

structure ReceiptPerformance where
  target : PaymentTarget
  stage : SettlementStage
  qualifiesInThisScope : Evidence := .unknown
  deriving Repr

def ReceiptPerformance.atStage (f : ReceiptPerformance) (target : PaymentTarget) (asOf : Tick)
    (requireReceived : Bool) (source : String) : Guard := .all [
  .check "Leistung oder Angebot betrifft genau den Gegenstand dieser Quittungsfrage" (f.target == target),
  premise source "Die Leistung oder das gleichzeitige Leistungsangebot ist im geprüften Umfang rechtlich einschlägig"
    f.qualifiesInThisScope,
  match f.stage with
  | .received r => r.observed asOf "Tatsächlicher rechtlich zugeordneter Empfang der Leistung" [source]
  | .concurrentlyOffered o => .all [.check "Für diesen Zweig genügt ein gehöriges Leistungsangebot gegen gleichzeitige Quittung"
        !requireReceived,
      o.observed asOf "Leistung wurde rechtlich gehörig gegen die Quittung angeboten" [source]]
  | .unknown => premise source "Rechtlich einschlägiger Empfang oder gehöriges Angebot ist offen" .unknown
  | .disputed => premise source "Rechtlich einschlägiger Empfang oder gehöriges Angebot ist streitig" .disputed]

inductive ReceiptShape where
  | written (facts : Form.Facts) (correspondingWrittenStandardApplies : Evidence)
  | particular (formDescription : String) (meetsThisParticularForm : Evidence)
  | unknown | disputed
  deriving Repr

def ReceiptShape.writtenForm (shape : ReceiptShape) (source : String) : Guard := match shape with
  | .written f legally => .all [
      .check "Formakte betrifft ein einzelnes Empfangsbekenntnis des Ausstellers" !f.declarations.isContract,
      premise source "Schriftformstandard der §§ 126 ff. ist für diese Quittung rechtlich einschlägig" legally,
      Form.writtenForm f]
  | .particular .. => premise source "Bei der besonderen Form ist die Einhaltung der Schriftform gesondert festzustellen" .unknown
  | .unknown => premise source "Form des Empfangsbekenntnisses ist offen" .unknown
  | .disputed => premise source "Form des Empfangsbekenntnisses ist streitig" .disputed

def ReceiptShape.meets (shape : ReceiptShape) (requested : DesiredReceiptForm) : Guard := match requested with
  | .written => shape.writtenForm writtenSource
  | .different description => match shape with
    | .particular name verified => .all [.check "Bestätigte besondere Form entspricht genau der verlangten Form" (description == name && !name.isEmpty),
        premise alternateFormSource "Die rechtlich verlangte besondere Form ist eingehalten" verified]
    | .unknown => premise alternateFormSource "Einhaltung der besonderen Quittungsform ist offen" .unknown
    | .disputed => premise alternateFormSource "Einhaltung der besonderen Quittungsform ist streitig" .disputed
    | .written .. => premise alternateFormSource "Es fehlt eine Zuordnung der belegten Schriftform zur konkret verlangten anderen Form" .unknown

structure ReceiptDocument where
  target : PaymentTarget
  receiptId : String
  issuer : String
  issued : Occurrence
  genuineOriginForThisCreditor : Evidence := .unknown
  acknowledgesExactlyThisPerformance : Evidence := .unknown
  shape : ReceiptShape := .unknown
  deriving Repr

def ReceiptDocument.scope (q : ReceiptDocument) (target : PaymentTarget) (asOf : Tick) (source : String) : Guard := .all [
  .check "Quittung trägt erhaltene Leistung und Gläubigerzuordnung für die bezeichnete Forderung"
    (q.target == target && !q.receiptId.isEmpty && !q.issuer.isEmpty),
  q.issued.observed asOf "Konkretes Empfangsbekenntnis ist ausgestellt" [source],
  premise source "Empfangsbekenntnis stammt echt vom Gläubiger oder wurde ihm aufgrund rechtlich belegter Ausstellungsbefugnis zugeordnet"
    q.genuineOriginForThisCreditor,
  premise source "Bezeichnete Quittung bestätigt genau die vorgesehene Leistung" q.acknowledgesExactlyThisPerformance]

structure ReceiptDelivery where
  document : ReceiptDocument
  receivedBy : String
  delivered : Occurrence
  effectiveDeliveryForRequest : Evidence := .unknown
  deriving Repr

structure ReceiptCase where
  target : PaymentTarget
  asOf : Tick
  legalTextApplies : Evidence := .unknown
  demand : Record ReceiptDemand := {}
  settlement : ReceiptPerformance
  issuedToDebtor : Record ReceiptDelivery := {}
  deriving Repr

def ReceiptCase.base (f : ReceiptCase) (source : String) : Guard := .all [f.target.identified,
  premise source "Der gepinnte § 368 BGB ist für die beurteilte Beziehung anwendbar" f.legalTextApplies,
  f.settlement.atStage f.target f.asOf false source]

def ReceiptCase.writing (f : ReceiptCase) : Guard := .all [f.base writtenSource,
  f.demand.guard "Quittung wegen dieses Leistungsakts verlangt" [writtenSource]
    (fun d => d.regularForm f.target f.asOf)]

def ReceiptCase.special (f : ReceiptCase) : Guard := .all [f.base alternateFormSource,
  f.demand.guard "Wirksames Verlangen nach der besonderen Quittungsform" [alternateFormSource]
    (fun d => d.alternateForm f.target f.asOf)]

def ReceiptCase.deliveredInForm (f : ReceiptCase) : Guard := .all [
  f.issuedToDebtor.guard "Wirksam in der verlangten Form erteilte Quittung" [writtenSource] fun delivery => .all [
    delivery.document.scope f.target delivery.delivered.atTime writtenSource,
    delivery.delivered.observed f.asOf "Diese Quittung ist dem Schuldner erteilt worden" [writtenSource],
    .check "Quittung ging dem bezeichneten Schuldner zu" (delivery.receivedBy == f.target.debt.debtor),
    premise writtenSource "Quittungserteilung erfüllt genau das konkret zugeordnete Verlangen"
      delivery.effectiveDeliveryForRequest,
    f.settlement.atStage f.target delivery.delivered.atTime true writtenSource,
    match f.demand.selected with
    | none => premise writtenSource "Zuordnung einer begehrten Form ist offen" .unknown
    | some request => .any [
        .all [request.regularForm f.target delivery.delivered.atTime, delivery.document.shape.meets .written],
        .all [request.alternateForm f.target delivery.delivered.atTime, delivery.document.shape.meets request.form]]]]

def ReceiptCase.rules (f : ReceiptCase) : List (Branch String) := [
  finding "signed-receipt-due-on-demand-against-performance" [writtenSource] f.target.performanceId
    "Der Gläubiger muss dem Schuldner auf Verlangen gegen Empfang der bezeichneten Leistung eine schriftliche Quittung erteilen."
    f.writing,
  finding "particular-receipt-form-on-legal-interest" [alternateFormSource] f.target.performanceId
    "Aufgrund des festgestellten rechtlichen Interesses kann der Schuldner genau die verlangte andere Quittungsform verlangen."
    f.special,
  finding "receipt-issued-to-debtor-in-demanded-form" [writtenSource, alternateFormSource] f.target.performanceId
    "Das Empfangsbekenntnis in der für dieses Verlangen gebotenen Form ist dem Schuldner erteilt."
    (.all [.any [f.writing, f.special], f.deliveredInForm]) (f.issuedToDebtor.selected.map (·.delivered.atTime))]

inductive CostKind where
  | ordinary | additionalFromSuccessors | unknown | disputed
  deriving Repr

def CostKind.matches (kind : CostKind) (ordinary : Bool) : Evidence := match kind with
  | .ordinary => if ordinary then .yes else .no
  | .additionalFromSuccessors => if ordinary then .no else .yes
  | .unknown => .unknown | .disputed => .disputed

structure ReceiptCost where
  target : PaymentTarget
  receiptId : String
  costId : String
  determinedAt : Tick
  amountCent : Option Nat := none
  relatedToThisReceipt : Evidence := .unknown
  kind : CostKind := .unknown
  deriving Repr

def ReceiptCost.scope (cost : ReceiptCost) (target : PaymentTarget) (receiptId : String) (asOf : Tick) (source : String) : Guard := .all [
  .check "Kosten sind dieser bestimmten Quittung und derselben Leistung zugeordnet"
    (cost.target == target && cost.receiptId == receiptId && !cost.receiptId.isEmpty && !cost.costId.isEmpty && cost.determinedAt ≤ asOf),
  premise source "Diese Kosten fallen rechtlich für die bezeichnete Quittung an oder sind für den Vorschuss einschlägig bestimmt"
    cost.relatedToThisReceipt]

inductive OrdinaryCostRegime where
  | statutoryDefault (noContraryLegalRelationshipTerm : Evidence)
  | different (whoBears : String) (whoAdvances : String) (legallyFixedForThisReceipt : Evidence)
  | unknown | disputed
  deriving Repr

def OrdinaryCostRegime.defaultApplies (r : OrdinaryCostRegime) (source : String) : Guard :=
  premise source "Das Rechtsverhältnis zwischen Gläubiger und Schuldner enthält keine abweichende Kostentragungsregel"
    (match r with
     | .statutoryDefault e => e
     | .different _ _ e => absentEvidence e
     | .unknown => .unknown | .disputed => .disputed)

inductive CreditorTransitionBasis where
  | assignment | succession | other | unknown | disputed
  deriving Repr

def CreditorTransitionBasis.qualifies : CreditorTransitionBasis → Evidence
  | .assignment | .succession => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed

structure CreditorTransition where
  target : PaymentTarget
  receiptId : String
  affectedCostId : String
  originalCreditor : String
  successors : List String
  successorsComplete : Evidence := .unknown
  transitionBasis : CreditorTransitionBasis
  effective : Occurrence
  legallyEffectiveForThisClaim : Evidence := .unknown
  deriving Repr

def CreditorTransition.plurality (f : CreditorTransition) : Guard :=
  let named := (f.successors.filter (!·.isEmpty)).eraseDups
  premise extraCostSource "An die Stelle des ursprünglichen Gläubigers treten wenigstens zwei verschiedene bezeugte Gläubiger"
    (if named.length ≥ 2 then .yes else absentEvidence f.successorsComplete)

def CreditorTransition.applies (r : CreditorTransition) (f : ReceiptCost) (source : String) : Guard := .all [
  .check "Rechtsnachfolge betrifft die Forderung und die betreffende Quittung"
    (r.target == f.target && r.receiptId == f.receiptId && r.affectedCostId == f.costId && !r.originalCreditor.isEmpty),
  r.effective.observed f.determinedAt "Rechtsnachfolge ist bis zu den konkret beurteilten Kosten wirksam geworden" [source],
  premise source "Nachfolge beruht auf Forderungsübertragung oder Erbfolge" r.transitionBasis.qualifies,
  premise source "Die bezeichnete Rechtsnachfolge für genau diese Forderung ist rechtlich wirksam"
    r.legallyEffectiveForThisClaim,
  r.plurality]

structure ReceiptCostCase where
  target : PaymentTarget
  asOf : Tick
  legalTextApplies : Evidence := .unknown
  receiptId : String
  cost : ReceiptCost
  regime : OrdinaryCostRegime := .unknown
  transition : Record CreditorTransition := {}
  deriving Repr

def ReceiptCostCase.scope (f : ReceiptCostCase) (ordinary : Bool) (source : String) : Guard := .all [
  f.target.identified,
  premise source "Der gepinnte § 369 BGB ist für die beurteilte Beziehung anwendbar" f.legalTextApplies,
  f.cost.scope f.target f.receiptId f.asOf source,
  premise source "Beurteilt wird die einschlägige Kategorie von Quittungskosten" (f.cost.kind.matches ordinary)]

def ReceiptCostCase.extra (f : ReceiptCostCase) : Guard := .all [f.scope false extraCostSource,
  f.transition.guard "Übertragung oder Erbfolge auf mehrere Gläubiger mit diesem Mehrkostenzusammenhang" [extraCostSource]
    (fun r => r.applies f.cost extraCostSource)]

def ReceiptCostCase.rules (f : ReceiptCostCase) : List (Branch String) :=
  let amount := f.cost.amountCent.map (fun x => s!" ({x} Cent)") |>.getD ""
  let other : Guard × String := match f.regime with
    | .different bears advances proven => (.all [f.scope true variantCostSource,
        .check "Abweichende Kostenzuordnung benennt die tragende und vorschießende Person" (!bears.isEmpty && !advances.isEmpty),
        premise variantCostSource "Abweichung ergibt sich aus dem konkret maßgeblichen Rechtsverhältnis" proven],
        s!"{bears} trägt die bezeichneten Kosten, {advances} schießt sie nach der konkret belegten Abweichung vor.")
    | .unknown => (premise variantCostSource "Abweichendes Rechtsverhältnis ist offen" .unknown,
        "Eine abweichende Zuordnung ist für das konkret bezeichnete Rechtsverhältnis gesondert zu prüfen.")
    | .disputed => (premise variantCostSource "Abweichendes Rechtsverhältnis ist streitig" .disputed,
        "Eine abweichende Zuordnung ist für das konkret bezeichnete Rechtsverhältnis streitig.")
    | .statutoryDefault e => (.all [f.scope true variantCostSource,
        premise variantCostSource "Aus dem Rechtsverhältnis ergibt sich eine abweichende Kostenzuordnung" (absentEvidence e)],
        "Die konkret abweichende Kostenzuordnung ist noch zu bezeichnen.")
  [finding "debtor-bears-ordinary-receipt-cost" [ordinaryCostSource] f.receiptId
      (s!"{f.target.debt.debtor} trägt die festgestellten gewöhnlichen Quittungskosten{amount}.")
      (.all [f.scope true ordinaryCostSource, f.regime.defaultApplies ordinaryCostSource]),
   finding "debtor-advances-ordinary-receipt-cost" [advanceSource] f.receiptId
      (s!"{f.target.debt.debtor} schießt die gewöhnlichen Quittungskosten{amount} vor.")
      (.all [f.scope true advanceSource, f.regime.defaultApplies advanceSource]),
   finding "relationship-governs-ordinary-cost-differently" [variantCostSource] f.receiptId other.2 other.1,
   finding "successor-creditors-bear-added-cost" [extraCostSource] f.receiptId
      (s!"Die durch den Eintritt mehrerer Gläubiger entstandenen Mehrkosten{amount} fallen dieser Gläubigerseite zur Last.")
      f.extra]

structure BearerPresentation where
  target : PaymentTarget
  receiptId : String
  bearer : String
  toPerformer : String
  brought : Occurrence
  presentedForThisReceiptOfPerformance : Evidence := .unknown
  presentationLegallyTimely : Evidence := .unknown
  deriving Repr

structure KnownCircumstances where
  target : PaymentTarget
  receiptId : String
  bearer : String
  performer : String
  atReceipt : Tick
  actuallyKnownCircumstancesOpposeAuthority : Evidence := .unknown
  deriving Repr

structure BearerCase where
  target : PaymentTarget
  asOf : Tick
  intendedReceiptAt : Tick
  bearer : String
  performer : String
  legalTextApplies : Evidence := .unknown
  receipt : ReceiptDocument
  legallyQualifiesFor370 : Evidence := .unknown
  presentation : BearerPresentation
  knowledge : Option KnownCircumstances := none
  deriving Repr

def BearerCase.appearance (f : BearerCase) : Guard :=
  let q := f.receipt
  let p := f.presentation
  .all [f.target.identified,
    premise bearerSource "Der gepinnte § 370 BGB ist für die beurteilte Beziehung anwendbar" f.legalTextApplies,
    .check "Überbringer, Leistender und Gläubiger sind verschiedene bezeichnete Personen"
      (!f.bearer.isEmpty && !f.performer.isEmpty && f.bearer != f.performer && f.bearer != f.target.debt.creditor &&
        f.performer != f.target.debt.creditor && f.intendedReceiptAt ≤ f.asOf),
    q.scope f.target p.brought.atTime bearerSource,
    premise bearerSource "Das echte Empfangsbekenntnis ist eine für diesen Vorgang rechtlich zur Empfangslegitimation qualifizierende Quittung"
      f.legallyQualifiesFor370,
    .check "Gerade diese Quittung wurde für dieselbe Leistung durch den Überbringer dem Leistenden gegenüber verwendet"
      (p.target == f.target && p.receiptId == q.receiptId && p.bearer == f.bearer && p.toPerformer == f.performer),
    p.brought.observed f.intendedReceiptAt "Konkrete Quittung wurde für den konkreten Empfang überbracht" [bearerSource],
    premise bearerSource "Das Vorweisen ist rechtlich vor oder bei der Leistung zugeordnet" p.presentationLegallyTimely,
    premise bearerSource "Überbringung betrifft gerade den Empfang der bezeichneten Leistung" p.presentedForThisReceiptOfPerformance]

def BearerCase.knownObstacles (f : BearerCase) : Guard :=
  let unresolved := premise obstaclesSource "Kenntnis entgegenstehender Umstände durch den konkreten Leistenden beim Empfang ist offen" .unknown
  match f.knowledge with
  | none => unresolved
  | some k =>
    if k.target != f.target || k.receiptId != f.receipt.receiptId || k.bearer != f.bearer ||
       k.performer != f.performer || k.atReceipt != f.intendedReceiptAt then unresolved
    else premise obstaclesSource "Dem Leistenden sind beim Empfang Umstände bekannt, die der Annahme der Ermächtigung entgegenstehen"
      k.actuallyKnownCircumstancesOpposeAuthority

def BearerCase.authorized (f : BearerCase) : Guard := .all [f.appearance, .deny f.knownObstacles]

def BearerCase.rules (f : BearerCase) : List (Branch String) := [
  finding "receipt-bearer-deemed-authorized-to-receive" [bearerSource] f.target.performanceId
    "Der Überbringer gilt für diesen Empfang als ermächtigt."
    f.authorized (some f.intendedReceiptAt),
  finding "known-circumstances-bar-receiving-by-receipt-appearance" [obstaclesSource] f.target.performanceId
    "Bei den dem Leistenden im Empfangszeitpunkt bekannten entgegenstehenden Umständen greift die gesetzliche Empfangsermächtigung aus § 370 nicht."
    (.all [f.appearance, f.knownObstacles]) (some f.intendedReceiptAt)]

/-- Statutory deemed authority under § 370 is kept distinct from actual § 185
    consent. The otherwise applicable third-party satisfaction premises are reused. -/
def BearerCase.discharges (f : BearerCase) (actual : Fulfilment) : Branch String :=
  let source := PerformanceAndSubstitution.throughThirdRecipient
  let a := actual.performance
  let received := Guard.all [f.authorized, (ThirdReception.scope ⟨actual, none⟩), actual.base source,
    .check "§ 370-Vorgang betrifft genau denselben Empfangsakt, Schuldner, Gläubiger und Leistenden"
      (f.target == PaymentTarget.ofDelivery a && f.bearer == a.recipient && f.performer == a.provider &&
        f.intendedReceiptAt == a.actual.atTime && f.asOf == actual.matter.asOf)]
  finding "third-recipient-satisfaction-via-section-370" [bearerSource, source] f.target.performanceId
    "Der sonst wirksame, der Schuld genau zugeordnete Empfang trägt die Erfüllungswirkung über die rechtlich belegte Empfangsermächtigung nach § 370."
    received (some a.actual.atTime)

inductive Extinction where
  | assessed (debt : CreditorDefault.Performance) (event : Occurrence) (wholeDebtExtinguished : Evidence)
  | directPerformance (f : Fulfilment)
  | performanceToReceiptBearer (bearer : BearerCase) (f : Fulfilment)
  | unknown | disputed
  deriving Repr

def Extinction.whole (e : Extinction) (debt : CreditorDefault.Performance) (asOf : Tick)
    (effectiveThrough : Tick := asOf) : Guard :=
  let openDebt := premise returnSource "Vollständiges Erlöschen für die belegte Schuld ist offen" .unknown
  let sameDebt := fun (f : Fulfilment) => f.matter.key == debt && f.matter.asOf ≤ asOf
  let timely := fun (f : Fulfilment) => .check "Bewirkung liegt bis zu diesem rechtlichen Bezugspunkt"
    (f.performance.actual.atTime ≤ effectiveThrough)
  match e with
  | .assessed key event qualifies =>
    if key != debt then openDebt else .all [event.observed effectiveThrough "Konkretes Erlöschensereignis" [returnSource],
      premise returnSource "Die Forderung ist in ihrem ganzen maßgeblichen Umfang erloschen" qualifies]
  | .directPerformance f => if sameDebt f then .all [timely f, f.directRule.guard] else openDebt
  | .performanceToReceiptBearer b f => if sameDebt f then .all [timely f, (b.discharges f).guard] else openDebt
  | .unknown => openDebt
  | .disputed => premise returnSource "Vollständiges Erlöschen für die belegte Schuld ist streitig" .disputed

structure DebtInstrument where
  debt : CreditorDefault.Performance
  document : String
  issuer : String
  issued : Occurrence
  qualifiesAsDebtInstrumentForThisClaim : Evidence := .unknown
  deriving Repr

def DebtInstrument.scope (f : DebtInstrument) (debt : CreditorDefault.Performance) (asOf : Tick) (source : String) : Guard := .all [
  .check "Ausgestellter Schuldschein und Forderung sind in ihrer konkreten Zuordnung bestimmt"
    (f.debt == debt && !f.document.isEmpty && !f.issuer.isEmpty),
  f.issued.observed asOf "Schuldschein wurde für diese Forderung ausgestellt" [source],
  premise source "Die Urkunde ist rechtlich ein Schuldschein gerade über die bezeichnete Forderung"
    f.qualifiesAsDebtInstrumentForThisClaim]

structure NoteReturn where
  debt : CreditorDefault.Performance
  document : String
  byCreditor : String
  toDebtor : String
  returned : Occurrence
  returnedOriginalEffectively : Evidence := .unknown
  deriving Repr

structure UnavailabilityClaim where
  debt : CreditorDefault.Performance
  document : String
  byCreditor : String
  toDebtor : String
  asserted : Occurrence
  assertsInabilityForThisReturn : Evidence := .unknown
  deriving Repr

structure Acknowledgment where
  debt : CreditorDefault.Performance
  document : String
  byCreditor : String
  toDebtor : String
  rendered : Occurrence
  expresslyAcknowledgesEntireExtinction : Evidence := .unknown
  form : Form.Facts := {}
  deriving Repr

structure DebtInstrumentCase where
  debt : CreditorDefault.Performance
  asOf : Tick
  legalTextApplies : Evidence := .unknown
  instrument : DebtInstrument
  extinction : Extinction := .unknown
  actualReturn : Record NoteReturn := {}
  assertedInability : Record UnavailabilityClaim := {}
  renderedAcknowledgment : Record Acknowledgment := {}
  deriving Repr

def DebtInstrumentCase.returned (f : DebtInstrumentCase) : Guard :=
  f.actualReturn.guard "Der konkrete Schuldschein ist zurückgegeben" [returnSource] fun r => .all [
    .check "Rückgabe betrifft genau diesen Schuldschein, Gläubiger, Schuldner und die Forderung"
      (r.debt == f.debt && r.document == f.instrument.document && r.byCreditor == f.debt.creditor && r.toDebtor == f.debt.debtor &&
        f.instrument.issued.atTime ≤ r.returned.atTime),
    r.returned.observed f.asOf "Original des Schuldscheins wurde zurückgegeben" [returnSource],
    premise returnSource "Rückgabe genau dieser Urkunde ist rechtlich bewirkt" r.returnedOriginalEffectively]

def DebtInstrumentCase.returnRight (f : DebtInstrumentCase) : Guard := .all [f.debt.scope,
  premise returnSource "Der gepinnte § 371 BGB ist für die beurteilte Beziehung anwendbar" f.legalTextApplies,
  f.instrument.scope f.debt f.asOf returnSource, f.extinction.whole f.debt f.asOf, .deny f.returned]

def DebtInstrumentCase.claimedUnable (f : DebtInstrumentCase) : Guard :=
  f.assertedInability.guard "Gläubiger behauptet, den konkreten Schuldschein nicht zurückgeben zu können" [publicAdmissionSource] fun d => .all [
    .check "Behauptung stammt vom Gläubiger und betrifft genau diesen Schuldschein und diesen Schuldner"
      (d.debt == f.debt && d.document == f.instrument.document && d.byCreditor == f.debt.creditor && d.toDebtor == f.debt.debtor &&
        f.instrument.issued.atTime ≤ d.asserted.atTime),
    d.asserted.observed f.asOf "Die konkrete Behauptung der Rückgabeunfähigkeit wurde rechtlich beachtlich geäußert" [publicAdmissionSource],
    premise publicAdmissionSource "Die Erklärung behauptet gerade, zur Rückgabe dieser Urkunde außerstande zu sein"
      d.assertsInabilityForThisReturn]

def DebtInstrumentCase.publicRight (f : DebtInstrumentCase) : Guard := .all [f.returnRight, f.claimedUnable]

def DebtInstrumentCase.acknowledgment (f : DebtInstrumentCase) : Guard := .all [f.publicRight,
  f.renderedAcknowledgment.guard "Öffentlich beglaubigtes Anerkenntnis des Erlöschens" [publicAdmissionSource] fun a => .all [
    .check "Öffentlich beglaubigtes Anerkenntnis betrifft den Schuldschein dieser Forderung und seine Parteien"
      (a.debt == f.debt && a.document == f.instrument.document && a.byCreditor == f.debt.creditor && a.toDebtor == f.debt.debtor),
    a.rendered.observed f.asOf "Das öffentlich beglaubigte Anerkenntnis ist abgegeben" [publicAdmissionSource],
    f.extinction.whole f.debt f.asOf a.rendered.atTime,
    match f.assertedInability.selected with
    | none => premise publicAdmissionSource "Zeitliche Zuordnung der behaupteten Rückgabeunfähigkeit fehlt" .unknown
    | some claim => .check "Anerkenntnis folgt auf die zugeordnete Behauptung der Rückgabeunfähigkeit"
        (claim.asserted.atTime ≤ a.rendered.atTime),
    .check "Formakte enthält die einzelne Anerkenntniserklärung des Gläubigers" !a.form.declarations.isContract,
    premise publicAdmissionSource "Das Anerkenntnis bezeichnet das vollständige Erlöschen genau dieser Schuld"
      a.expresslyAcknowledgesEntireExtinction,
    Form.authenticationForm a.form]]

def DebtInstrumentCase.rules (f : DebtInstrumentCase) : List (Branch String) := [
  finding "debtor-may-demand-return-of-debt-instrument" [returnSource] f.instrument.document
    "Der Schuldner kann wegen der vollständig erloschenen Forderung die Rückgabe des Schuldscheins neben der Quittung verlangen."
    f.returnRight,
  finding "creditors-asserted-inability-allows-public-acknowledgment" [publicAdmissionSource] f.instrument.document
    "Nach der zugeordneten Behauptung der Rückgabeunfähigkeit kann der Schuldner das öffentlich beglaubigte Anerkenntnis des Erlöschens verlangen."
    f.publicRight,
  finding "public-acknowledgment-of-discharge-actually-rendered" [publicAdmissionSource] f.instrument.document
    "Das öffentlich beglaubigte Anerkenntnis des Erlöschens dieser Forderung ist abgegeben."
    f.acknowledgment (f.renderedAcknowledgment.selected.map (·.rendered.atTime))]

namespace Examples

private def dated (label : String) (when : Tick) : Occurrence := ⟨label, when, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def absent : Record α := { closed := .yes }

def debt : CreditorDefault.Performance := ⟨"Forderung F", "Zahlung", "Vergütung aus Vertrag", "Dora", "Gero"⟩
def target : PaymentTarget := ⟨debt, "Leistung L", "vereinbarte Geldleistung"⟩
def paper : Form.Facts := { declarations := .single { actualDocument := .yes, handwrittenNameSignature := .yes } }
def certifiedPaper : Form.Facts := {
  declarations := .single { actualDocument := .yes, certifiedPaperSignature := .yes }, authenticationChoice := .unrestricted
}

def request : ReceiptDemand := ⟨target, "Verlangen V", debt.debtor, debt.creditor, dated "Quittung wirksam verlangt" 20,
  .written, .yes, .unknown, .unknown⟩

def alternativeRequest : ReceiptDemand := { request with
  form := .different "öffentlich beglaubigte Quittung"
  legalInterestInThisDifferentForm := .yes
  alsoIncludesOrdinaryWriting := .no }

def document : ReceiptDocument := ⟨target, "Quittung Q", debt.creditor,
  dated "Echte Quittung vom Gläubiger ausgestellt" 22, .yes, .yes, .written paper .yes⟩

def actualReceipt : ReceiptDelivery := ⟨document, debt.debtor, dated "Quittung wirksam ausgehändigt" 26, .yes⟩

def performance : ReceiptPerformance := ⟨target, .received (dated "Leistung rechtlich empfangen" 25), .yes⟩

def receiptCase : ReceiptCase := ⟨target, 60, .yes, recorded request, performance, recorded actualReceipt⟩

def concurrent : ReceiptCase := {
  receiptCase with
  settlement := { performance with stage := .concurrentlyOffered (dated "Leistung gegen Quittung angeboten" 24) }
  issuedToDebtor := absent
}

def ordinary : ReceiptCost := ⟨target, document.receiptId, "Quittungskosten K", 28, some 800, .yes, .ordinary⟩
def supplemental : ReceiptCost := { ordinary with costId := "Mehrkosten M", kind := .additionalFromSuccessors, amountCent := some 350 }

def fees : ReceiptCostCase := ⟨target, 60, .yes, document.receiptId, ordinary, .statutoryDefault .yes, absent⟩

def successor : CreditorTransition := {
  target, receiptId := document.receiptId, affectedCostId := supplemental.costId, originalCreditor := "Vorinhaber V",
  successors := ["Gero", "Fia"], successorsComplete := .yes, transitionBasis := .assignment,
  effective := dated "Wirksamer Forderungsübergang" 23, legallyEffectiveForThisClaim := .yes
}

def withExtra : ReceiptCostCase := { fees with cost := supplemental, transition := recorded successor }

def presentation : BearerPresentation := ⟨target, document.receiptId, "Bea", debt.debtor,
  dated "Echte Quittung vorgelegt" 24, .yes, .yes⟩

def knowledge : KnownCircumstances := ⟨target, document.receiptId, presentation.bearer, debt.debtor, 25, .no⟩

def bearerCase : BearerCase :=
  ⟨target, 60, 25, presentation.bearer, debt.debtor, .yes, document, .yes, presentation, some knowledge⟩

def actualPerformance : Delivery := ⟨target.performanceId, debt, target.object, debt.debtor, bearerCase.bearer,
  dated "Vollständige Leistung an Quittungsüberbringer" 25, .yes, .yes, .yes⟩

def fulfilment : Fulfilment := ⟨⟨debt, dated "Entstehung der Verbindlichkeit F" 8, 60, .yes, .yes⟩,
  actualPerformance, .debtor, .yes⟩

def note : DebtInstrument := ⟨debt, "Schuldschein S", debt.debtor, dated "Schuldschein über Forderung ausgestellt" 10, .yes⟩

def claimsUnable : UnavailabilityClaim := ⟨debt, note.document, debt.creditor, debt.debtor,
  dated "Gläubiger behauptet, den Schuldschein nicht zurückgeben zu können" 32, .yes⟩

def publicAdmission : Acknowledgment := ⟨debt, note.document, debt.creditor, debt.debtor,
  dated "Öffentlich beglaubigtes Anerkenntnis des Erlöschens abgegeben" 35, .yes, certifiedPaper⟩

def noteCase : DebtInstrumentCase := {
  debt, asOf := 60, legalTextApplies := .yes, instrument := note,
  extinction := .performanceToReceiptBearer bearerCase fulfilment,
  actualReturn := absent, assertedInability := absent, renderedAcknowledgment := absent
}

def branch (rules : List (Branch String)) (id : String) : Guard :=
  ((rules.find? (·.id == id)).map (·.guard)).getD Guard.bottom

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem concurrentReceiptDemandAndActualReceiptAreSeparate :
  receiptCase.writing.established ∧ receiptCase.deliveredInForm.established ∧
  concurrent.writing.established ∧ concurrent.deliveredInForm.established false ∧
  ({ receiptCase with demand := absent }).writing.established false ∧
  ({ receiptCase with issuedToDebtor := recorded { actualReceipt with receivedBy := "Anderer Schuldner" } }).deliveredInForm.established false ∧
  ({ receiptCase with issuedToDebtor := recorded { actualReceipt with delivered := dated "Vor Leistung abgegeben" 24 } }).deliveredInForm.established false := by decide

theorem otherFormNeedsItsOwnLegalInterestAndMatchingProof :
  ({ receiptCase with demand := recorded alternativeRequest }).special.established ∧
  ({ receiptCase with demand := recorded { alternativeRequest with
    legalInterestInThisDifferentForm := .no } }).special.established false := by decide

theorem validFallbackCanStillRequestTheWrittenForm :
  ({ receiptCase with demand := recorded { alternativeRequest with
    legalInterestInThisDifferentForm := .no, alsoIncludesOrdinaryWriting := .yes } }).writing.established ∧
  unresolved ({ receiptCase with demand := recorded { alternativeRequest with legalInterestInThisDifferentForm := .unknown } }).special ∧
  ({ receiptCase with
    demand := recorded alternativeRequest
    issuedToDebtor := recorded { actualReceipt with document := { document with
      shape := .particular "öffentlich beglaubigte Quittung" .yes } } }).deliveredInForm.established := by decide

theorem ordinaryCostAndAdvanceCanBeVariedWithoutConflatingAdditionalCost :
  (branch fees.rules "debtor-bears-ordinary-receipt-cost").established ∧
  (branch fees.rules "debtor-advances-ordinary-receipt-cost").established ∧
  (branch ({ fees with regime := .different debt.creditor debt.creditor .yes }).rules
    "debtor-bears-ordinary-receipt-cost").established false ∧
  (branch ({ fees with regime := .different debt.creditor debt.creditor .yes }).rules
    "relationship-governs-ordinary-cost-differently").established ∧
  unresolved (branch ({ fees with regime := .unknown }).rules "debtor-advances-ordinary-receipt-cost") ∧
  (branch withExtra.rules "debtor-advances-ordinary-receipt-cost").established false := by decide

theorem extraCostsRequireActualSuccessionOfDistinctCreditors :
  withExtra.extra.established ∧
  ({ withExtra with transition := recorded { successor with transitionBasis := .succession } }).extra.established ∧
  ({ withExtra with transition := recorded { successor with successors := ["Gero", "Gero"] } }).extra.established false ∧
  ({ withExtra with transition := recorded { successor with effective := dated "Übergang nach Kosten" 29 } }).extra.established false ∧
  ({ withExtra with transition := recorded { successor with affectedCostId := "andere Mehrkosten" } }).extra.established false ∧
  unresolved ({ withExtra with transition := recorded { successor with successors := ["Gero"], successorsComplete := .unknown } }).extra := by decide

theorem bearerUsesTheActualQuittanceAndContemporaneousPerformerKnowledge :
  bearerCase.authorized.established ∧
  ({ bearerCase with receipt := { document with genuineOriginForThisCreditor := .no } }).authorized.established false ∧
  ({ bearerCase with knowledge := some { knowledge with actuallyKnownCircumstancesOpposeAuthority := .yes } }).authorized.established false ∧
  (branch ({ bearerCase with knowledge := some { knowledge with actuallyKnownCircumstancesOpposeAuthority := .yes } }).rules
    "known-circumstances-bar-receiving-by-receipt-appearance").established ∧
  ({ bearerCase with presentation := { presentation with brought := dated "Erst nach Zahlung präsentiert" 26 } }).authorized.established false ∧
  unresolved ({ bearerCase with knowledge := some { knowledge with atReceipt := 26, actuallyKnownCircumstancesOpposeAuthority := .yes } }).authorized := by decide

theorem section370UnlocksOnlyTheMatchingActualSatisfaction :
  (bearerCase.discharges fulfilment).supported ∧
  (bearerCase.discharges { fulfilment with performance := { actualPerformance with id := "Andere Leistung" } }).guard.established false ∧
  (bearerCase.discharges { fulfilment with performance := { actualPerformance with otherwiseLegallyEffected := .no } }).guard.established false ∧
  (bearerCase.discharges { fulfilment with asOriginallyOwed := .no }).guard.established false ∧
  (bearerCase.discharges { fulfilment with performance := { actualPerformance with recipient := "Anderer Überbringer" } }).guard.established false := by decide

theorem effectiveExtinctionAndAssertedUnavailabilityHaveSeparateEffects :
  noteCase.returnRight.established ∧ noteCase.publicRight.established false ∧
  ({ noteCase with assertedInability := recorded claimsUnable }).publicRight.established ∧
  ({ noteCase with assertedInability := recorded { claimsUnable with document := "Andere Urkunde" } }).publicRight.established false ∧
  ({ noteCase with extinction := .assessed debt (dated "Nur Teil der Schuld bezahlt" 25) .no }).returnRight.established false ∧
  unresolved ({ noteCase with extinction := .unknown }).returnRight := by decide

theorem acknowledgmentRequiresActualChronologyAndPublicForm :
  ({ noteCase with assertedInability := recorded claimsUnable, renderedAcknowledgment := recorded publicAdmission }).acknowledgment.established ∧
  ({ noteCase with
    assertedInability := recorded claimsUnable
    renderedAcknowledgment := recorded { publicAdmission with rendered := dated "Vor Extinktion" 24 } }).acknowledgment.established false ∧
  unresolved ({ noteCase with
    assertedInability := recorded claimsUnable
    renderedAcknowledgment := recorded { publicAdmission with form := {} } }).acknowledgment := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"pr-" ++ id, description, rules, some 60, [], []⟩

private def baseCases : List PackageCase := [
  demo "written-receipt" "Dora verlangt eine schriftliche Quittung. Die bezeichnete Leistung wird empfangen, die von Gero unterzeichnete Quittung daraufhin erteilt." receiptCase.rules,
  demo "concurrent-offer" "Dora bietet die konkrete Leistung gehörig gegen die schriftliche Quittung an. Leistung und Quittung sind noch nicht ausgetauscht." concurrent.rules,
  demo "no-demand" "Eine Leistung ist erfolgt. Die abgeschlossene Akte belegt, dass Dora keine Quittung verlangt hat."
    ({ receiptCase with demand := absent }).rules,
  demo "different-receipt-form" "Das rechtliche Interesse an einer öffentlich beglaubigten Quittung ist zugeordnet bejaht. Genau diese Form wurde vom Schuldner verlangt und bescheinigt."
    ({ receiptCase with
      demand := recorded alternativeRequest
      issuedToDebtor := recorded { actualReceipt with document := { document with
        shape := .particular "öffentlich beglaubigte Quittung" .yes } } }).rules,
  demo "different-form-no-interest" "Eine andere Quittungsform ist ausdrücklich verlangt. Das rechtliche Interesse gerade an dieser Form ist verneint."
    ({ receiptCase with demand := recorded { alternativeRequest with legalInterestInThisDifferentForm := .no } }).rules,
  demo "different-form-with-fallback" "Dora verlangt eine besondere Form und hilfsweise die Regelform. Das rechtliche Interesse für die besondere Form wird verneint."
    ({ receiptCase with demand := recorded { alternativeRequest with
      legalInterestInThisDifferentForm := .no, alsoIncludesOrdinaryWriting := .yes } }).rules,
  demo "different-form-interest-open" "Dora verlangt eine besondere Form. Das rechtliche Interesse ist noch ungeklärt."
    ({ receiptCase with demand := recorded { alternativeRequest with legalInterestInThisDifferentForm := .unknown } }).rules,
  demo "receipt-issued-to-other" "Die Quittung betrifft die bezeichnete Leistung. Aushändigung ist nur an eine andere Person belegt."
    ({ receiptCase with issuedToDebtor := recorded { actualReceipt with receivedBy := "Anderer Schuldner" } }).rules,
  demo "receipt-early" "Der Gläubiger erstellt die Quittung vorab. Eine als abschließende Empfangsbestätigung bezeichnete Übergabe wird vor dem tatsächlichen Empfang datiert."
    ({ receiptCase with issuedToDebtor := recorded { actualReceipt with delivered := dated "Vor Leistung abgegeben" 24 } }).rules,
  demo "ordinary-cost-and-advance" "800 Cent sind als gewöhnliche Kosten dieser Quittung belegt. Das Rechtsverhältnis enthält nach ausdrücklicher Feststellung keine Abweichung." fees.rules,
  demo "ordinary-cost-deviation" "Das konkrete Rechtsverhältnis weist die gewöhnlichen Quittungskosten und ihren Vorschuss Gero zu."
    ({ fees with regime := .different debt.creditor debt.creditor .yes }).rules,
  demo "ordinary-cost-regime-open" "Die gewöhnlichen Kosten sind festgestellt. Ob das zugrunde liegende Rechtsverhältnis abweicht, bleibt ungeklärt."
    ({ fees with regime := .unknown }).rules,
  demo "extra-cost-by-assignment" "Zwei belegte verschiedene Gläubiger treten durch Forderungsübertragung an die Stelle des Vorgängers. 350 Cent sind genau dadurch entstandene Mehrkosten." withExtra.rules,
  demo "extra-cost-by-inheritance" "An die Stelle der ursprünglichen Gläubigerin treten zwei Erben. Die diesen konkreten Übergang betreffenden Mehrkosten sind belegt."
    ({ withExtra with transition := recorded { successor with transitionBasis := .succession } }).rules,
  demo "extra-cost-single-creditor" "Der Übergang ist wirksam. Die vollständig festgestellte Gläubigerseite besteht aus einer einzigen Person."
    ({ withExtra with transition := recorded { successor with successors := ["Gero"] } }).rules,
  demo "extra-cost-remaining-creditors-open" "Ein Gläubiger ist festgestellt. Die Anzahl und Beteiligung weiterer Gläubiger bleibt offen."
    ({ withExtra with transition := recorded { successor with successors := ["Gero"], successorsComplete := .unknown } }).rules,
  demo "extra-cost-foreign-entry" "Die Mehrkostenakte betrifft einen anderen Kostenposten derselben Quittung."
    ({ withExtra with transition := recorded { successor with affectedCostId := "andere Mehrkosten" } }).rules]

private def bearerAndNoteCases : List PackageCase := [
  demo "bearer-for-this-payment" "Bea überbringt vor diesem Leistungsakt genau die echte Quittung. Dem Leistenden sind ausdrücklich keine entgegenstehenden Umstände bekannt."
    (bearerCase.rules ++ [bearerCase.discharges fulfilment]),
  demo "bearer-known-circumstances" "Die Quittung ist echt, aber im Zeitpunkt der Leistung kennt Dora Umstände, die einer Empfangsermächtigung von Bea entgegenstehen."
    ({ bearerCase with knowledge := some { knowledge with actuallyKnownCircumstancesOpposeAuthority := .yes } }).rules,
  demo "bearer-after-payment" "Bea hat gerade diese Quittung erst nach Erbringung der Leistung vorgewiesen."
    ({ bearerCase with presentation := { presentation with brought := dated "Quittung erst nach der Zahlung überbracht" 26 } }).rules,
  demo "bearer-not-genuine" "Die ausgewählte Quittung ist nachweislich keine echte Erklärung des Gläubigers."
    ({ bearerCase with receipt := { document with genuineOriginForThisCreditor := .no } }).rules,
  demo "bearer-knowledge-at-later-time" "Kenntnis entgegenstehender Umstände wird für einen späteren Zeitpunkt bezeugt. Was Dora beim Empfang wusste, ist ungeklärt."
    ({ bearerCase with knowledge := some { knowledge with atReceipt := 26, actuallyKnownCircumstancesOpposeAuthority := .yes } }).rules,
  demo "bearer-knowledge-by-other-person" "Ein beauftragter anderer Beobachter kannte Umstände. Für genau den Leistenden fehlt eine zurechenbare Feststellung."
    ({ bearerCase with knowledge := some { knowledge with performer := "Andere Person", actuallyKnownCircumstancesOpposeAuthority := .yes } }).rules,
  demo "bearer-another-performance" "Quittung und Empfangsbefugnis betreffen L. Die rechtlich verfolgte Erfüllungshandlung ist ein anderer Leistungsakt."
    (bearerCase.rules ++ [bearerCase.discharges { fulfilment with performance := { actualPerformance with id := "Andere Leistung" } }]),
  demo "bearer-incomplete-performance" "Die Empfangsbefugnis besteht. Der Leistungsempfang deckt nachweislich die vertraglich geschuldete Leistung im geprüften Umfang nicht."
    (bearerCase.rules ++ [bearerCase.discharges { fulfilment with asOriginallyOwed := .no }]),
  demo "return-after-extinction" "Der Schuldschein ist belegt. Die Leistung über den Quittungsüberbringer hat dieselbe Schuld vollständig zum Erlöschen gebracht." noteCase.rules,
  demo "return-at-partial-payment" "Trotz Quittung für eine gezahlte Teilmenge besteht die im Schuldschein dokumentierte Forderung teilweise fort."
    ({ noteCase with extinction := .assessed debt (dated "Nur Teil der Schuld bezahlt" 25) .no }).rules,
  demo "return-extinction-open" "Ob die über die konkrete Forderung lautende Schuld vollständig erloschen ist, bleibt ungeklärt."
    ({ noteCase with extinction := .unknown }).rules,
  demo "return-note-other-debt" "Der ausgewählte Schuldschein gehört einer anderen Forderung als der erfüllten an."
    ({ noteCase with instrument := { note with debt := { debt with obligation := "Andere Forderung" } } }).rules,
  demo "creditor-asserts-inability" "Gero behauptet, den genau bezeichneten Schuldschein nicht zurückgeben zu können."
    ({ noteCase with assertedInability := recorded claimsUnable }).rules,
  demo "creditor-unavailability-other-document" "Die bewiesene Behauptung über Rückgabeunfähigkeit bezieht sich auf ein anderes Dokument."
    ({ noteCase with assertedInability := recorded { claimsUnable with document := "Andere Urkunde" } }).rules,
  demo "admission-publicly-authenticated" "Die Schuld ist erloschen, Gero behauptet Rückgabeunfähigkeit und gibt ein öffentlich beglaubigtes Anerkenntnis für dieselbe Schuld ab."
    ({ noteCase with assertedInability := recorded claimsUnable, renderedAcknowledgment := recorded publicAdmission }).rules,
  demo "admission-premature" "Das ausgewählte öffentliche Anerkenntnis ist vor der belegten vollständigen Schuldtilgung datiert."
    ({ noteCase with
      assertedInability := recorded claimsUnable
      renderedAcknowledgment := recorded { publicAdmission with rendered := dated "Vor Extinktion" 24 } }).rules]

def cases : List PackageCase := baseCases ++ bearerAndNoteCases

end Examples

def package : Package := ⟨"payment-receipts", "Quittung, Kosten, Überbringermacht und Schuldschein (§§ 368–371 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.PaymentReceipts
