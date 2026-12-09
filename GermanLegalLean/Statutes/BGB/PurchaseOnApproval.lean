import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.PurchaseOnApproval

open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)

abbrev discretionSource := "bgb.454.1.1.approval-at-buyers-discretion"
abbrev conditionSource := "bgb.454.1.2.suspensive-condition-in-doubt"
abbrev inspectionSource := "bgb.454.2.1.seller-must-permit-inspection"
abbrev agreedDeadlineSource := "bgb.455.1.agreed-approval-deadline"
abbrev sellerDeadlineSource := "bgb.455.1.seller-sets-reasonable-deadline"
abbrev silenceSource := "bgb.455.2.silence-after-delivery-for-inspection"

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"purchase-on-approval-" ++ id, sources, subject, outcome, guard, if guard.established then t else none⟩

inductive TrialKind where
  | trial | inspection
  deriving BEq, Repr

def TrialKind.label : TrialKind → String
  | .trial => "Probe" | .inspection => "Besichtigung"

inductive TrialReading where
  | doubtAboutEffect | expressSuspensive | different | unknown | disputed
  deriving Repr

structure TrialPurchase where
  id : String
  item : String
  seller : String
  buyer : String
  purpose : TrialKind
  agreement : Occurrence
  asOf : Tick
  pinnedEditionApplies : Evidence := .unknown
  concludedApartFromApproval : Evidence := .unknown
  purchaseOnTrialOrInspection : Evidence := .unknown
  reading : TrialReading := .unknown
  deriving Repr

def TrialPurchase.subject (f : TrialPurchase) : String := s!"{f.id} über {f.item}, {f.buyer} und {f.seller}"

def TrialPurchase.scope (f : TrialPurchase) (source : String) : Guard := .all [
  .check "Kaufvorgang, Gegenstand und verschiedene Vertragsparteien sind bezeichnet"
    (!f.id.isEmpty && !f.item.isEmpty && !f.agreement.name.isEmpty && !f.seller.isEmpty && !f.buyer.isEmpty && f.seller != f.buyer),
  f.agreement.observed f.asOf "Rechtlich zugeordnete Kaufvereinbarung" [source],
  .fact "Zeitlicher Anwendungsbereich der geprüften Fassung ist für diesen Kauf rechtlich ermittelt"
    f.pinnedEditionApplies [source],
  .fact "Kaufvertrag ist abgesehen von der zu untersuchenden Billigung wirksam geschlossen"
    f.concludedApartFromApproval [source],
  .fact ("Kauf auf " ++ f.purpose.label ++ " ist nach der Vereinbarung rechtlich eingeordnet")
    f.purchaseOnTrialOrInspection [source]]

def TrialPurchase.doubt (f : TrialPurchase) : Guard :=
  .fact "Über die Wirkung der Billigung besteht nach Auslegung des konkreten Kaufs Zweifel" (match f.reading with
    | .doubtAboutEffect => .yes | .expressSuspensive | .different => .no | .unknown => .unknown | .disputed => .disputed) [conditionSource]

def TrialPurchase.isSuspensive (f : TrialPurchase) : Guard := .all [f.scope conditionSource,
  .any [f.doubt, .fact "Kauf ist nach der zugeordneten Vereinbarung ausdrücklich aufschiebend bedingt" (match f.reading with
    | .expressSuspensive => .yes | .doubtAboutEffect | .different => .no | .unknown => .unknown | .disputed => .disputed) [conditionSource]]]

def buyerDiscretionRule (f : TrialPurchase) : Branch String :=
  branch "approval-is-at-buyers-discretion" [discretionSource] f.subject
    "Die Entscheidung über die Billigung des konkret bezeichneten Kaufgegenstands steht im Belieben des Käufers."
    (f.scope discretionSource)

def suspensiveDefaultRule (f : TrialPurchase) : Branch String :=
  branch "trial-purchase-is-suspensively-conditioned-in-doubt" [conditionSource] f.subject
    "Für genau diesen Zweifelsfall gilt der Kauf als unter der aufschiebenden Bedingung der Billigung geschlossen."
    (.all [f.scope conditionSource, f.doubt]) (some f.agreement.atTime)

structure TrialMatter where
  contract : String
  item : String
  deriving BEq, Repr

def TrialMatter.scope (m : TrialMatter) (f : TrialPurchase) : Guard :=
  .check "Tatsache betrifft denselben zweckgebundenen Kauf und denselben Gegenstand"
    (m.contract == f.id && m.item == f.item)

structure InspectionPermission where
  matter : TrialMatter
  grantor : String
  grantee : String
  grant : Occurrence
  actuallyPermittedInspection : Evidence := .unknown
  deriving Repr

def inspectionDutyRule (f : TrialPurchase) : Branch String :=
  branch "seller-must-permit-inspection" [inspectionSource] f.subject
    "Der Verkäufer hat für genau den bezeichneten Kauf dem Käufer die Untersuchung des Gegenstands zu gestatten."
    (f.scope inspectionSource)

def permittedInspectionRule (f : TrialPurchase) (p : InspectionPermission) : Branch String :=
  let src := inspectionSource
  branch "seller-permitted-the-particular-inspection" [src] f.subject
    "Die für den konkreten Kauf geschuldete Untersuchung des Gegenstands ist tatsächlich gestattet worden."
    (.all [f.scope src, p.matter.scope f,
      .check "Untersuchungsgestattung gilt zwischen genau diesen Vertragsparteien und ist zeitlich zugeordnet"
        (p.grantor == f.seller && p.grantee == f.buyer && !p.grant.name.isEmpty && f.agreement.atTime ≤ p.grant.atTime),
      p.grant.observed f.asOf "Gestattung der Untersuchung" [src],
      .fact "Die rechtlich geschuldete Untersuchung wurde tatsächlich gestattet" p.actuallyPermittedInspection [src]]) (some p.grant.atTime)

structure ApprovalBoundary where
  matter : TrialMatter
  cutoff : Moment
  setAt : Occurrence
  legallyDeterminedFirstExcluded : Evidence := .unknown
  deriving Repr

def ApprovalBoundary.scope (b : ApprovalBoundary) (f : TrialPurchase) (source : String) : Guard := .all [
  b.matter.scope f,
  .check "Fristbestimmung ist konkret bezeichnet" !b.setAt.name.isEmpty,
  b.setAt.observed f.asOf "Wirksame Fristbestimmung im konkret bezeichneten Kauf" [source],
  .fact "Erste ausgeschlossene Zeitmarke ist für diese Billigungsfrist rechtlich bestimmt"
    b.legallyDeterminedFirstExcluded [source],
  match b.cutoff.tick? with
  | some t => .check "Erste ausgeschlossene Zeitmarke folgt auf Kauf und Fristsetzung"
      (f.agreement.atTime < t && b.setAt.atTime < t)
  | none => .fact "Fristgrenze ist im unterstützten kalendarischen Zeitraum" .unknown [source]]

structure SellerDeadline where
  details : ApprovalBoundary
  fixedBy : String
  receivedBy : String
  adequateAndEffective : Evidence := .unknown
  absenceOfAgreedTime : Evidence := .unknown
  deriving Repr

inductive DeadlineChoice where
  | agreed (boundary : ApprovalBoundary) (legallyAgreed : Evidence)
  | sellerSet (details : SellerDeadline)
  | unknown | disputed
  deriving Repr

def DeadlineChoice.boundary : DeadlineChoice → Option Moment
  | .agreed b _ => some b.cutoff | .sellerSet s => some s.details.cutoff | _ => none

def DeadlineChoice.details (f : DeadlineChoice) (p : TrialPurchase) : Guard :=
  match f with
  | .agreed b e => .all [b.scope p agreedDeadlineSource,
      .fact "Genau diese Billigungsfrist wurde für diesen Kauf vereinbart" e [agreedDeadlineSource]]
  | .sellerSet s =>
    let src := sellerDeadlineSource
    .all [s.details.scope p src,
      .fact "Eine dem konkreten Kauf zugeordnete vereinbarte Billigungsfrist fehlt nach ausdrücklicher Beurteilung"
        s.absenceOfAgreedTime [src],
      .check "Ersatzfrist wurde durch den Verkäufer gegenüber dem konkret betroffenen Käufer bestimmt"
        (s.fixedBy == p.seller && s.receivedBy == p.buyer && p.agreement.atTime ≤ s.details.setAt.atTime),
      .fact "Bestimmung ist dem Käufer rechtlich wirksam zugegangen und die Frist ist angemessen" s.adequateAndEffective [src]]
  | .unknown => .fact "Wirksam vereinbarte Frist oder bei erwiesenem Fehlen rechtlich wirksame angemessene Verkäuferfrist"
      .unknown [agreedDeadlineSource, sellerDeadlineSource]
  | .disputed => .fact "Auswahl oder Grenze der konkreten Billigungsfrist ist streitig"
      .disputed [agreedDeadlineSource, sellerDeadlineSource]

def approvalDeadlineRule (p : TrialPurchase) (f : DeadlineChoice) (agreed : Bool) : Branch String :=
  let src := if agreed then agreedDeadlineSource else sellerDeadlineSource
  branch (if agreed then "agreed-deadline-controls" else "reasonable-seller-deadline-controls") [src] p.subject
    (if agreed then "Für die Erklärung der Billigung ist die konkret vereinbarte Frist maßgeblich."
     else "Mangels vereinbarter Frist ist die vom Verkäufer dem Käufer rechtlich wirksam bestimmte angemessene Frist maßgeblich.")
    (.all [p.scope src, f.details p, match f with
      | .agreed _ _ => .check "Geprüft ist der Begründungszweig für eine vereinbarte Frist" agreed
      | .sellerSet _ => .check "Geprüft ist der Zweig der Ersatzfrist" !agreed
      | _ => .top])

inductive Choice where
  | approves | refuses
  deriving BEq, Repr

def Choice.label : Choice → String
  | .approves => "Billigung" | .refuses => "Verweigerung der Billigung"

structure ApprovalDeclaration where
  matter : TrialMatter
  maker : String
  recipient : String
  received : Occurrence
  choice : Choice
  legallyRelevantReceipt : Evidence := .unknown
  deriving Repr

def ApprovalDeclaration.scope (d : ApprovalDeclaration) (f : TrialPurchase) (chosen : Choice)
    (before : Tick) (src : String) : Guard := .all [
  d.matter.scope f,
  .check "Erklärung ist durch den Käufer gegenüber dem Verkäufer für gerade diesen Gegenstand erfolgt"
    (d.maker == f.buyer && d.recipient == f.seller && d.choice == chosen && !d.received.name.isEmpty),
  .check "Zugang ist spätestens bis zum Ende der tatsächlich maßgeblichen Frist und nicht vor dem Kauf erfolgt"
    (f.agreement.atTime ≤ d.received.atTime && d.received.atTime < before),
  d.received.observed f.asOf (chosen.label ++ " im geprüften Zeitraum") [src],
  .fact "Konkrete Erklärung ist dem Verkäufer so rechtlich wirksam zugegangen" d.legallyRelevantReceipt [src]]

structure ApprovalEvents where
  entries : List ApprovalDeclaration
  closedThrough : Tick
  complete : Evidence := .unknown
  deriving Repr

private def ApprovalEvents.isClosed (r : ApprovalEvents) (t : Tick) : Evidence :=
  if t ≤ r.closedThrough then r.complete else .unknown

def ApprovalEvents.occurs (r : ApprovalEvents) (f : TrialPurchase) (chosen : Choice)
    (before : Tick) (src : String) : Guard :=
  let searchedThrough := min f.asOf (before - 1)
  let remainder := Guard.fact ("Weiteres rechtlich erhebliches Ereignis: " ++ chosen.label)
    (absentEvidence (r.isClosed searchedThrough)) [src]
  .any ((r.entries.map (·.scope f chosen before src)) ++ [remainder])

def ApprovalEvents.earliest (r : ApprovalEvents) (f : TrialPurchase) (chosen : Choice)
    (before : Tick) (src : String) : Option Tick :=
  let times := r.entries.filterMap fun d =>
    if (d.scope f chosen before src).established then some d.received.atTime else none
  times.min?

structure TrialDelivery where
  matter : TrialMatter
  providedBy : String
  receivedBy : String
  purpose : TrialKind
  event : Occurrence
  actualDeliveryForThisPurpose : Evidence := .unknown
  deriving Repr

def TrialDelivery.scope (d : TrialDelivery) (f : TrialPurchase) (before : Tick) : Guard :=
  let src := silenceSource
  .all [d.matter.scope f,
    .check "Gegenstand wurde nach Kaufabschluss zur konkreten Prüfung durch den Käufer übergeben"
      (d.providedBy == f.seller && d.receivedBy == f.buyer && d.purpose == f.purpose && !d.event.name.isEmpty &&
        f.agreement.atTime ≤ d.event.atTime && d.event.atTime < before),
    d.event.observed f.asOf "Tatsächliche Übergabe zur Probe oder Besichtigung" [src],
    .fact "Der konkret gekaufte Gegenstand wurde tatsächlich für die zugeordnete Probe oder Besichtigung übergeben"
      d.actualDeliveryForThisPurpose [src]]

structure TrialReview where
  purchase : TrialPurchase
  deadline : DeadlineChoice
  decisions : ApprovalEvents
  delivery : Option TrialDelivery
  otherConditionEffectsAccountedFor : Evidence := .unknown
  deriving Repr

def TrialReview.cutoff (f : TrialReview) : Option Tick := f.deadline.boundary.bind (·.tick?)

def TrialReview.timedChoice (f : TrialReview) (c : Choice) (src : String) : Guard :=
  match f.cutoff with
  | some t => f.decisions.occurs f.purchase c t src
  | none => .fact "Erste ausgeschlossene Zeitmarke für die geprüfte Erklärung" .unknown [src]

def TrialReview.compatibleDecisions (f : TrialReview) : Guard :=
  if (f.timedChoice .approves agreedDeadlineSource).established && (f.timedChoice .refuses agreedDeadlineSource).established then
    .fact "Konkrete rechtlich zugeordnete rechtzeitige Billigung und Verweigerung widersprechen einander. Entscheidungsgeschichte prüfen."
      .disputed [agreedDeadlineSource, sellerDeadlineSource]
  else .top

def timelyApprovalDeclarationRule (f : TrialReview) (c : Choice) : Branch String :=
  let sources := match f.deadline with
    | .agreed _ _ => [agreedDeadlineSource] | .sellerSet _ => [sellerDeadlineSource]
    | _ => [agreedDeadlineSource, sellerDeadlineSource]
  let src := sources.headD agreedDeadlineSource
  let timing := f.cutoff.bind fun t =>
    if f.decisions.isClosed (min f.purchase.asOf (t - 1)) == .yes then
      f.decisions.earliest f.purchase c t src else none
  branch (if c == .approves then "approval-declared-in-time" else "refusal-declared-in-time") sources f.purchase.subject
    (c.label ++ " ist als rechtlich wirksam zugegangene Erklärung für den maßgeblichen Zeitraum belegt.")
    (.all [f.purchase.scope src, f.deadline.details f.purchase, f.timedChoice c src, f.compatibleDecisions]) timing

def TrialReview.silenceAfterDelivery (f : TrialReview) : Guard :=
  let src := silenceSource
  let delivery := match f.cutoff with
    | some t => .all [
      .check "Maßgebliche Billigungsfrist ist vollständig abgelaufen" (t ≤ f.purchase.asOf),
      match f.delivery with
      | some d => d.scope f.purchase t
      | none => .fact "Tatsächliche zweckgebundene Übergabe für genau diese Probe oder Besichtigung" .unknown [src]]
    | none => .fact "Maßgebliche Ablaufgrenze für die Schweigenswirkung" .unknown [src]
  .all [f.purchase.scope src, f.deadline.details f.purchase, delivery,
    .deny (.any [f.timedChoice .approves src, f.timedChoice .refuses src])]

def silenceCountsAsApprovalRule (f : TrialReview) : Branch String :=
  branch "silence-counts-as-approval-after-delivery-and-expiry" [silenceSource] f.purchase.subject
    "Das rechtlich maßgebliche Schweigen nach bestätigter Übergabe zur Probe oder Besichtigung gilt mit Fristablauf als Billigung."
    f.silenceAfterDelivery f.cutoff

def suspensivePurchaseEffectiveRule (f : TrialReview) (fromSilence : Bool) : Branch String :=
  let route := if fromSilence then silenceCountsAsApprovalRule f else timelyApprovalDeclarationRule f .approves
  let src := conditionSource
  branch (if fromSilence then "suspensive-contract-active-by-silence" else "suspensive-contract-active-by-declaration")
    (src :: route.sources) f.purchase.subject
    "Die aufschiebende Billigungsbedingung trägt die konkret bezeichnete Wirkung des Kaufvertrags. Kaufabschluss und Eintritt der Wirkung sind getrennt zugeordnet."
    (.all [f.purchase.isSuspensive, route.guard,
      .fact "Rechtliche Einwirkungen wie § 162 sowie weitere Bedingungswirkungen ändern den hier geprüften Eintritt nicht"
        f.otherConditionEffectsAccountedFor [src]]) route.eventAt

private def day (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 m d, 0⟩

private def tick (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Tick := (day m d).tick?.getD 0
private def event (name : String) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Occurrence :=
  ⟨name, tick m d, .yes⟩
private def asOf := tick 9 15
private def trial : TrialPurchase := ⟨"Probevereinbarung P", "Gegenstand S", "V", "K", .trial,
  event "Kauf auf Probe geschlossen" 8 3, asOf, .yes, .yes, .yes, .doubtAboutEffect⟩
private def matter : TrialMatter := ⟨trial.id, trial.item⟩
private def agreed : DeadlineChoice := .agreed ⟨matter, day 8 22, trial.agreement, .yes⟩ .yes
private def replacement : SellerDeadline := ⟨⟨matter, day 8 28, event "Verkäufer setzt Ersatzfrist" 8 6, .yes⟩,
  trial.seller, trial.buyer, .yes, .yes⟩
private def earlier := event "K erklärt Billigung gegenüber V" 8 15
private def assent : ApprovalDeclaration := ⟨matter, trial.buyer, trial.seller, earlier, .approves, .yes⟩
private def refusal : ApprovalDeclaration := { assent with
  received := event "K verweigert Billigung gegenüber V" 8 12
  choice := .refuses }
private def delivered : TrialDelivery := ⟨matter, trial.seller, trial.buyer, .trial,
  event "Tatsächliche Übergabe zur Probe" 8 7, .yes⟩
private def permitted : InspectionPermission := ⟨matter, trial.seller, trial.buyer,
  event "Verkäufer gestattet Untersuchung" 8 6, .yes⟩
private def silent : TrialReview := ⟨trial, agreed, ⟨[], asOf, .yes⟩, some delivered, .yes⟩
private def approved : TrialReview := { silent with decisions := ⟨[assent], asOf, .yes⟩ }
private def denied : TrialReview := { silent with decisions := ⟨[refusal], asOf, .yes⟩ }
private def contradictory : TrialReview := { silent with decisions := ⟨[assent, refusal], asOf, .yes⟩ }
private def late : TrialReview := { silent with decisions := ⟨[{ assent with received := event "Entgegennahme erst nach Frist" 8 22 }], asOf, .yes⟩ }
private def openRecord : TrialReview := { silent with decisions := { silent.decisions with complete := .unknown } }
private def sellerDeadlineReview : TrialReview := { silent with deadline := .sellerSet replacement }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem trialAgreementAndInspectionCases :
    (buyerDiscretionRule trial).supported = true ∧
    (suspensiveDefaultRule trial).supported = true ∧
    (suspensiveDefaultRule { trial with reading := .different }).guard.established false = true ∧
    (buyerDiscretionRule { trial with purchaseOnTrialOrInspection := .no }).guard.established false = true ∧
    (inspectionDutyRule trial).supported = true ∧
    (permittedInspectionRule trial permitted).supported = true ∧
    (permittedInspectionRule trial { permitted with actuallyPermittedInspection := .no }).guard.established false = true := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem approvalDeclarationAndFallbackDeadlineCases :
    (approvalDeadlineRule trial agreed true).supported = true ∧
    (approvalDeadlineRule trial (.sellerSet replacement) false).supported = true ∧
    isOpen (approvalDeadlineRule trial (.sellerSet { replacement with absenceOfAgreedTime := .unknown }) false) = true ∧
    (approvalDeadlineRule trial (.sellerSet { replacement with receivedBy := "Nicht der Käufer" }) false).guard.established false = true ∧
    (timelyApprovalDeclarationRule approved .approves).eventAt = some earlier.atTime ∧
    (timelyApprovalDeclarationRule late .approves).guard.established false = true ∧
    isOpen (timelyApprovalDeclarationRule contradictory .approves) = true ∧
    (suspensivePurchaseEffectiveRule approved false).supported = true := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem silenceRequiresPurposeDeliveryAndExpiredDeadline :
    (silenceCountsAsApprovalRule silent).eventAt = some (tick 8 22) ∧
    (silenceCountsAsApprovalRule sellerDeadlineReview).eventAt = some (tick 8 28) ∧
    (silenceCountsAsApprovalRule { silent with purchase := { trial with asOf := tick 8 21 } }).guard.established false = true ∧
    (silenceCountsAsApprovalRule { silent with delivery := some { delivered with actualDeliveryForThisPurpose := .no } }).guard.established false = true ∧
    (silenceCountsAsApprovalRule { silent with delivery := some { delivered with purpose := .inspection } }).guard.established false = true ∧
    (silenceCountsAsApprovalRule denied).guard.established false = true ∧
    isOpen (silenceCountsAsApprovalRule openRecord) = true ∧
    (silenceCountsAsApprovalRule late).supported = true ∧
    (suspensivePurchaseEffectiveRule silent true).supported = true ∧
    isOpen (suspensivePurchaseEffectiveRule { silent with otherConditionEffectsAccountedFor := .unknown } true) = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (asOf : Tick := asOf) : PackageCase := ⟨"KP-" ++ id, description, findings, some asOf, [], []⟩

def package : Package := {
  id := "purchase-on-approval"
  title := "Kauf auf Probe oder auf Besichtigung (§§ 454–455 BGB)"
  cases := [
    demo "KAEUFERENTSCHEIDUNG" "Der Kauf auf Probe ist mit zunächst ungeklärter rechtlicher Wirkung der Billigung vereinbart. Der Käufer hat freie Entscheidung über die Billigung."
      [buyerDiscretionRule trial, suspensiveDefaultRule trial],
    demo "VERTRAGSBEDINGUNG-ANDERS-FESTGESTELLT" "Der Vertrag hat nach ausdrücklicher Auslegung eine andere Wirkung als die gesetzliche Zweifelsregel."
      [buyerDiscretionRule { trial with reading := .different }, suspensiveDefaultRule { trial with reading := .different }],
    demo "UNTERSUCHUNG-GESTATTET" "Für denselben Kauf auf Probe hat der Verkäufer dem Käufer die geschuldete Untersuchung des Gegenstands tatsächlich gestattet."
      [inspectionDutyRule trial, permittedInspectionRule trial permitted],
    demo "UNTERSUCHUNG-NICHT-GESTATTET" "Es besteht die Untersuchungsbefugnis. Die vollständige Fallakte belegt, dass dem Käufer die Untersuchung nicht gestattet wurde."
      [inspectionDutyRule trial, permittedInspectionRule trial { permitted with actuallyPermittedInspection := .no }],
    demo "VEREINBARTE-BILLIGUNGSFRIST" "Die rechtlich wirksam vereinbarte Billigungsfrist endet mit Ablauf des 21. August. Die Erklärung geht während der Frist zu."
      [approvalDeadlineRule trial agreed true, timelyApprovalDeclarationRule approved .approves, suspensivePurchaseEffectiveRule approved false],
    demo "ANGEMESSENE-ERSATZFRIST" "Eine vereinbarte Frist fehlt nach ausdrücklichem Beleg. Die bestimmte angemessene Ersatzfrist des Verkäufers geht dem Käufer rechtlich wirksam zu."
      [approvalDeadlineRule trial (.sellerSet replacement) false, silenceCountsAsApprovalRule sellerDeadlineReview],
    demo "VEREINBARTE-FRIST-OFFEN" "Ungeklärt bleibt, ob eine vereinbarte Frist besteht. Die sonst angemessene Verkäuferfrist muss sich erst als maßgeblich erweisen."
      [approvalDeadlineRule trial (.sellerSet { replacement with absenceOfAgreedTime := .unknown }) false],
    demo "ERSATZFRIST-FALSCHER-EMPFAENGER" "Die Fristbestimmung ist einer Person zugegangen, die weder Käufer noch rechtlich dessen Empfangsperson ist."
      [approvalDeadlineRule trial (.sellerSet { replacement with receivedBy := "Andere Person" }) false],
    demo "BILLIGUNG-NACH-ABLAUF" "Die ausdrückliche Billigung geht erst am ersten ausgeschlossenen Tag zu. In der vollständig erfassten Vorperiode liegen weder Billigung noch Ablehnung vor und die Ware war zur Probe übergeben."
      [timelyApprovalDeclarationRule late .approves, silenceCountsAsApprovalRule late],
    demo "SCHWEIGEN-FRIST-ABGELAUFEN" "Die einschlägige Frist ist abgelaufen. Die Sache wurde zur Probe übergeben und bis Fristablauf ist Schweigen ausdrücklich belegt."
      [silenceCountsAsApprovalRule silent, suspensivePurchaseEffectiveRule silent true],
    demo "SCHWEIGEN-FRIST-LAEUFT" "Der Käufer schweigt nach der Prüfungsübergabe. Die einschlägige Billigungsfrist läuft zum Bewertungszeitpunkt noch."
      [silenceCountsAsApprovalRule { silent with purchase := { trial with asOf := tick 8 21 } }] (tick 8 21),
    demo "SCHWEIGEN-KEINE-UEBERGABE" "Bis zum Ablauf der Frist schweigt der Käufer. Die Sache wurde ausdrücklich nicht zur Probe übergeben."
      [silenceCountsAsApprovalRule { silent with delivery := some { delivered with actualDeliveryForThisPurpose := .no } }],
    demo "SCHWEIGEN-ZWECK-FALSCH" "Eine Übergabe ist dokumentiert. Sie diente nicht dem für diesen Kauf vereinbarten Prüfzweck."
      [silenceCountsAsApprovalRule { silent with delivery := some { delivered with purpose := .inspection } }],
    demo "SCHWEIGEN-ENTSCHEIDUNGSAKTE-OFFEN" "Fristablauf und Übergabe sind belegt. Es ist nicht geklärt, ob die Akte alle rechtlich erheblichen Erklärungen erfasst."
      [silenceCountsAsApprovalRule openRecord],
    demo "RECHTZEITIGE-VERWEIGERUNG" "Die ausdrückliche Verweigerung der Billigung ist rechtzeitig zugegangen."
      [timelyApprovalDeclarationRule denied .refuses, silenceCountsAsApprovalRule denied],
    demo "ENTSCHEIDUNGEN-WIDERSPRECHEN" "Die Fallakte behauptet sowohl rechtlich wirksame Billigung als auch rechtlich wirksame Verweigerung für denselben Vorgang."
      [timelyApprovalDeclarationRule contradictory .approves, timelyApprovalDeclarationRule contradictory .refuses]]
}

end GermanLegalLean.BGB.PurchaseOnApproval
