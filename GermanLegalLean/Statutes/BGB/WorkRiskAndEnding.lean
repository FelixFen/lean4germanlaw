import GermanLegalLean.Statutes.BGB.WorkAcceptance
import GermanLegalLean.Statutes.BGB.WorkCooperation
import GermanLegalLean.Statutes.BGB.PurchaseRiskAndCosts

namespace GermanLegalLean.BGB.WorkRiskAndEnding

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open ServiceContractDuration (dates earlier fact gap)
open WorkContracts (Review WorkRef)
open WorkAcceptance (Scope Acceptance Key)
open WorkCooperation (ReviewOfOmission)

abbrev reminderSource := "bgb.643.1.period-to-cooperate-with-notice-of-termination"
abbrev dissolutionSource := "bgb.643.2.contract-deemed-ended-when-cooperation-missed"
abbrev contractorRiskSource := "bgb.644.1.1.contractor-bears-risk-until-acceptance"
abbrev defaultRiskSource := "bgb.644.1.2.risk-passes-on-customers-default"
abbrev suppliedMaterialSource := "bgb.644.1.3.no-responsibility-for-accidental-loss-of-customer-material"
abbrev carriageSource := "bgb.644.2.1.corresponding-shipment-rule"
abbrev lossClaimSource := "bgb.645.1.1.fee-and-expenses-for-designated-pre-acceptance-loss"
abbrev dissolvedClaimSource := "bgb.645.1.2.fee-and-expenses-on-dissolution-under-section-643"
abbrev additionalLiabilitySource := "bgb.645.2.1.further-liability-for-customers-fault-remains-available"

private def before (x y : Moment) (source label : String) : Guard :=
  if x.noLaterThan y && y.noLaterThan x then gap source s!"{label}. Reihenfolge bei gleicher Zeitmarke bleibt offen."
  else .check label (earlier x y)

structure Fulfillment where
  ref : WorkRef
  reminderId : String
  action : String
  performedAt : Observation
  completedRequiredAction : Evidence := .unknown
  deriving Repr

structure Reminder where
  ref : WorkRef
  demandId : String
  requiredAction : String
  sentBy : String
  receivedBy : String
  received : Observation
  firstAfterDeadline : Datum Moment
  setsReasonableTime : Evidence := .unknown
  declaresEndIfActionNotPerformed : Evidence := .unknown
  fulfillment : Datum (Option Fulfillment) := .unknown
  stillPendingAtDeadline : Evidence := .unknown
  deriving Repr

private def Reminder.chronologyConsistent (q : Reminder) : Guard :=
  match q.fulfillment with
  | .found (some e) =>
    if e.ref == q.ref && e.action == q.requiredAction && e.reminderId == q.demandId then
      match e.performedAt.when?,q.received.when? with
      | some action,some receipt =>
        if action.noLaterThan receipt && (e.completedRequiredAction == .yes || e.completedRequiredAction == .disputed) then
          fact reminderSource "Behauptete Vornahme bei oder vor der Aufforderung widerspricht dem belegten fortbestehenden Ausbleiben"
            .disputed
        else .top
      | _,_ => .top
    else .top
  | _ => .top

def Reminder.authorized (q : Reminder) (o : ReviewOfOmission) (r : Review) : Guard := .all [
  r.inCase q.ref reminderSource,o.causedDefault r,
  .check "Aufforderung gehört zur bezeichneten Handlung und erfolgt vom Unternehmer an den Besteller"
    (q.ref == o.ref && !q.demandId.isEmpty && q.requiredAction == o.requiredAction &&
      q.sentBy == r.ref.contractor && q.receivedBy == r.ref.customer),
  q.received.seen r.asOf "Aufforderung zur Nachholung ist dem Besteller zugegangen" [reminderSource],
  match q.received.when?.bind Moment.tick? with
  | some time => o.default.activeGuard time
  | none => gap reminderSource "Annahmeverzug beim Empfang der bezeichneten Aufforderung",
  q.chronologyConsistent,
  fact reminderSource "Die für dieselbe Handlung gesetzte Nachholfrist ist angemessen" q.setsReasonableTime,
  fact reminderSource "Der Unternehmer erklärt zusammen mit der Frist, dass er bei Ausbleiben der Handlung kündigt"
    q.declaresEndIfActionNotPerformed,
  match q.firstAfterDeadline with
  | .found t => dates q.received (.occurred t) earlier reminderSource "Nachholfrist läuft nach Zugang der Aufforderung ab"
  | .unknown => gap reminderSource "Rechtlich ermitteltes Ende der Nachholfrist"
  | .disputed => fact reminderSource "Rechtlich ermitteltes Ende der Nachholfrist ist streitig" .disputed]

def Reminder.fulfilledInTime (q : Reminder) (r : Review) (boundary : Moment) : Guard :=
  match q.fulfillment with
  | .found none => .bottom
  | .found (some event) =>
    if event.ref != q.ref || event.action != q.requiredAction || event.reminderId != q.demandId then
      gap dissolutionSource "Vornahme der bezeichneten Mitwirkung im zugeordneten Werkvertrag ist bewiesen oder ausgeschlossen"
    else .all [
      event.performedAt.seen r.asOf "Die bestimmte Mitwirkung wurde tatsächlich vorgenommen" [dissolutionSource],
      dates q.received event.performedAt Moment.noLaterThan dissolutionSource
        "Die geprüfte Nachholung gehört zur Zeit seit der konkreten Aufforderung",
      dates event.performedAt (.occurred boundary) earlier dissolutionSource
        "Die Handlung erfolgte bis zum Ablauf der Nachholfrist",
      fact dissolutionSource "Gerade die erforderliche Handlung wurde in ausreichender Weise nachgeholt"
        event.completedRequiredAction]
  | .unknown => gap dissolutionSource "Vornahme oder Fristversäumnis ist für dieselbe Handlung zugeordnet"
  | .disputed => fact dissolutionSource "Vornahme der erforderlichen Handlung bis zum Fristablauf ist streitig" .disputed

def Reminder.dissolved (q : Reminder) (o : ReviewOfOmission) (r : Review) : Guard := .all [
  q.authorized o r,
  fact dissolutionSource "Das Werkverhältnis ist beim Eintritt der gesetzlichen Aufhebungsfolge noch nicht anderweitig beendet"
    q.stillPendingAtDeadline,
  match q.firstAfterDeadline with
  | .found boundary => .all [
    .check "Der rechtlich bestimmte Ablauf der Nachholfrist ist erreicht" (boundary.noLaterThan r.asOf),
    .deny (q.fulfilledInTime r boundary)]
  | .unknown => gap dissolutionSource "Das rechtlich bestimmte Ende der Nachholfrist liegt fest"
  | .disputed => fact dissolutionSource "Das rechtlich bestimmte Ende der Nachholfrist ist streitig" .disputed]

structure DefaultRisk where
  key : Key
  expectedItem : String
  facts : CreditorDefault.Facts
  riskTransferStaysOperativeAtLoss : Evidence := .unknown
  deriving Repr

def DefaultRisk.shifted (f : DefaultRisk) (s : Scope) (loss : Moment) : Guard :=
  let source := defaultRiskSource
  let contract := f.key.contract
  let expected : CreditorDefault.Performance := ⟨contract.id,f.expectedItem,contract.work,contract.contractor,contract.customer⟩
  .all [s.bound f.key source,.check "Annahmeverzug betrifft dieselbe Werkleistung und denselben Besteller" (f.facts.key == expected),
    f.facts.entryGuard,
    match loss.tick?,s.context.asOf.tick?,s.context.concluded.when?.bind Moment.tick? with
    | some lossTime,some now,some concluded =>
      if f.facts.time == lossTime then gap source "Reihenfolge von Annahmeverzug und Verlust ist nicht bestimmt"
      else .check "Annahmeverzug liegt beim Verlust nach Vertragsschluss und ist im Bewertungszeitraum belegt"
        (concluded ≤ f.facts.time && f.facts.time < lossTime && f.facts.asOf ≤ now)
    | _,_,_ => gap source "Eintritt des Annahmeverzugs ist im Verlustzeitraum zeitlich zugeordnet",
    fact source "Die infolge des Annahmeverzugs übergegangene Gefahr besteht beim konkreten Ereignis fort"
      f.riskTransferStaysOperativeAtLoss]

structure DispatchRisk where
  key : Key
  id : String
  delivery : Observation
  placeOfPerformance : String
  destination : String
  carrier : String
  carrierKind : PurchaseRiskAndCosts.Carrier
  shipmentRequestedByCustomer : Evidence := .unknown
  handedToDesignatedCarrierByContractor : Evidence := .unknown
  statutoryShipmentRiskAppliesToThisWork : Evidence := .unknown
  deriving Repr

def DispatchRisk.shipment (f : DispatchRisk) (s : Scope) (damage : Moment) : Guard := .all [
  s.bound f.key carriageSource,
  .check "Versendung, Erfüllungsort und anderer Bestimmungsort sind identifiziert"
    (!f.id.isEmpty && !f.placeOfPerformance.isEmpty && !f.destination.isEmpty && f.destination != f.placeOfPerformance),
  f.delivery.seen s.context.asOf "Der Unternehmer hat das bezeichnete Werk tatsächlich versandt" [carriageSource],
  dates s.context.concluded f.delivery Moment.noLaterThan carriageSource "Versendung gehört zum bestehenden Werkvertrag",
  (match f.delivery.when? with
   | some dispatched => before dispatched damage carriageSource "Die maßgebliche Versendung liegt vor dem Schaden"
   | none => gap carriageSource "Die Reihenfolge von Versendung und Schaden ist belegt"),
  fact carriageSource "Der Besteller hat gerade diese Versendung an den anderen Ort verlangt" f.shipmentRequestedByCustomer,
  fact carriageSource "Die entsprechende Versendungsregel gilt für diesen Werkgegenstand und Vorgang"
    f.statutoryShipmentRiskAppliesToThisWork]

def DispatchRisk.shifted (f : DispatchRisk) (s : Scope) (loss : Moment) : Guard :=
  let kind := match f.carrierKind with
    | .forwardingAgent | .freightCarrier | .designatedPersonOrInstitution => Evidence.yes
    | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed
  .all [f.shipment s loss,
    .check "Die beauftragte Beförderungsperson ist identifiziert" !f.carrier.isEmpty,
    fact carriageSource "Die Übergabe an den Beförderer ist der konkret bezeichneten Versendung zugeordnet"
      f.handedToDesignatedCarrierByContractor,
    fact carriageSource "Die bezeichnete Person oder Stelle erfüllt die Voraussetzungen des § 447 Abs. 1" kind]

structure DispatchInstruction where
  key : Key
  dispatchId : String
  directiveId : String
  directedToContractorByCustomer : Evidence
  delivered : Observation
  damage : Observation
  prescribesParticularMode : Evidence := .unknown
  deviatedWithoutFollowingInstruction : Evidence := .unknown
  urgentReason : Evidence := .unknown
  causedDamageToCustomer : Evidence := .unknown
  deriving Repr

def DispatchInstruction.responsibility (q : DispatchInstruction) (f : DispatchRisk) (s : Scope) : Guard := .all [
  s.bound q.key carriageSource,
  .check "Besondere Anweisung gehört zur bezeichneten Versendung dieses Werks"
    (q.key == f.key && q.dispatchId == f.id && !q.directiveId.isEmpty),
  q.delivered.seen s.context.asOf "Der Unternehmer erhielt die besondere Versendungsanweisung" [carriageSource],
  q.damage.seen s.context.asOf "Der bezeichnete Schaden ist eingetreten" [carriageSource],
  (match q.damage.when? with
   | some damage => f.shipment s damage
   | none => gap carriageSource "Der Schaden gehört zum konkreten Versendungsvorgang"),
  (match q.delivered.when?,f.delivery.when? with
   | some directed,some dispatched => before directed dispatched carriageSource "Die Anweisung liegt vor der Versendung"
   | _,_ => gap carriageSource "Die Reihenfolge von besonderer Anweisung und Versendung ist festgestellt"),
  fact carriageSource "Die zugeordnete Anweisung stammt vom Besteller und richtet sich an den Unternehmer"
    q.directedToContractorByCustomer,
  fact carriageSource "Der Besteller hat eine bestimmte Art der Versendung vorgeschrieben" q.prescribesParticularMode,
  fact carriageSource "Der Unternehmer ist von dieser spezifischen Vorgabe abgewichen" q.deviatedWithoutFollowingInstruction,
  .deny (fact carriageSource "Für die konkrete Abweichung bestand ein dringender Grund" q.urgentReason),
  fact carriageSource "Die Abweichung hat den konkret bezeichneten Schaden des Bestellers verursacht" q.causedDamageToCustomer]

structure LossReview where
  key : Key
  loss : Observation
  accidentalLossOfThisWork : Evidence := .unknown
  acceptance : Datum (Option Acceptance) := .unknown
  acceptanceDefault : Datum (Option DefaultRisk) := .unknown
  dispatch : Datum (Option DispatchRisk) := .unknown
  deriving Repr

private def assessedOption {α : Type} (file : Datum (Option α)) (source label : String) (judge : α → Guard) : Guard :=
  match file with
  | .found (some entry) => judge entry
  | .found none => .bottom
  | .unknown => gap source label
  | .disputed => fact source label .disputed

def LossReview.identified (r : LossReview) (s : Scope) (source : String) : Guard := .all [
  s.bound r.key source,
  r.loss.seen s.context.asOf "Das konkret bezeichnete Werk wurde vom Verlustereignis betroffen" [source],
  dates s.context.concluded r.loss Moment.noLaterThan source "Der Verlust betrifft den bestehenden Werkvertrag"]

def LossReview.accidental (r : LossReview) (s : Scope) (source : String) : Guard := .all [
  r.identified s source,fact source "Der Verlust dieses Werks trat zufällig ein" r.accidentalLossOfThisWork]

def LossReview.afterAcceptance (r : LossReview) (s : Scope) (source : String) : Guard :=
  assessedOption r.acceptance source "Zeit der Abnahme des betroffenen Werks" fun accepted =>
    let key := match accepted with | .actual a => a.key | .deemed d => d.demand.key
    if key != r.key then gap source "Abnahme des konkret betroffenen Werks ist belegt oder ausgeschlossen"
    else .all [accepted.checked s source,
      match accepted.at?,r.loss.when? with
      | some a,some lost => before a lost source "Die Abnahme liegt vor dem Verlust"
      | _,_ => gap source "Reihenfolge von Abnahme und Verlust ist nachgewiesen"]

def LossReview.afterDefault (r : LossReview) (s : Scope) : Guard :=
  assessedOption r.acceptanceDefault defaultRiskSource "Annahmeverzug desselben Bestellers" fun d =>
    if d.key != r.key then gap defaultRiskSource "Annahmeverzug gerade für das betroffene Werk ist geprüft"
    else match r.loss.when? with
      | some loss => d.shifted s loss
      | none => gap defaultRiskSource "Verlustzeitpunkt im Verhältnis zum Annahmeverzug"

def LossReview.afterDispatch (r : LossReview) (s : Scope) : Guard :=
  assessedOption r.dispatch carriageSource "Maßgebliche Versendung auf Verlangen des Bestellers" fun d =>
    if d.key != r.key then gap carriageSource "Versendung gerade des betroffenen Werks ist geprüft"
    else match r.loss.when? with
      | some loss => d.shifted s loss
      | none => gap carriageSource "Verlustzeitpunkt bei Versendung"

def LossReview.contractorBears (r : LossReview) (s : Scope) : Guard := .all [
  r.accidental s contractorRiskSource,.deny (.any [
    r.afterAcceptance s contractorRiskSource,r.afterDefault s,r.afterDispatch s])]

structure MaterialRisk where
  key : Key
  material : String
  suppliedBy : String
  supplied : Observation
  loss : Observation
  affectedTheSameSuppliedMaterial : Evidence := .unknown
  accidentalDestructionOrDeterioration : Evidence := .unknown
  deriving Repr

def MaterialRisk.relief (m : MaterialRisk) (s : Scope) : Guard := .all [
  s.bound m.key suppliedMaterialSource,
  .check "Der konkret gekennzeichnete Stoff wurde vom Besteller bereitgestellt"
    (!m.material.isEmpty && m.suppliedBy == s.context.ref.customer),
  m.supplied.seen s.context.asOf "Dieser Stoff ist vom Besteller geliefert worden" [suppliedMaterialSource],
  m.loss.seen s.context.asOf "Der Stoff ist untergegangen oder verschlechtert worden" [suppliedMaterialSource],
  dates s.context.concluded m.loss Moment.noLaterThan suppliedMaterialSource
    "Der Verlust des gelieferten Stoffs betrifft den bereits geschlossenen Werkvertrag",
  dates m.supplied m.loss Moment.noLaterThan suppliedMaterialSource
    "Untergang oder Verschlechterung betrifft den zuvor gelieferten Stoff",
  fact suppliedMaterialSource "Der konkrete Verlust betrifft denselben gelieferten Stoff"
    m.affectedTheSameSuppliedMaterial,
  fact suppliedMaterialSource "Untergang oder Verschlechterung trat zufällig ein" m.accidentalDestructionOrDeterioration]

inductive FailureKind where
  | destroyed | deteriorated | nowImpossible | other | unknown | disputed
  deriving Repr

structure AllocableWorkFailure where
  incident : LossReview
  kind : FailureKind := .unknown
  sourceOfCause : String := ""
  materialDefectOrCustomerInstruction : Evidence := .unknown
  actuallyCausedFailure : Evidence := .unknown
  contractorResponsibleCauseContributed : Evidence := .unknown
  deriving Repr

def AllocableWorkFailure.costsOwed (f : AllocableWorkFailure) (s : Scope) : Guard := .all [
  f.incident.identified s lossClaimSource,
  .deny (f.incident.afterAcceptance s lossClaimSource),
  fact lossClaimSource "Das Werk ist untergegangen, verschlechtert oder unausführbar geworden" (match f.kind with
    | .destroyed | .deteriorated | .nowImpossible => .yes
    | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed),
  .check "Die Mitwirkung oder die Materialquelle, aus der die Ursache folgt, ist konkret bezeichnet" !f.sourceOfCause.isEmpty,
  fact lossClaimSource "Ursache ist ein Mangel des vom Besteller gelieferten Stoffs oder seine Ausführungsanweisung"
    f.materialDefectOrCustomerInstruction,
  fact lossClaimSource "Genau diese Ursache hat sich im konkret bezeichneten Verlust ausgewirkt" f.actuallyCausedFailure,
  .deny (fact lossClaimSource "Ein vom Unternehmer zu vertretender Umstand hat zum Ereignis beigetragen"
    f.contractorResponsibleCauseContributed)]

structure PriorWorkCosts where
  key : Key
  feesForPriorWorkCents : Datum Nat := .unknown
  separateExpensesCents : Datum Nat := .unknown
  bothCalculatedWithoutOverlap : Evidence := .unknown
  deriving Repr

def PriorWorkCosts.amount (c : PriorWorkCosts) (s : Scope) (source : String) (legalBasis : Guard) : Option Nat := do
  if !(.all [legalBasis,s.bound c.key source,fact source
      "Die berechneten Auslagen sind der bislang geleisteten Arbeit zugeordnet und noch nicht im Vergütungsteil enthalten"
      c.bothCalculatedWithoutOverlap] : Guard).established then none else do
    let work ← c.feesForPriorWorkCents.value?
    let expenses ← c.separateExpensesCents.value?
    return work + expenses

def PriorWorkCosts.fromDissolution (c : PriorWorkCosts) (q : Reminder) (o : ReviewOfOmission) (s : Scope) : Option Nat :=
  c.amount s dissolvedClaimSource (q.dissolved o s.context)

structure FurtherLiability where
  key : Key
  claim : String
  faultBasedLiabilityEstablished : Evidence := .unknown
  deriving Repr

def FurtherLiability.remains (f : FurtherLiability) (s : Scope) : Guard := .all [
  s.bound f.key additionalLiabilitySource,
  .check "Der weitergehende Anspruch ist eigenständig bezeichnet" !f.claim.isEmpty,
  fact additionalLiabilitySource "Haftung des Bestellers wegen Verschuldens ist für den konkreten zusätzlichen Anspruch gesondert festgestellt"
    f.faultBasedLiabilityEstablished]

end GermanLegalLean.BGB.WorkRiskAndEnding
