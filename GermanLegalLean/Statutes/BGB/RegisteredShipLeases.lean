import GermanLegalLean.Statutes.BGB.LeaseRentAfterTransfer
import GermanLegalLean.Statutes.BGB.ResidentialTerminationForm

namespace GermanLegalLean.BGB.RegisteredShipLeases

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseContext LeaseRef)
open LeaseTermEndAndRenewal (CivilOccurrence)
open LeaseRentAfterTransfer (KnowledgeRecord)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open ResidentialTerminationForm (fact gap emit)
open Std.Time

abbrev referenceSource := "bgb.578a.1.1.corresponding-rules-for-registered-ship"
abbrev dispositionSource := "bgb.578a.2.1.prior-rent-disposition-effective-against-acquirer"
abbrev transactionSource := "bgb.578a.2.2.tenant-and-former-landlord-rent-transaction"
abbrev knowingSource := "bgb.578a.2.2.post-transfer-transaction-with-knowledge-ineffective"
abbrev offsetSource := "bgb.578a.2.3.section-566d-corresponds-for-setoff"

structure RegisterEntry where
  ship : String
  register : String
  reference : String
  atTime : Tick
  registeredInShipRegister : Evidence := .unknown
  deriving Repr

inductive TransactionKind where
  | ownershipTransfer (legallyPassedToAcquirer : Evidence)
  | encumbrance (right : String) (legallyGrantedToBeneficiary : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Change where
  lease : LeaseRef
  formed : Tick
  otherParty : String
  when : CivilOccurrence
  kind : TransactionKind
  deriving Repr

structure Review where
  lease : LeaseContext
  register : RegisterEntry
  change : Change
  deriving Repr

private def distinctEvents (a b : Occurrence) (source label : String) : Guard :=
  if a.name == b.name then fact source label .disputed else .top

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.lease.contract r.change.when.event.atTime source,
  .check "Der Mietvertrag ist beim Vorgang noch nicht beendet"
    (r.lease.period.endsBefore.all (r.change.when.event.atTime < ·)),
  fact source "Der Mietvertrag besteht zum geprüften Zeitpunkt" r.lease.period.legallyCoversThisExtent,
  .check "Registereintragung, Veräußerung oder Belastung betreffen genau das vermietete Schiff"
    (r.register.ship == r.lease.key.thing && !r.register.register.isEmpty && !r.register.reference.isEmpty &&
      r.register.atTime == r.change.when.event.atTime && r.change.lease == r.lease.key &&
      r.change.formed == r.lease.formation.atTime && !r.change.when.event.name.isEmpty &&
      !r.change.otherParty.isEmpty && r.change.otherParty != r.lease.key.landlord),
  fact source "Das bezeichnete Schiff war im maßgeblichen Zeitpunkt in einem Schiffsregister eingetragen"
    r.register.registeredInShipRegister,
  distinctEvents r.lease.formation r.change.when.event source
    "Dieselbe Ereigniskennung bezeichnet den Vertragsschluss und den dinglichen Vorgang",
  r.change.when.verifiedThrough r.lease.asOf source "Der genau bezeichnete rechtliche Vorgang ist eingetreten"]

def Review.transferred (r : Review) (source : String) : Guard := .all [
  r.scope source,
  match r.change.kind with
  | .ownershipTransfer passed => fact source "Das Eigentum an dem Schiffsobjekt ist zum belegten Zeitpunkt vom Vermieter auf den Erwerber übergegangen" passed
  | .unknown => gap source "Tatsächlicher Eigentumsübergang am konkret vermieteten Schiff"
  | .disputed => fact source "Eigentumsübergang am vermieteten Schiff ist streitig" .disputed
  | _ => .bottom]

def Review.referenceApplies (r : Review) (reference : String) : Guard := .all [
  .check "Die Vorschrift ist von der unmittelbaren Verweisung in § 578a Abs. 1 erfasst"
    (["566","566a","566e","567","567a","567b"].contains reference),
  r.scope referenceSource,
  match r.change.kind with
  | .ownershipTransfer passed => fact referenceSource "Die Veräußerung des Schiffes hat rechtlich stattgefunden" passed
  | .encumbrance right effective => .all [
      .check "Das konkrete Recht am Schiff ist bezeichnet" !right.isEmpty,
      fact referenceSource "Dieses Recht hat das vermietete Schiff wirksam belastet" effective]
  | .other => .bottom
  | .unknown => gap referenceSource "Rechtlich erfasste Veräußerung oder Belastung am Schiff"
  | .disputed => fact referenceSource "Veräußerung oder Belastung am Schiff ist streitig" .disputed]

structure RentPortion where
  lease : LeaseRef
  change : String
  acquirer : String
  claim : String
  beginsAt : Tick
  endsBefore : Tick
  dueAt : Datum Tick := .unknown
  legallyFallsInThisAcquirersEntitlement : Evidence := .unknown
  deriving Repr

def RentPortion.bound (p : RentPortion) (r : Review) (source : String) : Guard := .all [
  r.transferred source,
  .check "Mietforderung und Berechtigungsabschnitt sind diesem Erwerber und diesem Eigentumsübergang zugeordnet"
    (p.lease == r.lease.key && p.change == r.change.when.event.name && p.acquirer == r.change.otherParty &&
      !p.claim.isEmpty && r.change.when.event.atTime ≤ p.beginsAt &&
      r.lease.period.beginsAt ≤ p.beginsAt && p.beginsAt < p.endsBefore &&
      r.lease.period.endsBefore.all (p.endsBefore ≤ ·)),
  fact source "Genau der geprüfte Teil der Miete entfällt auf die Zeit der Berechtigung des Erwerbers"
    p.legallyFallsInThisAcquirersEntitlement]

structure Disposition where
  rent : RentPortion
  disposes : Occurrence
  byLandlord : String
  legallyDisposesOfThisRent : Evidence := .unknown
  deriving Repr

private def beforeEvent (earlier later : Tick) (source label : String) : Guard :=
  if earlier == later then gap source ("Reihenfolge an derselben Zeitmarke: " ++ label)
  else .check label (earlier < later)

def Disposition.effective (d : Disposition) (r : Review) : Guard := .all [
  d.rent.bound r dispositionSource,
  .check "Die Verfügung ist dem bisherigen Vermieter zugeordnet"
    (d.byLandlord == r.lease.key.landlord && !d.disposes.name.isEmpty),
  distinctEvents d.disposes r.change.when.event dispositionSource
    "Dieselbe Ereigniskennung bezeichnet die Vorausverfügung und den Eigentumsübergang",
  d.disposes.observed r.lease.asOf "Die zugeordnete Vorausverfügung ist vorgenommen" [dispositionSource],
  beforeEvent d.disposes.atTime r.change.when.event.atTime dispositionSource
    "Verfügung liegt vor dem rechtlichen Eigentumsübergang",
  fact dispositionSource "Der Vermieter hat mit der bezeichneten Verfügung gerade über diesen Mietanteil verfügt"
    d.legallyDisposesOfThisRent]

structure TenantKnowledge where
  lease : LeaseRef
  change : String
  tenant : String
  record : KnowledgeRecord
  deriving Repr

def TenantKnowledge.byTime (k : TenantKnowledge) (r : Review) (time : Tick) (source : String) : Guard :=
  let transfer := r.change.when.event.atTime
  if time < transfer then .bottom
  else if k.lease != r.lease.key || k.change != r.change.when.event.name || k.tenant != r.lease.key.tenant ||
      r.lease.asOf < time then gap source "Kenntnis des konkret betroffenen Mieters von diesem Eigentumsübergang"
  else match k.record with
    | .learned occurred first =>
        let observed := occurred.verifiedThrough r.lease.asOf source "Erstmalige Kenntnis ist zeitlich belegt"
        if first == .disputed then fact source "Erstmalige Kenntnis vom Eigentumsübergang ist streitig" .disputed
        else if first != .yes || observed.established false then gap source "Nachweis der ersten tatsächlichen Kenntnis"
        else if occurred.event.name == r.change.when.event.name then
          fact source "Dieselbe Ereigniskennung bezeichnet die Kenntnisnahme und den Eigentumsübergang" .disputed
        else if occurred.event.atTime < transfer then
          fact source "Angegebene tatsächliche Kenntnis liegt vor dem Eigentumsübergang" .disputed
        else .all [
          observed,
          fact source "Der Mieter erlangte erstmals tatsächliche Kenntnis von diesem Eigentumsübergang" first,
          beforeEvent occurred.event.atTime time source "Tatsächliche Kenntnis lag vor dem maßgeblichen Zeitpunkt"]
    | .absentThrough horizon complete =>
        if complete == .disputed then fact source "Fehlende Kenntnis ist streitig" .disputed
        else if complete == .yes && horizon.tick?.any (fun endTime => time ≤ endTime && endTime ≤ r.lease.asOf) then
          fact source "Tatsächliche Kenntnis bis zum maßgeblichen Zeitpunkt ist nach vollständiger Prüfung ausgeschlossen" .no
        else gap source "Belegter Kenntnisverlauf bis zum maßgeblichen Zeitpunkt"
    | .unknown => gap source "Tatsächliche Kenntnis bei Vornahme des Rechtsgeschäfts"
    | .disputed => fact source "Kenntnis vom Eigentumswechsel ist streitig" .disputed

def knowinglyAfterTransfer (r : Review) (k : TenantKnowledge) (time : Tick) (source : String) : Guard := .all [
  beforeEvent r.change.when.event.atTime time source "Rechtsgeschäft liegt nach dem belegten Eigentumsübergang",
  k.byTime r time source]

inductive RentActKind where
  | payment | otherTransaction
  deriving Repr

structure RentAct where
  rent : RentPortion
  takesPlace : Occurrence
  tenant : String
  toPreviousLandlord : String
  kind : RentActKind
  legallyConcernsThisRentClaim : Evidence := .unknown
  deriving Repr

def RentAct.bound (a : RentAct) (r : Review) (source : String) : Guard := .all [
  a.rent.bound r source,
  .check "Der Mieter und der frühere Vermieter sind die Parteien des konkret bezeichneten Geschäfts"
    (a.tenant == r.lease.key.tenant && a.toPreviousLandlord == r.lease.key.landlord &&
      !a.takesPlace.name.isEmpty && r.lease.formation.atTime ≤ a.takesPlace.atTime),
  distinctEvents a.takesPlace r.change.when.event source
    "Dieselbe Ereigniskennung bezeichnet das Mietgeschäft und den Eigentumsübergang",
  a.takesPlace.observed r.lease.asOf "Das zugeordnete Rechtsgeschäft ist vorgenommen" [source],
  fact source "Das Geschäft betrifft rechtlich gerade die geprüfte Mietforderung" a.legallyConcernsThisRentClaim]

def RentAct.effective (a : RentAct) (r : Review) (k : TenantKnowledge) : Guard := .all [
  a.bound r transactionSource,.deny (knowinglyAfterTransfer r k a.takesPlace.atTime knowingSource)]

def RentAct.excluded (a : RentAct) (r : Review) (k : TenantKnowledge) : Guard := .all [
  a.bound r knowingSource,knowinglyAfterTransfer r k a.takesPlace.atTime knowingSource]

structure Counterclaim where
  rent : RentPortion
  claim : String
  tenant : String
  previousLandlord : String
  acquired : Occurrence
  dueAt : Datum Tick := .unknown
  legallyExisting : Evidence := .unknown
  deriving Repr

structure SetoffReview where
  counterclaim : Counterclaim
  timeOfPaymentComparison : Tick
  relevantComparisonForThisRent : Evidence := .unknown
  remainingSetoffRequirements : Evidence := .unknown
  deriving Repr

def SetoffReview.bound (s : SetoffReview) (r : Review) : Guard :=
  let c := s.counterclaim
  .all [c.rent.bound r offsetSource,
    .check "Die zugeordnete Gegenforderung richtet sich vom Mieter gegen den früheren Vermieter"
      (c.tenant == r.lease.key.tenant && c.previousLandlord == r.lease.key.landlord &&
        !c.claim.isEmpty && c.claim != c.rent.claim && !c.acquired.name.isEmpty),
    c.acquired.observed r.lease.asOf "Erwerb dieser Gegenforderung ist belegt" [offsetSource],
    fact offsetSource "Die Gegenforderung besteht im geprüften Umfang" c.legallyExisting]

def SetoffReview.possiblePayment (s : SetoffReview) (r : Review) (k : TenantKnowledge) : Guard := .all [
  s.bound r,
  .check "Der Vergleichszeitpunkt liegt im Zeitraum der prüfbaren Mietakte"
    (r.lease.formation.atTime ≤ s.timeOfPaymentComparison && s.timeOfPaymentComparison ≤ r.lease.asOf),
  fact offsetSource "Die Wirksamkeit einer Zahlung für gerade diese Miete wird zum rechtlich maßgeblichen Zeitpunkt beurteilt"
    s.relevantComparisonForThisRent,
  .deny (knowinglyAfterTransfer r k s.timeOfPaymentComparison knowingSource)]

def SetoffReview.acquiredLate (s : SetoffReview) (r : Review) (k : TenantKnowledge) : Guard :=
  .all [s.bound r,k.byTime r s.counterclaim.acquired.atTime offsetSource]

def SetoffReview.dueLate (s : SetoffReview) (r : Review) (k : TenantKnowledge) : Guard := .all [
  s.bound r,
  s.counterclaim.dueAt.checked "Fälligkeit der zugeordneten Gegenforderung" [offsetSource] fun due =>
    s.counterclaim.rent.dueAt.checked "Fälligkeit der geprüften Mietforderung" [offsetSource] fun rentDue =>
      .all [k.byTime r due offsetSource,.check "Gegenforderung ist erst nach der Mietforderung fällig" (rentDue < due)]]

def SetoffReview.permitted (s : SetoffReview) (r : Review) (k : TenantKnowledge) : Guard := .all [
  s.possiblePayment r k,.deny (s.acquiredLate r k),.deny (s.dueLate r k),
  fact offsetSource "Die übrigen Aufrechnungsvoraussetzungen für das konkret bezeichnete Forderungspaar sind erfüllt"
    s.remainingSetoffRequirements]

def Review.findings (r : Review) (reference : String) : List (Branch String) :=
  [emit "578a-direct-corresponding-reference" [referenceSource] r.lease.key.subject
    s!"§ {reference} BGB ist bei dem nachgewiesenen Vorgang am vermieteten registrierten Schiff entsprechend anzuwenden."
    (r.referenceApplies reference) (some r.change.when.event.atTime)]

def Disposition.finding (d : Disposition) (r : Review) : Branch String :=
  emit "578a-prior-rent-disposition-binds" [dispositionSource] d.rent.claim
    "Die frühere Verfügung wirkt für den auf die Berechtigung des Erwerbers entfallenden Mietanteil."
    (d.effective r) (some r.change.when.event.atTime)

def RentAct.findings (a : RentAct) (r : Review) (k : TenantKnowledge) : List (Branch String) :=
  let act := match a.kind with
    | .payment => "Diese Entrichtung der Miete"
    | .otherTransaction => "Dieses Rechtsgeschäft über die Mietforderung"
  [emit "578a-rent-transaction-binds" [transactionSource] a.rent.claim (act ++ " ist dem Erwerber gegenüber wirksam.")
    (a.effective r k) (some (max a.takesPlace.atTime r.change.when.event.atTime)),
   emit "578a-known-transfer-excludes-transaction" [knowingSource] a.rent.claim
    (act ++ " ist wegen tatsächlicher Kenntnis beim Geschäft nach dem Eigentumsübergang dem Erwerber gegenüber unwirksam.")
    (a.excluded r k) (some a.takesPlace.atTime)]

def SetoffReview.findings (s : SetoffReview) (r : Review) (k : TenantKnowledge) : List (Branch String) :=
  let subject := s.counterclaim.rent.claim ++ " · " ++ s.counterclaim.claim
  [emit "578a-setoff-against-acquirer" [offsetSource,LeaseRentAfterTransfer.setoffSource] subject
    "Der Mieter kann mit der bezeichneten Gegenforderung gegen den Erwerber aufrechnen." (s.permitted r k),
   emit "578a-setoff-barred-late-acquisition" [offsetSource,LeaseRentAfterTransfer.setoffAcquisitionSource] subject
    "Der Erwerb der Gegenforderung nach Kenntnis schließt die Aufrechnung aus." (s.acquiredLate r k),
   emit "578a-setoff-barred-late-maturity" [offsetSource,LeaseRentAfterTransfer.setoffMaturitySource] subject
    "Fälligkeit der Gegenforderung erst nach der Kenntnis und später als die Miete schließt die Aufrechnung aus." (s.dueLate r k)]

namespace Examples

private def date (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2032 m d,sec⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def occurrence (label : String) (m : Moment) : Occurrence := ⟨label,tick m,.yes⟩
private def dated (label : String) (m : Moment) : CivilOccurrence := ⟨occurrence label m,m⟩
private def key : LeaseRef := ⟨"Schiffsmiete L29","MS Linde, IMO 9876543","Alma Koop","Linde Touristik"⟩
private def formed := occurrence "Vertrag L29" (date 1 2)
private def passed := dated "Eigentumswechsel E29" (date 5 12 43200)
private def reviewTime := tick (date 12 31)
private def lease : LeaseContext :=
  ⟨key,formed,⟨formed.atTime,none,reviewTime,.yes⟩,reviewTime,.otherProperty,.yes,.yes,.yes⟩
private def r : Review :=
  ⟨lease,⟨key.thing,"Schiffsregister Hamburg","Blatt 8201",passed.event.atTime,.yes⟩,
   ⟨key,formed.atTime,"Neue Küstenschiff GmbH",passed,.ownershipTransfer .yes⟩⟩
private def pledge : Review := {r with change := {r.change with kind := .encumbrance "Schiffshypothek H9" .yes}}
private def beforeDelivery : Review := {r with lease := {lease with
  period := {lease.period with beginsAt := tick (date 7 1)}}}
private def notRegistered : Review := {r with register := {r.register with registeredInShipRegister := .no}}
private def rent : RentPortion :=
  ⟨key,passed.event.name,r.change.otherParty,"Schiffsmiete für Oktober",tick (date 10 1),tick (date 11 1),.found (tick (date 10 1)),.yes⟩
private def prior : Disposition :=
  ⟨rent,occurrence "Vorausabtretung Oktober" (date 3 3),key.landlord,.yes⟩
private def knowledge : TenantKnowledge :=
  ⟨key,passed.event.name,key.tenant,.learned (dated "Erste Kenntnis" (date 6 4)) .yes⟩
private def payment (when : Moment) : RentAct :=
  ⟨rent,occurrence "Zahlung Oktobermiete" when,key.tenant,key.landlord,.payment,.yes⟩
private def beforeLearning := payment (date 5 24)
private def afterLearning := payment (date 6 7)
private def setoff : SetoffReview :=
  ⟨⟨rent,"Gegenforderung F29",key.tenant,key.landlord,occurrence "Gegenforderung erworben" (date 3 14),
     .found (tick (date 5 22)),.yes⟩,tick (date 5 24),.yes,.yes⟩
private def offsetDueLate : SetoffReview :=
  {setoff with counterclaim := {setoff.counterclaim with dueAt := .found (tick (date 10 2))}}
private def sameDisposition : Disposition := {prior with disposes.name := passed.event.name}
private def samePayment : RentAct := {beforeLearning with takesPlace.name := passed.event.name}
private def sameKnowledge : TenantKnowledge :=
  {knowledge with record := .learned (dated passed.event.name (date 6 4)) .yes}
private def undecided (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 14000000

theorem corresponding_reference_requires_covered_transaction_and_registration :
    (r.referenceApplies "566a").established ∧
    (pledge.referenceApplies "567").established ∧
    (beforeDelivery.referenceApplies "567a").established ∧
    (r.referenceApplies "566b").established false ∧
    (r.referenceApplies "566c").established false ∧
    (notRegistered.referenceApplies "566a").established false := by decide

theorem prior_disposition_covers_later_rent_for_the_actual_acquirer :
    (prior.effective r).established ∧
    (prior.effective pledge).established false ∧
    ({prior with disposes := occurrence "Spätere Abtretung" (date 5 14)}.effective r).established false ∧
    ({prior with rent := {rent with acquirer := "Fremde Partei"}}.effective r).established false := by decide

theorem payment_turns_on_actual_knowledge_at_the_transaction :
    ((payment (date 5 1)).effective r {knowledge with record := .unknown}).established ∧
    (beforeLearning.effective r knowledge).established ∧
    (afterLearning.effective r knowledge).established false ∧
    (afterLearning.excluded r knowledge).established ∧
    (afterLearning.effective r {knowledge with record := .unknown}).established = false ∧
    (afterLearning.effective r {knowledge with record := .unknown}).established false = false := by decide

theorem corresponding_setoff_compares_payment_positions_acquisition_and_maturity :
    (setoff.permitted r knowledge).established ∧
    (offsetDueLate.dueLate r knowledge).established ∧
    (offsetDueLate.permitted r knowledge).established false ∧
    ({setoff with counterclaim := {setoff.counterclaim with acquired := occurrence "Späterer Erwerb" (date 6 6)}}.acquiredLate r knowledge).established ∧
    ({setoff with timeOfPaymentComparison := tick (date 6 9)}.permitted r knowledge).established false := by decide

theorem conflicted_event_identity_cannot_establish_a_ship_rent_effect :
    undecided (sameDisposition.effective r) ∧ undecided (samePayment.effective r knowledge) ∧
    undecided (beforeLearning.effective r sameKnowledge) ∧ undecided (afterLearning.excluded r sameKnowledge) := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"RSL-" ++ id,description,findings,some reviewTime,[],[]⟩

def cases : List PackageCase := [
  demo "REGISTERSCHIFF-VERAEUSSERT" "Das konkret vermietete und registrierte Schiff wird veräußert. Geprüft wird die unmittelbare Verweisung auf § 566a."
    (r.findings "566a"),
  demo "REGISTERSCHIFF-BELASTET" "Das vermietete und registrierte Schiff wird wirksam mit einer Schiffshypothek belastet."
    (pledge.findings "567"),
  demo "REGISTEREINTRAG-AUSGESCHLOSSEN" "Der abgefragte Registerstatus war bei der Veräußerung nachweislich nicht vorhanden."
    (notRegistered.findings "566a"),
  demo "VORAUSVERFUEGUNG-OKTOBERMIETE" "Der Vermieter tritt im März die auf die spätere Berechtigung des Erwerbers entfallende Oktobermiete ab. Das Eigentum geht im Mai über."
    [prior.finding r],
  demo "SCHIFFSRENTEN-GESCHAEFT-VOR-KENNTNIS" "Der Mieter entrichtet die Oktobermiete nach dem Eigentumsübergang im Mai und vor seiner ersten tatsächlichen Kenntnis im Juni."
    (beforeLearning.findings r knowledge),
  demo "SCHIFFSRENTEN-GESCHAEFT-IN-KENNTNIS" "Der Mieter entrichtet die Miete an den früheren Vermieter nach dem Eigentumsübergang und in bereits nachgewiesener Kenntnis."
    (afterLearning.findings r knowledge),
  demo "SCHIFFSRENTEN-KENNTNIS-OFFEN" "Die Zahlung erfolgte nach dem Eigentumsübergang. Der Kenntnisstand des Mieters bei der Zahlung ist ungeklärt."
    (afterLearning.findings r {knowledge with record := .unknown}),
  demo "VORAUSVERFUEGUNG-EREIGNISKENNUNG-WIDERSPRUCH" "Die frühere Vorausverfügung hat dieselbe Ereigniskennung wie der Eigentumsübergang."
    [sameDisposition.finding r],
  demo "ZAHLUNG-EREIGNISKENNUNG-WIDERSPRUCH" "Die spätere Zahlung hat dieselbe Ereigniskennung wie der Eigentumsübergang."
    (samePayment.findings r knowledge),
  demo "KENNTNIS-EREIGNISKENNUNG-WIDERSPRUCH" "Die spätere Kenntnisnahme hat dieselbe Ereigniskennung wie der Eigentumsübergang."
    (beforeLearning.findings r sameKnowledge),
  demo "SCHIFFSRENTEN-AUFRECHNUNG" "Die wirksame Zahlung an den früheren Vermieter wäre zum Prüfzeitpunkt noch möglich. Die Gegenforderung ist vor Kenntnis erworben und fällig geworden."
    (setoff.findings r knowledge),
  demo "SCHIFFSRENTEN-AUFRECHNUNG-SPAETE-FAELLIGKEIT" "Der frühe Erwerb der Gegenforderung ist belegt. Ihre Fälligkeit tritt nach der Kenntnis und nach Fälligkeit der Miete ein."
    (offsetDueLate.findings r knowledge)]

end Examples

def package : Package := ⟨"registered-ship-leases","Miete eingetragener Schiffe (§ 578a BGB)",Examples.cases⟩

end GermanLegalLean.BGB.RegisteredShipLeases
