import GermanLegalLean.Statutes.BGB.ConveyanceByAgreement
import GermanLegalLean.Statutes.BGB.LeaseTermEndAndRenewal

namespace GermanLegalLean.BGB.ResidentialLeaseTransfer

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseContext LeaseRef Handover Interval)
open LeaseTermEndAndRenewal (CivilOccurrence)
open Obligations (Datum)
open PerformanceBreach (Occurrence Record)

abbrev entrySource := "bgb.566.1.1.acquirer-enters-after-handover-and-actual-title-transfer"
abbrev periodSource := "bgb.566.1.1.lease-rights-and-obligations-during-acquirers-ownership"
abbrev backstopSource := "bgb.566.2.1.transferor-liability-as-surety-without-defense-of-prior-action"
abbrev releaseSource := "bgb.566.2.2.transferor-released-after-notified-knowledge-unless-tenant-terminates"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def finding (id : String) (sources : List String) (subject outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then eventAt else none⟩

structure Tenancy where
  lease : LeaseContext
  handover : Handover
  asOf : Tick
  deriving Repr

def Tenancy.contract (t : Tenancy) (time : Tick) (source : String) : Guard := .all [
  .check "Prüfzeitpunkt liegt innerhalb der Fallakte" (time ≤ t.asOf),
  t.lease.contract time source,
  t.lease.residential source]

def Tenancy.overlaps (t : Tenancy) (time : Tick) (source : String) : Guard := .all [
  t.contract time source,
  t.lease.period.contains time source "Fortbestehendes Wohnraummietverhältnis"]

structure ChangeRef where
  previousLease : LeaseRef
  acquirer : String
  id : String
  atTime : Tick
  deriving Repr, BEq

def ChangeRef.followingLease (c : ChangeRef) : LeaseRef :=
  {c.previousLease with landlord := c.acquirer}

inductive OwnershipProof where
  | assessed (actualEffectiveTransferOfTitle : Evidence)
  | registered (facts : ConveyanceByAgreement.TitleTransfer)
  deriving Repr

structure Acquisition where
  change : ChangeRef
  realEstate : String
  transferred : CivilOccurrence
  includesTheRentedDwelling : Evidence := .unknown
  proof : OwnershipProof := .assessed .unknown
  deriving Repr

def Acquisition.legallyPassed (a : Acquisition) (t : Tenancy) (source : String) : Guard :=
  let c := a.change
  let e := a.transferred.event
  .all [
    t.contract c.atTime source,
    .check "Veräußerer, Erwerber, Mietvertrag, Grundstück und dinglicher Vorgang sind bestimmt"
      (c.previousLease == t.lease.key && c.acquirer != c.previousLease.landlord &&
        c.acquirer != c.previousLease.tenant && !c.acquirer.isEmpty && !a.realEstate.isEmpty &&
        c.id == e.name && c.atTime == e.atTime),
    fact source "Die Eigentumsübertragung erfasst gerade den vermieteten Wohnraum" a.includesTheRentedDwelling,
    a.transferred.verifiedThrough t.asOf source "Tatsächlicher Eigentumsübergang ist bis zum Prüfzeitpunkt eingetreten",
    match a.proof with
    | .assessed effective => fact source "Der bisherige Vermieter hat dem Dritten das Eigentum rechtlich wirksam übertragen" effective
    | .registered proof =>
      let matter := proof.conveyance.matter
      let title := ConveyanceByAgreement.acquiredTitleRule proof
      .all [
        .check "Dinglicher Eigentumserwerb betrifft dasselbe Grundstück und dieselben Beteiligten"
          (matter.parcel == a.realEstate && matter.holder == c.previousLease.landlord && matter.other == c.acquirer),
        .check "Zeitpunkt und Aktenkennung stimmen mit dem vollendeten dinglichen Erwerb überein"
          (proof.completion.any (fun event => event.atTime == c.atTime && event.name == c.id)),
        title.guard]]

structure Review where
  tenancy : Tenancy
  acquisition : Acquisition
  ownership : Interval
  deriving Repr

def Review.enters (r : Review) : Guard :=
  let time := r.acquisition.change.atTime
  .all [
    r.tenancy.overlaps time entrySource,
    r.acquisition.legallyPassed r.tenancy entrySource,
    r.tenancy.handover.qualified r.tenancy.lease time entrySource,
    .check "Wohnraum wurde diesem Mieter vor dem tatsächlichen Eigentumsübergang überlassen"
      (r.tenancy.handover.event.atTime < time)]

def Review.followingLease (r : Review) : Option LeaseRef :=
  if r.enters.established then some r.acquisition.change.followingLease else none

private def Review.nextEntryIsForThisLease (current next : Review) : Bool :=
  let change := current.acquisition.change
  let later := next.acquisition.change
  later.previousLease == change.followingLease && change.atTime < later.atTime &&
    current.tenancy.lease.formation.atTime == next.tenancy.lease.formation.atTime &&
    current.tenancy.handover.event.name == next.tenancy.handover.event.name &&
    current.tenancy.handover.event.atTime == next.tenancy.handover.event.atTime

def Review.landlordAt (r : Review) (time : Tick) (laterTransfers : List Review := []) : Option LeaseRef :=
  let change := r.acquisition.change
  if !r.enters.established || time < change.atTime || r.tenancy.asOf < time ||
      r.ownership.beginsAt != change.atTime then none
  else
    let ownPosition := if (r.ownership.contains time releaseSource "Eigentumszeit für diese Vermieterstellung").established
      then some change.followingLease else none
    match laterTransfers with
    | [] => ownPosition
    | next :: remainder =>
      let laterTime := next.acquisition.change.atTime
      if r.nextEntryIsForThisLease next && laterTime ≤ time && next.enters.established then
        if r.ownership.endsBefore == some laterTime && r.ownership.legallyCoversThisExtent == .yes &&
            laterTime ≤ r.ownership.observedThrough then next.landlordAt time remainder
        else none
      else ownPosition
termination_by structural laterTransfers

structure Position where
  change : ChangeRef
  id : String
  legallyArisesAt : Occurrence
  rightOrDutyFromThisTenancy : Evidence := .unknown
  deriving Repr

def Position.withinOwnership (p : Position) (r : Review) : Guard :=
  let time := p.legallyArisesAt.atTime
  .all [
    r.enters,
    .check "Anspruch oder Pflicht betrifft denselben Eigentumsübergang und dieselbe Vermieterstellung"
      (p.change == r.acquisition.change && !p.id.isEmpty && !p.legallyArisesAt.name.isEmpty &&
        r.ownership.beginsAt == p.change.atTime),
    p.legallyArisesAt.observed r.tenancy.asOf "Rechtlich maßgeblicher Entstehungszeitpunkt der Position" [periodSource],
    r.ownership.contains time periodSource "Eigentumszeit des bezeichneten Erwerbers",
    fact periodSource "Die bezeichnete Position ergibt sich aus dem konkreten Mietverhältnis" p.rightOrDutyFromThisTenancy]

structure Nonperformance where
  obligation : Position
  missed : Occurrence
  owedByAcquirerAndNotFulfilled : Evidence := .unknown
  damageCents : Datum Nat := .unknown
  lossOwedByAcquirerForThisNonperformance : Evidence := .unknown
  deriving Repr

def Nonperformance.backstop (n : Nonperformance) (r : Review) : Guard := .all [
  n.obligation.withinOwnership r,
  .check "Die Pflichtverletzung betrifft die bezeichnete Pflicht nach deren rechtlich maßgeblicher Entstehung"
    (!n.missed.name.isEmpty && n.obligation.legallyArisesAt.atTime ≤ n.missed.atTime),
  n.missed.observed r.tenancy.asOf "Ausbleiben der geschuldeten Leistung des Erwerbers" [backstopSource],
  fact backstopSource "Der Erwerber erfüllt die ihm obliegende Pflicht aus dem Mietverhältnis nicht"
    n.owedByAcquirerAndNotFulfilled,
  fact backstopSource "Der Erwerber schuldet gerade wegen dieser Pflichtverletzung Schadensersatz"
    n.lossOwedByAcquirerForThisNonperformance]

def Nonperformance.cents (n : Nonperformance) (r : Review) : Option Nat :=
  if (n.backstop r).established then n.damageCents.value? else none

structure KnowledgeNotice where
  change : ChangeRef
  sender : String
  tenant : String
  received : Occurrence
  learnedOfActualTransfer : Occurrence
  communicatesThisTransfer : Evidence := .unknown
  knowledgeCameFromThisNotice : Evidence := .unknown
  deriving Repr

def KnowledgeNotice.causesKnowledge (n : KnowledgeNotice) (r : Review) : Guard := .all [
  .check "Die Mitteilung stammt vom bisherigen Vermieter und betrifft den Übergang gerade an diesen Erwerber"
    (n.change == r.acquisition.change && n.sender == n.change.previousLease.landlord &&
      n.tenant == n.change.previousLease.tenant && !n.received.name.isEmpty && !n.learnedOfActualTransfer.name.isEmpty),
  n.received.observed r.tenancy.asOf "Mitteilung des Eigentumsübergangs beim Mieter eingegangen" [releaseSource],
  n.learnedOfActualTransfer.observed r.tenancy.asOf "Mieter hat Kenntnis vom tatsächlichen Eigentumsübergang" [releaseSource],
  .check "Kenntnis liegt ab dem rechtlichen Übergang und ab Eingang der Mitteilung"
    (n.change.atTime ≤ n.learnedOfActualTransfer.atTime && n.received.atTime ≤ n.learnedOfActualTransfer.atTime),
  fact releaseSource "Die Mitteilung betrifft diesen tatsächlichen Eigentumsübergang" n.communicatesThisTransfer,
  fact releaseSource "Der Mieter erlangte diese Kenntnis gerade durch die Mitteilung des bisherigen Vermieters"
    n.knowledgeCameFromThisNotice]

structure FirstOpportunity where
  change : ChangeRef
  knowledgeAt : Tick
  lastTimelyReceiptAt : Tick
  earliestLegalEnd : Tick
  earliestPermittedAndTimely : Evidence := .unknown
  deriving Repr

def FirstOpportunity.verified (w : FirstOpportunity) (n : KnowledgeNotice) : Guard := .all [
  .check "Der früheste zulässige Kündigungstermin und seine Zugangsfrist sind dieser Kenntnis zugeordnet"
    (w.change == n.change && w.knowledgeAt == n.learnedOfActualTransfer.atTime &&
      w.knowledgeAt ≤ w.lastTimelyReceiptAt && w.lastTimelyReceiptAt ≤ w.earliestLegalEnd),
  fact releaseSource "Frühester zulässiger Termin und letztmöglicher Zugang sind für diesen Mietvertrag rechtlich geprüft"
    w.earliestPermittedAndTimely]

structure Termination where
  change : ChangeRef
  sender : String
  legalRecipient : String
  receipt : Occurrence
  endsAt : Tick
  isLegallyEffectiveTermination : Evidence := .unknown
  deriving Repr

def Termination.uses (x : Termination) (w : FirstOpportunity) (r : Review)
    (laterTransfers : List Review := []) : Guard := .all [
  .check "Die Kündigung ist dem betroffenen Mieter und demselben fortbestehenden Mietverhältnis zugeordnet"
    (x.change == w.change && x.change == r.acquisition.change && x.sender == w.change.previousLease.tenant &&
      !x.legalRecipient.isEmpty && !x.receipt.name.isEmpty),
  x.receipt.observed r.tenancy.asOf "Zugang der konkreten Kündigung ist festgestellt" [releaseSource],
  .check "Die Kündigung nutzt die erste gesetzlich relevante Möglichkeit nach Kenntniserlangung"
    (w.knowledgeAt ≤ x.receipt.atTime && x.receipt.atTime ≤ w.lastTimelyReceiptAt && x.endsAt == w.earliestLegalEnd),
  (match r.landlordAt x.receipt.atTime laterTransfers with
   | some current => .check s!"Die Kündigung ging bei Zugang dem für dieses Mietverhältnis zuständigen Vermieter {current.landlord} zu"
       (x.legalRecipient == current.landlord)
   | none => gap releaseSource "Zum Zugang der Kündigung zuständiger Vermieter nach Prüfung weiterer Eigentumsübergänge"),
  fact releaseSource "Die Kündigung zum bezeichneten Termin ist rechtlich wirksam"
    x.isLegallyEffectiveTermination]

structure LiabilityRelease where
  notified : Record KnowledgeNotice := {}
  window : Option FirstOpportunity := none
  termination : Record Termination := {}
  deriving Repr

def LiabilityRelease.applies (l : LiabilityRelease) (r : Review) (laterTransfers : List Review := []) : Guard := .all [
  r.enters,
  l.notified.guard "Für die Haftungsbefreiung einschlägige Kenntnis durch Mitteilung des bisherigen Vermieters" [releaseSource]
    fun n => .all [n.causesKnowledge r,
      match l.window with
      | none => gap releaseSource "Erster zulässiger Kündigungstermin und zugehörige Zugangsfrist"
      | some w => .all [
        w.verified n,
        .check "Die Zugangsfrist für den ersten zulässigen Kündigungstermin ist abgelaufen"
          (w.lastTimelyReceiptAt < r.tenancy.asOf),
        .deny (l.termination.guard "Wirksame Kündigung zum ersten zulässigen Termin" [releaseSource]
          (fun x => x.uses w r laterTransfers))]]]

def Nonperformance.continuingBackstop (n : Nonperformance) (r : Review) (release : LiabilityRelease)
    (laterTransfers : List Review := []) : Guard :=
  .all [n.backstop r,.deny (release.applies r laterTransfers)]

def Review.findings (r : Review) (p : Option Position := none) (n : Option Nonperformance := none)
    (release : Option LiabilityRelease := none) (laterTransfers : List Review := []) : List (Branch String) :=
  let ref := r.acquisition.change
  let subject := ref.previousLease.subject
  [finding "residential-lease-enters-on-title-transfer" [entrySource] subject
    s!"{ref.acquirer} tritt anstelle des bisherigen Vermieters in das bezeichnete Mietverhältnis ein."
    r.enters (some ref.atTime)] ++
  p.toList.map (fun position => finding "residential-lease-position-during-acquirers-ownership" [periodSource]
    position.id "Die bezeichnete Position aus dem Mietverhältnis fällt in die Eigentumszeit des Erwerbers."
    (position.withinOwnership r) (some position.legallyArisesAt.atTime)) ++
  n.toList.flatMap (fun failure =>
    [finding "residential-lease-transferor-grounds-for-surety-liability" [backstopSource] subject
      "Die Voraussetzungen der Haftung des bisherigen Vermieters wie ein Bürge mit Verzicht auf die Vorausklage sind gegeben."
      (failure.backstop r) (some failure.missed.atTime)] ++
    release.toList.map (fun assessment => finding "residential-lease-transferor-remains-liable" [backstopSource,releaseSource]
      subject "Der bisherige Vermieter haftet weiterhin für den gesetzlich bezeichneten Schaden."
      (failure.continuingBackstop r assessment laterTransfers))) ++
  release.toList.map (fun assessment => finding "residential-lease-transferor-released-from-surety-liability" [releaseSource] subject
    "Nach Kenntnis durch die Mitteilung des bisherigen Vermieters und Ablauf der ersten Kündigungsmöglichkeit ist dieser von der Haftung befreit."
    (assessment.applies r laterTransfers))

namespace Examples

private def moment (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2028 m d,0⟩
private def mark (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Tick := (moment m d).tick?.getD 0
private def asOf := mark 10 21
private def key : LeaseRef := ⟨"W-218","Kiefernweg 18, Wohnung 3","Lale Timm","Nele Malin"⟩
private def lease : LeaseContext :=
  ⟨key,⟨"Wohnraummietvertrag",mark 1 4,.yes⟩,⟨mark 1 8,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def tenancy : Tenancy := ⟨lease,⟨key,key.thing,⟨"Schlüssel übergeben",mark 1 8,.yes⟩,.yes⟩,asOf⟩
private def c : ChangeRef := ⟨key,"Ruth Dorn","Grundbuchvollzug 252",mark 4 17⟩
private def reviewed : Review :=
  ⟨tenancy,⟨c,"Flurstück 78/13",⟨⟨c.id,c.atTime,.yes⟩,moment 4 17⟩,.yes,.assessed .yes⟩,
    ⟨c.atTime,some (mark 9 18),asOf,.yes⟩⟩
private def duty : Position := ⟨c,"Wiederherstellung der Wasserversorgung",⟨"Neu aufgetretene Undichtigkeit",mark 6 5,.yes⟩,.yes⟩
private def loss : Nonperformance :=
  ⟨duty,⟨"Pflicht zum erforderlichen Austausch unerfüllt",mark 6 8,.yes⟩,.yes,.found 47900,.yes⟩
private def notice : KnowledgeNotice :=
  ⟨c,key.landlord,key.tenant,⟨"Zugang Vermietermitteilung",mark 5 2,.yes⟩,⟨"Erwiesene Kenntnis",mark 5 3,.yes⟩,.yes,.yes⟩
private def window : FirstOpportunity := ⟨c,mark 5 3,mark 5 5 - 1,mark 8 1,.yes⟩
private def allowedExit : Termination :=
  ⟨c,key.tenant,c.acquirer,⟨"Wohnraummietkündigung zugegangen",mark 5 5 - 1,.yes⟩,mark 8 1,.yes⟩
private def release : LiabilityRelease := ⟨⟨some notice,.yes⟩,some window,⟨none,.yes⟩⟩
private def pendingConveyance : Acquisition :=
  {reviewed.acquisition with
    proof := .assessed .no
    transferred := ⟨⟨c.id,c.atTime,.no⟩,moment 4 17⟩}
private def secondChange : ChangeRef := ⟨c.followingLease,"Sina Berndt","Grundbuchvollzug 267",mark 6 20⟩
private def firstOwner : Review := {reviewed with ownership := {reviewed.ownership with endsBefore := some secondChange.atTime}}
private def secondOwner : Review :=
  let continuation := c.followingLease
  let presentTenancy := {tenancy with lease := {lease with key := continuation},handover := {tenancy.handover with lease := continuation}}
  ⟨presentTenancy,
    ⟨secondChange,reviewed.acquisition.realEstate,⟨⟨secondChange.id,secondChange.atTime,.yes⟩,moment 6 20⟩,.yes,.assessed .yes⟩,
    ⟨secondChange.atTime,none,asOf,.yes⟩⟩
private def laterOpportunity : FirstOpportunity := ⟨c,mark 7 13,mark 8 4 - 1,mark 11 1,.yes⟩
private def exitToSecondOwner : Termination :=
  ⟨c,key.tenant,secondChange.acquirer,⟨"Kündigung bei Sina Berndt zugegangen",laterOpportunity.lastTimelyReceiptAt,.yes⟩,
    laterOpportunity.earliestLegalEnd,.yes⟩
private def releaseWithLaterOwner : LiabilityRelease :=
  let laterNotice := {notice with
    received := ⟨"Späterer Zugang der Vermietermitteilung",mark 7 12,.yes⟩
    learnedOfActualTransfer := ⟨"Erste Kenntnis vom ursprünglichen Eigentumswechsel",mark 7 13,.yes⟩}
  ⟨⟨some laterNotice,.yes⟩,some laterOpportunity,⟨some exitToSecondOwner,.yes⟩⟩

theorem real_ownership_after_delivery_changes_only_the_landlord :
    reviewed.followingLease.map (fun x => (x.landlord,x.tenant,x.contract)) ==
      some (c.acquirer,key.tenant,key.contract) ∧
    ({reviewed with acquisition := {reviewed.acquisition with proof := .assessed .no}}.enters.established false) ∧
    ({reviewed with tenancy := {tenancy with handover := {tenancy.handover with
      event := ⟨"Überlassung nach Umschreibung",mark 4 18,.yes⟩}}}.enters.established false) := by decide

theorem acquirer_takes_positions_within_ownership :
    (duty.withinOwnership reviewed).established ∧
    ({duty with legallyArisesAt := ⟨"Frühere Position",mark 4 16,.yes⟩}.withinOwnership reviewed).established false ∧
    ({duty with legallyArisesAt := ⟨"Spätere Position",mark 9 18,.yes⟩}.withinOwnership reviewed).established false := by decide

theorem liable_as_surety_for_damage_owed_by_acquirer :
    loss.cents reviewed = some 47900 ∧
    ({loss with lossOwedByAcquirerForThisNonperformance := .no}.backstop reviewed).established false ∧
    ({loss with owedByAcquirerAndNotFulfilled := .no}.backstop reviewed).established false := by decide

theorem release_requires_notice_and_no_timely_first_termination :
    let exits := {release with termination := ⟨some allowedExit,.yes⟩}
    let otherNotice := {release with notified := ⟨some {notice with sender := c.acquirer},.yes⟩}
    let earlyReview := {reviewed with tenancy := {tenancy with asOf := window.lastTimelyReceiptAt}}
    (release.applies reviewed).established ∧ (loss.continuingBackstop reviewed release).established false ∧
    (exits.applies reviewed).established false ∧ (loss.continuingBackstop reviewed exits).established ∧
    (otherNotice.applies reviewed).established false ∧ (release.applies earlyReview).established false := by decide

theorem timely_exit_to_attested_further_landlord_preserves_original_liability :
    let unresolved := releaseWithLaterOwner.applies firstOwner
    let obsoleteRecipient := {releaseWithLaterOwner with termination :=
      ⟨some {exitToSecondOwner with legalRecipient := c.acquirer},.yes⟩}
    let wrongTenant := {secondOwner with acquisition := {secondOwner.acquisition with
      change := {secondChange with previousLease := {secondChange.previousLease with tenant := "Andere Person"}}}}
    (secondOwner.enters.established) ∧
    (exitToSecondOwner.uses laterOpportunity firstOwner [secondOwner]).established ∧
    (releaseWithLaterOwner.applies firstOwner [secondOwner]).established false ∧
    (loss.continuingBackstop firstOwner releaseWithLaterOwner [secondOwner]).established ∧
    (obsoleteRecipient.applies firstOwner [secondOwner]).established ∧
    !unresolved.established ∧ !unresolved.established false ∧
    (firstOwner.landlordAt exitToSecondOwner.receipt.atTime [wrongTenant]).isNone := by decide

private def demo (id description : String) (r : Review) (p : Option Position := none)
    (n : Option Nonperformance := none) (l : Option LiabilityRelease := none)
    (laterTransfers : List Review := []) : PackageCase :=
  ⟨"RLT-566-" ++ id,description,r.findings p n l laterTransfers,some r.tenancy.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "EIGENTUMSUEBERGANG-NACH-UEBERLASSUNG" "Nach der Überlassung der Wohnung geht das Eigentum an Ruth Dorn über. Die neue Pflicht entsteht während ihrer Eigentumszeit."
    reviewed (some duty),
  demo "KAUFVERTRAG-OHNE-EIGENTUMSUEBERGANG" "Der Grundstückskaufvertrag liegt vor. Die dingliche Veräußerung ist noch nicht erfolgt."
    {reviewed with acquisition := pendingConveyance},
  demo "POSITION-VOR-EIGENTUMSZEIT" "Die für die Forderung rechtlich maßgebliche Grundlage entstand vor der Eigentumszeit der Erwerberin."
    reviewed (some {duty with legallyArisesAt := ⟨"Frühere Position",mark 4 16,.yes⟩}),
  demo "ERSATZPFLICHT-ERWERBERIN" "Die Erwerberin erfüllt eine mietvertragliche Pflicht nicht und schuldet Ersatz. Eine einschlägige Mitteilung des alten Vermieters fehlt."
    reviewed (some duty) (some loss) (some {notified := ⟨none,.yes⟩}),
  demo "BEFREIUNG-NACH-MITTEILUNG" "Der Mieter erlangt durch den bisherigen Vermieter Kenntnis. Nach Ablauf der Zugangsfrist liegt keine Kündigung zum ersten zulässigen Termin vor."
    reviewed none (some loss) (some release),
  demo "KUENDIGUNG-ZUM-ERSTEN-TERMIN" "Der Mieter kündigt mit rechtzeitigem Zugang zum ersten zulässigen Termin."
    reviewed none (some loss) (some {release with termination := ⟨some allowedExit,.yes⟩}),
  demo "KUENDIGUNG-GEGENUEBER-WEITERER-ERWERBERIN" "Der Mieter kündigt rechtzeitig gegenüber der weiteren Erwerberin, die bei Zugang die Vermieterstellung innehat."
    firstOwner none (some loss) (some releaseWithLaterOwner) [secondOwner],
  demo "WEITERE-VERMIETERSTELLUNG-OFFEN" "Bei Zugang der Kündigung ist die Eigentumszeit der ersten Erwerberin beendet. Die weitere Vermieterstellung ist noch nicht belegt."
    firstOwner none (some loss) (some releaseWithLaterOwner)]

end Examples

def package : Package :=
  ⟨"residential-lease-transfer","Eigentumswechsel und Vermieterhaftung (§ 566 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ResidentialLeaseTransfer
