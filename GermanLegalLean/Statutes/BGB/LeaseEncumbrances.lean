import GermanLegalLean.Statutes.BGB.ResidentialLeaseTransfer

namespace GermanLegalLean.BGB.LeaseEncumbrances

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseRef)
open LeaseTermEndAndRenewal (CivilOccurrence)
open PerformanceBreach (Occurrence)
open ResidentialLeaseTransfer (Acquisition ChangeRef Tenancy Review Nonperformance LiabilityRelease FirstOpportunity Termination)

abbrev deprivationSource := "bgb.567.1.deprivation-by-exercise-triggers-corresponding-566-through-566e"
abbrev constraintSource := "bgb.567.2.restricted-use-entitles-tenant-to-forbearance"
abbrev assumptionSource := "bgb.567a.1.prehandover-disposition-with-assumption-triggers-corresponding-protection"
abbrev onwardSource := "bgb.567b.1.further-alienation-or-encumbrance-triggers-corresponding-protection"
abbrev liabilitySource := "bgb.567b.2.earlier-landlord-liability-for-further-acquirers-default"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def finding (id source subject outcome : String) (g : Guard) (when : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then when else none⟩

structure Encumbrance where
  lease : LeaseRef
  right : String
  beneficiary : String
  created : Occurrence
  legallyEncumbersThisDwelling : Evidence := .unknown
  deriving Repr

def Encumbrance.granted (b : Encumbrance) (t : Tenancy) (source : String) : Guard := .all [
  t.contract b.created.atTime source,
  .check "Wohnraum, belastender Vermieter und konkretes Recht des Dritten sind bestimmt"
    (b.lease == t.lease.key && !b.beneficiary.isEmpty && b.beneficiary != b.lease.landlord &&
      b.beneficiary != b.lease.tenant && !b.right.isEmpty && !b.created.name.isEmpty),
  b.created.observed t.asOf "Recht des Dritten am vermieteten Wohnraum ist begründet" [source],
  fact source "Der Vermieter hat den Wohnraum wirksam mit genau diesem Recht des Dritten belastet"
    b.legallyEncumbersThisDwelling]

inductive Impairment where
  | deprivation | restriction | noImpairment | unknown | disputed
  deriving Repr, BEq

structure Exercise where
  lease : LeaseRef
  right : String
  byPerson : String
  occurs : Occurrence
  affectedContractualUse : String
  impact : Impairment
  exerciseOfThisRightCausesThisImpact : Evidence := .unknown
  deriving Repr

def Exercise.hasEffect (x : Exercise) (b : Encumbrance) (t : Tenancy) (expected : Impairment)
    (source : String) : Guard := .all [
  b.granted t source,
  t.overlaps x.occurs.atTime source,
  .check "Betroffene Nutzung und Ausübung des Rechts durch den zugeordneten Dritten sind bestimmt"
    (x.lease == b.lease && x.right == b.right && x.byPerson == b.beneficiary &&
      !x.affectedContractualUse.isEmpty && !x.occurs.name.isEmpty),
  x.occurs.observed t.asOf "Ausübung des bezeichneten Rechts ist eingetreten" [source],
  .check "Die Ausübung liegt ab der rechtlichen Begründung des Rechts" (b.created.atTime ≤ x.occurs.atTime),
  (match x.impact with
   | .unknown => gap source "Entzug oder Beschränkung des vertragsgemäßen Gebrauchs"
   | .disputed => fact source "Wirkung auf den vertragsgemäßen Gebrauch ist streitig" .disputed
   | known => .check "Die Rechtsausübung hat die geprüfte Wirkung auf den vertragsgemäßen Gebrauch" (known == expected)),
  fact source "Der Inhaber übte das fortbestehende Recht aus und verursachte so die bezeichnete Gebrauchsbeeinträchtigung"
    x.exerciseOfThisRightCausesThisImpact]

def Encumbrance.afterHandover (b : Encumbrance) (t : Tenancy) (source : String) : Guard := .all [
  t.handover.qualified t.lease b.created.atTime source,
  .check "Der bisherige Vermieter belastete den Wohnraum nach dessen Überlassung"
    (t.handover.event.atTime < b.created.atTime)]

def Exercise.deprivesAfterHandover (x : Exercise) (b : Encumbrance) (t : Tenancy) : Guard :=
  .all [b.afterHandover t deprivationSource,x.hasEffect b t .deprivation deprivationSource]

def Exercise.restrictsAfterHandover (x : Exercise) (b : Encumbrance) (t : Tenancy) : Guard :=
  .all [b.afterHandover t constraintSource,x.hasEffect b t .restriction constraintSource]

def Exercise.findings (x : Exercise) (b : Encumbrance) (t : Tenancy) : List (Branch String) :=
  [finding "lease-deprivation-corresponding-sale-protection" deprivationSource b.lease.subject
    "Wegen des Entzugs des vertragsgemäßen Gebrauchs durch Ausübung des zugeordneten Rechts gelten die §§ 566 bis 566e BGB entsprechend."
    (x.deprivesAfterHandover b t) (some x.occurs.atTime),
   finding "lease-restriction-duty-to-refrain" constraintSource b.lease.subject
    s!"{b.beneficiary} ist dem Mieter gegenüber verpflichtet, die Rechtsausübung im Umfang der Beeinträchtigung zu unterlassen: {x.affectedContractualUse}."
    (x.restrictsAfterHandover b t) (some x.occurs.atTime)]

structure Assumption where
  lease : LeaseRef
  actor : String
  promisedTo : String
  disposition : String
  assumed : Occurrence
  fulfillsObligationsFromThisLease : Evidence := .unknown
  deriving Repr

def Assumption.binds (a : Assumption) (t : Tenancy) (actor disposition : String) : Guard := .all [
  .check "Der bezeichnete Erwerber übernimmt gegenüber diesem Vermieter die Erfüllung der Pflichten aus diesem Mietvertrag"
    (a.lease == t.lease.key && a.actor == actor && a.promisedTo == a.lease.landlord &&
      a.disposition == disposition && !a.assumed.name.isEmpty),
  a.assumed.observed t.asOf "Die eigenständige Übernahme der Vertragspflichten ist erfolgt" [assumptionSource],
  fact assumptionSource "Abrede verpflichtet den bezeichneten Erwerber zur Erfüllung der Pflichten aus dieser Wohnraummiete"
    a.fulfillsObligationsFromThisLease]

inductive BeforeDeliveryDisposition where
  | sale (transfer : Acquisition)
  | burden (encumbrance : Encumbrance) (exercise : Exercise)
  deriving Repr

structure BeforeDelivery where
  tenancy : Tenancy
  disposition : BeforeDeliveryDisposition
  assumed : Assumption
  dwellingHadNotBeenDeliveredAtDisposition : Evidence := .unknown
  deriving Repr

def BeforeDelivery.precedesHandover (a : BeforeDelivery) (time : Tick) : Guard :=
  let delivery := a.tenancy.handover
  .all [
    .check "Der Wohnraummietvertrag war im Zeitpunkt des Vorgangs rechtlich noch nicht beendet"
      (a.tenancy.lease.period.endsBefore.all (time < ·)),
    fact assumptionSource "Der maßgebliche Fortbestand des konkret geschlossenen Mietvertrags ist rechtlich festgestellt"
      a.tenancy.lease.period.legallyCoversThisExtent,
    fact assumptionSource "Im Zeitpunkt des geprüften Vorgangs war dieser Wohnraum dem Mieter noch nicht überlassen"
      a.dwellingHadNotBeenDeliveredAtDisposition,
    if (delivery.qualified a.tenancy.lease a.tenancy.asOf assumptionSource).established then
      .check "Die tatsächlich festgestellte spätere Überlassung liegt nach dem Verfügungsvorgang" (time < delivery.event.atTime)
    else .top]

def BeforeDelivery.saleApplies (a : BeforeDelivery) : Guard :=
  match a.disposition with
  | .sale transfer => .all [
      transfer.legallyPassed a.tenancy assumptionSource,
      a.precedesHandover transfer.change.atTime,
      a.assumed.binds a.tenancy transfer.change.acquirer transfer.change.id]
  | .burden .. => .bottom

def BeforeDelivery.burdenApplies (a : BeforeDelivery) (effect : Impairment) : Guard :=
  match a.disposition with
  | .burden b x => .all [
      x.hasEffect b a.tenancy effect assumptionSource,
      a.precedesHandover b.created.atTime,
      a.assumed.binds a.tenancy b.beneficiary b.created.name]
  | .sale _ => .bottom

def BeforeDelivery.findings (a : BeforeDelivery) : List (Branch String) :=
  let subject := a.tenancy.lease.key.subject
  match a.disposition with
  | .sale _ => [finding "lease-prehandover-sale-with-assumption" assumptionSource subject
      "Für die Veräußerung vor der Überlassung mit übernommener Pflichterfüllung gilt dieselbe Eintrittsfolge wie nach § 566 Abs. 1 BGB."
      a.saleApplies]
  | .burden _ _ => [
      finding "lease-prehandover-burden-with-assumption-deprivation" assumptionSource subject
        "Bei Entzug des Gebrauchs nach der Belastung und Pflichtübernahme gilt die Rechtsfolge des § 567 Satz 1 BGB."
        (a.burdenApplies .deprivation),
      finding "lease-prehandover-burden-with-assumption-restriction" assumptionSource subject
        "Bei der festgestellten Beschränkung nach der Belastung und Pflichtübernahme gilt die Unterlassungspflicht des § 567 Satz 2 BGB."
        (a.burdenApplies .restriction)]

inductive FurtherDisposition where
  | sale (r : Review)
  | burden (tenancy : Tenancy) (encumbrance : Encumbrance)
  deriving Repr

structure FurtherReview where
  firstTransfer : Review
  intermediateTransfers : List Review
  disposition : FurtherDisposition
  deriving Repr

private def BeforeDelivery.matchesSale (a : BeforeDelivery) (r : Review) : Bool :=
  match a.disposition with
  | .sale transfer => transfer.change == r.acquisition.change && transfer.realEstate == r.acquisition.realEstate &&
    a.tenancy.lease.key == r.tenancy.lease.key && a.tenancy.lease.formation.atTime == r.tenancy.lease.formation.atTime &&
    a.tenancy.asOf ≤ r.tenancy.asOf
  | .burden .. => false

private def establishedEntry (r : Review) (beforeDelivery : List BeforeDelivery) (time : Tick) : Guard := .any [
  .all [r.enters,.check "Der unmittelbare gesetzliche Eintritt liegt bis zum Prüfzeitpunkt" (r.acquisition.change.atTime ≤ time)],
  match beforeDelivery.find? (·.matchesSale r) with
  | some verified => .all [verified.saleApplies,r.acquisition.legallyPassed r.tenancy onwardSource,
      .check "Der Eigentumsübergang und die Erfüllungsübernahme liegen bis zu diesem Zeitpunkt"
        (r.acquisition.change.atTime ≤ time && verified.assumed.assumed.atTime ≤ time)]
  | none => gap onwardSource "Gegebenenfalls vor Überlassung wirksamer Erwerb und Erfüllungsübernahme nach § 567a BGB"]

private def matchesNext (previous next : Review) : Bool :=
  let old := previous.tenancy
  let current := next.tenancy
  next.acquisition.change.previousLease == previous.acquisition.change.followingLease &&
    next.acquisition.change.atTime > previous.acquisition.change.atTime &&
    current.lease.formation.atTime == old.lease.formation.atTime && current.handover.event.name == old.handover.event.name &&
    current.handover.event.atTime == old.handover.event.atTime

private def ownershipBoundary (current : Review) (time : Tick) : Guard :=
  let period := current.ownership
  if period.endsBefore == some time || (period.endsBefore.isNone && period.observedThrough < time) then .top
  else fact onwardSource "Vollzug der Weiterveräußerung und belegtes Ende der bisherigen Eigentumszeit stimmen nicht überein" .disputed

private def recordedOwnerAt (time : Tick) (beforeDelivery : List BeforeDelivery) (current : Review)
    (following : List Review) : Option Review :=
  let start := current.acquisition.change.atTime
  if time < start || current.tenancy.asOf < time || current.ownership.beginsAt != start ||
      !(establishedEntry current beforeDelivery time).established then none
  else
    let owner := if (current.ownership.contains time onwardSource "Bisherige Eigentumszeit").established then some current else none
    match following with
    | [] => owner
    | next :: rest =>
      let atTime := next.acquisition.change.atTime
      if matchesNext current next && atTime ≤ time && (establishedEntry next beforeDelivery time).established then
        if (ownershipBoundary current atTime).established then recordedOwnerAt time beforeDelivery next rest else none
      else owner
termination_by structural following

def FurtherReview.previousOwnerFor (r : FurtherReview) (t : Tenancy) (time : Tick) (source : String)
    (beforeDelivery : List BeforeDelivery := []) (ownershipWillEnd : Bool := false) : Guard :=
  let initial := r.firstTransfer.tenancy
  .all [
    t.contract time source,
    .check "Das Wohnraummietverhältnis ist bei der weiteren Verfügung rechtlich noch nicht beendet"
      (t.lease.period.endsBefore.all (time < ·)),
    fact source "Fortbestand des konkret bezeichneten Mietvertrags ist festgestellt" t.lease.period.legallyCoversThisExtent,
    .check "Auch nach dem bisherigen Vermieterwechsel werden Vertragsschluss und tatsächliche Überlassung desselben Mietverhältnisses beurteilt"
      (initial.lease.formation.atTime == t.lease.formation.atTime && initial.handover.event.name == t.handover.event.name &&
        initial.handover.event.atTime == t.handover.event.atTime && r.firstTransfer.acquisition.change.atTime < time),
    (match recordedOwnerAt (time - 1) beforeDelivery r.firstTransfer r.intermediateTransfers with
     | some before => .all [
         .check "Die weitere Verfügung stammt vom bis zu ihr zuständigen Erwerber desselben Wohnraummietverhältnisses"
           (before.acquisition.change.followingLease == t.lease.key),
         if ownershipWillEnd then ownershipBoundary before time else .top]
     | none => gap source "Bisheriger Erwerber und Eigentumsfolge unmittelbar vor der weiteren Verfügung")]

def FurtherReview.correspondence (r : FurtherReview) (beforeDelivery : List BeforeDelivery := []) : Guard :=
  match r.disposition with
  | .sale successor => .all [
      r.previousOwnerFor successor.tenancy successor.acquisition.change.atTime onwardSource beforeDelivery true,
      establishedEntry successor beforeDelivery successor.tenancy.asOf]
  | .burden t encumbrance => .all [
      r.previousOwnerFor t encumbrance.created.atTime onwardSource beforeDelivery,
      encumbrance.granted t onwardSource]

private def defaultAfterEarlyEntry (failure : Nonperformance) (successor : Review) : Guard :=
  let duty := failure.obligation
  .all [
    .check "Die Pflicht und ihr Entstehungszeitpunkt betreffen den Eintritt gerade dieses weiteren Erwerbers"
      (duty.change == successor.acquisition.change && successor.ownership.beginsAt == duty.change.atTime &&
        !duty.id.isEmpty && !duty.legallyArisesAt.name.isEmpty),
    duty.legallyArisesAt.observed successor.tenancy.asOf "Die bezeichnete Pflicht ist entstanden" [liabilitySource],
    successor.ownership.contains duty.legallyArisesAt.atTime liabilitySource "Eigentumszeit des weiteren Erwerbers",
    fact liabilitySource "Die Pflicht ergibt sich aus diesem Wohnraummietvertrag" duty.rightOrDutyFromThisTenancy,
    .check "Ausbleiben der geschuldeten Leistung liegt ab Entstehung der Pflicht"
      (duty.legallyArisesAt.atTime ≤ failure.missed.atTime && !failure.missed.name.isEmpty),
    failure.missed.observed successor.tenancy.asOf "Die geschuldete Leistung ist unterblieben" [liabilitySource],
    fact liabilitySource "Der weitere Erwerber erfüllt eine ihn treffende Pflicht nicht" failure.owedByAcquirerAndNotFulfilled,
    fact liabilitySource "Der weitere Erwerber schuldet gerade deswegen Schadensersatz" failure.lossOwedByAcquirerForThisNonperformance]

def FurtherReview.backstop (r : FurtherReview) (failure : Nonperformance)
    (beforeDelivery : List BeforeDelivery := []) : Guard :=
  match r.disposition with
  | .sale successor => .all [r.correspondence beforeDelivery,
      if successor.enters.established then failure.backstop successor
      else .all [establishedEntry successor beforeDelivery failure.obligation.legallyArisesAt.atTime,
        defaultAfterEarlyEntry failure successor]]
  | .burden .. => .bottom

private def timelyExitFromEarlyChain (r : FurtherReview) (x : Termination) (w : FirstOpportunity)
    (chain : List Review) (beforeDelivery : List BeforeDelivery) : Guard := .all [
  .check "Die Kündigung betrifft das fragliche Mietverhältnis und stammt vom betroffenen Mieter"
    (x.change == w.change && x.sender == w.change.previousLease.tenant && !x.receipt.name.isEmpty),
  x.receipt.observed r.firstTransfer.tenancy.asOf "Zugang der konkreten Kündigung ist belegt" [liabilitySource],
  .check "Die Kündigung wurde zum ersten gesetzlich relevanten Termin ausgeübt"
    (w.knowledgeAt ≤ x.receipt.atTime && x.receipt.atTime ≤ w.lastTimelyReceiptAt && x.endsAt == w.earliestLegalEnd),
  (match recordedOwnerAt x.receipt.atTime beforeDelivery r.firstTransfer chain with
   | some current => .check "Die Kündigung ging dem beim Zugang zuständigen Vermieter zu"
       (x.legalRecipient == current.acquisition.change.acquirer)
   | none => gap liabilitySource "Zum Zugang der Kündigung zuständiger Vermieter ist belegt"),
  fact liabilitySource "Die Kündigung zu diesem Termin ist rechtlich wirksam" x.isLegallyEffectiveTermination]

private def earlyChainRelease (r : FurtherReview) (release : LiabilityRelease) (chain : List Review)
    (beforeDelivery : List BeforeDelivery) : Guard := .all [
  establishedEntry r.firstTransfer beforeDelivery r.firstTransfer.tenancy.asOf,
  release.notified.guard "Kenntnis durch die konkrete Mitteilung des ursprünglichen Vermieters" [liabilitySource]
    fun notification => .all [notification.causesKnowledge r.firstTransfer,
      match release.window with
      | none => gap liabilitySource "Erster zulässiger Kündigungstermin und maßgebliche Zugangsfrist"
      | some window => .all [window.verified notification,
          .check "Die Zugangsfrist zum ersten zulässigen Kündigungstermin ist abgelaufen"
            (window.lastTimelyReceiptAt < r.firstTransfer.tenancy.asOf),
          .deny (release.termination.guard "Wirksame Kündigung zum ersten zulässigen Termin" [liabilitySource]
            (fun x => timelyExitFromEarlyChain r x window chain beforeDelivery))]]]

def FurtherReview.liabilityAfterNotice (r : FurtherReview) (failure : Nonperformance) (release : LiabilityRelease)
    (laterTransfers : List Review := []) (beforeDelivery : List BeforeDelivery := []) : Guard :=
  match r.disposition with
  | .sale successor =>
    let chain := r.intermediateTransfers ++ [successor] ++ laterTransfers
    .all [r.backstop failure beforeDelivery,
      .deny (if r.firstTransfer.enters.established then release.applies r.firstTransfer chain
        else earlyChainRelease r release chain beforeDelivery)]
  | .burden .. => .bottom

def FurtherReview.findings (r : FurtherReview) (failure : Option Nonperformance := none)
    (release : Option LiabilityRelease := none) (beforeDelivery : List BeforeDelivery := []) : List (Branch String) :=
  let subject := r.firstTransfer.tenancy.lease.key.subject
  [finding "lease-further-disposition-corresponding-application" onwardSource subject
    "Für die weitere Verfügung gelten § 566 Abs. 1 und §§ 566a bis 567a BGB entsprechend."
    (r.correspondence beforeDelivery)] ++
  failure.toList.flatMap fun loss =>
    [finding "lease-further-acquirer-default-grounds-for-original-landlord-liability" liabilitySource subject
      "Die Nichterfüllung des weiteren Erwerbers eröffnet die Haftung des ursprünglichen Vermieters nach § 566 Abs. 2 BGB."
      (r.backstop loss beforeDelivery)] ++
    release.toList.map fun notification =>
      finding "lease-further-acquirer-default-continuing-original-landlord-liability" liabilitySource subject
        "Der ursprüngliche Vermieter haftet für den Schaden aus der Nichterfüllung des weiteren Erwerbers."
        (r.liabilityAfterNotice loss notification [] beforeDelivery)

namespace Examples

private def moment (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2030 m d,0⟩
private def mark (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Tick := (moment m d).tick?.getD 0
private def asOf := mark 10 20

private def key : LeaseRef := ⟨"Mietvertrag T39","Sandstraße 1, Wohnung 10","Farah Schindler","Owen Volz"⟩
private def lease : LeaseObligationsAndRentReduction.LeaseContext :=
  ⟨key,⟨"Wohnraummietvertrag T39",mark 1 3,.yes⟩,⟨mark 2 10,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def tenancy : Tenancy := ⟨lease,⟨key,key.thing,⟨"Wohnungsüberlassung T39",mark 2 10,.yes⟩,.yes⟩,asOf⟩
private def burden : Encumbrance :=
  ⟨key,"Dingliches Wohnungsrecht R7","Daria Dao",⟨"Wirksame Belastung T39",mark 3 12,.yes⟩,.yes⟩
private def exercise : Exercise :=
  ⟨key,burden.right,burden.beneficiary,⟨"Dingliches Recht ausgeübt",mark 3 18,.yes⟩,
    "Gebrauch der im Wohnraummietvertrag erfassten Räume",.deprivation,.yes⟩
private def curtailed : Exercise := {exercise with impact := .restriction,affectedContractualUse := "Benutzung des mitvermieteten Kellerraums"}

private def acquire (t : Tenancy) (next id : String) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Acquisition :=
  ⟨⟨t.lease.key,next,id,mark m d⟩,"Flurstück 119/30",⟨⟨id,mark m d,.yes⟩,moment m d⟩,.yes,.assessed .yes⟩

private def beforeSale := acquire tenancy "Ferhat Kroll" "Eigentumsübergang noch vor Überlassung" 1 27
private def assumeFor (actor id : String) : Assumption :=
  ⟨key,actor,key.landlord,id,⟨"Erfüllungsübernahme vereinbart",mark 1 21,.yes⟩,.yes⟩
private def earlySale : BeforeDelivery :=
  ⟨tenancy,.sale beforeSale,assumeFor beforeSale.change.acquirer beforeSale.change.id,.yes⟩
private def earlyBurden : Encumbrance := {burden with created := ⟨"Belastung vor Überlassung",mark 2 2,.yes⟩}
private def withEarlyRestriction : BeforeDelivery :=
  ⟨tenancy,.burden earlyBurden curtailed,assumeFor earlyBurden.beneficiary earlyBurden.created.name,.yes⟩

private def firstAcquisition := acquire tenancy "Jale Krüger" "Erste Veräußerung T39" 4 18
private def firstTransfer : Review := ⟨tenancy,firstAcquisition,⟨firstAcquisition.change.atTime,some (mark 6 20),asOf,.yes⟩⟩
private def continued := firstAcquisition.change.followingLease
private def continuedTenancy : Tenancy := {tenancy with
  lease := {lease with key := continued}
  handover := {tenancy.handover with lease := continued}}
private def anotherAcquisition := acquire continuedTenancy "Milan Voigt" "Weitere Veräußerung T39" 6 20
private def furtherTransfer : Review :=
  ⟨continuedTenancy,anotherAcquisition,⟨anotherAcquisition.change.atTime,none,asOf,.yes⟩⟩
private def furtherSale : FurtherReview := ⟨firstTransfer,[],.sale furtherTransfer⟩
private def laterBurden : FurtherReview :=
  ⟨firstTransfer,[],.burden continuedTenancy {burden with lease := continued,created := ⟨"Weitere Belastung T39",mark 6 5,.yes⟩}⟩
private def loss : Nonperformance :=
  ⟨⟨anotherAcquisition.change,"Warmwasserbereitung reparieren",⟨"Pflicht entstanden",mark 7 8,.yes⟩,.yes⟩,
    ⟨"Geschuldete Reparatur unterblieben",mark 7 20,.yes⟩,.yes,.found 28750,.yes⟩
private def releaseFile : LiabilityRelease := {notified := ⟨none,.yes⟩}

private def earlyChain : FurtherReview :=
  let middle := beforeSale.change.followingLease
  let intermediate : Tenancy := {tenancy with
    lease := {lease with key := middle}
    handover := {tenancy.handover with lease := middle}}
  let secondary := acquire intermediate "Milan Voigt" "Weiterveräußerung vor Übergabe T39" 2 2
  ⟨⟨tenancy,beforeSale,⟨beforeSale.change.atTime,some secondary.change.atTime,asOf,.yes⟩⟩,[],
    .sale ⟨intermediate,secondary,⟨secondary.change.atTime,none,asOf,.yes⟩⟩⟩

private def earlyProofs : List BeforeDelivery :=
  match earlyChain.disposition with
  | .sale successor =>
    let change := successor.acquisition.change
    let transferred : BeforeDelivery := ⟨successor.tenancy,.sale successor.acquisition,
      ⟨change.previousLease,change.acquirer,change.previousLease.landlord,change.id,
        ⟨"Zweiter Erwerber übernimmt die Erfüllung",mark 2 1,.yes⟩,.yes⟩,.yes⟩
    [earlySale,transferred]
  | .burden .. => []

theorem actual_exercise_distinguishes_deprivation_and_restriction :
    (exercise.deprivesAfterHandover burden tenancy).established ∧
    (exercise.restrictsAfterHandover burden tenancy).established false ∧
    (curtailed.restrictsAfterHandover burden tenancy).established ∧
    (curtailed.deprivesAfterHandover burden tenancy).established false ∧
    ({exercise with exerciseOfThisRightCausesThisImpact := .no}.deprivesAfterHandover burden tenancy).established false ∧
    (curtailed.restrictsAfterHandover earlyBurden tenancy).established false := by decide

theorem prehandover_disposition_requires_obligation_assumed_toward_the_landlord :
    let wrongRecipient := {earlySale with assumed := {earlySale.assumed with promisedTo := key.tenant}}
    let tooLate := {earlySale with disposition := .sale firstAcquisition}
    earlySale.saleApplies.established ∧ (withEarlyRestriction.burdenApplies .restriction).established ∧
    wrongRecipient.saleApplies.established false ∧ tooLate.saleApplies.established false := by decide

theorem chain_of_dispositions_and_nonperformance_bind_to_the_current_landlord_and_tenant :
    let outsider := {continuedTenancy with lease := {continuedTenancy.lease with key := {continued with tenant := "Fremder Mieter"}}}
    let unrelated := {laterBurden with disposition := .burden outsider {burden with lease := outsider.lease.key}}
    let endedLease := {continuedTenancy.lease with period := {continuedTenancy.lease.period with endsBefore := some (mark 6 1)}}
    let ended := {furtherSale with disposition := .sale {furtherTransfer with tenancy := {continuedTenancy with lease := endedLease}}}
    furtherSale.correspondence.established ∧ laterBurden.correspondence.established ∧
    unrelated.correspondence.established false ∧ ended.correspondence.established false ∧ (furtherSale.backstop loss).established ∧
    (furtherSale.liabilityAfterNotice loss releaseFile).established ∧
    (furtherSale.backstop {loss with owedByAcquirerAndNotFulfilled := .no}).established false := by decide

theorem early_chain_needs_its_two_assumptions_and_coherent_ownership_time :
    let mismatched := {furtherSale with firstTransfer := {firstTransfer with ownership :=
      {firstTransfer.ownership with endsBefore := some (mark 7 6)}}}
    let openChain := earlyChain.correspondence [earlySale]
    let conflict := mismatched.correspondence
    (earlyChain.correspondence earlyProofs).established ∧
    !openChain.established ∧ !openChain.established false ∧
    !conflict.established ∧ !conflict.established false := by decide

private def demo (id text : String) (results : List (Branch String)) : PackageCase :=
  ⟨"LEC-" ++ id,text,results,some asOf,[],[]⟩

def cases : List PackageCase := [
  demo "567-GEBRAUCH-ENTZOGEN" "Der Vermieter belastet die Wohnung nach Überlassung mit einem Recht Darias. Seine Ausübung entzieht dem Mieter den vertragsgemäßen Gebrauch."
    (exercise.findings burden tenancy),
  demo "567-GEBRAUCH-BESCHRAENKT" "Die Ausübung des Rechts beschränkt den vertragsgemäßen Gebrauch des Kellerraums."
    (curtailed.findings burden tenancy),
  demo "567-RECHT-BLOSS-BESTELLT" "Das Recht ist bestellt. Die bezeichnete Ausübung ist widerlegt."
    ({exercise with occurs := {exercise.occurs with established := .no}}.findings burden tenancy),
  demo "567A-VERAEUSSERUNG-VOR-UEBERLASSUNG" "Das Eigentum geht vor Überlassung der Wohnung über. Der Erwerber übernimmt gegenüber der Vermieterin die Erfüllung der Mietpflichten."
    earlySale.findings,
  demo "567A-PFLICHTEN-NICHT-UEBERNOMMEN" "Der Erwerb liegt vor Überlassung. Die behauptete Abrede zur Erfüllungsübernahme ist widerlegt."
    ({earlySale with assumed := {earlySale.assumed with fulfillsObligationsFromThisLease := .no}}.findings),
  demo "567A-FRUEHE-BELASTUNG-MIT-PFLICHTUEBERNAHME" "Der Vermieter belastet den Wohnraum vor Überlassung. Der Rechtsinhaber übernimmt die bezeichneten Pflichten und beschränkt später die vertragliche Nutzung durch Ausübung des Rechts."
    withEarlyRestriction.findings,
  demo "567B-WEITERE-VERAEUSSERUNG-UND-ERSATZ" "Die erste Erwerberin veräußert dieselbe Wohnung. Der weitere Erwerber erfüllt eine während seiner Eigentumszeit entstandene Pflicht nicht und schuldet Ersatz."
    (furtherSale.findings (some loss) (some releaseFile)),
  demo "567B-WEITERE-BELASTUNG" "Die erste Erwerberin belastet den vermieteten Wohnraum während ihrer Eigentumszeit erneut."
    laterBurden.findings,
  demo "567B-WEITERVERAEUSSERUNG-VOR-UEBERLASSUNG" "Beide Eigentumsübertragungen liegen vor Überlassung. Die beiden Erwerber übernehmen gegenüber dem jeweiligen Vermieter die Erfüllung der Mietpflichten."
    (earlyChain.findings none none earlyProofs),
  demo "567B-PFLICHT-ERFUELLT" "Der weitere Erwerber erfüllt die konkrete mietvertragliche Pflicht."
    (furtherSale.findings (some {loss with owedByAcquirerAndNotFulfilled := .no}) (some releaseFile))]

end Examples

def package : Package :=
  ⟨"lease-encumbrances","Belastung, Übernahme und Weiterveräußerung vermieteten Wohnraums (§§ 567–567b BGB)",Examples.cases⟩

end GermanLegalLean.BGB.LeaseEncumbrances
