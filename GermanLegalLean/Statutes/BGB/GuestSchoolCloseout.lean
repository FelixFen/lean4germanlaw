import GermanLegalLean.Statutes.BGB.GuestSchoolStay
import GermanLegalLean.Statutes.BGB.PackageTravelRescission
import GermanLegalLean.Statutes.BGB.PackageTravelTermination

namespace GermanLegalLean.BGB.GuestSchoolCloseout

open GuestSchoolStay (Case)
open PackageTravelContracts (fact gap)
open PackageTravelChangeEvidence (Booking Declaration)
open PackageTravelTermination (Termination)
open PackageTravelRescission (AgreedFlatRate IndividualCompensation individualAmount)
open LeaseNoticeEvidence (Access)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev compensationSource := "bgb.651u.3.1.section-651h-compensation-requires-preparation-and-advance-information"
abbrev familySource := "bgb.651u.3.1.1.name-and-address-of-the-assigned-host-family"
abbrev localSource := "bgb.651u.3.1.2.reachable-local-contact-for-remedy"
abbrev terminationSource := "bgb.651u.4.1.traveller-may-terminate-until-completion"
abbrev balanceSource := "bgb.651u.4.2.agreed-price-less-costs-saved"
abbrev measuresSource := "bgb.651u.4.3.necessary-closeout-measures-including-included-return-transport"
abbrev extraSource := "bgb.651u.4.4.traveller-bears-closeout-extra-costs"
abbrev displacementSource := "bgb.651u.4.5.section-651l-availability-displaces-special-closeout"

inductive Completion where
  | ended (event : Occurrence)
  | unfinishedThrough (lastObserved : Tick) (stillUnfinishedThen : Evidence)
  | unknown | disputed
  deriving Repr

structure StayTimeline where
  contract : String
  commencement : Datum Tick
  completion : Completion
  latestInformation : Datum Tick := .unknown
  latestInformationLegallyTwoWeeksBeforeDeparture : Evidence := .unknown
  actualDeparture : Datum (Option Occurrence) := .unknown
  deriving Repr

private def recognizedDeparture (c : Case) (notice departure : Occurrence) (source : String) : Guard := .all [
  departure.observed c.trip.asOf "Gastschulreise hat tatsächlich begonnen" [source],
  .check "Reiseantritt ist als eigener Vorgang bezeichnet" !departure.name.isEmpty,
  if departure.name == notice.name then
    fact source "Reiseantritt und Auflösungserklärung haben widersprüchlich dieselbe Ereigniskennung" .disputed
  else .top,
  LinkedOnlineTravel.evidenceTimeline [departure,notice,c.contract.concluded] source,
  .check "Tatsächlicher Reiseantritt liegt frühestens bei Abschluss des bezeichneten Vertrages"
    (c.contract.concluded.atTime ≤ departure.atTime)]

private def sharedDepartureOrder (source label : String) (preferred opposing : Evidence) : Guard :=
  fact source label (match preferred,opposing with
    | .yes,.yes | .yes,.disputed => .disputed
    | .unknown,.yes => .no
    | _,_ => preferred)

def StayTimeline.beforeDeparture (s : StayTimeline) (c : Case) (notice : Occurrence) (received : Tick)
    (beforeDepartureAtSameMarker afterDepartureAtSameMarker : Evidence) : Guard := .all [
  .check "Reiseantritt ist genau diesem Gastschulvertrag zugeordnet" (s.contract == c.contract.id),
  s.actualDeparture.checked "Tatsächlicher Reiseantritt oder Ausbleiben bis zur Bewertung" [compensationSource] fun
    | none => fact compensationSource "Die Reise war im Zeitpunkt des wirksamen Rücktritts noch nicht angetreten" .yes
    | some departure => .all [
      recognizedDeparture c notice departure compensationSource,
      if received == departure.atTime then
        sharedDepartureOrder compensationSource
          "Rücktritt wurde bei gleicher Zeitmarke vor dem tatsächlichen Reiseantritt wirksam"
          beforeDepartureAtSameMarker afterDepartureAtSameMarker
      else .check "Der festgestellte Rücktritt ist vor dem tatsächlichen Antritt der Reise wirksam geworden"
        (received < departure.atTime)]]

def StayTimeline.afterDeparture (s : StayTimeline) (c : Case) (notice : Occurrence) (received : Tick)
    (afterDepartureAtSameMarker beforeDepartureAtSameMarker : Evidence) : Guard := .all [
  .check "Antritt betrifft genau diesen Gastschulvertrag" (s.contract == c.contract.id),
  s.actualDeparture.checked "Tatsächlicher Reiseantritt der konkret bezeichneten Reise" [terminationSource] fun
    | none => fact terminationSource "Der Gastschulreisende hat die Reise bereits angetreten" .no
    | some departure => .all [
      recognizedDeparture c notice departure terminationSource,
      if received == departure.atTime then
        sharedDepartureOrder terminationSource
          "Kündigung ging bei gleicher Zeitmarke nach dem tatsächlichen Reiseantritt zu"
          afterDepartureAtSameMarker beforeDepartureAtSameMarker
      else .check "Kündigung ging nach dem tatsächlichen Antritt der Reise zu" (departure.atTime < received)]]

def StayTimeline.beforeEnd (s : StayTimeline) (c : Case) (exit : Occurrence) (received : Tick)
    (beforeCompletionAtSameMarker : Evidence) : Guard := .all [
  .check "Beendigung bezieht sich auf diesen Gastschulaufenthalt" (s.contract == c.contract.id),
  match s.completion with
  | .ended finished => .all [
    .check "Beendigung ist als eigener Vorgang bezeichnet" (!finished.name.isEmpty && finished.name != exit.name),
    finished.observed c.trip.asOf "Beendigung der konkreten Reise" [terminationSource],
    if received == finished.atTime then
      fact terminationSource "Kündigung ging bei gleicher Zeitmarke vor Reisebeendigung zu" beforeCompletionAtSameMarker
    else .check "Kündigung ging vor Beendigung der Reise zu" (received < finished.atTime)]
  | .unfinishedThrough through established => .all [
    .check "Festgestellte Fortdauer reicht nur bis zum Bewertungszeitpunkt" (through ≤ c.trip.asOf),
    if received ≤ through then fact terminationSource "Die Reise war beim Zugang der Erklärung noch nicht beendet" established
    else gap terminationSource "Fortdauer beim Zugang der Kündigung"]
  | .unknown => gap terminationSource "Zeitpunkt der Reisebeendigung oder belegte Fortdauer"
  | .disputed => fact terminationSource "Zeitpunkt der Reisebeendigung ist streitig" .disputed]

def StayTimeline.informationByDeadline (s : StayTimeline) (c : Case) (disclosed : Tick) : Guard := .all [
  .check "Zeitvorgabe betrifft diese Reise" (s.contract == c.contract.id),
  fact compensationSource "Zeitgrenze ist für diesen Reiseantritt rechtlich als spätestens zwei Wochen vor Antritt bestimmt"
    s.latestInformationLegallyTwoWeeksBeforeDeparture,
  s.commencement.checked "Konkreter Antritt zur Zuordnung der Zweiwochenvorgabe" [compensationSource] fun start =>
    s.latestInformation.checked "Gesondert rechtlich bestimmter letzter Zeitpunkt der Vorinformationen" [compensationSource] fun last =>
      if start ≤ last then fact compensationSource "Belegte Grenze der Vorinformation liegt beim oder nach dem Antritt" .disputed
      else .check "Information erreichte den Reisenden bis zum vorgesehenen letzten Zeitpunkt" (disclosed ≤ last)]

def declarationAccess (d : Declaration) (c : Case) (fromParty toParty source : String) : Guard × Option Tick :=
  let (access,when) := Access.recorded d.access d.issued.name toParty c.trip.asOf source
  let attested := match d.access with
    | some (.assessed f) =>
      if f.declaration == d.issued.name && f.addressee == toParty &&
          f.assignmentLegallyEstablished == Evidence.yes && f.stamp.occurred == Evidence.yes then some f.stamp else none
    | some (.fromReceipt f) => f.toStamp? d.issued.name toParty
    | none => none
  let g := Guard.all [
    c.applies,
    .check "Erklärung bezeichnet den konkreten Gastschulvertrag und die zuständigen Beteiligten"
      (d.contract == c.contract.id && d.sender == fromParty && d.recipient == toParty && !d.issued.name.isEmpty),
    d.issued.observed c.trip.asOf "Die konkret bezeichnete Erklärung ist abgegeben" [source],
    LinkedOnlineTravel.evidenceTimeline [c.contract.concluded,d.issued] source,
    fact source "Erklärung ist der benannten Person rechtlich zurechenbar" d.legallyAttributedToSender,access,
    match attested with
    | some evidence => if evidence.madeAt == d.issued.atTime then .top
        else fact source "Zugangsakte und Erklärung enthalten verschiedene Abgabezeitpunkte" .disputed
    | none => gap source "Dem konkreten Vorgang zugeordnete wirksame Zustellung"]
  (g,if g.established then when else none)

structure ExitNotice where
  declaration : Declaration
  withdrawsBeforeDeparture : Evidence := .unknown
  terminatesThisContract : Evidence := .unknown
  receivedBeforeCompletionAtSharedMark : Evidence := .unknown
  receivedAfterDepartureAtSharedMark : Evidence := .unknown
  receivedBeforeDepartureAtSharedMark : Evidence := .unknown
  deriving Repr

def ExitNotice.withReceipt (n : ExitNotice) (c : Case) (source : String) (test : Tick → Guard) : Guard :=
  let (verified,when) := declarationAccess n.declaration c c.contract.traveller c.contract.organiser source
  .all [verified,.check "Die Auflösungserklärung folgt beim oder nach dem belegten Vertragsschluss"
    (c.contract.concluded.atTime ≤ n.declaration.issued.atTime),
    match when with | some t => test t | none => gap source "Zugangszeitpunkt des bezeichneten Auflösungsvorgangs"]

def ExitNotice.withdrawal (n : ExitNotice) (c : Case) (s : StayTimeline) (test : Tick → Guard) : Guard := .all [
  fact compensationSource "Reisender hat zu diesem Gastschulvertrag seinen Rücktritt erklärt" n.withdrawsBeforeDeparture,
  n.withReceipt c compensationSource fun when => .all [
    s.beforeDeparture c n.declaration.issued when n.receivedBeforeDepartureAtSharedMark n.receivedAfterDepartureAtSharedMark,
    test when]]

structure Preparation where
  contract : String
  pupil : String
  performed : Occurrence
  reasonablyPreparesForTheSpecificStay : Evidence := .unknown
  completedByWithdrawalAtSharedMark : Evidence := .unknown
  deriving Repr

def Preparation.readyBy (p : Preparation) (c : Case) (n : ExitNotice) (when : Tick) : Guard := .all [
  .check "Die Leistung zur Vorbereitung betrifft denselben Vertrag und Gastschüler"
    (p.contract == c.contract.id && p.pupil == c.pupil && !p.performed.name.isEmpty),
  p.performed.observed c.trip.asOf "Tatsächliche angemessene Vorbereitung auf den Aufenthalt" [compensationSource],
  LinkedOnlineTravel.evidenceTimeline [p.performed,n.declaration.issued] compensationSource,
  if p.performed.atTime == when then
    fact compensationSource "Vorbereitung war bei gleicher Zeitmarke beim wirksamen Rücktritt nachweislich abgeschlossen"
      p.completedByWithdrawalAtSharedMark
  else .check "Die Vorbereitung war beim rechtlich maßgeblichen Rücktritt bereits vorgenommen" (p.performed.atTime < when),
  fact compensationSource "Der Reisende wurde für genau diesen Aufenthalt angemessen vorbereitet" p.reasonablyPreparesForTheSpecificStay]

structure HostFamilyAdvice where
  household : String
  name : String
  address : String
  familyAssignedForArrivalOfThisPupil : Evidence := .unknown
  deriving Repr

def HostFamilyAdvice.complete (a : HostFamilyAdvice) : Guard := .all [
  .check "Für die konkret bestimmte Gastfamilie sind Name und Anschrift mitgeteilt"
    (!a.household.isEmpty && !a.name.isEmpty && !a.address.isEmpty),
  fact familySource "Mitteilung betrifft die bei Ankunft für den Gastschüler bestimmte Gastfamilie"
    a.familyAssignedForArrivalOfThisPupil]

structure LocalAdvice where
  contact : String
  name : String
  channel : String
  state : String
  actuallyReachableAndCanTakeRequestsForRemedy : Evidence := .unknown
  deriving Repr

def LocalAdvice.complete (a : LocalAdvice) (c : Case) : Guard := .all [
  .check "Name und Erreichbarkeit des bezeichneten Ansprechpartners im richtigen Aufnahmeland sind mitgeteilt"
    (!a.contact.isEmpty && !a.name.isEmpty && !a.channel.isEmpty && a.state == c.hostState),
  fact localSource "Ansprechpartner ist erreichbar und nimmt für den Aufenthalt Abhilfeverlangen entgegen"
    a.actuallyReachableAndCanTakeRequestsForRemedy]

structure AdvanceInformation where
  communication : Declaration
  pupil : String
  family : HostFamilyAdvice
  localContact : LocalAdvice
  suppliedBeforeWithdrawalAtSharedMark : Evidence := .unknown
  deriving Repr

def AdvanceInformation.timing (a : AdvanceInformation) (c : Case) (s : StayTimeline)
    (n : ExitNotice) (when : Tick) : Guard :=
  let (received,stamp) := declarationAccess a.communication c c.contract.organiser c.contract.traveller compensationSource
  .all [
    .check "Auskunft betrifft genau den bezeichneten Gastschüler" (a.pupil == c.pupil),
    received,LinkedOnlineTravel.evidenceTimeline [a.communication.issued,n.declaration.issued] compensationSource,
    match stamp with
    | some disclosed => .all [s.informationByDeadline c disclosed,
      if disclosed == when then
        fact compensationSource "Die Angaben lagen bei gleicher Zeitmarke bei Wirksamwerden des Rücktritts bereits vor"
          a.suppliedBeforeWithdrawalAtSharedMark
      else .check "Die Angaben lagen beim wirksamen Rücktritt bereits vor" (disclosed < when)]
    | none => gap compensationSource "Zugeordneter Zugangszeitpunkt der Vorinformation"]

structure CompensationConditions where
  preparation : Preparation
  advice : AdvanceInformation
  exceptionalCircumstancesExcludeUnderSection651h : Evidence := .unknown
  deriving Repr

def CompensationConditions.referredCompensation (x : CompensationConditions) (n : ExitNotice) (c : Case)
    (s : StayTimeline) : Guard :=
  n.withdrawal c s fun when =>
    .all [x.preparation.readyBy c n when,x.advice.timing c s n when,x.advice.family.complete,x.advice.localContact.complete c]

def CompensationConditions.compensationMayBeDemanded (x : CompensationConditions) (n : ExitNotice) (c : Case)
    (s : StayTimeline) : Guard := .all [
  x.referredCompensation n c s,
  .deny (fact compensationSource "Der konkret bewertete Rücktritt ist wegen der Voraussetzungen aus § 651h Abs. 3 entschädigungsfrei"
    x.exceptionalCircumstancesExcludeUnderSection651h)]

inductive CompensationMethod where
  | flat (rate : AgreedFlatRate)
  | individual (account : IndividualCompensation)
  | unknown | disputed
  deriving Repr

def CompensationMethod.calculated (m : CompensationMethod) (x : CompensationConditions) (n : ExitNotice)
    (c : Case) (s : StayTimeline) : Guard × Option Nat :=
  let source := compensationSource
  let (selected,amount) := match m with
    | .flat rate => (.all [
      .check "Vereinbarte Pauschale betrifft diesen Vertrag, Rücktritt und eine bezeichnete Klausel"
        (rate.contract == c.contract.id && rate.withdrawal == n.declaration.issued.name && !rate.clause.isEmpty),
      fact source "Pauschale wurde wirksam vereinbart und ist für diesen Rücktritt einschlägig" rate.agreedAndEffectiveForThisWithdrawal,
      fact source "Die Höhe der Pauschale ist unter den Fallumständen rechtlich angemessen" rate.legallyReasonable,
      fact source "Maßgeblich ist auch die Zeit vom Rücktritt zum vorgesehenen Reisebeginn"
        rate.timeFromNoticeToDepartureDeterminesRate,
      fact source "Zu erwartende Kosteneinsparungen sind berücksichtigt" rate.reasonablyExpectedSavingsReflected,
      fact source "Zu erwartender anderweitiger Erwerb ist berücksichtigt" rate.reasonablyExpectedOtherEarningsReflected,
      rate.grossCents.checked "Rechtlich bestätigte Pauschale in Eurocent" [source] (fun _ => .top)],
      rate.grossCents.value?)
    | .individual i => (.all [
      .check "Einzelberechnung betrifft genau diesen Vertrag und Rücktritt"
        (i.contract == c.contract.id && i.withdrawal == n.declaration.issued.name),
      fact source "Für den Rücktritt ist nach vollständiger Prüfung keine wirksame Pauschale bestimmt" i.noBindingFlatRateForThisWithdrawal,
      fact source "Reisepreis ist für genau diesen Gastschulvertrag vereinbart" c.contract.priceWasAgreed,
      fact source "Entlastende Abzüge sind diesem Fall vollständig und ohne Doppelberücksichtigung zugeordnet"
        i.amountsCompleteAndAllocatedWithoutOverlap,
      c.contract.price.checked "Vereinbarter Reisepreis in Eurocent" [source] (fun _ => .top),
      i.actualSavings.checked "Tatsächlich ersparte Aufwendungen in Eurocent" [source] (fun _ => .top),
      i.actualOtherEarnings.checked "Erwerb aus anderweitiger Verwendung in Eurocent" [source] (fun _ => .top)],
      do
        let price ← c.contract.price.value?
        let savings ← i.actualSavings.value?
        let earnings ← i.actualOtherEarnings.value?
        return individualAmount price savings earnings)
    | .unknown => (gap source "Pauschale oder Einzelberechnung dieser Entschädigung nach § 651h Abs. 2",none)
    | .disputed => (fact source "Die Bemessungsgrundlage nach § 651h Abs. 2 ist streitig" .disputed,none)
  let g := Guard.all [x.compensationMayBeDemanded n c s,selected]
  (g,if g.established then amount else none)

structure ExplanationRequest where
  withdrawal : String
  demand : Declaration
  request : Declaration
  concernsTheClaimedAmount : Evidence := .unknown
  amountDemanded : Datum Nat := .unknown
  requestAfterDemandAtSharedMark : Evidence := .unknown
  deriving Repr

def ExplanationRequest.reasoningOwed (e : ExplanationRequest) (x : CompensationConditions) (n : ExitNotice)
    (c : Case) (s : StayTimeline) : Guard :=
  let (demand,received) := declarationAccess e.demand c c.contract.organiser c.contract.traveller compensationSource
  let (request,_) := declarationAccess e.request c c.contract.traveller c.contract.organiser compensationSource
  .all [x.referredCompensation n c s,demand,request,
    .check "Verlangen, zu begründende Forderung und Rücktritt sind demselben Ablauf als eigene Vorgänge zugeordnet"
      (e.withdrawal == n.declaration.issued.name &&
        e.demand.issued.name != e.withdrawal && e.request.issued.name != e.withdrawal &&
        e.request.issued.name != e.demand.issued.name),
    n.withdrawal c s fun effective =>
      .check "Entschädigung wurde beim oder nach dem wirksamen Rücktritt geltend gemacht" (effective ≤ e.demand.issued.atTime),
    e.amountDemanded.checked "Tatsächlich verlangte bezifferte Entschädigung in Eurocent" [compensationSource]
      (fun cents => .check "Geltend gemachter Entschädigungsbetrag ist positiv" (0 < cents)),
    match received with
      | some atTime =>
        if atTime == e.request.issued.atTime then
          fact compensationSource "Begründungsverlangen folgte bei gleicher Zeitmarke auf die zugegangene Entschädigungsforderung"
            e.requestAfterDemandAtSharedMark
        else .check "Die konkret bezifferte Forderung lag beim Begründungsverlangen bereits vor"
          (atTime < e.request.issued.atTime)
      | none => gap compensationSource "Zugang der bereits geltend gemachten Entschädigungsforderung",
    fact compensationSource "Reisender verlangt eine Begründung der Höhe genau dieser Entschädigung"
      e.concernsTheClaimedAmount]

structure Section651lFinding where
  contract : String
  trip : String
  traveller : String
  organiser : String
  evaluatedAt : Datum Tick
  rightAvailableUnderSection651l : Evidence := .unknown
  deriving Repr

inductive PriorityReview where
  | checkedRule (applicableOrdinaryBooking : Booking) (statutoryRequirements : Termination)
  | otherwiseAssessed (record : Section651lFinding)
  | unknown | disputed
  deriving Repr

def PriorityReview.available (p : PriorityReview) (c : Case) (time : Tick) : Guard :=
  match p with
  | .checkedRule booking z =>
    let same := if booking.contractId == c.contract.id && booking.organiser == c.contract.organiser then .top
      else gap displacementSource "§ 651l-Akte gehört genau zum Gastschulvertrag und den beteiligten Personen"
    .all [same,booking.withConclusion c.trip displacementSource fun agreed =>
      .check "Beide Vertragsakten nennen denselben identifizierten Vertragsschluss"
        (agreed.name == c.contract.concluded.name && agreed.atTime == c.contract.concluded.atTime),
      z.defect.established booking {c.trip with asOf := time},
      z.unresolved.atTime z.defect booking time,
      fact displacementSource "Der Reisemangel beeinträchtigt die Reise erheblich" z.substantialImpairmentOfThePackage,
      z.deadlineProcedure.qualifies z.defect booking c.trip time]
  | .otherwiseAssessed record =>
    if record.contract != c.contract.id || record.trip != c.trip.id || record.traveller != c.contract.traveller ||
        record.organiser != c.contract.organiser then
      gap displacementSource "Feststellung zur Kündigung nach § 651l gehört zu genau diesem Gastschulvertrag"
    else record.evaluatedAt.checked "Zeitpunkt der Prüfung der vorrangigen Kündigungsvoraussetzungen"
      [displacementSource] fun inspected =>
        if inspected != time then gap displacementSource "§ 651l ist für denselben maßgeblichen Zeitpunkt geprüft"
        else fact displacementSource "Reisender kann bei diesem Vertrag und Zeitpunkt nach § 651l kündigen"
          record.rightAvailableUnderSection651l
  | .unknown => gap displacementSource "Kündigungsrecht unter den Voraussetzungen des § 651l"
  | .disputed => fact displacementSource "Bestehen eines vorrangigen Kündigungsrechts nach § 651l ist streitig" .disputed

structure WindingUp where
  exit : ExitNotice
  priority : PriorityReview
  deriving Repr

def WindingUp.consideredAt (w : WindingUp) (c : Case) (s : StayTimeline) (test : Tick → Guard) : Guard := .all [
  fact terminationSource "Der Reisende hat die Kündigung gerade des bezeichneten Gastschulvertrags erklärt"
    w.exit.terminatesThisContract,
  w.exit.withReceipt c terminationSource fun when => .all [
    s.afterDeparture c w.exit.declaration.issued when
      w.exit.receivedAfterDepartureAtSharedMark w.exit.receivedBeforeDepartureAtSharedMark,
    s.beforeEnd c w.exit.declaration.issued when w.exit.receivedBeforeCompletionAtSharedMark,test when]]

def WindingUp.displaced (w : WindingUp) (c : Case) (s : StayTimeline) : Guard :=
  w.consideredAt c s (w.priority.available c)

def WindingUp.specialCloseout (w : WindingUp) (c : Case) (s : StayTimeline) : Guard :=
  w.consideredAt c s fun when => .deny (w.priority.available c when)

structure PriceAccount where
  contract : String
  ending : String
  costsSaved : Datum Nat
  properlyAllocatedAndComplete : Evidence := .unknown
  deriving Repr

def PriceAccount.balance (a : PriceAccount) (w : WindingUp) (c : Case) (s : StayTimeline) : Guard × Option Nat :=
  let g := Guard.all [w.specialCloseout c s,
    .check "Reisepreis und ersparte Aufwendungen betreffen genau diesen Vertrag und dieselbe Kündigung"
      (a.contract == c.contract.id && a.ending == w.exit.declaration.issued.name),
    fact balanceSource "Der Reisepreis ist für diesen Vertrag vereinbart" c.contract.priceWasAgreed,
    fact balanceSource "Ersparnis ist für diese Kündigung vollständig und rechtlich zutreffend zugeordnet" a.properlyAllocatedAndComplete,
    c.contract.price.checked "Vereinbarter Reisepreis in Eurocent" [balanceSource] (fun _ => .top),
    a.costsSaved.checked "Ersparte Aufwendungen in Eurocent" [balanceSource] (fun _ => .top)]
  (g,if !g.established then none else do
    let price ← c.contract.price.value?
    let saved ← a.costsSaved.value?
    return price - saved)

structure NecessaryMeasure where
  contract : String
  ending : String
  measure : String
  necessaryBecauseOfThisTermination : Evidence := .unknown
  deriving Repr

def NecessaryMeasure.bound (a : NecessaryMeasure) (w : WindingUp) (c : Case) (s : StayTimeline) : Guard := .all [
  w.specialCloseout c s,
  .check "Maßnahme betrifft genau diese Kündigung und denselben Gastschulvertrag"
    (a.contract == c.contract.id && a.ending == w.exit.declaration.issued.name && !a.measure.isEmpty)]

def NecessaryMeasure.owed (a : NecessaryMeasure) (w : WindingUp) (c : Case) (s : StayTimeline) : Guard := .all [
  a.bound w c s,fact measuresSource "Maßnahme ist infolge der Kündigung rechtlich notwendig" a.necessaryBecauseOfThisTermination]

structure TransportMeasure where
  necessary : NecessaryMeasure
  pupil : String
  contractIncludesTransportOfThisPupil : Evidence := .unknown
  deriving Repr

def TransportMeasure.owed (r : TransportMeasure) (w : WindingUp) (c : Case) (s : StayTimeline) : Guard := .all [
  r.necessary.owed w c s,
  .check "Rückbeförderung betrifft den Gastschüler dieses Vertrags" (r.pupil == c.pupil),
  fact measuresSource "Der Vertrag umfasste die Beförderung dieses Gastschülers" r.contractIncludesTransportOfThisPupil]

structure ExtraCost where
  contract : String
  ending : String
  position : String
  cost : Datum Nat
  necessaryExtraCostOfTheCloseout : Evidence := .unknown
  deriving Repr

def ExtraCost.travellerBears (a : ExtraCost) (w : WindingUp) (c : Case) (s : StayTimeline) : Guard := .all [
  w.specialCloseout c s,
  .check "Mehrkostenposition betrifft genau diese Kündigung und denselben Reisevertrag"
    (a.contract == c.contract.id && a.ending == w.exit.declaration.issued.name && !a.position.isEmpty),
  fact extraSource "Es handelt sich um notwendig gewordene Mehrkosten dieses Abwicklungsvorgangs"
    a.necessaryExtraCostOfTheCloseout,
  a.cost.checked "Tatsächliche Mehrkosten in Eurocent" [extraSource] (fun cents => .check "Mehrkosten sind positiv" (0 < cents))]

end GermanLegalLean.BGB.GuestSchoolCloseout
