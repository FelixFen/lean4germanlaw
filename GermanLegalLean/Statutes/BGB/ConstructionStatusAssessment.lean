import GermanLegalLean.Statutes.BGB.ConstructionMortgageClaim

namespace GermanLegalLean.BGB.ConstructionStatusAssessment

open AvoidanceGrounds (Moment Observation)
open ConstructionMortgageClaim (ConstructionBasis)
open Obligations (Datum)
open ServiceContractDuration (dates earlier)
open WorkAcceptance (Scope Key)
open WorkContracts (Review fact gap)

abbrev cooperationSource := "bgb.650g.1.1.joint-status-after-refusal-with-defects"
abbrev jointDateSource := "bgb.650g.1.2.joint-assessment-should-be-dated"
abbrev jointSignSource := "bgb.650g.1.2.both-parties-sign-joint-assessment"
abbrev unilateralSource := "bgb.650g.2.1.unilateral-after-qualified-nonattendance"
abbrev excuseSource := "bgb.650g.2.2.excused-and-promptly-reported-absence"
abbrev unaryFormSource := "bgb.650g.2.3.date-and-sign-unilateral-assessment"
abbrev copySource := "bgb.650g.2.3.send-copy-of-unilateral-assessment"
abbrev lateDefectSource := "bgb.650g.3.1.omitted-obvious-defect-presumed-later"
abbrev buyerFaultSource := "bgb.650g.3.1.customer-responsibility-presumed"
abbrev impossibleCauseSource := "bgb.650g.3.2.nature-of-defect-excludes-customer-cause"

structure RefusalOfAcceptance where
  key : Key
  id : String
  customer : String
  contractor : String
  received : Observation
  statedDefects : List String
  legallyRefusesAcceptanceWithThoseDefects : Evidence := .unknown
  deriving Repr

def RefusalOfAcceptance.qualified (a : RefusalOfAcceptance) (s : Scope) (b : ConstructionBasis) : Guard := .all [
  b.applies s.context,s.bound a.key cooperationSource,
  .check "Besteller und Unternehmer sind der konkret bezeichneten Abnahmeverweigerung zugeordnet"
    (!a.id.isEmpty && a.customer == s.context.ref.customer && a.contractor == s.context.ref.contractor),
  a.received.seen s.context.asOf "Abnahmeverweigerung ging mit Mängelangaben zu" [cooperationSource],
  s.context.onOrAfterConclusion a.received cooperationSource,
  .check "Mindestens ein Mangel wurde zur Verweigerung bezeichnet" (a.statedDefects.any (fun item => !item.isEmpty)),
  fact cooperationSource "Erklärung verweigert die Abnahme gerade mit den bezeichneten Mängelangaben"
    a.legallyRefusesAcceptanceWithThoseDefects]

structure Request where
  key : Key
  id : String
  refusal : String
  received : Observation
  contractorRequiresJointAssessment : Evidence := .unknown
  deriving Repr

def Request.cooperationOwed (q : Request) (a : RefusalOfAcceptance) (s : Scope) (b : ConstructionBasis) : Guard := .all [
  a.qualified s b,s.bound q.key cooperationSource,
  .check "Verlangen zur Zustandsfeststellung ist der konkreten Abnahmeverweigerung zugeordnet"
    (!q.id.isEmpty && q.refusal == a.id),
  q.received.seen s.context.asOf "Mitwirkungsverlangen des Unternehmers ist dem Besteller zugegangen" [cooperationSource],
  dates a.received q.received Moment.noLaterThan cooperationSource
    "Das Verlangen betrifft die bereits zugeordnete Abnahmeverweigerung",
  fact cooperationSource "Unternehmer hat gerade die gemeinsame Zustandsfeststellung des Werks verlangt"
    q.contractorRequiresJointAssessment]

inductive AppointmentBasis where
  | agreed (confirmed : Evidence)
  | setByContractor (announcement : Observation) (legallyAnnouncedToCustomer reasonable : Evidence)
  | unknown | disputed
  deriving Repr

structure Appointment where
  key : Key
  request : String
  id : String
  atTime : Observation
  basis : AppointmentBasis
  actuallyForJointStatus : Evidence := .unknown
  deriving Repr

def Appointment.qualified (t : Appointment) (q : Request) (s : Scope) : Guard := .all [
  s.bound t.key unilateralSource,
  .check "Termin dient dem bezeichneten Mitwirkungsverlangen" (!t.id.isEmpty && t.request == q.id),
  t.atTime.seen s.context.asOf "Der bezeichnete Zustandsfeststellungstermin ist erreicht" [unilateralSource],
  dates q.received t.atTime earlier unilateralSource "Gemeinsamer Termin liegt nach dem zugeordneten Verlangen",
  fact unilateralSource "Termin dient der gemeinsamen Zustandsfeststellung dieses Werks" t.actuallyForJointStatus,
  match t.basis with
  | .agreed e => fact unilateralSource "Beide Beteiligten haben diesen Termin vereinbart" e
  | .setByContractor notice valid reasonable => .all [
      notice.seen s.context.asOf "Terminbestimmung des Unternehmers ist dem Besteller zugegangen" [unilateralSource],
      dates q.received notice Moment.noLaterThan unilateralSource "Mitteilung des Termins gehört zum geltend gemachten Verlangen",
      dates notice t.atTime earlier unilateralSource "Rechtlich zugeordneter Zugang liegt vor dem Termin",
      fact unilateralSource "Terminbestimmung und Zugang sind dem Unternehmer und dem Besteller rechtlich zugeordnet" valid,
      fact unilateralSource "Der Unternehmer bestimmte den Termin innerhalb angemessener Frist" reasonable]
  | .unknown => gap unilateralSource "Vereinbarung oder angemessene Bestimmung des Termins ist geklärt"
  | .disputed => fact unilateralSource "Qualifikation des Termins ist streitig" .disputed]

structure AbsenceReason where
  appointment : String
  id : String
  customerCausedAbsence : Evidence := .unknown
  actuallyPreventedAttendance : Evidence := .unknown
  reportedToContractor : Observation := .unknown
  timelyNoticeOfSameReason : Evidence := .unknown
  deriving Repr

def AbsenceReason.excuses (e : AbsenceReason) (t : Appointment) (s : Scope) : Guard :=
  if e.appointment != t.id || e.id.isEmpty then gap excuseSource "Entschuldigung betrifft genau diesen Termin"
  else .all [
    .deny (fact excuseSource "Besteller hat den Verhinderungsumstand zu vertreten" e.customerCausedAbsence),
    fact excuseSource "Das Fernbleiben beruht auf diesem Umstand" e.actuallyPreventedAttendance,
    e.reportedToContractor.seen s.context.asOf "Der Besteller teilte den Umstand dem Unternehmer mit" [excuseSource],
    fact excuseSource "Gerade dieser Umstand wurde ohne schuldhaftes Zögern mitgeteilt" e.timelyNoticeOfSameReason]

inductive AbsenceFile where
  | examined (reason : AbsenceReason) (noFurtherGround : Evidence)
  | noExcuseAfterReview (closed : Evidence)
  | unknown | disputed
  deriving Repr

def AbsenceFile.excused (f : AbsenceFile) (t : Appointment) (s : Scope) : Guard :=
  let label := "Weiterer nicht zu vertretender und unverzüglich mitgeteilter Grund des Fernbleibens"
  match f with
  | .examined cause closed => .any [cause.excuses t s,fact excuseSource label (absentEvidence closed)]
  | .noExcuseAfterReview closed => fact excuseSource label (absentEvidence closed)
  | .unknown => gap excuseSource label
  | .disputed => fact excuseSource label .disputed

structure Nonattendance where
  appointment : Appointment
  customerWasAbsent : Evidence := .unknown
  reasons : AbsenceFile
  deriving Repr

def Nonattendance.qualified (m : Nonattendance) (q : Request) (a : RefusalOfAcceptance) (s : Scope)
    (b : ConstructionBasis) : Guard := .all [
  q.cooperationOwed a s b,m.appointment.qualified q s,
  fact unilateralSource "Besteller blieb dem bezeichneten Termin fern" m.customerWasAbsent]

def Nonattendance.unilateralAllowed (m : Nonattendance) (q : Request) (a : RefusalOfAcceptance) (s : Scope)
    (b : ConstructionBasis) : Guard := .all [
  m.qualified q a s b,.deny (m.reasons.excused m.appointment s)]

structure StatusDocument where
  key : Key
  request : String
  id : String
  prepared : Observation
  dated : Datum Deadlines.Date := .unknown
  contractorSignature : Evidence := .unknown
  customerSignature : Evidence := .unknown
  recordedDefects : List String := []
  defectsInventoryCompleteForThisDocument : Evidence := .unknown
  deriving Repr

def StatusDocument.bound (p : StatusDocument) (q : Request) (s : Scope) (source : String) : Guard := .all [
  s.bound p.key source,.check "Zustandsfeststellung erfasst das Werk des bezeichneten Mitwirkungsverlangens"
    (p.request == q.id && !p.id.isEmpty),
  p.prepared.seen s.context.asOf "Zustandsfeststellung ist tatsächlich angefertigt" [source],
  dates q.received p.prepared Moment.noLaterThan source "Zustandsfeststellung gehört zum geltend gemachten Verlangen"]

def StatusDocument.dateConfirmed (p : StatusDocument) (source : String) : Guard :=
  p.dated.checked "Tagesangabe der Anfertigung" [source] fun day =>
    match p.prepared.when? with
    | some made => .check "Tagesangabe entspricht der tatsächlichen Anfertigung" (compare day made.day == .eq)
    | none => gap source "Tagesangabe ist dem beobachteten Zeitpunkt der Anfertigung zugeordnet"

def StatusDocument.bothSign (p : StatusDocument) : Guard := .all [
  fact jointSignSource "Unternehmer hat die gemeinsame Zustandsfeststellung unterschrieben" p.contractorSignature,
  fact jointSignSource "Besteller hat dieselbe gemeinsame Zustandsfeststellung unterschrieben" p.customerSignature]

def StatusDocument.unilateralForm (p : StatusDocument) : Guard := .all [
  p.dateConfirmed unaryFormSource,
  fact unaryFormSource "Unternehmer hat die einseitige Zustandsfeststellung unterschrieben" p.contractorSignature]

inductive Assessment where
  | joint (jointlyPrepared : Evidence)
  | unilateral (nonattendance : Nonattendance)
  deriving Repr

def Assessment.effective (mode : Assessment) (p : StatusDocument) (q : Request) (a : RefusalOfAcceptance)
    (s : Scope) (b : ConstructionBasis) : Guard :=
  match mode with
  | .joint same => .all [q.cooperationOwed a s b,p.bound q s jointSignSource,p.bothSign,
      fact cooperationSource "Dieselbe Zustandsfeststellung ist gemeinsam angefertigt worden" same]
  | .unilateral absence => .all [
      absence.unilateralAllowed q a s b,p.bound q s unaryFormSource,p.unilateralForm,
      dates absence.appointment.atTime p.prepared Moment.noLaterThan unilateralSource
        "Die Zustandsfeststellung ist frühestens beim ausgebliebenen Termin angefertigt"]

structure CopyDelivery where
  key : Key
  document : String
  received : Observation
  madeAvailableToCustomer : Evidence := .unknown
  deriving Repr

def CopyDelivery.provided (c : CopyDelivery) (a : Nonattendance) (p : StatusDocument) (q : Request)
    (f : RefusalOfAcceptance) (s : Scope) (b : ConstructionBasis) : Guard := .all [
  (Assessment.unilateral a).effective p q f s b,s.bound c.key copySource,
  .check "Zur Verfügung gestellte Abschrift betrifft das konkret einseitig angefertigte Dokument" (c.document == p.id),
  c.received.seen s.context.asOf "Abschrift wurde dem Besteller zur Verfügung gestellt" [copySource],
  dates p.prepared c.received Moment.noLaterThan copySource "Abschrift der angefertigten Zustandsfeststellung",
  fact copySource "Abschrift ist genau dieser Zustandsfeststellung zugeordnet" c.madeAvailableToCustomer]

def Assessment.usableForPresumption (mode : Assessment) (p : StatusDocument) (q : Request)
    (a : RefusalOfAcceptance) (s : Scope) (b : ConstructionBasis) (copy : Option CopyDelivery) : Guard :=
  match mode with
  | .joint _ => mode.effective p q a s b
  | .unilateral missed =>
    match copy with
    | some delivered => delivered.provided missed p q a s b
    | none => .all [mode.effective p q a s b,
        gap copySource "Die Abschrift der einseitigen Zustandsfeststellung ist dem Besteller nachweislich zur Verfügung gestellt"]

structure OmittedDefect where
  key : Key
  document : String
  id : String
  workSuppliedToCustomer : Observation
  actuallySuppliedToCustomer : Evidence := .unknown
  obvious : Evidence := .unknown
  natureRulesOutCustomerCause : Evidence := .unknown
  contraryProofOnTime : Evidence := .unknown
  contraryProofOnResponsibility : Evidence := .unknown
  deriving Repr

def OmittedDefect.basic (e : OmittedDefect) (p : StatusDocument) (s : Scope) : Guard := .all [
  s.bound e.key lateDefectSource,
  .check "Der bezeichnete Mangel gehört zum selben Werk und Dokument" (e.document == p.id && !e.id.isEmpty),
  e.workSuppliedToCustomer.seen s.context.asOf "Werk ist dem Besteller verschafft worden" [lateDefectSource],
  s.context.onOrAfterConclusion e.workSuppliedToCustomer lateDefectSource,
  fact lateDefectSource "Das bezeichnete Werk wurde dem Besteller rechtlich verschafft" e.actuallySuppliedToCustomer,
  fact lateDefectSource "Der konkret bezeichnete Mangel ist im gesetzlichen Sinn offenkundig" e.obvious,
  fact lateDefectSource "Die Mängelangaben der Zustandsfeststellung zu diesem Mangel sind geprüft"
    p.defectsInventoryCompleteForThisDocument,
  .check "Der bezeichnete offenkundige Mangel ist in der Zustandsfeststellung nicht angegeben"
    (!p.recordedDefects.contains e.id)]

def OmittedDefect.exception (e : OmittedDefect) (p : StatusDocument) (s : Scope) : Guard := .all [
  e.basic p s,fact impossibleCauseSource "Der Besteller kann den Mangel nach seiner Art nicht verursacht haben"
    e.natureRulesOutCustomerCause]

def OmittedDefect.presumed (e : OmittedDefect) (mode : Assessment) (p : StatusDocument) (q : Request)
    (a : RefusalOfAcceptance) (s : Scope) (b : ConstructionBasis) (attribution : Bool)
    (copy : Option CopyDelivery := none) : Guard := .all [
  mode.usableForPresumption p q a s b copy,e.basic p s,.deny (e.exception p s),
  .deny (if attribution then fact buyerFaultSource "Belegter Gegenbeweis zur Verantwortlichkeit" e.contraryProofOnResponsibility
    else fact lateDefectSource "Belegter Gegenbeweis zum Entstehungszeitpunkt" e.contraryProofOnTime)]

end GermanLegalLean.BGB.ConstructionStatusAssessment
