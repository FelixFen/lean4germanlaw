import GermanLegalLean.Statutes.BGB.DirectionPerformance

namespace GermanLegalLean.BGB.DirectionEvents

open DocumentaryDirections DirectionPerformance
open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)
open LeaseNoticeEvidence (Access)

abbrev refusedAcceptanceSource := "bgb.789.1.notice-of-refusal-to-accept-before-performance-time"
abbrev refusedPerformanceSource := "bgb.789.1.notice-of-refusal-to-perform"
abbrev cannotAssertSource := "bgb.789.2.notice-if-the-recipient-cannot-assert-the-direction"
abbrev willNotAssertSource := "bgb.789.2.notice-if-the-recipient-will-not-assert-the-direction"
abbrev revokeSource := "bgb.790.1.revocation-to-drawee-before-effective-acceptance-or-performance"
abbrev breachSource := "bgb.790.2.revocation-remains-possible-despite-duty-to-recipient"
abbrev deathSource := "bgb.791.1.death-of-participant-does-not-extinguish-direction"
abbrev incapacitySource := "bgb.791.1.subsequent-incapacity-of-participant-does-not-extinguish-direction"

structure Trigger where
  key : Key
  concernedActor : String
  occurrence : Occurrence
  legallyThisTriggerForThisDocument : Evidence := .unknown
  afterDeliveryIfAtSameTime : Evidence := .unknown
  deriving Repr

def Trigger.bound (t : Trigger) (d : Direction) (actor : String) (asOf : Tick) (source : String) : Guard :=
  if t.key != d.key || t.concernedActor != actor then
    gap source "Relevantes Ereignis der genau bezeichneten Partei für diese Anweisungsurkunde"
  else .all [
    d.deliveredWithAuthority asOf source,
    t.occurrence.observed asOf "Belegtes Ereignis bei dieser konkreten Anweisung" [source],
    followedBy d.delivered.physicallyGiven t.occurrence t.afterDeliveryIfAtSameTime source,
    fact source "Das bestimmte Ereignis erfüllt gerade den bezeichneten gesetzlichen Anzeigegrund"
      t.legallyThisTriggerForThisDocument]

inductive ReportCause where
  | refusalToAccept (trigger : Trigger) (performanceDue : Datum Tick) (precedesIfSameTime : Evidence)
  | refusalToPerform (trigger : Trigger)
  | cannotAssert (trigger : Trigger)
  | willNotAssert (trigger : Trigger)
  deriving Repr

def ReportCause.trigger : ReportCause → Trigger
  | .refusalToAccept event .. | .refusalToPerform event | .cannotAssert event | .willNotAssert event => event

def ReportCause.source : ReportCause → String
  | .refusalToAccept .. => refusedAcceptanceSource
  | .refusalToPerform _ => refusedPerformanceSource
  | .cannotAssert _ => cannotAssertSource
  | .willNotAssert _ => willNotAssertSource

def ReportCause.noticeObligation (c : ReportCause) (d : Direction) (asOf : Tick) : Guard :=
  let src := c.source
  match c with
  | .refusalToAccept t legalDue sameTime => .all [
    t.bound d d.key.drawee asOf src,
    legalDue.checked "Für diese Anweisung rechtlich bestimmte Leistungszeit" [src] (fun due =>
      if due == t.occurrence.atTime then
        fact src "Annahmeverweigerung liegt innerhalb derselben Zeitmarke noch vor der Leistungszeit" sameTime
      else .check "Zeitpunkt der Annahmeverweigerung liegt vor dem Eintritt der Leistungszeit" (t.occurrence.atTime < due))]
  | .refusalToPerform t => t.bound d d.key.drawee asOf src
  | .cannotAssert t | .willNotAssert t => t.bound d d.key.beneficiary asOf src

structure Communication where
  key : Key
  actor : String
  counterpart : String
  issued : Occurrence
  legallyAssignedMessage : Evidence := .unknown
  received : Option Access := none
  deriving Repr

private def Access.issuedAt? (a : Access) (declaration counterpart : String) : Option Tick :=
  match a with
  | .assessed reception => some reception.stamp.madeAt
  | .fromReceipt file => (file.toStamp? declaration counterpart).map (·.madeAt)

def Communication.arrival (m : Communication) (asOf : Tick) (source : String) : Guard × Option Tick :=
  let (access, arrival) := Access.recorded m.received m.issued.name m.counterpart asOf source
  let timing := match arrival,m.received.bind (fun doc => Access.issuedAt? doc m.issued.name m.counterpart) with
    | some time, some issued =>
      if access.established && issued != m.issued.atTime then
        fact source "Die Abgabezeit und der Zugangsbeleg derselben Erklärung widersprechen sich" .disputed
      else .check "Die bezeichnete Erklärung wurde spätestens beim festgestellten Zugang abgegeben" (m.issued.atTime ≤ time)
    | _,_ => gap source "Rechtlich zugeordneter Zugang der konkreten Erklärung"
  let g := Guard.all [
    m.issued.observed asOf "Tatsächlich abgegebene Erklärung des bezeichneten Erklärenden" [source],
    fact source "Die Erklärung äußert rechtlich genau die bezeichnete Anzeige oder den Widerruf" m.legallyAssignedMessage,
    access, timing]
  (g, if g.established then arrival else none)

structure Notice where
  message : Communication
  reasonEvent : String
  promptlyGivenUnderTheLegalAssessment : Evidence := .unknown
  triggerPrecedesArrivalIfAtSameTime : Evidence := .unknown
  triggerPrecedesIssuanceIfAtSameTime : Evidence := .unknown
  deriving Repr

def Notice.dischargesDuty (n : Notice) (c : ReportCause) (d : Direction) (asOf : Tick) : Guard :=
  let src := c.source
  if n.message.key != d.key || n.message.actor != d.key.beneficiary || n.message.counterpart != d.key.issuer ||
     n.reasonEvent != c.trigger.occurrence.name then
    gap src "Anzeige des Anweisungsempfängers gegenüber dem richtigen Anweisenden für genau diesen Anzeigegrund"
  else
    let (receipt, whenArrived) := n.message.arrival asOf src
    .all [c.noticeObligation d asOf,receipt,
      followedBy c.trigger.occurrence n.message.issued n.triggerPrecedesIssuanceIfAtSameTime src,
      match whenArrived with
      | some time => followedBy c.trigger.occurrence ⟨n.message.issued.name,time,.yes⟩
          n.triggerPrecedesArrivalIfAtSameTime src
      | none => gap src "Für die Anzeigepflicht maßgeblicher Zugang beim Anweisenden",
      fact src "Die Anzeige ging in der maßgeblichen Sachlage unverzüglich zu"
        n.promptlyGivenUnderTheLegalAssessment]

structure BindingHistory where
  acceptances : Record Acceptance := {}
  performances : Record ActualPerformance := {}
  acceptanceAlreadyBindingIfAtSameTime : Evidence := .unknown
  performanceAlreadyEffectiveIfAtSameTime : Evidence := .unknown
  performanceEffectiveForTheExaminedScope : Evidence := .unknown

private def alreadyAt (time : Tick) (candidate : Option Tick) (sameTime : Evidence) (source : String) : Guard :=
  match candidate with
  | some earlier =>
    if earlier == time then
      fact source "Die Annahme oder Leistung war bei Zugang in derselben Zeitmarke bereits rechtlich wirksam" sameTime
    else .check "Der bindende Vorgang liegt vor Zugang der Erklärung" (earlier < time)
  | none => gap source "Maßgeblicher Zeitpunkt der wirksamen Annahme oder Leistung"

def BindingHistory.priorAcceptance (h : BindingHistory) (d : Direction) (asOf cutoff : Tick)
    (source : String) : Guard :=
  h.acceptances.guard "Bei Zugang schon bindende Annahme der Anweisung gegenüber dem Empfänger" [source] (fun a =>
    let (status,date) := a.effective d asOf
    .all [status,alreadyAt cutoff date h.acceptanceAlreadyBindingIfAtSameTime source])

def BindingHistory.priorPerformance (h : BindingHistory) (d : Direction) (asOf cutoff : Tick)
    (source : String) : Guard :=
  h.performances.guard "Bei Zugang schon gesetzlich bewirkte Leistung aus genau der Anweisung" [source] (fun p =>
    .all [p.qualified d asOf source,
      fact source "Die bewirkte Leistung betrifft den gesamten hier rechtlich geprüften Umfang der Anweisung"
        h.performanceEffectiveForTheExaminedScope,
      alreadyAt cutoff (some p.performed.atTime) h.performanceAlreadyEffectiveIfAtSameTime source])

private def directionDocumentPrepared (d : Direction) (asOf : Tick) (src : String) : Guard := .all [
  .check "Aussteller, Angewiesener, Empfänger und Originalurkunde sind bestimmt" d.key.identified,
  d.property.qualifies src,
  d.documentMade.observed asOf "Die konkret bezeichnete Anweisung ist ausgefertigt" [src],
  fact src "Die bezeichnete Urkunde ist dem Anweisenden rechtlich zugeordnet" d.signedOrOtherwiseEstablishedAsIssuersUrkunde,
  fact src "Die Urkunde enthält die rechtlich einschlägige Anweisung für genau diese Parteien" d.containsAuthenticDirectionForTheseParties,
  fact src "Der geprüfte Rechtsstand ist für diese Anweisung anwendbar" d.versionAppliesToThisRelationship]

def Communication.revokes (r : Communication) (d : Direction) (h : BindingHistory) (asOf : Tick) :
    Guard × Option Tick :=
  if r.key != d.key || r.actor != d.key.issuer || r.counterpart != d.key.drawee then
    (gap revokeSource "Widerruf des Anweisenden gegenüber dem konkret Angewiesenen",none)
  else
    let (receipt,time) := r.arrival asOf revokeSource
    let status := Guard.all [receipt,
      match time with
      | some cutoff => .all [
        directionDocumentPrepared d cutoff revokeSource,
        .deny (h.priorAcceptance d asOf cutoff revokeSource),
        .deny (h.priorPerformance d asOf cutoff revokeSource)]
      | none => gap revokeSource "Der rechtlich maßgebliche Widerrufszeitpunkt ist offen"]
    (status, if status.established then time else none)

structure RevocationCase where
  revocation : Communication
  historyWhenRevoked : BindingHistory

def RevocationCase.appliesBy (r : RevocationCase) (d : Direction) (asOf : Tick) : Guard :=
  (r.revocation.revokes d r.historyWhenRevoked asOf).1

def notRevokedBy (history : Record RevocationCase) (d : Direction) (asOf : Tick) : Guard :=
  .deny (history.guard "Bis zum konkreten Beurteilungszeitpunkt wirksamer Widerruf derselben Anweisung"
    [revokeSource] (·.appliesBy d asOf))

def operativeAuthority (d : Direction) (history : Record RevocationCase) (asOf : Tick) : Guard :=
  .all [d.recipientAuthority asOf,notRevokedBy history d asOf]

def operativeAcceptance (a : Acceptance) (d : Direction) (history : Record RevocationCase) (asOf : Tick) : Guard :=
  .all [a.dutyToRecipient d asOf,notRevokedBy history d asOf]

structure RecipientDuty where
  key : Key
  protectedRecipient : String
  revocationDeclaration : String
  revokedAgainstOwedDuty : Evidence := .unknown
  deriving Repr

def RecipientDuty.revocationDespiteBreach (u : RecipientDuty) (d : Direction) (r : Communication)
    (h : BindingHistory) (asOf : Tick) : Guard :=
  if u.key != d.key || u.protectedRecipient != d.key.beneficiary || u.revocationDeclaration != r.issued.name then
    gap breachSource "Verpflichtungsverhältnis des Anweisenden zum konkreten Anweisungsempfänger bei demselben Widerruf"
  else .all [
    (r.revokes d h asOf).1,
    fact breachSource "Der belegt wirksame Widerruf verstößt gegen eine gesonderte Pflicht zum Anweisungsempfänger"
      u.revokedAgainstOwedDuty]

inductive ParticipantRole where
  | issuer | drawee | beneficiary
  deriving Repr

def ParticipantRole.party (r : ParticipantRole) (k : Key) : String := match r with
  | .issuer => k.issuer
  | .drawee => k.drawee
  | .beneficiary => k.beneficiary

inductive LifeChange where
  | death | lacksCapacityFromNow
  deriving Repr

def LifeChange.source : LifeChange → String
  | .death => deathSource
  | .lacksCapacityFromNow => incapacitySource

structure Dispatch where
  key : Key
  issued : Occurrence
  legallyReleasedDeclarationBeforeDelivery : Evidence := .unknown
  preparedBeforeIssueAtSameTime : Evidence := .unknown
  issuePrecedesChangeAtSameTime : Evidence := .unknown
  deriving Repr

def Dispatch.precedesChange (q : Dispatch) (d : Direction) (change : Occurrence) (asOf : Tick) (source : String) : Guard :=
  if q.key != d.key then gap source "Belegte Abgabe derselben bereits ausgefertigten Anweisung"
  else .all [
    directionDocumentPrepared d asOf source,
    q.issued.observed asOf "Tatsächliche rechtliche Abgabe der bezeichneten Anweisung vor späterer Aushändigung" [source],
    followedBy d.documentMade q.issued q.preparedBeforeIssueAtSameTime source,
    followedBy q.issued change q.issuePrecedesChangeAtSameTime source,
    fact source "Die Urkunde wurde vor der Aushändigung mit der gesetzlich erheblichen Abgabe in den Verkehr gegeben"
      q.legallyReleasedDeclarationBeforeDelivery]

structure ParticipantEvent where
  key : Key
  party : String
  role : ParticipantRole
  change : LifeChange
  occurred : Occurrence
  legallyDeathOrNewIncapacity : Evidence := .unknown
  afterDeliveryAtSameTime : Evidence := .unknown
  dispatchBeforeDelivery : Option Dispatch := none
  deriving Repr

def ParticipantEvent.noExtinctionOnThisGround (e : ParticipantEvent) (d : Direction) (asOf : Tick) : Guard :=
  let src := e.change.source
  if e.key != d.key || e.party != e.role.party d.key then
    gap src "Tod oder späterer Eintritt der Geschäftsunfähigkeit bei einer tatsächlich beteiligten Person"
  else
    let afterDelivery := Guard.all [d.deliveredWithAuthority asOf src,
      followedBy d.delivered.physicallyGiven e.occurred e.afterDeliveryAtSameTime src]
    let afterDispatch := match e.dispatchBeforeDelivery with
      | some submitted => submitted.precedesChange d e.occurred asOf src
      | none => gap src "Falls das Ereignis vor Aushändigung lag, ist die etwaige vorherige rechtliche Abgabe festzustellen"
    .all [.check "Ausfertigung der Anweisung liegt spätestens beim persönlichen Ereignis vor"
        (d.documentMade.atTime ≤ e.occurred.atTime), .any [afterDelivery,afterDispatch],
    e.occurred.observed asOf "Tod oder Eintritt der Geschäftsunfähigkeit in der konkreten beteiligten Rolle" [src],
    fact src "Der bezeichnete Tod oder erst später eintretende Geschäftsunfähigkeit ist rechtlich festgestellt"
      e.legallyDeathOrNewIncapacity]

end GermanLegalLean.BGB.DirectionEvents
