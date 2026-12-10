import GermanLegalLean.Statutes.BGB.PartnershipRegistration

namespace GermanLegalLean.BGB.PartnershipStatusChange

open PartnershipFormationAndSeat
open PartnershipRegistration (Disclosure Filing)
open PaidBusinessManagement (fact gap ordered chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Time (PlainDate)

abbrev filingSource := "bgb.707c.1.1.exclusive-filing-at-origin-register"
abbrev markerSource := "bgb.707c.2.1.origin-enters-future-legal-form"
abbrev warningSource := "bgb.707c.2.2.conditional-warning-on-different-days"
abbrev effectSource := "bgb.707c.2.2.marker-effective-at-destination-entry"
abbrev handoverSource := "bgb.707c.2.3.ex-officio-transfer-to-competent-court"
abbrev postingSource := "bgb.707c.2.4.origin-posts-actual-destination-entry-day"
abbrev rejectionDeleteSource := "bgb.707c.2.5.marker-deletion-after-final-rejection"
abbrev withdrawalDeleteSource := "bgb.707c.2.5.marker-deletion-after-withdrawal"
abbrev incomingFilingSource := "bgb.707c.3.1.1.incoming-filing-through-previous-register"
abbrev incomingMarkerSource := "bgb.707c.3.1.2.incoming-status-change-marker"
abbrev incomingHandoverSource := "bgb.707c.3.1.3.incoming-file-transfer"
abbrev incomingDetailsSource := "bgb.707c.3.2.disclosures-remain-applicable"
abbrev originDetailsSource := "bgb.707c.4.1.new-entry-identifies-old-register-record"
abbrev completionNoticeSource := "bgb.707c.4.2.notify-origin-of-entry-day-and-number"
abbrev rejectionNoticeSource := "bgb.707c.4.3.notify-origin-of-final-rejection"

private def selected (d : Datum (Option α)) (source text : String) (qualifies : α → Guard) : Guard :=
  d.checked text [source] fun item => item.elim .bottom qualifies

inductive Form where
  | civil | openCommercial | limitedCommercial | professional | unsupported | unknown | disputed
  deriving BEq, Repr

def Form.atRegister (form : Form) (register : Register) (source : String) : Guard :=
  match form with
  | .civil => .check "Diese Rechtsform gehört im geprüften Verfahren zum Gesellschaftsregister" (register == .society)
  | .openCommercial | .limitedCommercial => .check "Diese Rechtsform gehört im geprüften Verfahren zum Handelsregister" (register == .commercial)
  | .professional => .check "Diese Rechtsform gehört im geprüften Verfahren zum Partnerschaftsregister" (register == .partnership)
  | .unsupported => gap source "Für diese weitere Rechtsform ist das zuständige Register im Modell offen"
  | .unknown => gap source "Rechtsform der rechtsfähigen Personengesellschaft ist bestimmt"
  | .disputed => fact source "Rechtsform der beteiligten Gesellschaft ist streitig" .disputed

structure Office where
  register : Register
  court : String
  deriving BEq, Repr

structure Key where
  company : Ref
  application : String
  origin : Office
  previousNumber : String
  destination : Office
  continuingForm : Form
  deriving BEq, Repr

structure Matter where
  company : Company
  filing : Filing
  old : Registration
  previousForm : Form
  destination : Office
  continuingForm : Form
  continuationOfSameLegalPerson : Evidence := .unknown
  lawfulFilingByAuthorizedApplicants : Evidence := .unknown
  registeredBeforeFilingAtSharedTime : Evidence := .unknown
  /-- § 107 Abs. 3 HGB, gegebenenfalls über § 161 Abs. 2. -/
  noContinuingTradeWithinSection1Abs2 : Evidence := .unknown
  partnershipProfessionalEligibility : Evidence := .unknown
  noContinuingTradeWhenOriginExamined : Evidence := .unknown
  deriving Repr

def Matter.key (m : Matter) : Key :=
  ⟨m.company.formation.ref, m.filing.identity, ⟨m.old.register, m.old.court⟩,
    m.old.number, m.destination, m.continuingForm⟩

def Matter.asOf (m : Matter) : Tick := m.company.formation.asOf

def Matter.originatingRegistration (m : Matter) (time : Tick) (source : String) : Guard :=
  m.old.activeAt m.company.formation m.key.origin.register time source

def Matter.hasStatusChangeScope (m : Matter) : Guard := .all [
  m.previousForm.atRegister m.old.register filingSource,
  m.continuingForm.atRegister m.destination.register filingSource,
  .check "Der Vorgang betrifft eine andere Rechtsform und eine andere Registerart"
    (m.previousForm != m.continuingForm && m.old.register != m.destination.register),
  fact filingSource "Die Gesellschaft wird unter anderer Rechtsform identitätswahrend fortgesetzt"
    m.continuationOfSameLegalPerson]

def Matter.filedAtOrigin (m : Matter) : Guard := .all [m.hasStatusChangeScope,
  m.filing.receivedAt m.company filingSource fun receipt => .all [
    m.originatingRegistration receipt.atTime filingSource,
    .check "Die Anmeldung ging beim Gericht ein, das das bisherige Register dieser Gesellschaft führt"
      (m.filing.court == m.old.court),
    ordered filingSource "Die Gesellschaft war vor Eingang dieser Anmeldung im bisherigen Register eingetragen"
      m.old.entered receipt m.registeredBeforeFilingAtSharedTime,
    fact filingSource "Anmeldung wurde in der maßgeblichen Form durch die für diesen Vorgang legitimierten Personen bewirkt"
      m.lawfulFilingByAuthorizedApplicants]]

def Matter.incomingToSociety (m : Matter) (source : String) : Guard := .all [m.hasStatusChangeScope,
  .check "Bisher Handels- oder Partnerschaftsregister und vorgesehenes Gesellschaftsregister"
    (m.continuingForm == .civil && (m.old.register == .commercial || m.old.register == .partnership)),
  m.originatingRegistration m.filing.atTime source]

def Matter.permitContinuationAcrossCommerce (m : Matter) : Guard :=
  if m.destination.register == .partnership ||
      (m.destination.register == .society && m.old.register != .society) then
    fact markerSource "Der konkreten Fortsetzung als GbR oder Partnerschaft steht kein Handelsgewerbe nach § 1 Abs. 2 HGB entgegen"
      m.noContinuingTradeWithinSection1Abs2
  else .top

def Matter.originCommerceGate (m : Matter) : Guard :=
  if m.old.register == .commercial && m.destination.register == .society then
    fact markerSource "Das abgebende Handelsregister hat für die beanspruchte Fortsetzung als GbR geprüft, dass § 1 Abs. 2 HGB bei seiner Entscheidung nicht entgegensteht"
      m.noContinuingTradeWhenOriginExamined
  else .top

def Matter.targetProfessionCompatible (m : Matter) : Guard :=
  if m.continuingForm == .professional then
    fact effectSource "Am konkret beurteilten Ziel erfüllen die natürlichen Partner und ihre gemeinsamen Freien Berufe die berufsrechtlichen Voraussetzungen der Partnerschaft"
      m.partnershipProfessionalEligibility
  else .top

/-- Akten- und Gerichtsschlüssel bleiben auch bei demselben Gericht mit zwei Registern getrennt. -/
structure Stage where
  key : Key
  performedBy : Office
  act : Occurrence
  legallyDone : Evidence := .unknown
  deriving Repr

def Stage.confirmed (s : Stage) (m : Matter) (office : Office) (source label : String) : Guard := .all [
  .check "Vorgang gehört zu derselben Anmeldung, demselben Registerblatt und genau der zuständigen Registerabteilung"
    (s.key == m.key && s.performedBy == office && !office.court.isEmpty && !s.act.name.isEmpty),
  s.act.observed m.asOf label [source],
  fact source (label ++ " ist für diesen Vorgang rechtlich verifiziert") s.legallyDone]

structure DatedAct where
  occurrence : String
  time : Tick
  calendarDay : PlainDate
  dayConfirmedForActualRegisterEvent : Evidence := .unknown
  deriving Repr

def DatedAct.confirmed (d : DatedAct) (action : Occurrence) (source : String) : Guard := .all [
  .check "Kalendertag gehört gerade zu dieser tatsächlichen Registereintragung und Zeitmarke"
    (d.occurrence == action.name && d.time == action.atTime),
  fact source "Rechtlich maßgeblicher Kalendertag dieser Eintragung ist festgestellt" d.dayConfirmedForActualRegisterEvent]

structure Marker where
  stage : Stage
  futureForm : Form
  day : Datum DatedAct := .unknown
  warningOfEffectOnlyUponDestinationEntry : Evidence := .unknown
  afterFilingAtSharedTime : Evidence := .unknown
  deriving Repr

structure Handover where
  stage : Stage
  linkedMarker : String
  toOffice : Office
  legalRecipientCompetence : Evidence := .unknown
  exOfficio : Evidence := .unknown
  afterMarkerAtSharedTime : Evidence := .unknown
  deriving Repr

structure OldEntryData where
  office : Office
  formerName : String
  formerNumber : String
  matchesPreviousLegalNameAtTransfer : Evidence := .unknown
  deriving Repr

structure NewEntry where
  key : Key
  registration : Registration
  formEntered : Form
  day : Datum DatedAct := .unknown
  previousData : Datum (Option OldEntryData) := .unknown
  otherLegalEntryRequirements : Evidence := .unknown
  afterMarkerAtSharedTime : Evidence := .unknown
  afterHandoverAtSharedTime : Evidence := .unknown
  deriving Repr

def NewEntry.actual (n : NewEntry) (m : Matter) (source : String) : Guard := .all [
  m.hasStatusChangeScope,
  .check "Tatsächliche Neueintragung erfasst dieselbe Gesellschaft, Anmeldung, Zielrechtsform und Zielabteilung"
    (n.key == m.key && n.formEntered == m.continuingForm && n.registration.court == m.destination.court),
  n.registration.identified m.company.formation m.destination.register source,
  fact source "Die Eintragung entspricht den übrigen materiellen Anforderungen für diese Zielrechtsform"
    n.otherLegalEntryRequirements,
  m.permitContinuationAcrossCommerce,m.targetProfessionCompatible]

structure Rejection where
  stage : Stage
  final : Datum (Option Occurrence) := .unknown
  legallyFinalForThisSameDecision : Evidence := .unknown
  afterDecisionAtSharedTime : Evidence := .unknown
  afterFilingAtSharedTime : Evidence := .unknown
  afterHandoverAtSharedTime : Evidence := .unknown
  deriving Repr

def Rejection.finalized (r : Rejection) (m : Matter) (source : String) : Guard := .all [
  r.stage.confirmed m m.destination source "Die konkrete Zieleintragung wurde abgelehnt",
  m.filing.receivedAt m.company source fun receipt =>
    ordered source "Ablehnung betrifft eine bereits beim Ausgangsregister eingereichte Anmeldung" receipt r.stage.act r.afterFilingAtSharedTime,
  selected r.final source "Rechtskraft dieser Ablehnung" fun terminates => .all [
    terminates.observed m.asOf "Rechtskraft der konkreten Ablehnung" [source],
    if terminates.name == r.stage.act.name && terminates.atTime == r.stage.act.atTime then .top
    else ordered source "Rechtskraft folgt der konkret bezeichneten Ablehnung" r.stage.act terminates r.afterDecisionAtSharedTime,
    fact source "Genau diese Entscheidung ist für den geprüften Verfahrensstand rechtskräftig"
      r.legallyFinalForThisSameDecision]]

structure Withdrawal where
  stage : Stage
  recipientIsLegallyCompetentAtWithdrawal : Evidence := .unknown
  afterFilingAtSharedTime : Evidence := .unknown
  deriving Repr

def Withdrawal.operative (w : Withdrawal) (m : Matter) (source : String) : Guard := .all [
  .check "Die Rücknahme ist einem der beiden am Verfahren beteiligten Registergerichte zugeordnet"
    (w.stage.performedBy == m.key.origin || w.stage.performedBy == m.destination),
  w.stage.confirmed m w.stage.performedBy source "Wirksamer Eingang der Rücknahme genau dieser Anmeldung",
  fact source "Das beteiligte Gericht war für den Eingang dieser Rücknahme rechtlich zuständig" w.recipientIsLegallyCompetentAtWithdrawal,
  m.filing.receivedAt m.company source fun receipt =>
    ordered source "Die wirksame Rücknahme setzt die frühere Anmeldung voraus" receipt w.stage.act w.afterFilingAtSharedTime]

structure SameDayClosure where
  key : Key
  marker : String
  day : PlainDate
  checked : Occurrence
  legalDayHasElapsedWithoutThisDestinationEntry : Evidence := .unknown
  deriving Repr

structure Procedure where
  matter : Matter
  marker : Datum (Option Marker) := .unknown
  handover : Datum (Option Handover) := .unknown
  entered : Datum (Option NewEntry) := .unknown
  rejection : Datum (Option Rejection) := .unknown
  withdrawal : Datum (Option Withdrawal) := .unknown
  closedSourceDay : Datum (Option SameDayClosure) := .unknown
  deriving Repr

def Procedure.markerOwed (p : Procedure) : Guard := .all [p.matter.filedAtOrigin, p.matter.originCommerceGate]

def Procedure.markerRecorded (p : Procedure) (source : String := markerSource) : Guard := .all [
  p.matter.filedAtOrigin,
  selected p.marker source "Tatsächlicher Statuswechselvermerk im bisherigen Register" fun marker => .all [
    marker.stage.confirmed p.matter p.matter.key.origin source "Statuswechselvermerk wurde im bisherigen Register eingetragen",
    .check "Der eingetragene Vermerk nennt die Rechtsform der konkreten Fortsetzung" (marker.futureForm == p.matter.continuingForm),
    p.matter.originatingRegistration marker.stage.act.atTime source,
    p.matter.filing.receivedAt p.matter.company source fun receipt =>
      ordered source "Vermerk folgt der konkret zugeordneten Anmeldung" receipt marker.stage.act marker.afterFilingAtSharedTime]]

def Procedure.handoverOwed (p : Procedure) : Guard := p.markerRecorded handoverSource

def Procedure.handedOver (p : Procedure) (source : String := handoverSource) : Guard := .all [
  p.markerRecorded source,
  selected p.handover source "Aktenabgabe des Ausgangsgerichts an das Zielgericht" fun transfer => .all [
    transfer.stage.confirmed p.matter p.matter.key.origin source "Abgabe des konkret bezeichneten Verfahrens",
    .check "Abgabe führt zu genau der für das Zielregister geprüften Abteilung" (transfer.toOffice == p.matter.destination &&
      !p.matter.destination.court.isEmpty),
    fact source "Zielgericht ist für das aufnehmende Register in diesem konkreten Verfahren zuständig"
      transfer.legalRecipientCompetence,
    fact source "Die konkrete Aktenabgabe erfolgte von Amts wegen" transfer.exOfficio,
    selected p.marker source "Diese Abgabe ist dem konkreten vorhergehenden Statuswechselvermerk zugeordnet" fun marker => .all [
      .check "Abgabe und Statuswechselvermerk beziehen sich auf denselben einzelnen Vorgang" (transfer.linkedMarker == marker.stage.act.name),
      ordered source "Das Verfahren wird nach dem eingetragenen Vermerk abgegeben" marker.stage.act transfer.stage.act
        transfer.afterMarkerAtSharedTime]]]

def Procedure.newEntry (p : Procedure) (source : String) : Guard :=
  selected p.entered source "Tatsächlich rechtlich wirksame Neueintragung im Zielregister" (·.actual p.matter source)

def Procedure.finalRejected (p : Procedure) (source : String) : Guard :=
  selected p.rejection source "Rechtskräftige Ablehnung desselben Vorgangs im Zielregister" (·.finalized p.matter source)

def Procedure.withdrawn (p : Procedure) (source : String) : Guard :=
  selected p.withdrawal source "Dieselbe Anmeldung wurde rechtswirksam zurückgenommen" (·.operative p.matter source)

private def Procedure.stageEvent (p : Procedure) (s : Stage) : Option Occurrence :=
  if s.key == p.matter.key then some s.act else none

def Procedure.distinctEvents (p : Procedure) (source : String) : Guard :=
  let rejectionEvents := (p.rejection.value?.join.map fun refusal =>
    (p.stageEvent refusal.stage).toList ++ ((refusal.final.value?.join.filter fun endAct =>
      refusal.stage.key == p.matter.key && (endAct.name != refusal.stage.act.name || endAct.atTime != refusal.stage.act.atTime)).toList)).getD []
  let entryEvent := p.entered.value?.join.bind fun result =>
    if result.key == p.matter.key && result.registration.ref == p.matter.key.company &&
       result.registration.register == p.matter.destination.register && result.registration.court == p.matter.destination.court then
      some result.registration.entered else none
  let allEvents := [p.matter.old.entered] ++ p.matter.filing.received.value?.join.toList ++
    (p.marker.value?.join.bind (p.stageEvent ∘ Marker.stage)).toList ++
    (p.handover.value?.join.bind (p.stageEvent ∘ Handover.stage)).toList ++ entryEvent.toList ++
    rejectionEvents ++ (p.withdrawal.value?.join.bind (p.stageEvent ∘ Withdrawal.stage)).toList
  let names := (allEvents.filter fun item => item.established == .yes && !item.name.isEmpty).map (·.name)
  if names.eraseDups.length != names.length then
    fact source "Unterschiedliche positiv festgestellte Verfahrenshandlungen verwenden dieselbe Ereigniskennung" .disputed
  else .top

def Procedure.coherentOutcome (p : Procedure) (source : String) : Guard := .all [p.distinctEvents source,
  if (p.newEntry source).established && ((p.finalRejected source).established || (p.withdrawn source).established) then
    fact source "Derselbe Verfahrensstand trägt zugleich vollzogenen Statuswechsel und rechtskräftige Ablehnung oder wirksame Rücknahme" .disputed
  else .top]

def Procedure.completed (p : Procedure) : Guard := .all [
  p.markerRecorded effectSource, p.newEntry effectSource, p.coherentOutcome effectSource,
  selected p.entered effectSource "Zielregistereintrag nach bisherigem Registervermerk" fun entry =>
    selected p.marker effectSource "Zeitlich vorhergehender Statuswechselvermerk" fun marker => .all [
      chronology effectSource ([marker.stage.act,entry.registration.entered] ++
        ((p.handover.value?.join.map (·.stage.act)).toList)),
      ordered effectSource "Wirksamer Zielregistereintrag folgt dem zugeordneten Statuswechselvermerk" marker.stage.act
        entry.registration.entered entry.afterMarkerAtSharedTime,
      if (p.handedOver effectSource).established then
        selected p.handover effectSource "Tatsächliche vorherige Aktenabgabe" fun handover =>
          ordered effectSource "Zielregistervollzug folgt der tatsächlich belegten Abgabe"
            handover.stage.act entry.registration.entered entry.afterHandoverAtSharedTime
      else .top]]

def Procedure.completionTime (p : Procedure) : Option Tick :=
  if p.completed.established then p.entered.value?.join.map (·.registration.entered.atTime) else none

def Procedure.sameDay (p : Procedure) : Guard := .all [p.completed,
  selected p.marker warningSource "Eintragungstag des Statuswechselvermerks" fun marker =>
    selected p.entered warningSource "Tag des rechtswirksamen Zielregistereintrags" fun entry =>
      marker.day.checked "Kalenderdatum beim Ausgangsregister" [warningSource] fun oldDay =>
      entry.day.checked "Kalenderdatum beim Zielregister" [warningSource] fun to =>
        .all [oldDay.confirmed marker.stage.act warningSource, to.confirmed entry.registration.entered warningSource,
          if to.calendarDay.toDaysSinceUNIXEpoch.val < oldDay.calendarDay.toDaysSinceUNIXEpoch.val then
            fact warningSource "Positiv datierte Kalenderakte widersprechen der Reihenfolge der festgestellten Eintragungen" .disputed
          else .check "Die beiden konkret festgestellten Registertage sind gleich" (oldDay.calendarDay == to.calendarDay)]]

/-- Eine zurückgewiesene Datumszuordnung beweist noch keinen verschiedenen Tag. -/
def Procedure.distinctDays (p : Procedure) : Guard :=
  if !p.completed.established then p.completed else
    selected p.marker warningSource "Eintragungstag des Ausgangsvermerks" fun marker =>
    selected p.entered warningSource "Eintragungstag im Zielregister" fun entry =>
    marker.day.checked "Tag des Ausgangsvermerks" [warningSource] fun oldDay =>
    entry.day.checked "Tag des Zielregistereintrags" [warningSource] fun to => .all [
      oldDay.confirmed marker.stage.act warningSource, to.confirmed entry.registration.entered warningSource,
      if to.calendarDay.toDaysSinceUNIXEpoch.val < oldDay.calendarDay.toDaysSinceUNIXEpoch.val then
        fact warningSource "Kalenderakten widersprechen der bestätigten Reihenfolge" .disputed
      else .check "Eintragungen haben nachweislich verschiedene Kalendertage" (oldDay.calendarDay != to.calendarDay)]

def Procedure.sameDayExcludedByRecord (p : Procedure) : Guard := .all [p.markerRecorded warningSource,
  selected p.marker warningSource "Maßgeblicher Ausgangsvermerk" fun marker =>
    marker.day.checked "Festgestellter Eintragungstag des Ausgangsvermerks" [warningSource] fun date => .all [
      date.confirmed marker.stage.act warningSource,
      selected p.closedSourceDay warningSource "Vollständig geklärter Zielregisterbestand am Ende dieses Kalendertags" fun review => .all [
        .check "Prüfung betrifft genau dieses Zielregisterverfahren, den Vermerk und seinen tatsächlichen Kalendertag"
          (review.key == p.matter.key && review.marker == marker.stage.act.name && review.day == date.calendarDay && !review.checked.name.isEmpty),
        review.checked.observed p.matter.asOf "Registerprüfung bis zum abgeschlossenen Kalendertag" [warningSource],
        ordered warningSource "Prüfung des abgelaufenen Kalendertags folgt dem Vermerk" marker.stage.act review.checked .unknown,
        fact warningSource "Der Tag des Ausgangsvermerks endete nachweislich ohne die konkrete Zieleintragung"
          review.legalDayHasElapsedWithoutThisDestinationEntry]]]

def Procedure.warningOwed (p : Procedure) : Guard :=
  let closure := p.sameDayExcludedByRecord
  if closure.established && p.sameDay.established then
    fact warningSource "Eintragung und geprüfte Eintragungslosigkeit werden für denselben Kalendertag behauptet" .disputed
  else .any [p.distinctDays,closure]

def Procedure.warningIncluded (p : Procedure) : Guard := .all [p.warningOwed,
  selected p.marker warningSource "Inhalt des tatsächlichen Ausgangsvermerks" fun m =>
    fact warningSource "Der Vermerk nennt als Wirksamkeitsbedingung den Eintrag in das andere Register"
      m.warningOfEffectOnlyUponDestinationEntry]

def Procedure.removalAfterRejectionOwed (p : Procedure) : Guard := .all [
  p.markerRecorded rejectionDeleteSource, p.coherentOutcome rejectionDeleteSource,
  p.finalRejected rejectionDeleteSource]

def Procedure.removalAfterWithdrawalOwed (p : Procedure) : Guard := .all [
  p.markerRecorded withdrawalDeleteSource, p.coherentOutcome withdrawalDeleteSource,
  p.withdrawn withdrawalDeleteSource]

inductive AssuranceScope where
  | reviewedAsReplacedByDisclosureOfPreviousRegistration (caseSpecificAssessment : Evidence)
  | unresolved | disputed
  deriving Repr

structure DetailsReview where
  filingDetails : Disclosure
  seatAtFiling : SeatReview
  sendAsStatusChangeRatherThanFirstGeneralApplication : Evidence := .unknown
  negativeAssuranceInThisProceeding : AssuranceScope := .unresolved
  deriving Repr

def DetailsReview.disclosed (d : DetailsReview) (m : Matter) : Guard := .all [
  m.incomingToSociety incomingDetailsSource,
  fact incomingDetailsSource "Diese konkreten Angaben gehören zur vom Ausgangsgericht zu prüfenden Statuswechselanmeldung"
    d.sendAsStatusChangeRatherThanFirstGeneralApplication,
  d.filingDetails.statesAllPublicDetails m.filing m.company d.seatAtFiling]

def DetailsReview.assuranceAssessment (d : DetailsReview) (m : Matter) : Guard := .all [
  d.filingDetails.assigned m.filing m.company incomingDetailsSource,
  m.originatingRegistration m.filing.atTime incomingDetailsSource,
  if d.filingDetails.assuranceNoPriorCommercialOrPartnershipRegistration == .yes then
    fact incomingDetailsSource "Angegebene Versicherung fehlender Voreintragung widerspricht dem festgestellten Handels- oder Partnerschaftsregistereintrag" .disputed
  else if d.filingDetails.assuranceNoPriorCommercialOrPartnershipRegistration == .disputed then
    fact incomingDetailsSource "Ob eine mit der bekannten Voreintragung unvereinbare Erklärung eingereicht wurde, ist streitig" .disputed
  else match d.negativeAssuranceInThisProceeding with
    | .reviewedAsReplacedByDisclosureOfPreviousRegistration e =>
      fact incomingDetailsSource "Für diese Statuswechselakte ist rechtlich geklärt, in welcher Weise die offengelegte Voreintragung die gegenteilige Versicherung ersetzt" e
    | .unresolved => gap incomingDetailsSource "Reichweite des Verweises auf § 707 Abs. 2 Nr. 4 BGB bei nachgewiesener Voreintragung ist gesondert zu klären"
    | .disputed => fact incomingDetailsSource "Reichweite von § 707 Abs. 2 Nr. 4 BGB in diesem Statuswechsel ist streitig" .disputed]

def Procedure.incomingStandard (p : Procedure) (d : DetailsReview) : Guard := .all [
  p.matter.incomingToSociety incomingFilingSource, p.matter.filedAtOrigin,
  p.markerRecorded incomingMarkerSource, p.handedOver incomingHandoverSource,
  d.disclosed p.matter,d.assuranceAssessment p.matter]

structure SpecificDeviation where
  key : Key
  legalAct : Occurrence
  statedReasonsForDepartingFromTheSollRequirement : String
  authorizedForThisProcedure : Evidence := .unknown
  deriving Repr

def Procedure.deviationNormallyOpen (p : Procedure) (r : SpecificDeviation) : Guard := .all [
  p.matter.incomingToSociety incomingHandoverSource,
  .check "Rechtlich geprüfte Abweichung betrifft genau diese Sollvoraussetzungen und diese Akte"
    (r.key == p.matter.key && !r.statedReasonsForDepartingFromTheSollRequirement.isEmpty && !r.legalAct.name.isEmpty),
  r.legalAct.observed p.matter.asOf "Spezifisch begründete Entscheidung zur Abweichung vom Regelfall" [incomingHandoverSource],
  fact incomingHandoverSource "Für den Einzelfall ist eine Abweichung von den Sollanforderungen aus Satz 1 tragfähig belegt"
    r.authorizedForThisProcedure]

def Procedure.oldEntryDetailsIncluded (p : Procedure) : Guard := .all [
  p.matter.incomingToSociety originDetailsSource, p.completed,
  selected p.entered originDetailsSource "Neueintragung mit den gesetzlich erforderlichen Altregisterdaten" fun entry =>
    selected entry.previousData originDetailsSource "Bezeichnung der tatsächlichen Voreintragung im neuen Register" fun previous => .all [
      .check "Altgericht, bisherige Registernummer sowie Firma oder Name stehen in der bezeichneten Neueintragung"
        (previous.office == p.matter.key.origin && previous.formerNumber == p.matter.old.number && !previous.formerName.isEmpty),
      fact originDetailsSource "Angegebener Name oder angegebene Firma stimmt mit der bisherigen Eintragung überein"
        previous.matchesPreviousLegalNameAtTransfer]]

structure Communication where
  stage : Stage
  toOffice : Office
  regarding : String
  issuedExOfficio : Evidence := .unknown
  afterTriggerAtSharedTime : Evidence := .unknown
  deriving Repr

def Communication.associated (c : Communication) (m : Matter) (sending receiving : Office) (trigger : Occurrence)
    (source label : String) : Guard := .all [
  c.stage.confirmed m sending source label,
  .check "Mitteilung ist genau dem empfangenden Gericht und diesem vorausgegangenen Vorgang zugeordnet"
    (c.toOffice == receiving && c.regarding == trigger.name),
  fact source "Die gesetzlich beschriebene Mitteilung wurde von Amts wegen bewirkt" c.issuedExOfficio,
  ordered source "Mitteilung folgt dem tatsächlichen auslösenden Vorgang" trigger c.stage.act c.afterTriggerAtSharedTime]

structure CompletionNotice where
  message : Communication
  entryDay : PlainDate
  entryNumber : String
  deriving Repr

structure CompletionPosting where
  stage : Stage
  markerId : String
  destinationDay : PlainDate
  afterCompletionAtSharedTime : Evidence := .unknown
  deriving Repr

inductive PostingReading where
  | currentWording
  | dayAlreadyDocumented (specificLegalAssessment : Evidence)
  deriving Repr

structure MarkerDeletion where
  record : Communication
  deletedMarker : String
  deriving Repr

structure FollowUps where
  successNotice : Datum (Option CompletionNotice) := .unknown
  refusalNotice : Datum (Option Communication) := .unknown
  posting : Datum (Option CompletionPosting) := .unknown
  deletion : Datum (Option MarkerDeletion) := .unknown
  postingReading : PostingReading := .currentWording
  deriving Repr

def Procedure.mustNotifyEntry (p : Procedure) : Guard := .all [
  p.matter.incomingToSociety completionNoticeSource,p.handedOver completionNoticeSource,p.completed]

def FollowUps.notifiedEntry (f : FollowUps) (p : Procedure) : Guard := .all [p.mustNotifyEntry,
  selected f.successNotice completionNoticeSource "Tatsächliche Mitteilung der Neueintragung" fun notice =>
    selected p.entered completionNoticeSource "Konkret mitzuteilende Neueintragung" fun entry => .all [
      notice.message.associated p.matter p.matter.destination p.matter.key.origin entry.registration.entered
        completionNoticeSource "Zielgericht teilte die wirksame Eintragung mit",
      entry.day.checked "Rechtlich bestätigter Tag der einzutragenden Gesellschaft" [completionNoticeSource] fun date => .all [
        date.confirmed entry.registration.entered completionNoticeSource,
        .check "Mitteilung enthält tatsächlichen Eintragungstag und aktuelle zugehörige Registernummer"
          (notice.entryDay == date.calendarDay && notice.entryNumber == entry.registration.number)]]]

def Procedure.mustNotifyRefusal (p : Procedure) : Guard := .all [
  p.matter.incomingToSociety rejectionNoticeSource,p.handedOver rejectionNoticeSource,
  p.finalRejected rejectionNoticeSource,p.coherentOutcome rejectionNoticeSource,
  selected p.handover rejectionNoticeSource "Tatsächlich vorhergehende Aktenabgabe" fun transfer =>
    selected p.rejection rejectionNoticeSource "Zielgericht entschied nach dieser konkreten Aktenabgabe" fun refusal =>
      ordered rejectionNoticeSource "Entscheidung im Zielregister nach tatsächlich belegter Verfahrensabgabe"
        transfer.stage.act refusal.stage.act refusal.afterHandoverAtSharedTime]

def FollowUps.notifiedRefusal (f : FollowUps) (p : Procedure) : Guard := .all [p.mustNotifyRefusal,
  selected f.refusalNotice rejectionNoticeSource "Tatsächliche Mitteilung der rechtskräftigen Ablehnung" fun notice =>
    selected p.rejection rejectionNoticeSource "Konkrete rechtskräftige Ablehnung" fun refusal =>
      selected refusal.final rejectionNoticeSource "Maßgeblicher Rechtskraftvorgang" fun finality =>
        notice.associated p.matter p.matter.destination p.matter.key.origin finality rejectionNoticeSource
          "Zielgericht hat die rechtskräftige Ablehnung mitgeteilt"]

def FollowUps.mustPostCompletion (f : FollowUps) (p : Procedure) : Guard := .all [p.completed,
  match f.postingReading with
  | .currentWording => .top
  | .dayAlreadyDocumented e => .any [p.distinctDays, .all [p.sameDay,
    .deny (fact postingSource "Für diesen taggleichen Vollzug ist rechtlich geprüft, dass die erkennbare Eintragung bereits genügt" e)]]]

def FollowUps.postedCompletion (f : FollowUps) (p : Procedure) : Guard := .all [p.completed,
  selected f.posting postingSource "Tatsächlich eingetragener Vollzugstag im bisherigen Register" fun update =>
    selected p.entered postingSource "Rechtlich maßgeblicher Zielregistereintrag" fun entry =>
      selected p.marker postingSource "Genau der zu aktualisierende Vermerk" fun marker => .all [
        update.stage.confirmed p.matter p.matter.key.origin postingSource "Ausgangsgericht hat den Vollzugstag eingetragen",
        .check "Nachtrag gehört gerade zu diesem Ausgangsvermerk" (update.markerId == marker.stage.act.name),
        ordered postingSource "Nachtrag folgt dem tatsächlichen Zielregistereintrag" entry.registration.entered update.stage.act
          update.afterCompletionAtSharedTime,
        entry.day.checked "Tatsächlicher Kalendertag der Eintragung im Zielregister" [postingSource] fun date =>
          .all [date.confirmed entry.registration.entered postingSource,
            .check "Nachgetragener Tag entspricht dem tatsächlichen Zielregistertag" (update.destinationDay == date.calendarDay)]]]

private def MarkerDeletion.checked (d : MarkerDeletion) (p : Procedure) (trigger : Occurrence) (source : String) : Guard := .all [
  d.record.associated p.matter p.matter.key.origin p.matter.key.origin trigger source "Vermerk von Amts wegen gelöscht",
  selected p.marker source "Von der Löschung tatsächlich betroffener Ausgangsvermerk" fun marker =>
    .check "Löschung betrifft genau den ursprünglich eingetragenen Vermerk" (d.deletedMarker == marker.stage.act.name)]

def FollowUps.deletedMarker (f : FollowUps) (p : Procedure) : Guard :=
  let fromReject := .all [p.removalAfterRejectionOwed,
    selected p.rejection rejectionDeleteSource "Rechtskräftige Ablehnung" fun r =>
    selected r.final rejectionDeleteSource "Konkrete Rechtskraft" fun finality =>
    selected f.deletion rejectionDeleteSource "Löschung dieses Statuswechselvermerks" fun d =>
      d.checked p finality rejectionDeleteSource]
  let fromWithdrawal := .all [p.removalAfterWithdrawalOwed,
    selected p.withdrawal withdrawalDeleteSource "Wirksamer Rücknahmevorgang" fun w =>
    selected f.deletion withdrawalDeleteSource "Löschung dieses Statuswechselvermerks" fun d =>
      d.checked p w.stage.act withdrawalDeleteSource]
  .any [fromReject, fromWithdrawal]

theorem Procedure.completion_has_matching_marker_and_target_entry (p : Procedure)
    (proved : p.completed.established = true) :
    (p.markerRecorded effectSource).Holds true ∧ (p.newEntry effectSource).Holds true := by
  have support := (Guard.established_iff p.completed true).mp proved
  exact ⟨support.1, support.2.1⟩

end GermanLegalLean.BGB.PartnershipStatusChange
