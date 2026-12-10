import GermanLegalLean.Statutes.BGB.ConsumerWithdrawalBasics
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.ElectronicWithdrawal

open ConsumerWithdrawalBasics (Deadline Notice RightBasis)
open Obligations (Datum)
open PerformanceBreach (Occurrence Record)
open WorkContracts (fact gap)

abbrev functionSource := "bgb.356a.1.1.function-on-the-conclusion-interface"
abbrev labelSource := "bgb.356a.1.2.legible-unambiguous-withdrawal-label"
abbrev availabilitySource := "bgb.356a.1.3.continuous-function-during-period"
abbrev prominenceSource := "bgb.356a.1.3.prominent-placement"
abbrev accessSource := "bgb.356a.1.3.easy-access"
abbrev transmitSource := "bgb.356a.2.1.transmission-to-the-trader"
abbrev nameSource := "bgb.356a.2.1.consumer-name"
abbrev targetSource := "bgb.356a.2.2.contract-or-part-identification"
abbrev replySource := "bgb.356a.2.3.electronic-contact-for-confirmation"
abbrev confirmationSource := "bgb.356a.3.1.confirmation-function-after-information"
abbrev confirmationLabelSource := "bgb.356a.3.2.legible-unambiguous-confirmation-label"
abbrev acknowledgementSource := "bgb.356a.4.1.prompt-acknowledgement-on-durable-medium"
abbrev acknowledgementContentSource := "bgb.356a.4.1.acknowledgement-content-receipt-date-and-time"
abbrev fictionSource := "bgb.356a.5.1.deemed-receipt-within-period-after-timely-dispatch"

structure ContractInterface where
  id : String
  contract : String
  consumer : String
  business : String
  concludedOverThisInterface : Evidence := .unknown
  deriving Repr

structure InsuranceConnection where
  contract : String
  policyholder : String
  insurer : String
  reviewedAt : Tick
  section8VVGApplies : Evidence := .unknown
  deriving Repr

inductive Right where
  | underSection355 (basis : RightBasis)
  | insurance (proof : InsuranceConnection)
  deriving Repr

def Right.applies (right : Right) (c : ConsumerWithdrawalBasics.Context) : Guard :=
  match right with
  | .underSection355 basis => basis.applies c
  | .insurance proof =>
    if proof.contract != c.contract.id || proof.policyholder != c.contract.customer ||
        proof.insurer != c.contract.business || proof.reviewedAt != c.asOf then
      gap functionSource "Der eigenständige Versicherungsbefund betrifft denselben Vertrag und beide Beteiligten"
    else .all [c.namedDeclaration,
      fact functionSource "Die Anwendbarkeit der elektronischen Funktion nach § 8 Abs. 1 Satz 3 VVG ist rechtlich belegt"
        proof.section8VVGApplies]

structure Context where
  withdrawal : ConsumerWithdrawalBasics.Context
  sales : ConsumerContractScope.SalesHistory
  right : Right
  interface : ContractInterface
  currentStatuteAppliesToThisContract : Evidence := .unknown
  deriving Repr

def Context.scope (c : Context) : Guard :=
  let sale := {c.withdrawal.contractFacts with sales := c.sales}
  let contract := sale.contract
  .all [sale.base,sale.distance,c.right.applies c.withdrawal,
    .check "Abschlussoberfläche betrifft denselben Verbraucher, Unternehmer und Vertrag"
      (!c.interface.id.isEmpty && c.interface.contract == contract.id && c.interface.consumer == contract.customer &&
        c.interface.business == contract.business),
    fact functionSource "Der Vertrag ist über genau diese Online-Benutzeroberfläche abgeschlossen worden"
      c.interface.concludedOverThisInterface,
    fact functionSource "Die gepinnte Fassung und ihr sachlicher Bereich gelten für diesen Vertrag und Prüfzeitpunkt"
      c.currentStatuteAppliesToThisContract]

structure Window where
  deadline : Deadline
  starts : Datum Tick
  startHasBeenDeterminedForThisRight : Evidence := .unknown
  deriving Repr

private def Window.startAgrees (w : Window) (c : Context) (supplied : Tick) : Guard :=
  let fromCalendar := if w.deadline.contract != c.withdrawal.contract.id then none else
    match w.deadline.interpretation with
    | .fourteenDays definition _ .yes => (definition.checked c.withdrawal).2.bind AvoidanceGrounds.Moment.tick?
    | _ => none
  if supplied < c.withdrawal.contract.atTime || fromCalendar.any (· != supplied) then
    fact availabilitySource "Belegte Angaben zum Fristbeginn und zu seinem Bezug auf den geschlossenen Vertrag widersprechen sich"
      .disputed
  else .top

private def Window.withinFromConsistentStart (w : Window) (c : Context) (atTime : Tick) : Guard :=
  if w.startHasBeenDeterminedForThisRight != .yes then
    fact availabilitySource "Beginn und Fristgrenze betreffen dasselbe Widerrufsrecht bei demselben Vertrag"
      (if w.startHasBeenDeterminedForThisRight == .no then .unknown else w.startHasBeenDeterminedForThisRight)
  else w.starts.checked "Rechtlich bestimmter Beginn der Widerrufsfrist" [availabilitySource] fun supplied =>
    let coherence := w.startAgrees c supplied
    if !coherence.established then coherence
    else .check "Beobachtung liegt am oder nach dem Beginn der Frist" (supplied ≤ atTime)

def Window.running (w : Window) (c : Context) (atTime : Tick) : Guard := .all [
  .check "Die Oberfläche wird zu einem festgestellten Zeitpunkt bis zur Bewertung untersucht" (atTime ≤ c.withdrawal.asOf),
  w.withinFromConsistentStart c atTime,
  w.deadline.timely c.withdrawal atTime]

inductive Wording where
  | exact | equivalent (unambiguouslySameMeaning : Evidence) | different | unknown | disputed
  deriving Repr

def Wording.qualifies (w : Wording) (source exact : String) : Guard :=
  match w with
  | .exact => fact source (s!"Beschriftung lautet „{exact}“") .yes
  | .equivalent meaning => fact source (s!"Beschriftung ist eindeutig gleichbedeutend mit „{exact}“") meaning
  | .different => fact source (s!"Beschriftung entspricht „{exact}“ oder einem eindeutigen Synonym") .no
  | .unknown => gap source "Wortlaut der Beschriftung"
  | .disputed => fact source "Wortlaut der Beschriftung ist streitig" .disputed

structure Button where
  readable : Evidence := .unknown
  wording : Wording := .unknown
  deriving Repr

def Button.qualifies (b : Button) (source exact : String) : Guard := .all [
  fact source "Beschriftung der konkreten Funktion ist gut lesbar" b.readable,b.wording.qualifies source exact]

structure Inspection where
  contract : String
  interfaceId : String
  observed : Occurrence
  canDeclareUsingWithdrawalFunction : Evidence := .unknown
  firstButton : Button := {}
  continuouslyAvailableForTheWholeObservedPeriod : Evidence := .unknown
  prominent : Evidence := .unknown
  accessibleWithoutDifficulty : Evidence := .unknown
  canSendToBusiness : Evidence := .unknown
  readilyProvidesOrConfirmsName : Evidence := .unknown
  readilyProvidesOrConfirmsContractOrPart : Evidence := .unknown
  readilyProvidesOrConfirmsReplyMedium : Evidence := .unknown
  confirmationButton : Button := {}
  canTransmitDeclarationAndDetailsUsingConfirmation : Evidence := .unknown
  deriving Repr

def Inspection.scope (v : Inspection) (c : Context) (source : String) : Guard := .all [
  c.scope,
  .check "Feststellung betrifft die Oberfläche und den Vertrag dieses Verbrauchers"
    (v.interfaceId == c.interface.id && v.contract == c.withdrawal.contract.id && !v.observed.name.isEmpty),
  v.observed.observed c.withdrawal.asOf "Zeitbezogene Prüfung dieser Online-Funktion" [source]]

def Inspection.enablesWithdrawal (v : Inspection) (c : Context) : Guard := .all [
  v.scope c functionSource,
  fact functionSource "Der Verbraucher kann über die Funktion eine Widerrufserklärung abgeben"
    v.canDeclareUsingWithdrawalFunction]

def Inspection.withdrawalLabel (v : Inspection) (c : Context) : Guard := .all [
  v.scope c labelSource,v.firstButton.qualifies labelSource "Vertrag widerrufen"]

private def Inspection.periodFeature (v : Inspection) (c : Context) (w : Window) (source label : String)
    (feature : Evidence) : Guard := .all [v.scope c source,w.running c v.observed.atTime,fact source label feature]

def Inspection.continuouslyAvailable (v : Inspection) (c : Context) (w : Window) : Guard :=
  v.periodFeature c w availabilitySource "Die Funktion war seit dem maßgeblichen Fristbeginn in der gesamten Akte stets verfügbar"
    v.continuouslyAvailableForTheWholeObservedPeriod

def Inspection.prominentlyPlaced (v : Inspection) (c : Context) (w : Window) : Guard :=
  v.periodFeature c w prominenceSource "Die Funktion ist zu diesem Zeitpunkt während der Frist hervorgehoben platziert" v.prominent

def Inspection.easilyAccessible (v : Inspection) (c : Context) (w : Window) : Guard :=
  v.periodFeature c w accessSource "Der Verbraucher erreicht die Funktion zum Prüfzeitpunkt ohne Schwierigkeiten" v.accessibleWithoutDifficulty

def Inspection.sendsToBusiness (v : Inspection) (c : Context) : Guard := .all [
  v.scope c transmitSource,fact transmitSource "Die bereitgestellte Funktion übermittelt die Erklärung an den Unternehmer" v.canSendToBusiness]

def Inspection.allowsName (v : Inspection) (c : Context) : Guard := .all [
  v.scope c nameSource,fact nameSource "Der Verbraucher kann den eigenen Namen ohne Weiteres angeben oder bestätigen"
    v.readilyProvidesOrConfirmsName]

def Inspection.allowsTarget (v : Inspection) (c : Context) : Guard := .all [
  v.scope c targetSource,fact targetSource "Der Verbraucher kann die Kennzeichnung des ganzen Vertrags oder des betroffenen Teils angeben oder bestätigen"
    v.readilyProvidesOrConfirmsContractOrPart]

def Inspection.allowsReplyContact (v : Inspection) (c : Context) : Guard := .all [
  v.scope c replySource,fact replySource "Der Verbraucher kann das elektronische Kommunikationsmittel ohne Weiteres angeben oder bestätigen"
    v.readilyProvidesOrConfirmsReplyMedium]

inductive Target where
  | contract (id : String)
  | part (contractId partId : String) (partBelongsToThisContract : Evidence)
  | unknown | disputed
  deriving Repr

def Target.qualifies (target : Target) (contract : String) : Guard :=
  match target with
  | .contract id => .check "Die mitgeteilten Angaben identifizieren denselben Vertrag" (id == contract)
  | .part id segment relation => .all [
      .check "Der Teil ist bezeichnet und demselben Vertrag zugeordnet" (id == contract && !segment.isEmpty),
      fact targetSource "Die Angaben identifizieren genau den gewählten Teil dieses Vertrags" relation]
  | .unknown => gap targetSource "Der zu widerrufende Vertrag oder Vertragsteil steht fest"
  | .disputed => fact targetSource "Vertrag oder Vertragsteil ist streitig" .disputed

structure Details where
  consumerName : Datum String
  target : Target
  replyMedium : Datum String
  namedMediumSuitableForElectronicConfirmation : Evidence := .unknown
  deriving Repr

def Details.qualifies (d : Details) (c : Context) : Guard := .all [
  d.consumerName.checked "Der angegebene oder bestätigte Name" [nameSource] (fun actual =>
    .check "Name bezeichnet den Verbraucher dieses Vertrags" (actual == c.withdrawal.contract.customer)),
  d.target.qualifies c.withdrawal.contract.id,
  d.replyMedium.checked "Elektronisches Kommunikationsmittel für die Eingangsbestätigung" [replySource]
    (fun medium => .all [.check "Kommunikationsmittel ist tatsächlich bezeichnet" !medium.isEmpty,
      fact replySource "Dieses elektronische Kommunikationsmittel kann für diese Eingangsbestätigung verwendet werden"
        d.namedMediumSuitableForElectronicConfirmation])]

structure Use where
  contract : String
  consumer : String
  business : String
  interfaceId : String
  withdrawalId : String
  details : Details
  providedOrConfirmed : Occurrence
  activation : Record Occurrence := {}
  actualStatutoryConfirmationForThisUse : Evidence := .unknown
  transmittedUsingThisConfirmation : Evidence := .unknown
  deriving Repr

def Use.scope (u : Use) (c : Context) : Guard := .all [
  c.scope,
  .check "Benutzung betrifft denselben Vertrag, beide Beteiligten und die bezeichnete Funktion"
    (u.contract == c.withdrawal.contract.id && u.consumer == c.withdrawal.contract.customer &&
      u.business == c.withdrawal.contract.business && u.interfaceId == c.interface.id &&
      !u.withdrawalId.isEmpty)]

def Use.provided (u : Use) (c : Context) : Guard := .all [
  u.scope c,.check "Die Bereitstellung oder Bestätigung der Angaben ist als Vorgang bezeichnet"
    (!u.providedOrConfirmed.name.isEmpty && c.withdrawal.contract.atTime ≤ u.providedOrConfirmed.atTime),
  u.providedOrConfirmed.observed c.withdrawal.asOf "Angaben wurden auf dieser Oberfläche bereitgestellt oder bestätigt" [confirmationSource],
  u.details.qualifies c]

private def Inspection.confirmationStage (v : Inspection) (u : Use) (c : Context) (source : String) : Guard := .all [
  v.scope c source,u.provided c,
  .check "Die Angaben waren zu diesem Prüfzeitpunkt bereits bereitgestellt oder bestätigt"
    (u.providedOrConfirmed.atTime ≤ v.observed.atTime)]

def Inspection.enablesConfirmation (v : Inspection) (u : Use) (c : Context) : Guard := .all [
  v.confirmationStage u c confirmationSource,
  fact confirmationSource "Über die Bestätigungsfunktion lassen sich Erklärung und Angaben zusammen übermitteln"
    v.canTransmitDeclarationAndDetailsUsingConfirmation]

def Inspection.confirmationLabel (v : Inspection) (u : Use) (c : Context) : Guard := .all [
  v.confirmationStage u c confirmationLabelSource,
  v.confirmationButton.qualifies confirmationLabelSource "Widerruf bestätigen"]

private def ordered (first next : Occurrence) (source wording : String) : Guard :=
  if first.established == .yes && next.established == .yes && first.name == next.name &&
      first.atTime != next.atTime then
    fact source "Zwei Zeitangaben widersprechen sich bei derselben Ereigniskennung" .disputed
  else .check wording (first.atTime ≤ next.atTime)

def Use.activationRecorded (u : Use) (c : Context) : Guard :=
  .all [u.scope c,
    u.activation.guard "Aktivierung der zur Erklärung gehörenden Bestätigungsfunktion" [acknowledgementSource] (fun activation =>
      .all [.check "Aktivierung der bezeichneten Funktion erfolgte zum oder nach dem Vertragsschluss"
          (!activation.name.isEmpty && c.withdrawal.contract.atTime ≤ activation.atTime),
        activation.observed c.withdrawal.asOf "Bestätigungsfunktion wurde für diese Erklärung aktiviert" [acknowledgementSource],
        if u.providedOrConfirmed.established == .yes then ordered u.providedOrConfirmed activation confirmationSource
          "Aktivierung erfolgte beim oder nach dem Bereitstellen der Angaben" else .top,
        fact acknowledgementSource "Dies ist die Bestätigungsfunktion nach Absatz 3 für diese konkrete Benutzung"
          u.actualStatutoryConfirmationForThisUse])]

/-- The fiction proves receipt within the period. The actual receipt time is a separate question. -/
def Use.deemedTimelyReceipt (u : Use) (c : Context) (w : Window) (n : Notice) : Guard :=
  let (supported,atTime) := n.sent c.withdrawal
  .all [u.activationRecorded c,u.provided c,n.statement c.withdrawal,
    .check "Abgesandte Erklärung und Benutzung derselben Bestätigungsfunktion sind eindeutig verbunden"
      (n.made.name == u.withdrawalId),
    fact fictionSource "Die bezeichnete Erklärung und die Angaben wurden über diese Bestätigungsfunktion versandt"
      u.transmittedUsingThisConfirmation,
    supported,
    (match w.starts,w.startHasBeenDeterminedForThisRight with
     | .found start,.yes => w.startAgrees c start
     | _,_ => .top),
    match u.activation.selected,n.dispatch,atTime with
    | some active,some dispatch,some when => .all [
        ordered active dispatch.sent fictionSource "Absendung erfolgte beim oder nach dem bestätigten Auslösen",
        w.deadline.timely c.withdrawal when]
    | _,_,_ => gap fictionSource "Zeitmarke der konkret bestätigten Absendung und Auslösung"]

def durableMedium (source : String) (medium : Form.DeclarationFacts) : Guard := .all [
  fact source "Bestätigung liegt auf dem bezeichneten Datenträger vor" medium.declarationOnMedium,
  Form.retention "Unternehmer" medium,Form.reproduction "Unternehmer" medium]

structure Entry where
  contract : String
  statement : String
  interfaceId : String
  receiver : String
  observed : Occurrence
  actualTechnicalReceipt : Evidence := .unknown
  deriving Repr

def Entry.qualifies (e : Entry) (u : Use) (c : Context) (n : Notice) : Guard := .all [
  .check "Eingang betrifft genau diese Erklärung, den Unternehmer, die Oberfläche und den Vertrag"
    (e.contract == u.contract && e.statement == u.withdrawalId && e.statement == n.made.name &&
      e.interfaceId == u.interfaceId && e.receiver == u.business && !e.observed.name.isEmpty),
  e.observed.observed c.withdrawal.asOf "Tatsächlicher Eingang der Erklärung an der betreffenden Schnittstelle" [acknowledgementContentSource],
  ordered n.made e.observed acknowledgementContentSource "Tatsächlicher Eingang erfolgte beim oder nach Abgabe",
  (match (n.sent c.withdrawal).2,n.dispatch with
   | some dispatched,some post =>
     if e.observed.atTime < dispatched || (post.sent.name == e.observed.name && dispatched != e.observed.atTime) then
       fact acknowledgementContentSource "Belegte Absendung und technischer Eingang derselben Erklärung sind widersprüchlich datiert"
         .disputed
     else .check "Der tatsächliche Eingang erfolgte beim oder nach dem Versand derselben Erklärung" (dispatched ≤ e.observed.atTime)
   | _,_ => .top),
  fact acknowledgementContentSource "Dieser Vorgang ist der tatsächliche Eingang bei der vorgesehenen Empfangsstelle"
    e.actualTechnicalReceipt]

structure Acknowledgement where
  contract : String
  notificationFor : String
  business : String
  consumer : String
  sent : Occurrence
  actuallySentToTheConsumer : Evidence := .unknown
  facts : Form.DeclarationFacts := {}
  withoutUndueDelay : Evidence := .unknown
  reproducesContentOfThisRequest : Evidence := .unknown
  entryDateAndTime : Datum Tick := .unknown
  actualEntry : Record Entry := {}
  usedReplyMedium : Datum String := .unknown
  deriving Repr

def Acknowledgement.usedChosenContact (ack : Acknowledgement) (u : Use) : Guard :=
  u.details.replyMedium.checked "Für die Bestätigung bestimmter elektronischer Kommunikationsweg" [replySource] (fun chosen =>
    ack.usedReplyMedium.checked "Bei der Bestätigung konkret benutzter elektronischer Kommunikationsweg" [replySource] (fun actual =>
      .all [.check "Die Bestätigung verwendet den angegebenen oder bestätigten konkreten Kommunikationsweg"
          (!chosen.isEmpty && actual == chosen),
        fact replySource "Das benannte elektronische Kommunikationsmittel ist für die Bestätigung geeignet"
          u.details.namedMediumSuitableForElectronicConfirmation]))

def Acknowledgement.delivered (a : Acknowledgement) (u : Use) (c : Context) : Guard := .all [
  u.activationRecorded c,
  .check "Unternehmer übermittelt die bezeichnete Bestätigung genau zu dieser Erklärung an ihren Verbraucher"
    (a.contract == u.contract && a.notificationFor == u.withdrawalId && a.business == u.business &&
      a.consumer == u.consumer && !a.sent.name.isEmpty),
  a.sent.observed c.withdrawal.asOf "Übermittlung der tatsächlichen Eingangsbestätigung" [acknowledgementSource],
  match u.activation.selected with
  | some activation => ordered activation a.sent acknowledgementSource "Bestätigung wurde beim oder nach dem Auslösen übermittelt"
  | none => gap acknowledgementSource "Zugeordneter Auslösezeitpunkt der elektronischen Erklärung",
  fact acknowledgementSource "Bestätigung wurde gerade dem bezeichneten Verbraucher übermittelt" a.actuallySentToTheConsumer,
  a.usedChosenContact u,
  durableMedium acknowledgementSource a.facts,
  fact acknowledgementSource "Bestätigung ist nach der konkreten Sachprüfung unverzüglich übermittelt worden"
    a.withoutUndueDelay]

def Acknowledgement.content (a : Acknowledgement) (u : Use) (c : Context) (n : Notice) : Guard :=
  let datum := a.actualEntry.selected
  .all [a.delivered u c,
    n.statement c.withdrawal,
    .check "Die Eingangsbestätigung betrifft die bezeichnete Erklärung" (n.made.name == u.withdrawalId),
    fact acknowledgementContentSource "Die Bestätigung enthält zumindest den Inhalt dieser Widerrufserklärung einschließlich Angaben"
      a.reproducesContentOfThisRequest,
    a.actualEntry.guard "Tatsächlicher Eingang dieser elektronischen Widerrufserklärung"
      [acknowledgementContentSource] (fun actual => actual.qualifies u c n),
    a.entryDateAndTime.checked "In der Eingangsbestätigung steht Datum und Uhrzeit des Eingangs"
      [acknowledgementContentSource] fun entry =>
        match datum with
        | some factual =>
          if (factual.qualifies u c n).established then .all [
            .check "Datum und Uhrzeit geben den tatsächlichen Eingang wieder" (entry == factual.observed.atTime),
            ordered factual.observed a.sent acknowledgementContentSource "Die Bestätigung wurde beim oder nach dem dokumentierten Eingang gesandt"]
          else gap acknowledgementContentSource "Rechtlich zugeordnete Zeitmarke des technischen Eingangs dieser Erklärung"
        | none => gap acknowledgementContentSource "Tatsächlicher Zeitpunkt des Eingangs derselben Erklärung"]

end GermanLegalLean.BGB.ElectronicWithdrawal
