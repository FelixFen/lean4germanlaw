import GermanLegalLean.Statutes.BGB.PackageTravelInformation
import GermanLegalLean.Statutes.BGB.PackageTravelAssistance
import GermanLegalLean.Statutes.BGB.EuropeanTravelInsolvency

namespace GermanLegalLean.BGB.PackageTravelAgency

open PackageTravelContracts (Trip fact gap evidenceFrom)
open PackageTravelChangeEvidence (Booking Declaration orderedAfter)
open PackageTravelInformation (Offer TravellerDeclaration ChangeRecord Notice sameConclusion)
open PackageTravelInformationContents (Annex NoticeDelivery precontractItems)
open PackageTravelDefectNotification (DefectRef currentTravelLawApplies)
open PackageTravelCure (DefectCase TravellerCommunication)
open EuropeanTravelInsolvency (RelationshipToGermany)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev agencySource := "bgb.651v.1.1.business-brokering-this-package-travel-contract"
abbrev noticeSource := "bgb.651v.1.1.travel-agency-must-inform-under-article-250"
abbrev organiseSource := "bgb.651v.1.2.agency-notice-also-satisfies-organiser"
abbrev burdenSource := "bgb.651v.1.3.agency-bears-proof-of-information"
abbrev seatSource := "bgb.651v.3.1.organiser-duties-follow-for-seat-outside-eea"
abbrev demonstratedSource := "bgb.651v.3.1.agency-can-demonstrate-organiser-compliance"
abbrev receiveSource := "bgb.651v.4.1.agency-has-statutory-authority-to-receive-performance-related-declarations"
abbrev relaySource := "bgb.651v.4.2.agency-must-promptly-notify-organiser"

structure Brokerage where
  offer : Offer
  agent : String
  establishedOnThisTrip : Occurrence
  independentBusinessForThisTransaction : Evidence := .unknown
  actuallyBrokersThisPackageForThatOrganiser : Evidence := .unknown
  deriving Repr

def Brokerage.applies (m : Brokerage) (t : Trip) (source : String) : Guard := .all [
  m.offer.inScope t,
  .check "Reisevermittler ist bezeichnet und weder Veranstalter in diesem Reisevertrag noch Reisender"
    (!m.agent.isEmpty && m.agent != m.offer.organiser && m.agent != t.traveller && !m.establishedOnThisTrip.name.isEmpty),
  m.establishedOnThisTrip.observed t.asOf "Für diese Reise festgestellter Vermittlungsvorgang" [source],
  fact agencySource "Der Vermittler handelt in diesem Vorgang als Unternehmer" m.independentBusinessForThisTransaction,
  fact agencySource "Der Unternehmer vermittelt gerade den Pauschalreisevertrag dieses Reisenden und Veranstalters"
    m.actuallyBrokersThisPackageForThatOrganiser]

def Brokerage.formed (m : Brokerage) (b : Booking) (t : Trip) (source : String) : Guard := .all [
  m.applies t source,currentTravelLawApplies b t source,
  .check "Tatsächlich entstandener Reisevertrag entspricht dem konkreten Vermittlungsvorgang"
    (m.offer.contract == b.contractId && m.offer.organiser == b.organiser),
  b.withConclusion t source fun concluded => .all [
    LinkedOnlineTravel.evidenceTimeline [concluded,m.establishedOnThisTrip] source,
    .check "Der belegte Vermittlungsvorgang liegt bei oder vor Abschluss des Reisevertrags"
      (m.establishedOnThisTrip.atTime ≤ concluded.atTime)]]

def Brokerage.noticeOwed (m : Brokerage) (t : Trip) : Guard := m.applies t noticeSource

def Brokerage.bearsProof (m : Brokerage) (t : Trip) : Guard := m.applies t burdenSource

private def Brokerage.form (m : Brokerage) : Datum Annex :=
  match m.offer.guestSchoolStay651u with
  | .yes => .found .guestSchool12
  | .no => .found .standard11
  | .disputed => .disputed
  | .unknown => .unknown

def Brokerage.changesDisclosed (m : Brokerage) (c : ChangeRecord)
    (original : PackageTravelInformation.Communication) (b : Option Booking)
    (t : Trip) (afterOriginalAtSharedTime : Evidence := .unknown) : Guard :=
  match c with
  | .noRelevantChange checked =>
    fact noticeSource "Nach Prüfung sind bis zum relevanten Zeitpunkt keine vorvertraglichen Angaben geändert worden" checked
  | .notified declaration suppliedClosing complete quality => .all [
    declaration.between m.offer t m.agent noticeSource,
    original.between m.offer t m.agent noticeSource,
    LinkedOnlineTravel.evidenceTimeline
      [m.establishedOnThisTrip,original.receipt,declaration.receipt,suppliedClosing] noticeSource,
    orderedAfter noticeSource "Änderungsmitteilung folgt auf den Zugang der konkret geänderten ursprünglichen Auskunft"
      original.receipt declaration.receipt afterOriginalAtSharedTime,
    fact noticeSource "Die Mitteilung enthält sämtliche einschlägigen Änderungen der konkreten Vermittlung" complete,
    quality.explained noticeSource,
    match b with
    | none => gap noticeSource "Tatsächlicher Vertragsschluss für die Nachricht über die Änderung der Angaben"
    | some booked => .all [
      m.formed booked t noticeSource,
      suppliedClosing.observed t.asOf "Abschluss der vermittelten Pauschalreise" [noticeSource],
      booked.withConclusion t noticeSource fun concluded => .all [
        sameConclusion suppliedClosing concluded noticeSource,
        orderedAfter noticeSource "Die Änderungsmitteilung ging vor dem tatsächlichen Vertragsschluss zu"
          declaration.receipt concluded declaration.beforeDeclarationAtEqualMark]]]
  | .unknown => gap noticeSource "Änderungen der Angaben und die dazu erteilten Informationen"
  | .disputed => fact noticeSource "Änderungen der Angaben oder ihre Unterrichtung sind streitig" .disputed

def Brokerage.informed (m : Brokerage) (n : Notice) (d : TravellerDeclaration) (b : Option Booking)
    (t : Trip) (changeAfterOriginalAtSharedTime : Evidence := .unknown) : Guard := .all [
  m.noticeOwed t,
  d.bound m.offer t,
  n.original.between m.offer t m.agent noticeSource,
  LinkedOnlineTravel.evidenceTimeline [m.establishedOnThisTrip,n.original.receipt,d.made] noticeSource,
  .check "Die Auskunft wurde im bereits begonnenen Vermittlungsvorgang erteilt"
    (m.establishedOnThisTrip.atTime ≤ n.original.receipt.atTime),
  orderedAfter noticeSource "Vermittlerauskunft ging vor der Vertragserklärung des Reisenden zu"
    n.original.receipt d.made n.original.beforeDeclarationAtEqualMark,
  n.quality.explained noticeSource,
  m.form.checked "Nach Art. 250 §§ 1 bis 3 EGBGB maßgebliches Formblatt" [noticeSource]
    (fun annex => n.form.sufficient annex noticeSource),
  precontractItems n.information noticeSource,
  m.changesDisclosed n.changes n.original b t changeAfterOriginalAtSharedTime]

def Brokerage.alsoSatisfiesOrganiser (m : Brokerage) (n : Notice) (d : TravellerDeclaration)
    (b : Option Booking) (t : Trip) (changeAfterOriginalAtSharedTime : Evidence := .unknown) : Guard :=
  .all [m.informed n d b t changeAfterOriginalAtSharedTime,
    fact organiseSource "Vollständige Vermittlerauskunft erfüllt im selben konkreten Umfang zugleich § 651d Abs. 1 Satz 1" .yes]

inductive RequiredDuty where
  | defectiveTravel | limitationRelated | cureAndLodging | termination | reduction | damages
  | defectNotificationRelated | liability | assistance | insolvency | eeaProtection | prepaymentAndReturn
  deriving BEq, Repr

structure DutyAssignment where
  contract : String
  traveller : String
  organiser : String
  issue : String
  duty : RequiredDuty
  dutyArisesUnderThisProvisionForTheseParties : Evidence := .unknown
  triggeringEvent : Datum Occurrence := .unknown
  deriving Repr

def DutyAssignment.bound (d : DutyAssignment) (b : Booking) (t : Trip) : Guard := .all [
  .check "Konkrete Veranstalterpflicht ist diesem Vertrag, diesen Parteien und dem Fall zugeordnet"
    (d.contract == b.contractId && d.traveller == t.traveller && d.organiser == b.organiser && !d.issue.isEmpty),
  fact seatSource "Die genau bezeichnete Verpflichtung des Veranstalters ergibt sich in diesem Fall aus dem zugeordneten Bereich der §§ 651i bis 651t"
    d.dutyArisesUnderThisProvisionForTheseParties]

def DutyAssignment.assistance (id : String) (s : PackageTravelAssistance.Situation) (b : Booking) (t : Trip) : DutyAssignment :=
  let trigger := match s.difficulty with
    | .impededReturn obstacle => .found obstacle.failure
    | .other onset _ => .found onset
    | .disputed => .disputed
    | _ => .unknown
  ⟨b.contractId,t.traveller,b.organiser,id,.assistance,evidenceFrom (s.assistanceOwed b t),trigger⟩

structure OrganiserSeat where
  contract : String
  organiser : String
  state : String
  atFormation : Occurrence
  relationship : RelationshipToGermany
  legallyThisOrganisersSeatAtTheSpecifiedConclusion : Evidence := .unknown
  deriving Repr

def OrganiserSeat.outside (s : OrganiserSeat) (b : Booking) (t : Trip) : Guard := .all [
  .check "Geprüfter Sitz ist dem konkret vermittelten Vertrag und seinem Veranstalter zugeordnet"
    (s.contract == b.contractId && s.organiser == b.organiser && !s.state.isEmpty),
  fact seatSource "Der benannte Ort ist beim tatsächlichen Vertragsschluss der rechtliche Sitz des Veranstalters"
    s.legallyThisOrganisersSeatAtTheSpecifiedConclusion,
  b.withConclusion t seatSource fun concluded => .all [
    s.atFormation.observed t.asOf "Befund zum Sitz im Zeitpunkt des tatsächlichen Abschlusses" [seatSource],
    sameConclusion s.atFormation concluded seatSource],
  match s.relationship with
  | .outsideTheseStates => fact seatSource "Staat gehörte beim Vertragsschluss weder zur EU noch zum EWR" .yes
  | .germany | .anotherEuropeanUnionMember | .otherEuropeanEconomicAreaParty =>
    fact seatSource "Veranstalter hat seinen Sitz außerhalb der EU und des EWR" .no
  | .unknown => gap seatSource "Einordnung des Staates des Veranstaltersitzes im Zeitpunkt des Vertragsschlusses"
  | .disputed => fact seatSource "Rechtliche Einordnung des Sitzstaats ist streitig" .disputed]

inductive PerformanceProof where
  | demonstrated (byAgency : Occurrence) (provesPerformanceOfThisDuty : Evidence)
      (organiserPerformance : Datum Occurrence := .unknown)
      (afterTriggerAtSharedTime : Evidence := .unknown)
      (afterPerformanceAtSharedTime : Evidence := .unknown)
  | absentInCheckedProceeding (legallyAssessedLackOfProofForThisDuty : Evidence)
  | unknown | disputed
  deriving Repr

structure ComplianceAssessment where
  contract : String
  agent : String
  organiser : String
  duty : RequiredDuty
  issue : String
  proof : PerformanceProof
  deriving Repr

def ComplianceAssessment.organiserPerformanceShown (p : ComplianceAssessment) (d : DutyAssignment)
    (m : Brokerage) (b : Booking) (t : Trip) : Guard :=
  if p.contract != b.contractId || p.agent != m.agent || p.organiser != b.organiser || p.duty != d.duty || p.issue != d.issue then
    gap demonstratedSource "Nachweis gehört zur konkreten Pflicht und dem Vermittler dieses Vertrags"
  else match p.proof with
  | .demonstrated byAgency conforms performance afterTrigger afterPerformance =>
    let attempt := Guard.all [
      .check "Vom Vermittler vorgelegter Nachweis ist konkret bezeichnet" !byAgency.name.isEmpty,
      byAgency.observed t.asOf "Vermittler hat Erfüllungsnachweis für diese konkrete Pflicht vorgelegt" [demonstratedSource],
      fact demonstratedSource "Der vorgelegte Nachweis belegt rechtswirksam die konkrete Erfüllung durch den Veranstalter" conforms,
      d.triggeringEvent.checked "Zeitpunkt, zu dem diese konkrete Veranstalterpflicht entstanden ist" [demonstratedSource] fun trigger =>
        performance.checked "Tatsächliche Erfüllung der bezeichneten Pflicht durch den Veranstalter" [demonstratedSource] fun provided =>
          b.withConclusion t demonstratedSource fun concluded => .all [
            trigger.observed t.asOf "Auslöser der konkreten organisatorischen Pflicht ist eingetreten" [demonstratedSource],
            provided.observed t.asOf "Erfüllung dieser Pflicht ist tatsächlich erfolgt" [demonstratedSource],
            .check "Auslöser und bezeichnete Erfüllung sind als Ereignisse identifiziert"
              (!trigger.name.isEmpty && !provided.name.isEmpty),
            LinkedOnlineTravel.evidenceTimeline [concluded,trigger,provided,byAgency] demonstratedSource,
            orderedAfter demonstratedSource "Konkrete Erfüllung folgt auf den Auslöser der betreffenden Pflicht"
              trigger provided afterTrigger,
            orderedAfter demonstratedSource "Der vorgelegte Nachweis folgt auf die konkret nachgewiesene Erfüllung"
              provided byAgency afterPerformance]]
    .any [attempt,gap demonstratedSource "Ein ungeeigneter Einzelbeleg entscheidet noch nicht über die vorhandenen Erfüllungsnachweise"]
  | .absentInCheckedProceeding confirmed =>
    fact demonstratedSource "Vermittler hat die konkrete Erfüllung durch den Veranstalter im einschlägigen Verfahren nachgewiesen"
      (absentEvidence confirmed)
  | .unknown => gap demonstratedSource "Vermittlernachweis der konkreten Pflichterfüllung ist offen"
  | .disputed => fact demonstratedSource "Nachweis des Vermittlers ist streitig" .disputed

def Brokerage.substituteDuty (m : Brokerage) (seat : OrganiserSeat) (d : DutyAssignment)
    (performance : ComplianceAssessment) (b : Booking) (t : Trip) : Guard := .all [
  m.formed b t seatSource,seat.outside b t,d.bound b t,
  .deny (performance.organiserPerformanceShown d m b t)]

inductive DeclarationSubject where
  | defectNotice (defect : DefectRef) (reportsThisMangelInThisContract : Evidence)
  | otherPerformanceDeclaration (subject : String) (relatesToActualSupplyUnderThisContract : Evidence)
  | unrelated | unknown | disputed
  deriving Repr

structure IncomingDeclaration where
  delivery : Declaration
  subject : DeclarationSubject
  receiptAfterConclusionAtSharedTime : Evidence := .unknown
  deriving Repr

def IncomingDeclaration.authority (x : IncomingDeclaration) (m : Brokerage) (b : Booking) (t : Trip) : Guard := .all [
  m.formed b t receiveSource,
  .check "Erklärung stammt vom Reisenden und richtet sich an den vermittelnden Unternehmer genau seines Reisevertrags"
    (x.delivery.contract == b.contractId && x.delivery.sender == t.traveller && x.delivery.recipient == m.agent &&
     !x.delivery.issued.name.isEmpty),
  match x.subject with
  | .defectNotice reference reports => .all [
    .check "Anzeige bezeichnet einen konkreten Leistungsaspekt dieser Pauschalreise"
      (reference.contract == b.contractId && !reference.defect.isEmpty && !reference.service.isEmpty && !reference.issue.isEmpty),
    fact receiveSource "Reisender zeigt mit dieser Erklärung einen Reisemangel seines Pauschalreisevertrags an" reports]
  | .otherPerformanceDeclaration subject relates => .all [
    .check "Anderer Leistungsgegenstand ist konkret bezeichnet" !subject.isEmpty,
    fact receiveSource "Diese weitere Erklärung betrifft im gesetzlichen Sinn die Erbringung der konkreten Reiseleistungen" relates]
  | .unrelated => fact receiveSource "Erklärung betrifft die Erbringung der Reiseleistungen" .no
  | .unknown => gap receiveSource "Einordnung der Erklärung als Mängelanzeige oder andere Aussage zur Leistungserbringung"
  | .disputed => fact receiveSource "Bezug der Erklärung auf die Reiseleistungen ist streitig" .disputed]

def IncomingDeclaration.receipt (x : IncomingDeclaration) (m : Brokerage) (b : Booking) (t : Trip) : Guard × Option Tick :=
  let checked := x.delivery.delivered b t t.traveller m.agent receiveSource
  let guard := Guard.all [x.authority m b t,checked.1,
    b.withConclusion t receiveSource fun concluded =>
      match checked.2 with
      | none => gap receiveSource "Maßgeblicher Zugang der Erklärung beim Vermittler"
      | some receivedAt => .all [
        LinkedOnlineTravel.evidenceTimeline [concluded,x.delivery.issued] receiveSource,
        if concluded.name == x.delivery.issued.name then
          fact receiveSource "Vertragsschluss und gesonderte leistungsspezifische Erklärung verwenden dieselbe Ereigniskennung" .disputed
        else if concluded.atTime == receivedAt then
          fact receiveSource "Die leistungsspezifische Erklärung ging bei gleicher Zeitmarke nach Vertragsschluss zu"
            x.receiptAfterConclusionAtSharedTime
        else .check "Zugang der leistungsspezifischen Erklärung betrifft den bereits geschlossenen Reisevertrag"
          (concluded.atTime < receivedAt)]]
  (guard,if guard.established then checked.2 else none)

def IncomingDeclaration.asTravellerCommunication (x : IncomingDeclaration) (m : Brokerage) (b : Booking)
    (t : Trip) : TravellerCommunication := ⟨x.delivery,evidenceFrom (x.receipt m b t).1⟩

def IncomingDeclaration.forwardingOwed (x : IncomingDeclaration) (m : Brokerage) (b : Booking) (t : Trip) : Guard :=
  .all [(x.receipt m b t).1,
    fact relaySource "Vermittler hat den Veranstalter unverzüglich vom Inhalt der entgegengenommenen leistungsspezifischen Erklärung in Kenntnis zu setzen" .yes]

structure Forwarding where
  incomingId : String
  relay : Declaration
  reproducesTheRelevantOriginalDeclaration : Evidence := .unknown
  afterOriginalReceiptAtSameTime : Evidence := .unknown
  legallyPromptForThisNotification : Evidence := .unknown
  deriving Repr

def Forwarding.promptlyInformed (f : Forwarding) (x : IncomingDeclaration) (m : Brokerage) (b : Booking) (t : Trip) : Guard :=
  .all [x.forwardingOwed m b t,
    .check "Weiterleitung bezieht sich auf die tatsächlich empfangene Erklärung des Reisenden und hat eine eigene Kennung"
      (f.incomingId == x.delivery.issued.name && f.relay.issued.name != x.delivery.issued.name),
    fact relaySource "Veranstalter erhielt den rechtlich einschlägigen Inhalt exakt der weitergeleiteten Erklärung"
      f.reproducesTheRelevantOriginalDeclaration,
    b.withConclusion t relaySource (fun concluded => .all [
      LinkedOnlineTravel.evidenceTimeline [concluded,x.delivery.issued,f.relay.issued] relaySource,
      if concluded.name == f.relay.issued.name then
        fact relaySource "Vertragsschluss und gesonderte Weiterleitung verwenden dieselbe Ereigniskennung" .disputed
      else .top]),
    f.relay.withReceipt b t m.agent b.organiser relaySource fun _ =>
      match (x.receipt m b t).2 with
      | none => gap relaySource "Zeit des ursprünglichen Zugangs beim Vermittler"
      | some receivedAt =>
        if f.relay.issued.atTime == receivedAt then
          fact relaySource "Vermittler leitete bei gleicher Zeitmarke nach dem Empfang weiter" f.afterOriginalReceiptAtSameTime
        else .check "Vermittler gab die Weiterleitung nach seinem Empfang ab" (receivedAt < f.relay.issued.atTime),
    fact relaySource "Zugang der Weiterleitung beim Veranstalter erfolgte ohne schuldhaftes Zögern"
      f.legallyPromptForThisNotification]

end GermanLegalLean.BGB.PackageTravelAgency
