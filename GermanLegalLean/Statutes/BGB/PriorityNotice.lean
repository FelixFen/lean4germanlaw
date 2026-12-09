import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.PriorityNotice

open PerformanceBreach (Occurrence Record)

def claimSource := "bgb.883.1.1.suitable-claims"
def futureSource := "bgb.883.1.2.future-conditional"
def relativeSource := "bgb.883.2.1.relative-ineffectiveness"
def expandedSource := "bgb.883.2.2.enforcement-arrest-insolvency"
def rankSource := "bgb.883.3.1.priority"
def heirSource := "bgb.884.1.heir-liability"
def orderSource := "bgb.885.1.1.interim-order"
def authorizationSource := "bgb.885.1.1.authorization"
def dangerSource := "bgb.885.1.2.danger-exemption"
def referenceSource := "bgb.885.2.1.reference"
def removalSource := "bgb.886.1.permanent-defense"
def exclusionSource := "bgb.887.1.unknown-creditor-exclusion"
def extinctionSource := "bgb.887.2.final-order-extinction"
def consentSource := "bgb.888.1.1.required-consent"
def banSource := "bgb.888.2.1.disposition-ban"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def present (value : Option α) (label : String) (sources : List String)
    (guard : α → Guard) : Guard :=
  match value with | some known => guard known | none => .fact label .unknown sources

inductive AffectedObject where
  | parcel (parcel : String)
  | landRight (parcel right : String)
  deriving BEq, Repr

def AffectedObject.identified : AffectedObject → Bool
  | .parcel property => !property.isEmpty
  | .landRight property right => !property.isEmpty && !right.isEmpty

def AffectedObject.parcelId : AffectedObject → String
  | .parcel property | .landRight property _ => property

inductive ClaimDirection where
  | grant | extinguish | changeContent | changeRank | outsideScope
  deriving BEq, Repr

inductive ClaimStage where
  | existing | future | conditional | futureAndConditional | missing | unknown | disputed
  deriving BEq, Repr

def ClaimStage.supported : ClaimStage → Evidence
  | .existing | .future | .conditional | .futureAndConditional => .yes
  | .missing => .no
  | .unknown => .unknown
  | .disputed => .disputed

def ClaimStage.prospective : ClaimStage → Evidence
  | .future | .conditional | .futureAndConditional => .yes
  | .existing | .missing => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure Claim where
  id : String
  originalCreditor : String
  debtor : String
  target : AffectedObject
  requestedRight : String
  direction : ClaimDirection
  stageAtEntry : ClaimStage := .unknown
  determinateScope : Evidence := .unknown
  qualifiedLegalBasis : Evidence := .unknown
  deriving Repr

def Claim.suitable (claim : Claim) : Guard := .all [
  .check "Anspruch, Gläubiger, Schuldner, Grundstück und vom Anspruch betroffenes Recht sind konkret bezeichnet"
    (!claim.id.isEmpty && !claim.originalCreditor.isEmpty && !claim.debtor.isEmpty && claim.target.identified &&
      !claim.requestedRight.isEmpty),
  .check "Anspruch ist auf Einräumung, Aufhebung, Inhaltsänderung oder Rangänderung des Rechts gerichtet"
    (claim.direction != .outsideScope),
  .fact "Zum Bezugspunkt besteht ein vorhandener, künftiger oder bedingter Anspruch im geprüften Sinne"
    claim.stageAtEntry.supported [claimSource],
  .fact "Der zu sichernde Anspruch ist nach Gegenstand und Umfang rechtlich hinreichend bestimmt"
    claim.determinateScope [claimSource],
  .fact "Vormerkungsfähige Anspruchsgrundlage und Grundstücksbezug des bezeichneten Rechts sind rechtlich festgestellt"
    claim.qualifiedLegalBasis [claimSource]]

def securityOptionRule (claim : Claim) : Branch String :=
  finding "notice-security-option" [claimSource] claim.id
    "Der bezeichnete Anspruch kann durch eine Vormerkung im Grundbuch gesichert werden." claim.suitable

def futureSecurityRule (claim : Claim) : Branch String :=
  finding "notice-future-or-conditional" [futureSource, claimSource] claim.id
    "Die Eintragung ist zur Sicherung dieses künftigen oder bedingten Anspruchs zulässig."
    (.all [claim.suitable, .fact "Der vormerkungsfähige Anspruch ist künftig oder bedingt"
      claim.stageAtEntry.prospective [futureSource]])

structure NoticeEntry where
  observation : Occurrence
  notice : String
  claim : String
  registry : String
  target : AffectedObject
  beneficiary : String
  exactEntry : Evidence := .unknown
  deriving Repr

structure InterimOrder where
  observation : Occurrence
  notice : String
  claim : String
  docket : String
  otherwiseOperative : Evidence := .unknown
  dangerMadeCredible : Evidence := .unknown
  deriving Repr

structure AffectedAuthorization where
  observation : Occurrence
  notice : String
  claim : String
  holder : String
  target : AffectedObject
  instrument : String
  otherwiseValid : Evidence := .unknown
  deriving Repr

structure Notice where
  id : String
  claim : Claim
  affectedHolderAtEntry : String
  registry : String
  registryCompetent : Evidence := .unknown
  entry : Record NoticeEntry := {}
  order : Record InterimOrder := {}
  authorization : Record AffectedAuthorization := {}
  deriving Repr

def Notice.scope (n : Notice) : Guard := .all [n.claim.suitable,
  .check "Vormerkung, betroffener Rechtsinhaber und Grundbuchamt sind bezeichnet"
    (!n.id.isEmpty && !n.affectedHolderAtEntry.isEmpty && !n.registry.isEmpty),
  .fact "Das bezeichnete Grundbuchamt ist für das Grundstück zuständig" n.registryCompetent [claimSource]]

def Notice.orderAt (n : Notice) (time : Tick) (document : Option String := none) : Guard :=
  n.order.guard "Einstweilige Verfügung zur Vormerkung" [orderSource] fun order => .all [
    order.observation.observed time "Eintragungsfähige einstweilige Verfügung" [orderSource],
    .check "Die einstweilige Verfügung betrifft die Vormerkung für gerade diesen Anspruch"
      (order.notice == n.id && order.claim == n.claim.id && !order.docket.isEmpty &&
        document.all (· == order.docket)),
    .fact "Die einstweilige Verfügung ist nach den im Übrigen einschlägigen Verfahrensregeln wirksam"
      order.otherwiseOperative [orderSource]]

def Notice.authorizationAt (n : Notice) (time : Tick) (document : Option String := none) : Guard :=
  n.authorization.guard "Eintragungsbewilligung des betroffenen Rechtsinhabers" [authorizationSource] fun auth => .all [
    auth.observation.observed time "Eintragungsbewilligung für die Vormerkung" [authorizationSource],
    .check "Bewilligung betrifft gerade diesen Anspruch, dieses Grundstück oder Recht und den davon betroffenen Rechtsinhaber"
      (auth.notice == n.id && auth.claim == n.claim.id && auth.holder == n.affectedHolderAtEntry &&
        auth.target == n.claim.target && !auth.instrument.isEmpty && document.all (· == auth.instrument)),
    .fact "Die Bewilligung ist für diesen Vorgang verfahrensrechtlich wirksam"
      auth.otherwiseValid [authorizationSource]]

def Notice.registeredAt (n : Notice) (time : Tick) : Guard := .all [n.scope,
  n.entry.guard "Einschlägige Grundbucheintragung der Vormerkung" [claimSource] fun entry => .all [
    entry.observation.observed time "Vormerkung im Grundbuch eingetragen" [claimSource],
    .check "Eintragung benennt den zu sichernden Anspruch, die richtige Vormerkung, den ursprünglichen Berechtigten und das betroffene Grundstück oder Recht"
      (entry.notice == n.id && entry.claim == n.claim.id && entry.registry == n.registry &&
        entry.target == n.claim.target && entry.beneficiary == n.claim.originalCreditor),
    .fact "Die Eintragung ist für den konkreten Sicherungsvorgang objektiv bestätigt"
      entry.exactEntry [claimSource],
    .any [n.orderAt entry.observation.atTime, n.authorizationAt entry.observation.atTime]]]

def Notice.entryTime (n : Notice) : Option Tick := n.entry.selected.map (·.observation.atTime)

def registeredSecurityRule (n : Notice) (time : Tick) : Branch String :=
  finding "notice-registered-security" [claimSource, orderSource, authorizationSource] n.id
    "Eintragung und eine eingetragene Anspruchssicherung tragende Grundlage sind für die bezeichnete Vormerkung belegt."
    (n.registeredAt time) n.entryTime

def orderBasisRule (n : Notice) (time : Tick) : Branch String :=
  finding "notice-order-basis" [orderSource] n.id
    "Die konkret bezeichnete einstweilige Verfügung ist eine Eintragungsgrundlage."
    (.all [n.scope, n.orderAt time])

def authorizationBasisRule (n : Notice) (time : Tick) : Branch String :=
  finding "notice-authorization-basis" [authorizationSource] n.id
    "Die Bewilligung des von der Vormerkung betroffenen Rechtsinhabers ist als Eintragungsgrundlage belegt."
    (.all [n.scope, n.authorizationAt time])

def dangerRequirementRule (n : Notice) (time : Tick) : Branch String :=
  finding "notice-no-danger-necessary" [dangerSource] n.id
    "Für die einstweilige Verfügung zur Vormerkung ist die Glaubhaftmachung einer Anspruchsgefährdung entbehrlich."
    (.all [n.scope, n.orderAt time])

inductive ReferenceDocument where
  | interimOrder | authorization
  deriving Repr

structure NoticeReference where
  documentKind : ReferenceDocument
  documentId : String
  recordedReference : Evidence := .unknown
  clarifiesSecuredClaim : Evidence := .unknown
  deriving Repr

def referenceRule (n : Notice) (ref : NoticeReference) (time : Tick) : Branch String :=
  finding "notice-reference" [referenceSource] n.id
    "Die eingetragene Bezugnahme kann den bezeichneten gesicherten Anspruch näher bezeichnen."
    (.all [n.registeredAt time,
      .fact "Die Bezugnahme steht im Eintrag gerade dieser Vormerkung" ref.recordedReference [referenceSource],
      .fact "Die Bezugnahme erläutert den konkret gesicherten Anspruch" ref.clarifiesSecuredClaim [referenceSource],
      present n.entryTime "Zeitpunkt der Eintragung mit Bezugnahme" [referenceSource] fun t =>
        match ref.documentKind with
        | .interimOrder => n.orderAt t (some ref.documentId)
        | .authorization => n.authorizationAt t (some ref.documentId)]) n.entryTime

structure FinalExclusion where
  finality : Occurrence
  notice : String
  claim : String
  operativeExclusionOrder : Evidence := .unknown
  deriving Repr

def FinalExclusion.matchesAt (order : FinalExclusion) (notice : Notice) (time : Tick) : Guard := .all [
  order.finality.observed time "Eintritt der Rechtskraft des Ausschließungsbeschlusses" [extinctionSource],
  .check "Ausschließungsbeschluss betrifft gerade diese Vormerkung und diesen Anspruch"
    (order.notice == notice.id && order.claim == notice.claim.id),
  present notice.entryTime "Für den Ausschluss maßgeblicher Eintrag" [extinctionSource] fun entry =>
    .check "Rechtskraft ist frühestens nach dem Entstehen der Vormerkung eingetreten" (entry ≤ order.finality.atTime),
  .fact "Ein wirksamer gerichtlicher Ausschließungsbeschluss ist festgestellt"
    order.operativeExclusionOrder [extinctionSource]]

structure CreditorTransition where
  observation : Occurrence
  notice : String
  claim : String
  fromCreditor : String
  toCreditor : String
  claimTransferred : Evidence := .unknown
  noticeFollowsClaim : Evidence := .unknown
  deriving Repr

inductive Beneficiary where
  | original (creditor : String)
  | successor (transition : CreditorTransition)
  | unknown | disputed
  deriving Repr

def Beneficiary.identifiedAs (b : Beneficiary) (party : String) (notice : Notice) (time : Tick) : Guard :=
  match b with
  | .original creditor => .check "Betroffene Person ist der weiterhin gesicherte ursprüngliche Gläubiger"
      (creditor == notice.claim.originalCreditor && creditor == party)
  | .successor event => .all [event.observation.observed time "Übergang der gesicherten Forderung" [relativeSource],
      .check "Übergang betrifft gerade diese Forderung und Vormerkung zur Rechtsnachfolge der bezeichneten Person"
        (event.notice == notice.id && event.claim == notice.claim.id && event.fromCreditor == notice.claim.originalCreditor &&
          !event.toCreditor.isEmpty && event.toCreditor == party),
      .fact "Die gesicherte Forderung ist rechtlich auf die bezeichnete Person übergegangen"
        event.claimTransferred [relativeSource],
      .fact "Die Vormerkung schützt nach gesonderter rechtlicher Prüfung diese Rechtsnachfolgerin"
        event.noticeFollowsClaim [relativeSource]]
  | .unknown => .fact "Berechtigte Person der Vormerkung" .unknown [relativeSource]
  | .disputed => .fact "Berechtigte Person der Vormerkung" .disputed [relativeSource]

structure Security where
  notice : Notice
  beneficiary : Beneficiary
  otherwiseSubsists : Evidence := .unknown
  exclusion : Record FinalExclusion := {}
  deriving Repr

def Security.protectsAt (s : Security) (party : String) (time : Tick) : Guard := .all [
  s.notice.registeredAt time, s.beneficiary.identifiedAs party s.notice time,
  .fact "Anspruch und Vormerkung bestehen abgesehen vom konkret geprüften Ausschluss im bezeichneten Umfang fort"
    s.otherwiseSubsists [relativeSource],
  .deny (s.exclusion.guard "Rechtskräftiger Ausschließungsbeschluss für diese Vormerkung"
    [extinctionSource] (fun decision => decision.matchesAt s.notice time))]

def excludedNoticeRule (s : Security) (time : Tick) : Branch String :=
  finding "notice-extinguished" [extinctionSource] s.notice.id
    "Mit der Rechtskraft des konkreten Ausschließungsbeschlusses erlischt die Wirkung der Vormerkung."
    (.all [s.notice.registeredAt time,
      .fact "Die Sicherungswirkung bestand vor dem geprüften Ausschluss im Übrigen fort"
        s.otherwiseSubsists [extinctionSource],
      s.exclusion.guard "Ausschließungsbeschluss" [extinctionSource] (fun decision => decision.matchesAt s.notice time)])
    (s.exclusion.selected.map (·.finality.atTime))

inductive DispositionMode where
  | transaction | execution | arrest | insolvencyAdministrator | unknown | disputed
  deriving Repr

def DispositionMode.recognized : DispositionMode → Evidence
  | .unknown => .unknown | .disputed => .disputed | _ => .yes

def DispositionMode.extended : DispositionMode → Evidence
  | .execution | .arrest | .insolvencyAdministrator => .yes
  | .transaction => .no | .unknown => .unknown | .disputed => .disputed

structure LaterDisposition where
  id : String
  observation : Occurrence
  target : AffectedObject
  mode : DispositionMode
  actor : String
  tookEffectInOtherRespects : Evidence := .unknown
  priorityFromEarlierPosition : Evidence := .unknown
  deriving Repr

inductive Impairment where
  | defeats | impairs | none | unknown | disputed
  deriving Repr

def Impairment.classified : Impairment → Evidence
  | .defeats | .impairs => .yes | .none => .no | .unknown => .unknown | .disputed => .disputed

structure AffectedPart where
  id : String
  claim : String
  disposition : String
  relation : Impairment
  deriving Repr

structure RelativeEffect where
  security : Security
  disposition : LaterDisposition
  beneficiary : String
  part : AffectedPart
  asOf : Tick
  deriving Repr

def RelativeEffect.effectReferenceTime (f : RelativeEffect) : Tick :=
  match f.security.beneficiary with
  | .successor event => max f.disposition.observation.atTime event.observation.atTime
  | _ => f.disposition.observation.atTime

def LaterDisposition.inScope (d : LaterDisposition) (claim : Claim) (time : Tick) (source : String) : Guard := .all [
  .check "Verfügung, verfügungsbeteiligte Person und betroffenes Grundbuchobjekt sind identifiziert"
    (!d.id.isEmpty && !d.actor.isEmpty && d.target.identified && d.target.parcelId == claim.target.parcelId),
  d.observation.observed time "Rechtlich maßgeblicher Zeitpunkt der Verfügung" [source],
  .fact "Der geprüfte Akt ist nach seinen sonstigen Voraussetzungen als Verfügung festgestellt"
    d.tookEffectInOtherRespects [source],
  .fact "Art der Verfügung ist rechtlich bestimmt" d.mode.recognized [source]]

def RelativeEffect.inScope (f : RelativeEffect) : Guard :=
  let n := f.security.notice
  let d := f.disposition
  .all [f.security.protectsAt f.beneficiary f.asOf, d.inScope n.claim f.asOf relativeSource,
    present n.entryTime "Eintragung der Vormerkung als maßgeblicher Zeitpunkt" [relativeSource] fun time =>
      .check s!"Die Verfügung zu t={d.observation.atTime} folgt der Vormerkung zu t={time}" (time < d.observation.atTime),
    .deny (.fact "Eine vorrangige frühere Erwerbsposition des Dritten ist für diesen Vorgang separat rechtlich bestätigt"
      d.priorityFromEarlierPosition [relativeSource]),
    .check "Der konkret bezeichnete Teil betrifft genau diesen Anspruch und diese Verfügung"
      (!f.part.id.isEmpty && f.part.claim == n.claim.id && f.part.disposition == d.id)]

def RelativeEffect.impairs (f : RelativeEffect) : Guard :=
  .fact "Die Verfügung vereitelt oder beeinträchtigt den gesicherten Anspruch in genau diesem Teil"
    f.part.relation.classified [relativeSource]

def RelativeEffect.guard (f : RelativeEffect) : Guard := .all [f.inScope, f.impairs]

def relativeIneffectivenessRule (f : RelativeEffect) : Branch String :=
  finding "notice-relative-ineffectiveness" [relativeSource] f.disposition.id
    s!"Die Verfügung ist gegenüber {f.beneficiary} im bezeichneten Teil {f.part.id} unwirksam."
    f.guard (some f.effectReferenceTime)

def unaffectedPartRule (f : RelativeEffect) : Branch String :=
  finding "notice-unaffected-part" [relativeSource] f.disposition.id
    s!"Eine Beeinträchtigung des gesicherten Anspruchs im Teil {f.part.id} ist ausdrücklich ausgeschlossen."
    (.all [f.inScope, .deny f.impairs])

def expandedDispositionRule (f : RelativeEffect) : Branch String :=
  finding "notice-enforcement-arrest-insolvency" [expandedSource, relativeSource] f.disposition.id
    "Die relative Schutzwirkung erfasst auch diese Verfügung im gesetzlich bezeichneten Vollstreckungs-, Arrest- oder Insolvenzpfad."
    (.all [f.guard, .fact "Verfügung im Wege der Zwangsvollstreckung, Arrestvollziehung oder durch den Insolvenzverwalter"
      f.disposition.mode.extended [expandedSource]]) (some f.effectReferenceTime)

structure GrantedRight where
  observation : Occurrence
  claim : String
  right : String
  beneficiary : String
  effectiveGrant : Evidence := .unknown
  deriving Repr

def securedPriorityRule (s : Security) (grant : GrantedRight) (time : Tick) : Branch String :=
  let claim := s.notice.claim
  finding "notice-priority-anchor" [rankSource] grant.right
    "Für den Rang des aufgrund dieses Anspruchs eingeräumten Rechts ist der Eintrag der Vormerkung maßgeblich."
    (.all [grant.observation.observed time "Einräumung des bezeichneten Rechts" [rankSource],
      s.protectsAt grant.beneficiary grant.observation.atTime,
      .check "Der gesicherte Anspruch ist auf Einräumung genau des erworbenen Rechts gerichtet"
        (claim.direction == .grant && grant.claim == claim.id && grant.right == claim.requestedRight),
      .fact "Das Recht wurde aufgrund des gesicherten Anspruchs wirksam eingeräumt" grant.effectiveGrant [rankSource]]) s.notice.entryTime

structure EstateIssue where
  security : Security
  beneficiary : String
  heir : String
  decedent : String
  succession : Occurrence
  legallyHeirOfDebtor : Evidence := .unknown
  portion : String
  portionSecured : Evidence := .unknown
  liabilityLimitationAtIssue : Evidence := .unknown
  asOf : Tick
  deriving Repr

def heirLiabilityRule (f : EstateIssue) : Branch String :=
  finding "notice-heir-liability" [heirSource] f.heir
    s!"{f.heir} kann sich gegenüber {f.beneficiary} im gesicherten Teil {f.portion} nicht auf die bezeichnete Haftungsbeschränkung berufen."
    (.all [f.security.protectsAt f.beneficiary f.asOf,
      f.succession.observed f.asOf "Erbfall des Verpflichteten" [heirSource],
      .check "Erbe und Erblasser dieses Anspruchs sowie dessen Teil sind bezeichnet"
        (!f.heir.isEmpty && f.heir != f.decedent && f.decedent == f.security.notice.claim.debtor && !f.portion.isEmpty),
      .fact "Die bezeichnete Person ist Erbe gerade des Verpflichteten" f.legallyHeirOfDebtor [heirSource],
      .fact "Bezeichneter Anspruchsteil ist von der Vormerkung gesichert" f.portionSecured [heirSource],
      .fact "Die benannte erbrechtliche Haftungsbeschränkung steht für diesen Anspruch im Raum"
        f.liabilityLimitationAtIssue [heirSource]])

inductive DefenseDuration where
  | permanent | temporary | unknown | disputed
  deriving Repr

def DefenseDuration.permanence : DefenseDuration → Evidence
  | .permanent => .yes | .temporary => .no | .unknown => .unknown | .disputed => .disputed

structure Defense where
  id : String
  holder : String
  target : AffectedObject
  claim : String
  holderCurrentlyAffected : Evidence := .unknown
  legallyAvailableAgainstClaim : Evidence := .unknown
  duration : DefenseDuration := .unknown
  deriving Repr

def removalClaimRule (s : Security) (creditor : String) (defense : Defense) (time : Tick) : Branch String :=
  let claim := s.notice.claim
  finding "notice-removal-claim" [removalSource] s.notice.id
    s!"{defense.holder} kann von {creditor} die Beseitigung der Vormerkung verlangen."
    (.all [s.protectsAt creditor time,
      .check "Einrede, betroffener Inhaber, Grundstück oder Recht und gesicherter Anspruch sind zugeordnet"
        (!defense.id.isEmpty && !defense.holder.isEmpty && defense.claim == claim.id && defense.target == claim.target),
      .fact "Einredender ist von der Vormerkung am bezeichneten Grundstück oder Recht betroffen"
        defense.holderCurrentlyAffected [removalSource],
      .fact "Er verfügt über die bezeichnete Einrede gegen den gesicherten Anspruch"
        defense.legallyAvailableAgainstClaim [removalSource],
      .fact "Die Einrede schließt die Geltendmachung des gesicherten Anspruchs dauernd aus"
        defense.duration.permanence [removalSource]])

inductive PaymentSchedule where
  | noCalendarDate
  | fixedCalendarDate (boundary : Tick) (legallyDetermined : Evidence)
  | unknown | disputed
  deriving Repr

structure Section1170Window where
  lastRelevantEntry : Occurrence
  entryRelatesToNotice : Evidence := .unknown
  paymentSchedule : PaymentSchedule := .unknown
  startAt : Option Tick := none
  firstExpiredAt : Option Tick := none
  tenYearWindowLegallyDetermined : Evidence := .unknown
  ownerAcknowledgedUnder212WithinWindow : Evidence := .unknown
  deriving Repr

def Section1170Window.expiredAt (w : Section1170Window) (asOf : Tick) : Guard := .all [
  w.lastRelevantEntry.observed asOf "Letzte einschlägige Grundbucheintragung zur Vormerkung" [exclusionSource],
  .fact "Der bezeichnete Zeitpunkt gehört zur letzten auf das vormerkungsgesicherte Recht bezogenen Eintragung"
    w.entryRelatesToNotice [exclusionSource],
  .fact "Beginn und Ablauf der entsprechenden Zehnjahresfrist sind rechtlich bestimmt"
    w.tenYearWindowLegallyDetermined [exclusionSource],
  present w.startAt "Rechtlich bestimmter Beginn der Zehnjahresfrist" [exclusionSource] fun start => .all [
    .check "Frist beginnt frühestens mit der letzten einschlägigen Eintragung" (w.lastRelevantEntry.atTime ≤ start),
    (match w.paymentSchedule with
      | .noCalendarDate => .deny (.fact "Kalendermäßig bestimmte Zahlungszeit" .no [exclusionSource])
      | .fixedCalendarDate boundary determined => .all [
          .fact "Ablauf des kalendermäßig bestimmten Zahlungstags ist rechtlich belegt" determined [exclusionSource],
          .check "Frist beginnt frühestens mit Ablauf des Zahlungstags" (boundary ≤ start)]
      | .unknown => .fact "Kalendermäßige Zahlungszeit und gegebenenfalls Ablauf des Zahlungstags" .unknown [exclusionSource]
      | .disputed => .fact "Kalendermäßige Zahlungszeit und gegebenenfalls Ablauf des Zahlungstags" .disputed [exclusionSource]),
    present w.firstExpiredAt "Erste Zeitmarke nach Ablauf der Zehnjahresfrist" [exclusionSource] fun expired =>
      .check s!"Erste Zeitmarke nach Fristablauf t={expired} ist nach Beginn und bis zum Bewertungszeitpunkt erreicht"
        (start < expired && expired ≤ asOf)],
  .deny (.fact "Eigentümer hat das Recht innerhalb der Frist in einer nach § 212 Abs. 1 Nr. 1 geeigneten Weise anerkannt"
    w.ownerAcknowledgedUnder212WithinWindow [exclusionSource])]

structure ExclusionFacts where
  security : Security
  unknownCreditor : Evidence := .unknown
  window : Section1170Window
  asOf : Tick
  deriving Repr

def creditorExclusionRule (f : ExclusionFacts) : Branch String :=
  finding "notice-creditor-exclusion-possible" [exclusionSource] f.security.notice.id
    "Die sachlichen Voraussetzungen des Ausschlusses des unbekannten Vormerkungsgläubigers im Aufgebotsverfahren sind belegt."
    (.all [f.security.notice.registeredAt f.asOf,
      .fact "Die Vormerkung sichert den Anspruch im geprüften Zeitraum" f.security.otherwiseSubsists [exclusionSource],
      .fact "Der Gläubiger ist nach der maßgeblichen rechtlichen Prüfung unbekannt" f.unknownCreditor [exclusionSource],
      present f.security.notice.entryTime "Eintragung dieser Vormerkung vor oder als letzte einschlägige Eintragung" [exclusionSource] fun entry =>
        .check "Letzte einschlägige Eintragung liegt frühestens bei der Eintragung der Vormerkung"
          (entry ≤ f.window.lastRelevantEntry.atTime),
      f.window.expiredAt f.asOf])

inductive AcquiredInterest where
  | registeredRight (right : String)
  | rightOnRegisteredRight (registered right : String)
  | otherwise
  deriving Repr

def AcquiredInterest.identified : AcquiredInterest → Bool
  | .registeredRight right => !right.isEmpty
  | .rightOnRegisteredRight parent right => !parent.isEmpty && !right.isEmpty && parent != right
  | .otherwise => false

structure LaterAcquisition where
  id : String
  disposition : String
  acquirer : String
  interest : AcquiredInterest
  observation : Occurrence
  acquisitionInOtherRespectsProved : Evidence := .unknown
  deriving Repr

inductive RegisterAction where
  | entry (right : String)
  | deletion (right : String)
  deriving Repr

def RegisterAction.right : RegisterAction → String
  | .entry right | .deletion right => right

def RegisterAction.description : RegisterAction → String
  | .entry right => s!"Eintragung von {right}"
  | .deletion right => s!"Löschung von {right}"

structure ConsentDemand where
  creditor : String
  against : String
  claim : String
  acquisition : String
  affectedPart : String
  action : RegisterAction
  acquisitionMatchesAffectedPart : Evidence := .unknown
  legallyNecessaryForRealization : Evidence := .unknown
  claimRealizableAtAssessment : Evidence := .unknown
  deriving Repr

def ConsentDemand.requirements (d : ConsentDemand) (claim : Claim) (disposition : LaterDisposition)
    (acquisition : LaterAcquisition) (beneficiary part : String) (time : Tick) (source : String) : Guard := .all [
  acquisition.observation.observed time "Anderweitiger Rechtserwerb" [source],
  .check "Rechtserwerb ist derselben Verfügung zugeordnet und liegt frühestens in ihrem maßgeblichen Zeitpunkt"
    (!acquisition.id.isEmpty && !acquisition.acquirer.isEmpty && acquisition.disposition == disposition.id &&
      disposition.observation.atTime ≤ acquisition.observation.atTime),
  .check "Erworben ist ein eingetragenes Recht oder ein Recht an einem solchen Recht" acquisition.interest.identified,
  .fact "Der Erwerb ohne die relative Schutzwirkung ist rechtlich festgestellt"
    acquisition.acquisitionInOtherRespectsProved [source],
  .check "Zustimmungsverlangen richtet sich an den richtigen Erwerber für den richtigen Anspruch, Erwerb und Wirkungsteil"
    (!d.action.right.isEmpty && d.claim == claim.id && d.creditor == beneficiary && d.against == acquisition.acquirer &&
      d.acquisition == acquisition.id && d.affectedPart == part),
  .fact "Das erworbene Recht ist dem konkret beeinträchtigenden Teil zugeordnet"
    d.acquisitionMatchesAffectedPart [source],
  .fact "Genau diese Eintragung oder Löschung ist zur Verwirklichung des im bezeichneten Teil geschützten Anspruchs erforderlich"
    d.legallyNecessaryForRealization [source],
  .fact "Der gesicherte Anspruch kann zu diesem Bewertungszeitpunkt verwirklicht werden"
    d.claimRealizableAtAssessment [source]]

def consentClaimRule (effect : RelativeEffect) (acquisition : LaterAcquisition) (d : ConsentDemand) : Branch String :=
  finding "notice-required-consent" [consentSource, relativeSource] acquisition.id
    s!"{d.creditor} kann vom Erwerber {d.against} die Zustimmung zur {d.action.description} verlangen."
    (.all [effect.guard,
      d.requirements effect.security.notice.claim effect.disposition acquisition effect.beneficiary effect.part.id effect.asOf consentSource])

inductive BanKind where
  | statutory | courtOrAuthority | merelyContractual | unknown | disputed
  deriving Repr

def BanKind.isQualified : BanKind → Evidence
  | .statutory | .courtOrAuthority => .yes
  | .merelyContractual => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure DispositionBan where
  id : String
  effectiveAt : Occurrence
  kind : BanKind
  claim : String
  beneficiary : String
  affectedPart : String
  disposition : String
  securedClaimAtDisposition : Evidence := .unknown
  relativeIneffectivenessOnViolation : Evidence := .unknown
  deriving Repr

def consentUnderBanRule (claim : Claim) (disposition : LaterDisposition) (ban : DispositionBan)
    (acquisition : LaterAcquisition) (d : ConsentDemand) (time : Tick) : Branch String :=
  finding "notice-consent-under-ban" [banSource] acquisition.id
    s!"Wegen des Veräußerungsverbots kann {d.creditor} vom Erwerber {d.against} die Zustimmung zur {d.action.description} verlangen."
    (.all [disposition.inScope claim time banSource,
      ban.effectiveAt.observed disposition.observation.atTime "Einschlägiges Veräußerungsverbot in Kraft" [banSource],
      .check "Verbot ist dem Anspruch, der geschützten Person, der konkreten Verfügung und dem bezeichneten Teil zugeordnet"
        (!ban.id.isEmpty && !ban.beneficiary.isEmpty && !ban.affectedPart.isEmpty && ban.claim == claim.id &&
          ban.disposition == disposition.id),
      .fact "Verbot ist ein gesetzliches oder zuständig hoheitlich angeordnetes Veräußerungsverbot der einschlägigen Art"
        ban.kind.isQualified [banSource],
      .fact "Das Veräußerungsverbot sichert den bezeichneten Anspruch genau dieser Person"
        ban.securedClaimAtDisposition [banSource],
      .fact "Der konkrete Erwerb ist wegen dieses Verbots in diesem Teil gegenüber der geschützten Person rechtlich unwirksam"
        ban.relativeIneffectivenessOnViolation [banSource],
      d.requirements claim disposition acquisition ban.beneficiary ban.affectedPart time banSource])

private def asOf : Tick := 30

private def occurred (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩

private def closed (event : α) : Record α := ⟨some event, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

private def unresolved (b : Branch String) : Bool := !b.supported && !b.guard.established false

private def parcel : AffectedObject := .parcel "Grundstück P"

private def claim : Claim := ⟨"Anspruch A1", "B", "A", parcel, "Eigentum B", .grant, .existing, .yes, .yes⟩

private def noticeEntry : NoticeEntry :=
  ⟨occurred "Vormerkung" 5, "Vormerkung V", claim.id, "Grundbuchamt G", parcel, "B", .yes⟩

private def order : InterimOrder := ⟨occurred "Einstweilige Verfügung" 3, noticeEntry.notice, claim.id, "G 23/1", .yes, .no⟩

private def authorization : AffectedAuthorization :=
  ⟨occurred "Bewilligung" 3, noticeEntry.notice, claim.id, "E", parcel, "Bewilligung E/1", .yes⟩

private def notice : Notice := {
  id := noticeEntry.notice
  claim
  affectedHolderAtEntry := "E"
  registry := noticeEntry.registry
  registryCompetent := .yes
  entry := closed noticeEntry
  order := absent
  authorization := closed authorization
}

private def byOrder : Notice := { notice with order := closed order, authorization := absent }

private def referenceByOrder : NoticeReference := ⟨.interimOrder, order.docket, .yes, .yes⟩

private def referenceByAuthorization : NoticeReference := ⟨.authorization, authorization.instrument, .yes, .yes⟩

private def security : Security := ⟨notice, .original "B", .yes, absent⟩

private def disposition : LaterDisposition :=
  ⟨"Verfügung D1", occurred "Anderweitige Verfügung" 12, parcel, .transaction, "E", .yes, .no⟩

private def part : AffectedPart := ⟨"Teil X", claim.id, disposition.id, .impairs⟩

private def relative : RelativeEffect := ⟨security, disposition, "B", part, asOf⟩

private def successor : CreditorTransition :=
  ⟨occurred "Rechtsnachfolge" 17, notice.id, claim.id, "B", "N", .yes, .yes⟩

private def successorRelative : RelativeEffect :=
  { relative with security := { security with beneficiary := .successor successor }, beneficiary := "N" }

private def granted : GrantedRight := ⟨occurred "Einräumung" 22, claim.id, claim.requestedRight, "B", .yes⟩

private def estate : EstateIssue := ⟨security, "B", "H", claim.debtor, occurred "Erbfall" 13, .yes,
  "Teil X", .yes, .yes, asOf⟩

private def defense : Defense := ⟨"Einrede E1", "E", parcel, claim.id, .yes, .yes, .permanent⟩

private def window : Section1170Window := {
  lastRelevantEntry := occurred "Letzter einschlägiger Eintrag" 7
  entryRelatesToNotice := .yes
  paymentSchedule := .fixedCalendarDate 9 .yes
  startAt := some 9
  firstExpiredAt := some 20
  tenYearWindowLegallyDetermined := .yes
  ownerAcknowledgedUnder212WithinWindow := .no
}

private def exclusion : ExclusionFacts := ⟨{ security with beneficiary := .unknown }, .yes, window, asOf⟩

private def finalOrder : FinalExclusion := ⟨occurred "Rechtskraft" 18, notice.id, claim.id, .yes⟩

private def excluded : Security := { security with exclusion := closed finalOrder }

private def acquisition : LaterAcquisition :=
  ⟨"Erwerb K", disposition.id, "K", .registeredRight "Recht K", occurred "Erwerb" 12, .yes⟩

private def demand : ConsentDemand :=
  ⟨"B", "K", claim.id, acquisition.id, part.id, .entry claim.requestedRight, .yes, .yes, .yes⟩

private def ban : DispositionBan :=
  ⟨"Veräußerungsverbot U", occurred "Verbotsbeginn" 7, .courtOrAuthority, claim.id, "B", part.id, disposition.id, .yes, .yes⟩

theorem orderGuardIndependentOfDanger (n : Notice) (original : InterimOrder) (time : Tick) (first second : Evidence) :
    ({ n with order := closed { original with dangerMadeCredible := first } }).orderAt time =
      ({ n with order := closed { original with dangerMadeCredible := second } }).orderAt time := rfl

theorem claimAndRegistrationCases :
    (securityOptionRule claim).supported = true ∧
    (securityOptionRule { claim with direction := .extinguish, target := .landRight "Grundstück P" "R" }).supported = true ∧
    (securityOptionRule { claim with direction := .changeContent }).supported = true ∧
    (securityOptionRule { claim with direction := .changeRank }).supported = true ∧
    (futureSecurityRule { claim with stageAtEntry := .future }).supported = true ∧
    (futureSecurityRule { claim with stageAtEntry := .conditional }).supported = true ∧
    (securityOptionRule { claim with stageAtEntry := .missing }).guard.established false = true ∧
    unresolved (securityOptionRule { claim with stageAtEntry := .future, qualifiedLegalBasis := .unknown }) = true ∧
    (registeredSecurityRule notice asOf).supported = true ∧
    (registeredSecurityRule { notice with entry := absent } asOf).guard.established false = true := by decide

theorem noticeGroundCases :
    (authorizationBasisRule notice asOf).supported = true ∧
    (authorizationBasisRule { notice with authorization := closed { authorization with holder := claim.debtor } } asOf).guard.established false = true ∧
    (registeredSecurityRule byOrder asOf).supported = true ∧
    (orderBasisRule byOrder asOf).supported = true ∧
    (dangerRequirementRule byOrder asOf).supported = true ∧
    unresolved (orderBasisRule { byOrder with order := closed { order with otherwiseOperative := .unknown } } asOf) = true ∧
    (referenceRule byOrder referenceByOrder asOf).supported = true ∧
    (referenceRule notice referenceByAuthorization asOf).supported = true ∧
    (referenceRule byOrder { referenceByOrder with documentId := "Anderer Beschluss" } asOf).guard.established false = true := by decide

theorem relativeEffectCases :
    (relativeIneffectivenessRule relative).supported = true ∧
    (relativeIneffectivenessRule { relative with part := { part with relation := .defeats } }).supported = true ∧
    (relativeIneffectivenessRule { relative with part := { part with id := "Teil Y", relation := .none } }).guard.established false = true ∧
    (unaffectedPartRule { relative with part := { part with id := "Teil Y", relation := .none } }).supported = true ∧
    (relativeIneffectivenessRule { relative with beneficiary := "D" }).guard.established false = true ∧
    (relativeIneffectivenessRule { relative with disposition := { disposition with
      observation := occurred "Vor der Eintragung" 4 } }).guard.established false = true ∧
    (relativeIneffectivenessRule { relative with disposition := { disposition with
      observation := occurred "Gleichzeitig" 5 } }).guard.established false = true ∧
    (relativeIneffectivenessRule { relative with disposition := { disposition with
      tookEffectInOtherRespects := .no } }).guard.established false = true ∧
    (relativeIneffectivenessRule { relative with disposition := { disposition with
      priorityFromEarlierPosition := .yes } }).guard.established false = true ∧
    unresolved (relativeIneffectivenessRule { relative with part := { part with relation := .unknown } }) = true ∧
    (relativeIneffectivenessRule successorRelative).supported = true ∧
    (relativeIneffectivenessRule successorRelative).eventAt = some 17 ∧
    unresolved (relativeIneffectivenessRule { successorRelative with security := { security with
      beneficiary := .successor { successor with noticeFollowsClaim := .unknown } } }) = true := by decide

theorem executionAndPriorityCases :
    (expandedDispositionRule { relative with disposition := { disposition with mode := .execution } }).supported = true ∧
    (expandedDispositionRule { relative with disposition := { disposition with mode := .arrest } }).supported = true ∧
    (expandedDispositionRule { relative with disposition := { disposition with mode := .insolvencyAdministrator } }).supported = true ∧
    (expandedDispositionRule relative).guard.established false = true ∧
    (securedPriorityRule security granted asOf).supported = true ∧
    (securedPriorityRule security granted asOf).eventAt = some 5 ∧
    (securedPriorityRule security { granted with right := "Anderes Recht" } asOf).guard.established false = true ∧
    (securedPriorityRule { security with notice := { notice with claim := { claim with direction := .changeRank } } }
      granted asOf).guard.established false = true := by decide

theorem heirAndDefenseCases :
    (heirLiabilityRule estate).supported = true ∧
    (heirLiabilityRule { estate with portionSecured := .no }).guard.established false = true ∧
    unresolved (heirLiabilityRule { estate with legallyHeirOfDebtor := .unknown }) = true ∧
    (removalClaimRule security "B" defense asOf).supported = true ∧
    (removalClaimRule security "B" { defense with duration := .temporary } asOf).guard.established false = true ∧
    unresolved (removalClaimRule security "B" { defense with duration := .unknown } asOf) = true := by decide

theorem creditorExclusionCases :
    (creditorExclusionRule exclusion).supported = true ∧
    (creditorExclusionRule { exclusion with asOf := 19 }).guard.established false = true ∧
    (creditorExclusionRule { exclusion with unknownCreditor := .no }).guard.established false = true ∧
    (creditorExclusionRule { exclusion with window := { window with startAt := some 8 } }).guard.established false = true ∧
    (creditorExclusionRule { exclusion with window := { window with
      lastRelevantEntry := occurred "Zu früher Eintrag" 4 } }).guard.established false = true ∧
    (creditorExclusionRule { exclusion with window := { window with
      ownerAcknowledgedUnder212WithinWindow := .yes } }).guard.established false = true ∧
    unresolved (creditorExclusionRule { exclusion with window := { window with
      ownerAcknowledgedUnder212WithinWindow := .unknown } }) = true ∧
    (excludedNoticeRule excluded asOf).supported = true ∧
    (excludedNoticeRule excluded 17).guard.established false = true ∧
    (relativeIneffectivenessRule { relative with security := excluded, asOf := 17 }).supported = true ∧
    (relativeIneffectivenessRule { relative with security := excluded }).guard.established false = true := by decide

theorem consentCases :
    (consentClaimRule relative acquisition demand).supported = true ∧
    (consentClaimRule relative { acquisition with interest := .rightOnRegisteredRight "Recht P" "Recht K" }
      { demand with action := .deletion "Recht K" }).supported = true ∧
    (consentClaimRule relative acquisition { demand with against := "D" }).guard.established false = true ∧
    (consentClaimRule relative acquisition { demand with legallyNecessaryForRealization := .no }).guard.established false = true ∧
    (consentClaimRule relative { acquisition with interest := .otherwise } demand).guard.established false = true ∧
    unresolved (consentClaimRule relative acquisition { demand with acquisitionMatchesAffectedPart := .unknown }) = true ∧
    unresolved (consentClaimRule relative acquisition { demand with claimRealizableAtAssessment := .unknown }) = true ∧
    (consentUnderBanRule claim disposition ban acquisition demand asOf).supported = true ∧
    (consentUnderBanRule claim disposition { ban with kind := .statutory } acquisition demand asOf).supported = true ∧
    (consentUnderBanRule claim disposition { ban with kind := .merelyContractual } acquisition demand asOf).guard.established false = true ∧
    unresolved (consentUnderBanRule claim disposition { ban with
      relativeIneffectivenessOnViolation := .unknown } acquisition demand asOf) = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (time : Tick := asOf) : PackageCase :=
  { id, description, findings, asOf := some time }

private def claimDemo (id description : String) (secured : Claim) : PackageCase :=
  demo id description [securityOptionRule secured, futureSecurityRule secured]

private def groundDemo (id description : String) (n : Notice) : PackageCase :=
  demo id description [orderBasisRule n asOf, authorizationBasisRule n asOf, registeredSecurityRule n asOf]

private def effectDemo (id description : String) (effect : RelativeEffect) : PackageCase :=
  demo id description [relativeIneffectivenessRule effect, expandedDispositionRule effect] effect.asOf

private def consentDemo (id description : String) (a : LaterAcquisition) (d : ConsentDemand) : PackageCase :=
  demo id description [relativeIneffectivenessRule relative, consentClaimRule relative a d]

private def formationCases : List PackageCase := [
  claimDemo "VM-ANSPRUCH-EINRAEUMUNG" "B hat einen hinreichend bestimmten festgestellten Anspruch auf Einräumung von Eigentum am Grundstück P."
    claim,
  claimDemo "VM-ANSPRUCH-AUFHEBUNG" "B hat einen hinreichend bestimmten Anspruch auf Aufhebung eines Rechts an einem das Grundstück belastenden Recht."
    { claim with direction := .extinguish, target := .landRight "Grundstück P" "Belastendes Recht R", requestedRight := "Recht T an R" },
  claimDemo "VM-ANSPRUCH-INHALT" "Der Anspruch ist auf eine hinreichend bestimmte Änderung des Inhalts des das Grundstück belastenden Rechts gerichtet."
    { claim with direction := .changeContent, requestedRight := "Dienstbarkeit R" },
  claimDemo "VM-ANSPRUCH-RANG" "Der Anspruch ist auf Änderung des Ranges eines bestimmten dinglichen Rechts an P gerichtet."
    { claim with direction := .changeRank, requestedRight := "Grundschuld R" },
  claimDemo "VM-ANSPRUCH-KUENFTIG" "Der künftige Grundstücksanspruch ist als hinreichend bestimmt und vormerkungsfähig belegt."
    { claim with stageAtEntry := .future },
  claimDemo "VM-ANSPRUCH-BEDINGT" "Die hinreichend bestimmte Anspruchsgrundlage ist belegt. Ob die Bedingung eintritt, steht noch aus."
    { claim with stageAtEntry := .conditional },
  claimDemo "VM-ANSPRUCH-GRUNDLAGE-OFFEN" "B beruft sich auf einen künftigen Anspruch. Ob eine tragfähige vormerkungsfähige Grundlage vorliegt, bleibt offen."
    { claim with stageAtEntry := .future, qualifiedLegalBasis := .unknown },
  claimDemo "VM-ANSPRUCH-FEHLT" "Der geltend gemachte Anspruch besteht nachweislich in keiner der erfassten zeitlichen Formen."
    { claim with stageAtEntry := .missing },
  groundDemo "VM-BEWILLIGUNG" "E ist der betroffene Rechtsinhaber und hat die Vormerkung für Bs bestimmten Anspruch bewilligt. Der entsprechende Eintrag ist belegt."
    notice,
  groundDemo "VM-BEWILLIGUNG-FALSCH" "Nur Schuldner A bewilligt die Eintragung. Der von der Vormerkung betroffene Rechtsinhaber E hat nachweislich keine Bewilligung erteilt."
    { notice with authorization := closed { authorization with holder := claim.debtor } },
  groundDemo "VM-BEWILLIGUNG-OHNE-EINTRAG" "E bewilligt die Eintragung. Die passende Vormerkung ist nachweislich noch nicht eingetragen."
    { notice with entry := absent },
  { demo "VM-EV-GEFAEHRDUNG-FEHLT" "Die einstweilige Verfügung ist im Übrigen wirksam. Eine Anspruchsgefährdung wurde ausdrücklich nicht glaubhaft gemacht. Der passende Eintrag ist erfolgt."
      [orderBasisRule byOrder asOf, dangerRequirementRule byOrder asOf, registeredSecurityRule byOrder asOf] with
      premises := [⟨"Anspruchsgefährdung glaubhaft gemacht", order.dangerMadeCredible, .casePremise, [dangerSource]⟩] },
  groundDemo "VM-EV-VERFAHREN-OFFEN" "Ob die einstweilige Verfügung im Übrigen verfahrensrechtlich wirksam ist, bleibt offen."
    { byOrder with order := closed { order with otherwiseOperative := .unknown } },
  demo "VM-BEZUGNAHME-EV" "Die passende Vormerkung nimmt zur näheren Bezeichnung des Anspruchs auf genau die zugrunde liegende einstweilige Verfügung Bezug."
    [referenceRule byOrder referenceByOrder asOf],
  demo "VM-BEZUGNAHME-BEWILLIGUNG" "Die passende Vormerkung nimmt zur näheren Bezeichnung des Anspruchs auf die einschlägige Eintragungsbewilligung Bezug."
    [referenceRule notice referenceByAuthorization asOf],
  demo "VM-BEZUGNAHME-FALSCH" "Die Bezugnahme bezeichnet einen anderen Beschluss als die für diese Vormerkung passende einstweilige Verfügung."
    [referenceRule byOrder { referenceByOrder with documentId := "Anderer Beschluss" } asOf]]

private def effectCases : List PackageCase := [
  effectDemo "VM-VERFUEGUNG-SPAETER" "Vormerkung zu t=5, Verfügung zu t=12. Die Verfügung beeinträchtigt den geschützten Anspruch in Teil X."
    relative,
  demo "VM-VERFUEGUNG-UMFANG" "Die spätere Verfügung berührt Bs Anspruch in Teil X. Eine Beeinträchtigung in Teil Y ist ausdrücklich ausgeschlossen."
    [relativeIneffectivenessRule relative, unaffectedPartRule { relative with part := { part with id := "Teil Y", relation := .none } }],
  effectDemo "VM-VERFUEGUNG-VORHER" "Die Verfügung war zu t=4 bereits getroffen. Die Vormerkung wurde erst zu t=5 eingetragen."
    { relative with disposition := { disposition with observation := occurred "Frühere Verfügung" 4 } },
  effectDemo "VM-VERFUEGUNG-ZEITGLEICH" "Vormerkung und Verfügung fallen auf denselben nach der Fallprämisse gesicherten Zeitpunkt."
    { relative with disposition := { disposition with observation := occurred "Zeitgleich" 5 } },
  effectDemo "VM-VERFUEGUNG-VERSPRECHEN" "Es gibt nur einen späteren schuldrechtlichen Kaufvertrag. Eine dingliche Verfügung fehlt nachweislich."
    { relative with disposition := { disposition with tookEffectInOtherRespects := .no } },
  effectDemo "VM-VERFUEGUNG-FREMDER-GLAEUBIGER" "D beruft sich auf Bs Vormerkung. D ist nach der Fallprämisse weder ursprünglicher Gläubiger noch Rechtsnachfolger."
    { relative with beneficiary := "D" },
  effectDemo "VM-VERFUEGUNG-BEEINTRAECHTIGUNG-OFFEN" "Die Zeitpunkte und die dingliche Verfügung stehen fest. Ihre Beeinträchtigung für Teil X bleibt offen."
    { relative with part := { part with relation := .unknown } },
  effectDemo "VM-VERFUEGUNG-FRUEHERER-VORRANG" "Die spätere Verfügung betrifft Teil X. Eine für sie maßgebliche frühere vorrangige Erwerbsposition ist als externe Rechtsfeststellung vorgegeben."
    { relative with disposition := { disposition with priorityFromEarlierPosition := .yes } },
  effectDemo "VM-RECHTSNACHFOLGE" "N wird nach der Verfügung als Rechtsnachfolger des B festgestellt. Die Erstreckung von Bs Vormerkung auf N ist eine gesondert belegte Fallprämisse zu t=17."
    successorRelative,
  effectDemo "VM-RECHTSNACHFOLGE-OFFEN" "Die spätere Übertragung der Forderung auf N steht fest. Ob die Vormerkung N schützt, bleibt offen."
    { successorRelative with security := { security with beneficiary := .successor { successor with noticeFollowsClaim := .unknown } } },
  effectDemo "VM-VOLLSTRECKUNG" "Die spätere Verfügung im Wege der Zwangsvollstreckung vereitelt den gesicherten Anspruch im bezeichneten Teil."
    { relative with disposition := { disposition with mode := .execution }, part := { part with relation := .defeats } },
  effectDemo "VM-ARREST" "Die spätere Verfügung im Wege der Arrestvollziehung beeinträchtigt den gesicherten Anspruch im bezeichneten Teil."
    { relative with disposition := { disposition with mode := .arrest } },
  effectDemo "VM-INSOLVENZ" "Die spätere Verfügung des Insolvenzverwalters beeinträchtigt den vormerkungsgesicherten Anspruch im bezeichneten Teil."
    { relative with disposition := { disposition with mode := .insolvencyAdministrator } },
  demo "VM-RANG-EINTRAG" "Das gesicherte Recht wird zu t=22 wirksam eingeräumt. Die zugehörige Vormerkung ist seit t=5 eingetragen."
    [securedPriorityRule security granted asOf],
  demo "VM-RANG-FREMDES-RECHT" "Die vorgemerkte Einräumung betrifft Eigentum für B. Eingetragen wird ein anderes Recht."
    [securedPriorityRule security { granted with right := "Anderes Recht" } asOf],
  demo "VM-ERBE-GESICHERTER-TEIL" "H ist Erbe des Verpflichteten A. H will eine festgestellte erbrechtliche Haftungsbeschränkung gegenüber dem vormerkungsgesicherten Teil einwenden."
    [heirLiabilityRule estate],
  demo "VM-ERBE-OHNE-SICHERUNG" "H ist Erbe des Verpflichteten. Der geprüfte Teil ist nachweislich durch die Vormerkung ungesichert."
    [heirLiabilityRule { estate with portionSecured := .no }],
  demo "VM-ERBE-OFFEN" "Ob H Erbe gerade des Verpflichteten ist, bleibt offen."
    [heirLiabilityRule { estate with legallyHeirOfDebtor := .unknown }]]

private def removalAndConsentCases : List PackageCase := [
  demo "VM-BESEITIGUNG-DAUERND" "E hat eine rechtlich festgestellte dauernde Einrede gegen den durch Bs Vormerkung gesicherten Anspruch."
    [removalClaimRule security "B" defense asOf],
  demo "VM-BESEITIGUNG-VORUEBERGEHEND" "Die festgestellte Einrede wirkt nur vorübergehend."
    [removalClaimRule security "B" { defense with duration := .temporary } asOf],
  demo "VM-BESEITIGUNG-OFFEN" "Die Einrede ist belegt. Ihre dauernde Wirkung gegen die Geltendmachung bleibt offen."
    [removalClaimRule security "B" { defense with duration := .unknown } asOf],
  demo "VM-AUFGEBOT" "Der Gläubiger ist nach rechtlicher Prüfung unbekannt. Die rechtlich berechnete Zehnjahresfrist begann erst nach Ablauf des kalendermäßigen Zahlungstags und ist beendet. Eine anspruchsbezogene Anerkennung des Eigentümers im Prüfzeitraum fehlt nachweislich."
    [creditorExclusionRule exclusion],
  demo "VM-AUFGEBOT-FRIST-LAEUFT" "Der unbekannte Gläubiger ist festgestellt. Der rechtlich bestimmte Fristablauf liegt nach dem Bewertungszeitpunkt."
    [creditorExclusionRule { exclusion with asOf := 19 }] 19,
  demo "VM-AUFGEBOT-LETZTER-EINTRAG-ZU-FRUEH" "Die Vormerkung ist seit t=5 eingetragen. Die als letzte einschlägige Eintragung bezeichnete Zeitmarke t=4 liegt vor diesem Eintrag."
    [creditorExclusionRule { exclusion with window := { window with lastRelevantEntry := occurred "Zu früher Eintrag" 4 } }],
  demo "VM-AUFGEBOT-ZAHLUNGSTAG" "Der eingetragene Fristbeginn liegt vor dem rechtlich festgestellten Ablauf des kalendermäßig bestimmten Zahlungstags."
    [creditorExclusionRule { exclusion with window := { window with startAt := some 8 } }],
  demo "VM-AUFGEBOT-ANERKANNT" "Eigentümer E hat das einschlägige Recht innerhalb des maßgeblichen Zeitraums in der nach § 212 Abs. 1 Nr. 1 geeigneten Weise anerkannt."
    [creditorExclusionRule { exclusion with window := { window with ownerAcknowledgedUnder212WithinWindow := .yes } }],
  demo "VM-AUFGEBOT-ANERKENNUNG-OFFEN" "Ob eine einschlägige Anerkennung des Rechts durch den Eigentümer vorliegt, bleibt offen."
    [creditorExclusionRule { exclusion with window := { window with ownerAcknowledgedUnder212WithinWindow := .unknown } }],
  demo "VM-AUSSCHLUSS-VOR-RECHTSKRAFT" "Der konkrete Ausschließungsbeschluss wird zu t=18 rechtskräftig. Der Bewertungszeitpunkt liegt bei t=17."
    [excludedNoticeRule excluded 17, relativeIneffectivenessRule { relative with security := excluded, asOf := 17 }] 17,
  demo "VM-AUSSCHLUSS-RECHTSKRAFT" "Der für diese Vormerkung wirksame Ausschließungsbeschluss ist seit t=18 rechtskräftig."
    [excludedNoticeRule excluded asOf, relativeIneffectivenessRule { relative with security := excluded }],
  consentDemo "VM-ZUSTIMMUNG-EINTRAGUNG" "K erwirbt aufgrund der im Teil X gegenüber B unwirksamen Verfügung ein eingetragenes Recht. Genau die verlangte Eintragung ist zur Verwirklichung von Bs Anspruch erforderlich."
    acquisition demand,
  consentDemo "VM-ZUSTIMMUNG-LOESCHUNG" "K erwirbt ein Recht an einem eingetragenen Recht. Die konkrete Löschung ist für die Verwirklichung von Bs Anspruch im betroffenen Teil erforderlich."
    { acquisition with interest := .rightOnRegisteredRight "Recht P" "Recht K" } { demand with action := .deletion "Recht K" },
  consentDemo "VM-ZUSTIMMUNG-FALSCHER-GEGNER" "K erwirbt das einschlägige Recht. B verlangt die Zustimmung von D, der dieses Recht nicht erworben hat."
    acquisition { demand with against := "D" },
  consentDemo "VM-ZUSTIMMUNG-NICHT-ERFORDERLICH" "Die verlangte Eintragung ist für die Verwirklichung von Bs Anspruch nachweislich entbehrlich."
    acquisition { demand with legallyNecessaryForRealization := .no },
  consentDemo "VM-ZUSTIMMUNG-ERWERBSUMFANG-OFFEN" "K hat ein Recht erworben. Ob es den durch die Verfügung beeinträchtigten Teil des gesicherten Anspruchs betrifft, bleibt offen."
    acquisition { demand with acquisitionMatchesAffectedPart := .unknown },
  consentDemo "VM-ZUSTIMMUNG-VERWIRKLICHUNG-OFFEN" "Vormerkung und Eingriff sind belegt. Ob Bs Anspruch jetzt verwirklicht werden kann, bleibt offen."
    acquisition { demand with claimRealizableAtAssessment := .unknown },
  demo "VM-VERAEUSSERUNGSVERBOT" "Ein geeignetes behördliches Veräußerungsverbot sichert Bs Anspruch. Der Erwerb des K ist deswegen im bezeichneten Teil gegenüber B unwirksam. Die verlangte Eintragung ist erforderlich."
    [consentUnderBanRule claim disposition ban acquisition demand asOf],
  demo "VM-VERAEUSSERUNGSVERBOT-PRIVAT" "Die Parteien trafen nur eine schuldrechtliche Verpflichtung zur Nichtveräußerung."
    [consentUnderBanRule claim disposition { ban with kind := .merelyContractual } acquisition demand asOf],
  demo "VM-VERAEUSSERUNGSVERBOT-WIRKUNG-OFFEN" "Das einschlägige Veräußerungsverbot ist festgestellt. Die relative Wirkung gegenüber B im geprüften Teil bleibt offen."
    [consentUnderBanRule claim disposition { ban with relativeIneffectivenessOnViolation := .unknown } acquisition demand asOf]]

def package : Package := {
  id := "priority-notice"
  title := "Vormerkung, Aufgebot und Zustimmung zum Grundbuchvollzug (§§ 883–888 BGB)"
  cases := formationCases ++ effectCases ++ removalAndConsentCases
}

end GermanLegalLean.BGB.PriorityNotice
