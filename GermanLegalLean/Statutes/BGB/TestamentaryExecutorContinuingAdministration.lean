import GermanLegalLean.Statutes.BGB.TestamentaryExecutorCommitments

namespace GermanLegalLean.BGB.TestamentaryExecutorContinuingAdministration

open AvoidanceGrounds (Moment)
open EstatePartition (Scope)
open InheritanceAcceptance (Observed)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorCommitments (CommitmentReview)
open TestamentaryExecutorDuties (Administration EstateAsset OfficeState)

abbrev administrationOnlySource := "bgb.2209.1.exclusive-estate-administration"
abbrev continuedAdministrationSource := "bgb.2209.1.continued-estate-administration-after-other-duties"
abbrev presumedAuthoritySource := "bgb.2209.2.presumed-section-2207-authority-in-doubt"
abbrev thirtyYearsSource := "bgb.2210.1.thirty-years-from-the-opening-of-the-succession"
abbrev personalEventSource := "bgb.2210.2.duration-until-death-or-other-personal-event"
abbrev legalPersonSource := "bgb.2210.3.corresponding-thirty-year-limit-for-legal-persons"
abbrev heirBarSource := "bgb.2211.1.1.heir-cannot-dispose-of-an-administered-estate-asset"
abbrev protectedAcquisitionSource := "bgb.2211.2.1.corresponding-protection-of-acquisition-from-unauthorized-transferor"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def emit (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,refs,subject,outcome,guard,if guard.established then time else none⟩

inductive ManagementMode where
  | administrationOnly
  | afterOtherDuties (tasks : String) (completion : Observed)
      (completionCoversEveryOtherAssignedDuty : Evidence)
  | unknown | disputed
  deriving Repr

inductive CommitmentAuthorityReading where
  | grantedByWill
  | withheldByWill
  | doubtAfterInterpretation
  | unknown | disputed
  deriving Repr

structure ManagementOrder where
  administration : Administration
  clause : String
  mode : ManagementMode
  directsAdministrationInThisCapacity : Evidence := .unknown
  commitmentAuthority : CommitmentAuthorityReading := .unknown
  deriving Repr

def ManagementOrder.bound (a : ManagementOrder) (o : OfficeState) (refs : List String) : Guard := .all [
  o.context.bound refs,
  .check "Anordnung, Amt und Verwaltungsgegenstand sind bestimmt"
    (a.administration.office == o.ref && !o.accepted.appointment.isEmpty &&
      !o.accepted.person.isEmpty && o.accepted.person != o.context.will.testator &&
      !a.clause.isEmpty && !a.administration.scope.subject.isEmpty),
  fact "Die Verwaltung ist im bezeichneten Umfang testamentarisch zugewiesen"
    a.administration.managementAssignedInThisScope refs,
  fact "Die Anordnung betrifft diese Verwaltungsaufgabe nach § 2209"
    a.directsAdministrationInThisCapacity refs]

def ManagementOrder.onlyAdministration (a : ManagementOrder) (o : OfficeState) : Guard :=
  let refs := [administrationOnlySource]
  .all [a.bound o refs,
    match a.mode with
    | .administrationOnly => .top
    | .afterOtherDuties .. => .bottom
    | .unknown => fact "Ausschließlichkeit des Verwaltungsauftrags ist geprüft" .unknown refs
    | .disputed => fact "Ausschließlichkeit des Verwaltungsauftrags ist streitig" .disputed refs]

def ManagementOrder.continuesAfterOtherDuties (a : ManagementOrder) (o : OfficeState) : Guard :=
  let refs := [continuedAdministrationSource]
  .all [a.bound o refs,
    match a.mode with
    | .afterOtherDuties tasks _ _ => .check "Die daneben zugewiesenen Aufgaben sind bezeichnet" !tasks.isEmpty
    | .administrationOnly => .bottom
    | .unknown => fact "Anordnung der Verwaltung nach Erledigung anderer Aufgaben ist geprüft" .unknown refs
    | .disputed => fact "Anordnung der Verwaltung nach Erledigung anderer Aufgaben ist streitig" .disputed refs]

def ManagementOrder.provided (a : ManagementOrder) (o : OfficeState) : Guard :=
  .any [a.onlyAdministration o,a.continuesAfterOtherDuties o]

def ManagementOrder.phaseStarted (a : ManagementOrder) (o : OfficeState) : Guard :=
  let refs := [administrationOnlySource,continuedAdministrationSource]
  .all [a.provided o,o.operative refs,
    match a.mode with
    | .afterOtherDuties _ completion allDone => .all [
        completion.byTime "Die Erledigung der übrigen Aufgaben ist bis zum Amtsstand eingetreten" o.atTime refs,
        match completion.time with
        | some time => .check "Die Aufgabe ist seit dem maßgeblichen Erbfall erledigt" (o.context.fall ≤ time)
        | none => fact "Zeitpunkt der Erledigung ist festgestellt" .unknown refs,
        fact "Die Erledigung umfasst alle anderen zugewiesenen Aufgaben" allDone refs]
    | _ => .top]

inductive EndpointPersonKind where
  | naturalPerson | legalPerson | unknown | disputed
  deriving BEq, Repr

inductive EndpointRole where
  | heir | executor | unrelated | unknown | disputed
  deriving Repr

inductive EndpointKind where
  | death
  | otherPersonalEvent (event : String)
  deriving Repr

/-- Eine negative Ereignisakte hat einen eigenen Nachweisstichtag. -/
inductive EndpointObservation where
  | reached (atTime : Tick)
  | pendingThrough (checkedThrough : Tick)
  | unknown | disputed
  deriving Repr

structure PersonalEndpoint where
  office : AppointmentRef
  clause : String
  person : String
  role : EndpointRole
  personKind : EndpointPersonKind
  kind : EndpointKind
  observation : EndpointObservation
  thisEventEndsThisMandate : Evidence := .unknown
  roleAndEventAreTheStatutoryPersonalAnchor : Evidence := .unknown
  deriving Repr

def PersonalEndpoint.bound (e : PersonalEndpoint) (a : ManagementOrder) (o : OfficeState) : Guard :=
  let refs := [personalEventSource]
  .all [.check "Das Endereignis ist diesem Amt, dieser Anordnung und einem bestimmten Ereignisträger zugeordnet"
      (e.office == o.ref && e.clause == a.clause && !e.person.isEmpty && e.person != o.context.will.testator),
    match e.kind with
    | .death => .top
    | .otherPersonalEvent event => .check "Das sonstige Ereignis ist bestimmt" !event.isEmpty,
    fact "Genau dieses Ereignis soll nach dem ausgelegten Testament die bezeichnete Verwaltung beenden"
      e.thisEventEndsThisMandate refs]

def PersonalEndpoint.personalRole (e : PersonalEndpoint) (a : ManagementOrder) (o : OfficeState) : Guard :=
  let refs := [personalEventSource]
  .all [e.bound a o,
    match e.role with
    | .heir | .executor => .top
    | .unrelated => .bottom
    | .unknown => fact "Die maßgebliche Stellung als Erbe oder Testamentsvollstrecker ist geprüft" .unknown refs
    | .disputed => fact "Die Stellung des Ereignisträgers ist streitig" .disputed refs,
    fact "Das Ende knüpft im gesetzlichen Sinn an gerade diese Person als Erben oder Testamentsvollstrecker an"
      e.roleAndEventAreTheStatutoryPersonalAnchor refs]

def PersonalEndpoint.canExtendBeyondThirtyYears (e : PersonalEndpoint) (a : ManagementOrder)
    (o : OfficeState) : Guard :=
  let refs := [personalEventSource,legalPersonSource]
  .all [e.personalRole a o,
    match e.personKind with
    | .naturalPerson => .top
    | .legalPerson => .bottom
    | .unknown => fact "Rechtsnatur des maßgeblichen Ereignisträgers ist geklärt" .unknown refs
    | .disputed => fact "Rechtsnatur des maßgeblichen Ereignisträgers ist streitig" .disputed refs]

def PersonalEndpoint.notYetReached (e : PersonalEndpoint) (a : ManagementOrder) (o : OfficeState) : Guard :=
  let refs := [personalEventSource]
  .all [e.bound a o,
    match e.observation with
    | .reached t =>
      if t ≤ o.context.asOf then .check "Das Endereignis lag zur geprüften Zeit noch in der Zukunft" (o.atTime < t)
      else fact "Nachweis über den Eintritt des Endereignisses liegt bis zum Bewertungszeitpunkt vor" .unknown refs
    | .pendingThrough through =>
      if o.atTime ≤ through && through ≤ o.context.asOf then
        fact "Der Nichteintritt genau dieses Endereignisses ist bis zum geprüften Rechtszeitpunkt belegt" .yes refs
      else fact "Der vorhandene Nachweis über den Nichteintritt deckt den geprüften Rechtszeitpunkt ab" .unknown refs
    | .unknown => fact "Eintritt des bezeichneten Endereignisses ist zum geprüften Zeitpunkt geklärt" .unknown refs
    | .disputed => fact "Eintritt des bezeichneten Endereignisses ist streitig" .disputed refs]

inductive DurationLimit where
  | ordinary (earlierFirstIneffectiveTime : Option Tick := none)
  | untilPersonalEndpoint (endpoint : PersonalEndpoint)
  | unknown | disputed
  deriving Repr

structure DurationReview where
  order : ManagementOrder
  opening : Moment
  limit : DurationLimit
  deriving Repr

/-- § 2210 bemisst die Laufzeit der Anordnung ab Erbfall. §§ 187, 188 bestimmen die
    Kalendergrenze. Die Grenze fällt auf den Beginn des Folgetages. -/
def DurationReview.firstTimeOutsideThirtyYears (d : DurationReview) (o : OfficeState) : Option Tick := do
  let true := d.opening.tick? == some o.context.fall | none
  let firstDay ← (Deadlines.evaluate .statute (.period d.opening.day .event (.years 30) .other)).firstAfter?
  (⟨firstDay,0⟩ : Moment).tick?

def DurationReview.withinThirtyYears (d : DurationReview) (o : OfficeState) : Guard :=
  match d.firstTimeOutsideThirtyYears o with
  | some cutoff => .check "Seit demselben Erbfall sind am Prüfzeitpunkt noch keine dreißig Jahre verstrichen"
      (o.atTime < cutoff)
  | none => fact "Kalenderzeitpunkt des konkreten Erbfalls und gesetzliche Dreißigjahresgrenze sind eindeutig zugeordnet"
      .unknown [thirtyYearsSource]

def DurationReview.withinTerm (d : DurationReview) (o : OfficeState) : Guard :=
  let refs := [thirtyYearsSource,personalEventSource,legalPersonSource]
  .all [d.order.provided o,
    .check "Der beurteilte Zeitpunkt liegt seit dem Erbfall bis zum Bewertungszeitpunkt"
      (o.context.fall ≤ o.atTime && o.atTime ≤ o.context.asOf),
    match d.limit with
    | .ordinary earlier => .all [d.withinThirtyYears o,
        .check "Die gegebenenfalls früher befristete Anordnung gilt zu dieser Zeit fort"
          (earlier.all (o.atTime < ·))]
    | .untilPersonalEndpoint e => .all [e.notYetReached d.order o,
        .any [d.withinThirtyYears o,e.canExtendBeyondThirtyYears d.order o]]
    | .unknown => fact "Weitergeltungsanordnung und maßgebliches Ende sind geklärt" .unknown refs
    | .disputed => fact "Weitergeltungsanordnung oder maßgebliches Ende sind streitig" .disputed refs]

def DurationReview.active (d : DurationReview) (o : OfficeState) : Guard :=
  .all [d.order.phaseStarted o,d.withinTerm o]

def DurationReview.cappedByThirtyYears (d : DurationReview) (o : OfficeState) : Guard :=
  let refs := [thirtyYearsSource,personalEventSource,legalPersonSource]
  .all [d.order.provided o,
    match d.limit with
    | .ordinary _ => .top
    | .untilPersonalEndpoint e => .all [e.bound d.order o,.deny (e.canExtendBeyondThirtyYears d.order o)]
    | .unknown => fact "Eine personengebundene Fortdauer über dreißig Jahre ist geprüft" .unknown refs
    | .disputed => fact "Eine personengebundene Fortdauer über dreißig Jahre ist streitig" .disputed refs]

def DurationReview.expiresUnderStatutoryCap (d : DurationReview) (o : OfficeState) : Guard := .all [
  d.cappedByThirtyYears o,
  .check "Der geprüfte Zeitpunkt liegt bis zum Bewertungszeitpunkt" (o.atTime ≤ o.context.asOf),
  .deny (d.withinThirtyYears o)]

def DurationReview.continuesPastStatutoryCap (d : DurationReview) (o : OfficeState) : Guard :=
  let refs := [personalEventSource,legalPersonSource]
  .all [d.active o,.deny (d.withinThirtyYears o),
    match d.limit with
    | .untilPersonalEndpoint e => e.canExtendBeyondThirtyYears d.order o
    | .ordinary _ => .bottom
    | .unknown => fact "Personengebundene Fortdauer ist für diese Anordnung festgestellt" .unknown refs
    | .disputed => fact "Personengebundene Fortdauer ist für diese Anordnung streitig" .disputed refs]

def DurationReview.legalPersonKeepsCap (d : DurationReview) (o : OfficeState) : Guard :=
  let refs := [legalPersonSource]
  .all [d.order.provided o,
    match d.limit with
    | .untilPersonalEndpoint e => .all [e.personalRole d.order o,
        match e.personKind with
        | .legalPerson => .top
        | .naturalPerson => .bottom
        | .unknown => fact "Ereignisträger ist als natürliche oder juristische Person bestimmt" .unknown refs
        | .disputed => fact "Rechtsnatur des Ereignisträgers ist streitig" .disputed refs]
    | .ordinary _ => .bottom
    | .unknown => fact "Personengebundene Anordnung ist geprüft" .unknown refs
    | .disputed => fact "Personengebundene Anordnung ist streitig" .disputed refs]

def CommitmentAuthorityReading.confers (reading : CommitmentAuthorityReading) (presumption : Bool) : Guard :=
  let refs := [presumedAuthoritySource]
  match reading with
  | .grantedByWill => if presumption then .bottom else
      fact "Der Erblasser hat die Ermächtigung nach § 2207 für diesen Auftrag wirksam erteilt" .yes refs
  | .withheldByWill => .deny (fact "Der ausgelegte Wille schließt die Ermächtigung wirksam aus" .yes refs)
  | .doubtAfterInterpretation => fact "Nach Auslegung verbleiben Zweifel an der Ermächtigung nach § 2207" .yes refs
  | .unknown => fact "Für die Ermächtigung ist die testamentarische Auslegung abgeschlossen" .unknown refs
  | .disputed => fact "Die der Prüfung zugrunde liegende Ermächtigung ist streitig" .disputed refs

def DurationReview.presumesSection2207Authority (d : DurationReview) (o : OfficeState) : Guard :=
  .all [d.active o,d.order.commitmentAuthority.confers true]

def DurationReview.section2207Authority (d : DurationReview) (o : OfficeState) : Guard :=
  .all [d.active o,d.order.commitmentAuthority.confers false]

def DurationReview.mayEnterBySection2207 (d : DurationReview) (o : OfficeState) (p : CommitmentReview) : Guard :=
  let scope := d.order.administration.scope
  .all [d.section2207Authority o,p.base o [presumedAuthoritySource],
    .check "Verbindlichkeit und Verwaltungsauftrag gehören zu demselben Mandat und Umfang"
      (p.administration.office == o.ref && p.administration.scope == scope &&
        match scope,p.administrationPurpose with
        | .entireEstate,_ => !p.administrationPurpose.subject.isEmpty
        | .asset asset,.asset purpose => !asset.isEmpty && asset == purpose
        | .asset _,.entireEstate => false)]

def DurationReview.findings (d : DurationReview) (o : OfficeState) : List (Branch String) :=
  let subject := o.context.estate
  let now := some o.atTime
  [emit "2209-exclusive-estate-administration" subject
      "Der Erblasser hat dem Testamentsvollstrecker ausschließlich die Verwaltung zugewiesen."
      [administrationOnlySource] (d.order.onlyAdministration o) o.context.will.executed.time,
    emit "2209-continued-administration-after-other-duties" subject
      "Der Erblasser hat die Fortführung der Verwaltung nach Erledigung der übrigen Aufgaben angeordnet."
      [continuedAdministrationSource] (d.order.continuesAfterOtherDuties o) o.context.will.executed.time,
    emit "2209-assigned-administration-is-operative" subject
      "Der Auftrag zur Verwaltung nach § 2209 gilt für das bezeichnete Amt zu diesem Zeitpunkt."
      [administrationOnlySource,continuedAdministrationSource,thirtyYearsSource] (d.active o) now,
    emit "2209-section-2207-authority-presumed-in-doubt" subject
      "Nach der Auslegung verbleibende Zweifel führen zur Annahme der Ermächtigung nach § 2207."
      [presumedAuthoritySource] (d.presumesSection2207Authority o) now,
    emit "2210-thirty-year-limit-has-expired" subject
      "Die am Erbfall beginnende gesetzliche Dreißigjahresfrist ist abgelaufen. Für die Anordnung greift keine personengebundene Ausnahme."
      [thirtyYearsSource] (d.expiresUnderStatutoryCap o) (d.firstTimeOutsideThirtyYears o),
    emit "2210-administration-continues-until-personal-event" subject
      "Die Verwaltung gilt über die Dreißigjahresgrenze hinaus bis zum festgelegten Tod oder sonstigen persönlichen Ereignis fort."
      [personalEventSource] (d.continuesPastStatutoryCap o) now,
    emit "2210-legal-person-keeps-thirty-year-limit" subject
      "Für den bezeichneten Ereignisträger als juristische Person bleibt die Dreißigjahresgrenze maßgeblich."
      [legalPersonSource] (d.legalPersonKeepsCap o)]

def DurationReview.commitmentFinding (d : DurationReview) (o : OfficeState) (p : CommitmentReview) :
    Branch String :=
  emit "2209-commitment-authorized-under-section-2207" p.debt.id
    "Die Ermächtigung nach § 2207 deckt die bezeichnete Verpflichtung im übertragenen Verwaltungsumfang."
    [presumedAuthoritySource] (d.mayEnterBySection2207 o p) (some o.atTime)

inductive AdministrationAtDisposition where
  | ordinary (administration : Administration) (continuesForThisActUnderOrdinaryMandate : Evidence)
  | continuing (duration : DurationReview)
  | unknown | disputed
  deriving Repr

def AdministrationAtDisposition.coversAsset (a : AdministrationAtDisposition) (v : EstateAsset)
    (o : OfficeState) : Guard :=
  let refs := [heirBarSource]
  match a with
  | .ordinary assigned active => .all [v.within assigned o heirBarSource,
      fact "Die gewöhnliche Testamentsvollstreckung umfasst die Verwaltung dieses Gegenstands zum konkreten Zeitpunkt"
        active refs]
  | .continuing duration => .all [duration.active o,v.within duration.order.administration o heirBarSource]
  | .unknown => fact "Die Verwaltung gerade dieses Nachlassgegenstands ist zum Verfügungszeitpunkt geprüft" .unknown refs
  | .disputed => fact "Die Verwaltung gerade dieses Nachlassgegenstands ist zum Verfügungszeitpunkt streitig" .disputed refs

inductive AssetCategory where
  | movable | landOrRegisteredRight | other | unknown | disputed
  deriving BEq, Repr

inductive HeirActKind where
  | propertyDisposition (right : String)
  | obligation | other | unknown | disputed
  deriving Repr

structure HeirAct where
  asset : EstateAsset
  assetCategory : AssetCategory
  id : String
  heir : String
  recipient : Option String
  atTime : Tick
  kind : HeirActKind
  heirOfThisEstateAtDisposition : Evidence := .unknown
  legallyConcernsThisActOfTheHeir : Evidence := .unknown
  deriving Repr

def HeirAct.ownDispositionBarred (d : HeirAct) (a : AdministrationAtDisposition) (o : OfficeState) : Guard :=
  let refs := [heirBarSource]
  .all [.check "Verfügung, Erbe und rechtlich maßgeblicher Amtsstand sind bestimmt"
      (!d.id.isEmpty && !d.heir.isEmpty && d.atTime == o.atTime),
    .check "Der als Erbe bezeichnete Verfügende ist vom verstorbenen Erblasser verschieden"
      (d.heir != o.context.will.testator),
    fact "Die handelnde Person ist beim bezeichneten Vorgang Erbe dieses Nachlasses" d.heirOfThisEstateAtDisposition refs,
    fact "Der geprüfte Vorgang betrifft die eigene Rechtsausübung genau dieses Erben"
      d.legallyConcernsThisActOfTheHeir refs,
    match d.kind with
    | .propertyDisposition right => .check "Das von der Verfügung betroffene Recht ist bezeichnet" !right.isEmpty
    | .obligation | .other => .bottom
    | .unknown => fact "Der geprüfte Vorgang ist rechtlich als Verfügung eingeordnet" .unknown refs
    | .disputed => fact "Einordnung des Vorgangs als Verfügung ist streitig" .disputed refs,
    a.coversAsset d.asset o]

inductive AcquisitionBasis where
  | movable (transferMechanismSatisfied goodFaithAsToAuthority statutoryInvoluntaryLossBarCleared : Evidence)
  | landRegister (registerShowsRestriction positiveKnowledgeAtRelevantTime : Evidence)
      (remainingRegisterAcquisitionRequirements : Evidence)
  | inheritanceCertificate (certificate : String) (publicFaithCoversMissingRestriction knowsError knowsReturnDemand : Evidence)
  | other (provision : String) (requirementsOfCorrespondingProtectionMet : Evidence)
  | noneVerified | unknown | disputed
  deriving Repr

private def AssetCategory.requires (actual required : AssetCategory) (refs : List String) : Guard :=
  match actual with
  | .unknown => fact "Rechtliche Art des Gegenstands ist bestimmt" .unknown refs
  | .disputed => fact "Rechtliche Art des Gegenstands ist streitig" .disputed refs
  | known => .check "Die Erwerbsregel erfasst die Art des konkreten Gegenstands" (known == required)

def AcquisitionBasis.protects (b : AcquisitionBasis) (asset : AssetCategory) : Guard :=
  let refs := [protectedAcquisitionSource]
  match b with
  | .movable transfer faith loss => .all [asset.requires .movable refs,
      fact "Übereignungsweg und der dafür erforderliche Besitzübergang oder Besitzbezug sind erfüllt" transfer refs,
      fact "Dem Erwerber ist die fehlende Verfügungsbefugnis weder bekannt noch grob fahrlässig unbekannt" faith refs,
      fact "Ein gesetzlicher Ausschluss wegen Abhandenkommens hindert diesen Erwerb nicht" loss refs]
  | .landRegister visible knows remaining => .all [asset.requires .landOrRegisteredRight refs,
      .deny (fact "Die hier erhebliche Verfügungsbeschränkung ist aus dem Grundbuch ersichtlich" visible refs),
      .deny (fact "Der Erwerber kennt die Beschränkung zum gesetzlich maßgeblichen Zeitpunkt" knows refs),
      fact "Übrige Voraussetzungen des konkret geprüften Grundbucherwerbs sind erfüllt" remaining refs]
  | .inheritanceCertificate certificate covers knows knowsDemand => .all [
      .check "Der konkret maßgebliche Erbschein ist bezeichnet" !certificate.isEmpty,
      fact "Der öffentliche Glaube dieses Erbscheins erfasst die konkrete fehlende Angabe der Beschränkung" covers refs,
      .deny (fact "Der Erwerber kennt die Unrichtigkeit des Erbscheins" knows refs),
      .deny (fact "Der Erwerber weiß vom gerichtlichen Rückgabeverlangen wegen der Unrichtigkeit" knowsDemand refs)]
  | .other provision requirements => .all [
      .check "Die erwogene Schutzvorschrift ist bestimmt" !provision.isEmpty,
      fact "Die konkrete Vorschrift schützt bei entsprechender Anwendung den bezeichneten Rechtserwerb" requirements refs]
  | .noneVerified => .bottom
  | .unknown => fact "Die für den Nichtberechtigtenerwerb einschlägige Schutzvorschrift ist geprüft" .unknown refs
  | .disputed => fact "Schutzgrundlage für den Erwerb ist streitig" .disputed refs

structure ThirdPartyAcquisition where
  office : AppointmentRef
  disposition : String
  asset : String
  transferor : String
  acquirer : String
  right : String
  completedAt : Tick
  protectedTransactionBetweenIndependentParties : Evidence := .unknown
  requirementsApartFromHeirsAuthorityMet : Evidence := .unknown
  basis : AcquisitionBasis := .unknown
  deriving Repr

def ThirdPartyAcquisition.protected (g : ThirdPartyAcquisition) (d : HeirAct)
    (a : AdministrationAtDisposition) (o : OfficeState) : Guard :=
  let refs := [protectedAcquisitionSource]
  .all [d.ownDispositionBarred a o,
    .check "Rechtserwerb, Erwerbsgegenstand, Verfügender, Erwerber und rechtlich maßgebliche Zeit sind genau zugeordnet"
      (g.office == o.ref && g.disposition == d.id && g.asset == d.asset.id && g.transferor == d.heir &&
        d.recipient == some g.acquirer && g.acquirer != g.transferor && !g.acquirer.isEmpty && !g.right.isEmpty &&
        g.completedAt == d.atTime),
    .check "Der behauptete Erwerber ist vom bereits verstorbenen Erblasser verschieden"
      (g.acquirer != o.context.will.testator),
    match d.kind with
    | .propertyDisposition right => .check "Der Dritte leitet genau das von der Verfügung betroffene Recht her" (g.right == right)
    | _ => .top,
    fact "Bei der bezeichneten Verfügung liegt ein von der einschlägigen Vorschrift erfasstes Verkehrsgeschäft vor"
      g.protectedTransactionBetweenIndependentParties refs,
    fact "Die vom Mangel der Verfügungsbefugnis unabhängigen Erwerbsvoraussetzungen liegen für dieses Recht vor"
      g.requirementsApartFromHeirsAuthorityMet refs,
    g.basis.protects d.assetCategory]

def dispositionFindings (d : HeirAct) (a : AdministrationAtDisposition) (o : OfficeState)
    (g : ThirdPartyAcquisition) : List (Branch String) := [
  emit "2211-heir-is-barred-from-disposing-of-administered-asset" d.id
    "Für diese Verfügung des Erben über den verwalteten Gegenstand fehlt dem Erben die eigene Verfügungsbefugnis."
    [heirBarSource] (d.ownDispositionBarred a o) (some d.atTime),
  emit "2211-third-party-right-protected-by-corresponding-rule" g.right
    "Der Dritte erwirbt das bezeichnete Recht aufgrund der entsprechend anwendbaren Schutzvorschrift."
    [protectedAcquisitionSource] (g.protected d a o) (some g.completedAt)]

namespace Examples

open Std.Time
open TestamentaryExecutorCommitments (EstateCommitment)

private def atDate (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal)
    (second : Fin 86400 := 0) : Moment := ⟨PlainDate.ofYearMonthDayClip year month day,second⟩
private def stamp (m : Moment) : Tick := m.tick?.getD 0
private def fall := atDate 2028 2 29 40200
private def through := stamp (atDate 2064 1 7)
private def endOfThirtyYears := stamp (atDate 2058 3 1)
private def during := stamp (atDate 2034 10 16 54000)
private def after := stamp (atDate 2061 5 9 34000)
private def finished := stamp (atDate 2035 6 9 60000)
private def personalEvent := stamp (atDate 2062 3 8 57000)

private def office (when : Tick) : OfficeState :=
  let c : TestamentaryExecutorAppointment.Context :=
    ⟨⟨⟨"Mandat TX31","",through,.yes⟩,"Testament J28","Thierry Kraut",Observed.at (stamp (atDate 2027 9 2))⟩,
      "Nachlass Kraut","Ernennung der Verwalterin",stamp fall,Observed.at (stamp fall),.yes,"Nachlassgericht Albbach",.yes⟩
  ⟨c,⟨c.key,"Edda Sturm","Ernennung E6",Observed.at (stamp (atDate 2028 5 15 32000)),.yes⟩,when,.yes⟩

private def duration (o : OfficeState) (mode : ManagementMode := .administrationOnly)
    (scope : Scope := .asset "Werkpresse P42") : DurationReview :=
  ⟨⟨⟨o.ref,scope,.yes⟩,"Dauerverwaltung V9",mode,.yes,.doubtAfterInterpretation⟩,fall,.ordinary none⟩

private def endpoint (o : OfficeState) : PersonalEndpoint :=
  ⟨o.ref,"Dauerverwaltung V9","Freya Kraut",.heir,.naturalPerson,.death,.reached personalEvent,.yes,.yes⟩

private def continuing (o : OfficeState) (e : PersonalEndpoint) : DurationReview :=
  {duration o with limit := .untilPersonalEndpoint e}

private def debt (o : OfficeState) (d : DurationReview) : CommitmentReview :=
  let obligation : EstateCommitment := ⟨o.ref,"Verbindlichkeit K26","Werkstatt Maris",.yes,.noGiftPromise⟩
  ⟨obligation,d.order.administration,d.order.administration.scope,.no,.noneVerified,.noneVerified,
    ⟨o.ref,.enterCommitment,obligation.id,.no⟩⟩

private def disposition (o : OfficeState) : HeirAct :=
  ⟨⟨o.ref,"Werkpresse P42",.yes,.yes⟩,.movable,"Übertragung W4","Freya Kraut",some "Malik Sievert",
    o.atTime,.propertyDisposition "Eigentum an Werkpresse P42",.yes,.yes⟩

private def acquirer (o : OfficeState) (act : HeirAct) (basis : AcquisitionBasis) : ThirdPartyAcquisition :=
  ⟨o.ref,act.id,act.asset.id,act.heir,"Malik Sievert","Eigentum an " ++ act.asset.id,o.atTime,.yes,.yes,basis⟩

private def openQuestion (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

theorem a_continuation_clause_exists_before_all_other_duties_have_been_completed :
    let o := office during
    let later := office finished
    let only := duration o
    let combined := duration o (.afterOtherDuties "Ausführung des Vermächtnisses und Teilungsplan" (Observed.at finished) .yes)
    let incomplete := duration o (.afterOtherDuties "Teilungsplan" (Observed.at during) .no)
    (only.order.onlyAdministration o).established &&
    (only.active o).established &&
    (combined.order.onlyAdministration o).established false &&
    (combined.order.continuesAfterOtherDuties o).established &&
    (combined.active o).established false &&
    (combined.active later).established &&
    (incomplete.active o).established false &&
    (only.active {o with stillHoldsThisOfficeAtTime := .no}).established false := by decide

theorem interpreting_the_will_precedes_presuming_section_2207_authority :
    let o := office during
    let d := duration o
    let p := debt o d
    let further := fun reading => {d with order := {d.order with commitmentAuthority := reading}}
    let otherProperty := {p with administrationPurpose := .asset "Gartenhaus G9"}
    let giftPromise := {p with debt := {p.debt with kind := .giftPromise .no .no}}
    (d.presumesSection2207Authority o).established &&
    (d.mayEnterBySection2207 o p).established &&
    (d.mayEnterBySection2207 o otherProperty).established false &&
    (d.mayEnterBySection2207 o giftPromise).established false &&
    ((further .grantedByWill).section2207Authority o).established &&
    ((further .grantedByWill).presumesSection2207Authority o).established false &&
    ((further .withheldByWill).section2207Authority o).established false &&
    openQuestion ((further .unknown).section2207Authority o) := by decide

theorem thirty_years_run_from_the_opening_even_if_the_executor_began_later :
    let last := office (endOfThirtyYears - 1)
    let first := office endOfThirtyYears
    let d := duration last
    let carelessCalendar := {d with opening := atDate 2028 2 29 40201}
    let earlyEnd := {d with limit := .ordinary (some (endOfThirtyYears - 20))}
    d.firstTimeOutsideThirtyYears last == some endOfThirtyYears &&
    (d.active last).established &&
    (d.active first).established false &&
    (d.expiresUnderStatutoryCap first).established &&
    (earlyEnd.active last).established false &&
    openQuestion (carelessCalendar.active first) := by decide

theorem a_living_human_in_the_right_role_can_extend_administration_until_the_exact_event :
    let o := office after
    let atEvent := office personalEvent
    let e := endpoint o
    let otherEvent := {e with
      person := o.accepted.person
      role := .executor
      kind := .otherPersonalEvent "Vollendung des im Testament festgelegten Lebensalters"}
    let unrelated := {e with role := .unrelated}
    let oldProof := {e with observation := .pendingThrough (after - 1)}
    let freshProof := {e with observation := .pendingThrough after}
    let d := continuing o e
    (d.continuesPastStatutoryCap o).established &&
    ((continuing o otherEvent).continuesPastStatutoryCap o).established &&
    (d.active atEvent).established false &&
    ((continuing o unrelated).active o).established false &&
    ((continuing o freshProof).active o).established &&
    openQuestion ((continuing o oldProof).active o) := by decide

theorem the_legal_person_cannot_override_the_cap_even_if_the_personal_event_is_later :
    let o := office after
    let e := {endpoint o with
      person := "Stiftung Farnweg"
      personKind := .legalPerson
      kind := .otherPersonalEvent "Verlust der Rechtsfähigkeit"}
    let d := continuing o e
    let before := office during
    let earlyEnd := {e with observation := .reached (during - 200)}
    let unknownType := {e with personKind := .unknown}
    (d.legalPersonKeepsCap o).established &&
    (d.active before).established &&
    (d.active o).established false &&
    (d.expiresUnderStatutoryCap o).established &&
    ((continuing before earlyEnd).active before).established false &&
    openQuestion ((continuing o unknownType).continuesPastStatutoryCap o) := by decide

theorem the_bar_targets_the_heirs_disposition_within_the_operating_administration :
    let o := office during
    let late := office after
    let d := duration o
    let act := disposition o
    let outside := {act with asset := {act.asset with id := "Gartenhaus G9"}}
    let ordinaryMandate := AdministrationAtDisposition.ordinary d.order.administration .yes
    (act.ownDispositionBarred (.continuing d) o).established &&
    (act.ownDispositionBarred ordinaryMandate o).established &&
    (outside.ownDispositionBarred (.continuing d) o).established false &&
    ({act with kind := .obligation}.ownDispositionBarred (.continuing d) o).established false &&
    ((disposition late).ownDispositionBarred (.continuing d) late).established false &&
    openQuestion ({act with heirOfThisEstateAtDisposition := .unknown}.ownDispositionBarred (.continuing d) o) := by decide

theorem a_purchase_from_the_restricted_heir_can_protect_the_exact_buyer_and_movable :
    let o := office during
    let d := duration o
    let a := AdministrationAtDisposition.continuing d
    let act := disposition o
    let g := acquirer o act (.movable .yes .yes .yes)
    (g.protected act a o).established &&
    (act.ownDispositionBarred a o).established &&
    ({g with asset := "Gartenhaus G9"}.protected act a o).established false &&
    ({g with right := "Andere dingliche Berechtigung an P42"}.protected act a o).established false &&
    ({g with acquirer := act.heir}.protected act a o).established false &&
    ({g with completedAt := o.atTime + 1}.protected act a o).established false &&
    ({g with basis := .movable .yes .no .yes}.protected act a o).established false &&
    ({g with basis := .movable .yes .yes .no}.protected act a o).established false &&
    openQuestion ({g with basis := .movable .yes .unknown .yes}.protected act a o) := by decide

theorem the_deceased_testator_cannot_take_part_in_the_later_disposition_of_this_estate :
    let o := office during
    let a := AdministrationAtDisposition.continuing (duration o)
    let act := disposition o
    let fromDeceased := {act with heir := o.context.will.testator}
    let toDeceased := {act with recipient := some o.context.will.testator}
    let deceasedAsBuyer := {acquirer o toDeceased (.movable .yes .yes .yes) with acquirer := o.context.will.testator}
    (fromDeceased.ownDispositionBarred a o).established false ∧
    ((acquirer o fromDeceased (.movable .yes .yes .yes)).protected fromDeceased a o).established false ∧
    (deceasedAsBuyer.protected toDeceased a o).established false ∧
    ((acquirer o act (.movable .yes .yes .yes)).protected act a o).established :=
  by decide

theorem the_register_and_the_inheritance_certificate_have_distinct_conditions :
    let o := office during
    let d := duration o .administrationOnly .entireEstate
    let a := AdministrationAtDisposition.continuing d
    let movable := disposition o
    let land := {movable with
      asset := {movable.asset with id := "Flurstück 19/8"}
      assetCategory := .landOrRegisteredRight
      kind := .propertyDisposition "Eigentum an Flurstück 19/8"}
    let g := acquirer o land (.landRegister .no .no .yes)
    let certificate := acquirer o movable (.inheritanceCertificate "Erbschein E91" .yes .no .no)
    (g.protected land a o).established &&
    ({g with basis := .landRegister .yes .no .yes}.protected land a o).established false &&
    ({g with basis := .landRegister .no .yes .yes}.protected land a o).established false &&
    ({g with basis := .movable .yes .yes .yes}.protected land a o).established false &&
    (certificate.protected movable a o).established &&
    ({certificate with basis := .inheritanceCertificate "Erbschein E91" .yes .no .yes}.protected movable a o).established false := by decide

private def demo (id description : String) (o : OfficeState) (rows : List (Branch String)) : PackageCase :=
  ⟨id,description,rows,some o.atTime,[],[]⟩

def cases : List PackageCase := [
  let o := office during
  let d := duration o
  demo "TV2209-ausschliesslicher-verwaltungsauftrag" "Die Testamentsvollstreckerin soll ausschließlich die Werkpresse verwalten. Nach Auslegung verbleiben Zweifel an der Ermächtigung zu Nachlassverbindlichkeiten." o
    (d.findings o ++ [d.commitmentFinding o (debt o d)]),
  let o := office during
  let d := duration o (.afterOtherDuties "Vermächtnis und Teilung" (Observed.at finished) .yes)
  demo "TV2209-fortdauer-vor-erledigung" "Das Testament ordnet die anschließende Verwaltung an. Die übrigen Aufgaben sind im geprüften Zeitpunkt noch nicht erledigt." o (d.findings o),
  let o := office finished
  let d := duration o (.afterOtherDuties "Vermächtnis und Teilung" (Observed.at finished) .yes)
  demo "TV2209-fortdauer-nach-erledigung" "Mit der Erledigung des Vermächtnisses und der Teilung gilt der anschließende Verwaltungsauftrag." o (d.findings o),
  let o := office during
  let d := duration o
  let d := {d with order := {d.order with commitmentAuthority := .withheldByWill}}
  demo "TV2209-ermaechtigung-testamentarisch-ausgeschlossen" "Die Verwaltung besteht. Die Auslegung ergibt einen wirksamen Ausschluss der Ermächtigung zu Verbindlichkeiten." o
    (d.findings o ++ [d.commitmentFinding o (debt o d)]),
  let o := office (endOfThirtyYears - 1)
  demo "TV2210-noch-im-dreissigsten-jahr" "Der letzte Tag der mit dem Erbfall am Schalttag ausgelösten Frist läuft noch." o ((duration o).findings o),
  let o := office endOfThirtyYears
  demo "TV2210-dreissig-jahre-seit-erbfall" "Die Dreißigjahresfrist ist nach dem am Schalttag eingetretenen Erbfall vollendet." o ((duration o).findings o),
  let o := office after
  demo "TV2210-fortdauer-bis-zum-tod-der-erbin" "Der maßgebliche Tod der natürlichen Erbin tritt erst nach dem jetzt geprüften Zeitpunkt ein." o
    ((continuing o (endpoint o)).findings o),
  let o := office personalEvent
  demo "TV2210-tod-beendet-personengebundene-fortdauer" "Die ausdrücklich an das Leben der Erbin gebundene Verwaltung endet bei ihrem Tod." o
    ((continuing o (endpoint o)).findings o),
  let o := office after
  let e := {endpoint o with
    person := "Stiftung Farnweg"
    personKind := .legalPerson
    kind := .otherPersonalEvent "Verlust der Rechtsfähigkeit"}
  demo "TV2210-juristische-person-unterliegt-dreissig-jahren" "Der Verlust der Rechtsfähigkeit der eingesetzten Stiftung ist als Ende bezeichnet. Die Dreißigjahresgrenze bleibt maßgeblich." o
    ((continuing o e).findings o),
  let o := office during
  let a := AdministrationAtDisposition.continuing (duration o)
  let act := disposition o
  demo "TV2211-verwaltete-sache-gutglaeubiger-erwerb" "Die Erbin veräußert die verwaltete Presse. Erwerbsweg, Gutgläubigkeit und die Voraussetzungen betreffend § 935 sind festgestellt." o
    (dispositionFindings act a o (acquirer o act (.movable .yes .yes .yes))),
  let o := office during
  let a := AdministrationAtDisposition.continuing (duration o)
  let act := {disposition o with heir := o.context.will.testator}
  demo "TV2211-verstorbener-erblasser-als-erbe" "Der bereits verstorbene Erblasser wird in der späteren Verfügungsakte zugleich als Erbe und als Verfügender angegeben." o
    (dispositionFindings act a o (acquirer o act (.movable .yes .yes .yes))),
  let o := office during
  let a := AdministrationAtDisposition.continuing (duration o)
  let act := {disposition o with recipient := some o.context.will.testator}
  let g := {acquirer o act (.movable .yes .yes .yes) with acquirer := o.context.will.testator}
  demo "TV2211-verstorbener-erblasser-als-erwerber" "Der bereits verstorbene Erblasser wird in der späteren Verfügungsakte als Erwerber angegeben." o
    (dispositionFindings act a o g),
  let o := office during
  let act := disposition o
  let d := duration o .administrationOnly (.asset "Gartenhaus G9")
  demo "TV2211-nachlassgegenstand-ausserhalb-der-verwaltung" "Die geprüfte Werkpresse liegt außerhalb der auf das Gartenhaus begrenzten Verwaltung." o
    (dispositionFindings act (.continuing d) o (acquirer o act .noneVerified)),
  let o := office during
  let act := disposition o
  demo "TV2211-abhandenkommen-hindert-erwerb" "Die Erwerbsvoraussetzungen des jeweiligen Übereignungswegs und Gutgläubigkeit liegen vor. Der gesetzliche Ausschluss wegen Abhandenkommens greift." o
    (dispositionFindings act (.continuing (duration o)) o (acquirer o act (.movable .yes .yes .no))),
  let o := office during
  let old := disposition o
  let act := {old with
    asset := {old.asset with id := "Flurstück 19/8"}
    assetCategory := .landOrRegisteredRight
    kind := .propertyDisposition "Eigentum an Flurstück 19/8"}
  let d := duration o .administrationOnly .entireEstate
  demo "TV2211-grundbuch-zeigt-verfuegungsbeschraenkung" "Das Grundbuch zeigt die Verfügungsbeschränkung beim bezeichneten Grundstückserwerb." o
    (dispositionFindings act (.continuing d) o (acquirer o act (.landRegister .yes .no .yes))),
  let o := office during
  let act := disposition o
  demo "TV2211-oeffentlicher-glaube-des-erbscheins" "Der öffentliche Glaube des vorliegenden Erbscheins erfasst die fehlende Angabe der Beschränkung. Kenntnis von Fehler oder Rückgabeverlangen ist ausgeschlossen." o
    (dispositionFindings act (.continuing (duration o)) o (acquirer o act (.inheritanceCertificate "Erbschein E91" .yes .no .no)))]

end Examples

def package : Package :=
  ⟨"testamentary-executor-continuing-administration", "Dauerverwaltung und Verfügungen des Erben (§§ 2209–2211 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorContinuingAdministration
