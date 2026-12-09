import GermanLegalLean.Statutes.BGB.AssociationDissolution
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.AssociationLiquidation

open PerformanceBreach (Occurrence Record)
open Deadlines (Date dateText)

abbrev boardSource := "bgb.48.1.1.board-liquidation"
abbrev appointmentSource := "bgb.48.1.2.other-liquidators"
abbrev appointmentLawSource := "bgb.48.1.2.board-appointment-law"
abbrev positionSource := "bgb.48.2.1.board-legal-position"
abbrev jointSource := "bgb.48.3.1.joint-representation"
abbrev unanimousSource := "bgb.48.3.1.unanimous-decision"
abbrev finishSource := "bgb.49.1.1.finish-pending-business"
abbrev collectSource := "bgb.49.1.1.collect-receivables"
abbrev cashSource := "bgb.49.1.1.convert-assets-to-cash"
abbrev paySource := "bgb.49.1.1.satisfy-creditors"
abbrev surplusSource := "bgb.49.1.1.transfer-surplus"
abbrev newBusinessSource := "bgb.49.1.2.new-business-for-completion"
abbrev dispensableSource := "bgb.49.1.3.dispensable-collection-and-conversion"
abbrev deemedContinuedSource := "bgb.49.2.1.purpose-bound-continuation"
abbrev publishSource := "bgb.50.1.1.public-announcement"
abbrev inviteSource := "bgb.50.1.2.invite-known-and-unknown-creditors"
abbrev paperSource := "bgb.50.1.3.charter-publication-medium"
abbrev effectSource := "bgb.50.1.4.second-day-after-first-publication"
abbrev knownCreditorSource := "bgb.50.2.1.separate-notice-to-known-creditors"
abbrev substitutePaperSource := "bgb.50a.1.seat-court-publication-medium"
abbrev waitingYearSource := "bgb.51.1.waiting-year-before-distribution"
abbrev depositSource := "bgb.52.1.1.deposit-for-silent-creditor"
abbrev securitySource := "bgb.52.2.1.security-before-distribution"
abbrev liquidatorLiabilitySource := "bgb.53.1.liability-for-breach"
abbrev liquidatorJointSource := "bgb.53.1.joint-liability-for-loss"
abbrev nonEconomicSource := "bgb.54.1.1.analogy-for-non-economic-association"
abbrev economicSource := "bgb.54.1.2.partnership-analogy-for-economic-association"
abbrev actorSource := "bgb.54.2.1.actor-personally-liable"
abbrev actorsJointSource := "bgb.54.2.1.actors-jointly-liable"

structure LiquidationCase where
  association : String
  asOf : Tick
  legallyDue : Evidence := .unknown
  beginning : Occurrence
  completion : Record Occurrence := {}
  deriving Repr

def LiquidationCase.active (f : LiquidationCase) : Guard := .all [
  .check "Verein identifiziert" (!f.association.isEmpty),
  .fact "Liquidation ist für diesen Verein nach § 47 geboten" f.legallyDue [AssociationDissolution.liquidationSource],
  f.beginning.observed f.asOf "Beginn der Liquidation" [],
  .deny (f.completion.guard "Beendigung derselben Liquidation" [deemedContinuedSource] fun event => .all [
    event.observed f.asOf "Beendigung der Liquidation" [deemedContinuedSource],
    .check "Beendigung ab Beginn" (f.beginning.atTime ≤ event.atTime)])]

def evidenceOfComplete (evidence : Evidence) : Evidence :=
  if evidence == .no then .unknown else evidence

structure PersonsLedger where
  persons : List String := []
  complete : Evidence := .unknown
  deriving Repr

def PersonsLedger.consistent (f : PersonsLedger) : Bool :=
  f.persons.eraseDups.length == f.persons.length && f.persons.all (!·.isEmpty)

def PersonsLedger.multiple (f : PersonsLedger) : Guard := .fact "Mindestens zwei wirksam bestellte Liquidatoren"
  (if !f.consistent then .disputed else if f.persons.length > 1 then .yes
    else if f.complete == .yes then .no else evidenceOfComplete f.complete)

def PersonsLedger.includeMembers (observed required : PersonsLedger) (label : String) : Guard := .all [
  .fact "Vollständiger Bestand der Liquidatoren" (evidenceOfComplete required.complete),
  .fact "Personenangaben sind widerspruchsfrei" (if observed.consistent && required.consistent then .yes else .disputed),
  .fact label (if required.persons.all observed.persons.contains then .yes
    else if observed.complete == .yes then .no else evidenceOfComplete observed.complete)]

structure LiquidatorOffice where
  phase : LiquidationCase
  boardEntitled : Evidence := .unknown
  separateAppointment : Record Occurrence := {}
  appointmentRuleSatisfied : Evidence := .unknown
  appointmentDisplacesBoard : Evidence := .unknown
  actorIsLiquidator : Evidence := .unknown
  positionLimitedByPurpose : Evidence := .unknown
  liquidators : PersonsLedger := {}
  jointRepresentationVaried : Evidence := .unknown
  unanimityVaried : Evidence := .unknown
  representatives : PersonsLedger := {}
  consentingLiquidators : PersonsLedger := {}
  deriving Repr

def officeRules (f : LiquidatorOffice) : List (Branch String) :=
  let s := f.phase.association
  let scope := f.phase.active
  let appointment := f.separateAppointment.guard "Gesonderte Liquidatorenbestellung" [appointmentSource]
    fun order => .all [order.observed f.phase.asOf "Bestellung eines anderen Liquidators" [appointmentSource],
      .fact "Bestellungsverfahren entspricht den für den Vorstand maßgeblichen Regeln"
        f.appointmentRuleSatisfied [appointmentLawSource]]
  let joint := Guard.all [scope, f.liquidators.multiple,
    .deny (.fact "Anderes Vertretungsverfahren wirksam bestimmt" f.jointRepresentationVaried [jointSource])]
  let unanimous := Guard.all [scope, f.liquidators.multiple,
    .deny (.fact "Andere Beschlussregel wirksam bestimmt" f.unanimityVaried [unanimousSource])]
  [⟨"board-conducts-liquidation", [boardSource], s, "Der zuständige Vorstand führt die Liquidation.",
    .all [scope, .deny (.all [appointment,
        .fact "Die Bestellung verdrängt den Vorstand in diesem Aufgabenbereich" f.appointmentDisplacesBoard [appointmentSource]]),
      .fact "Vorstandsbestellung für diesen Zeitraum wirksam" f.boardEntitled [boardSource]], none⟩,
   ⟨"other-liquidators-may-be-appointed", [appointmentSource, appointmentLawSource], s,
    "Andere Personen dürfen nach den Regeln über die Bestellung des Vorstands zu Liquidatoren bestellt werden.", scope, none⟩,
   ⟨"separate-appointment-effective", [appointmentSource, appointmentLawSource], s,
    "Eine getrennte Liquidatorenbestellung nach den maßgeblichen Bestellungsregeln ist belegt.",
    .all [scope, appointment], f.separateAppointment.selected.map (·.atTime)⟩,
   ⟨"liquidator-holds-board-position-for-matter", [positionSource], s,
    "Für die bezeichnete Handlung hat der Liquidator die rechtliche Stellung des Vorstands.",
    .all [scope, .fact "Handelnde Person ist hierfür Liquidator" f.actorIsLiquidator [positionSource],
      .deny (.fact "Liquidationszweck verlangt hier eine abweichende Stellung" f.positionLimitedByPurpose [positionSource])], none⟩,
   ⟨"joint-representation-required", [jointSource], s,
    "Die mehreren Liquidatoren können nur gemeinschaftlich vertreten.", joint, none⟩,
   ⟨"joint-representation-satisfied", [jointSource], s,
    "Die gemeinschaftliche Vertretung durch alle festgestellten Liquidatoren ist belegt.",
    .all [joint, f.representatives.includeMembers f.liquidators "Alle Liquidatoren wirken an der Vertretung mit"], none⟩,
   ⟨"unanimity-required", [unanimousSource], s,
    "Die mehreren Liquidatoren können nur einstimmig Beschlüsse fassen.", unanimous, none⟩,
   ⟨"unanimity-satisfied", [unanimousSource], s, "Alle Liquidatoren stimmen dem bezeichneten Beschluss zu.",
    .all [unanimous, f.consentingLiquidators.includeMembers f.liquidators "Zustimmung aller Liquidatoren ist belegt"], none⟩]

inductive BusinessTask where
  | finishPending | collectReceivable | convertAssets | payCreditor | transferSurplus | enterNewBusiness | other
  deriving BEq, Repr

structure LiquidationTask where
  phase : LiquidationCase
  task : BusinessTask
  subject : String
  actorIsLiquidator : Evidence := .unknown
  existsInThisPhase : Evidence := .unknown
  neededForCreditors : Evidence := .unknown
  neededForAllocation : Evidence := .unknown
  servesEndingPendingBusiness : Evidence := .unknown
  associationNeededForPurpose : Evidence := .unknown
  deriving Repr

def taskRules (f : LiquidationTask) : List (Branch String) :=
  let scope := Guard.all [f.phase.active, .check "Liquidationssache identifiziert" (!f.subject.isEmpty)]
  let relevant := Guard.all [scope, .fact "Pflichtiger oder Handelnder ist Liquidator" f.actorIsLiquidator,
    .fact "Diese Aufgabe oder Handlung besteht in der Liquidation" f.existsInThisPhase]
  let task (choice : BusinessTask) := Guard.check "Die Aufgabe gehört zu diesem Tätigkeitszweig" (f.task == choice)
  let needed := Guard.any [
    .fact "Maßnahme ist zur Gläubigerbefriedigung erforderlich" f.neededForCreditors [dispensableSource],
    .fact "Maßnahme ist zur Verteilung des Überschusses erforderlich" f.neededForAllocation [dispensableSource]]
  [⟨"pending-business-must-end", [finishSource], f.subject, "Der Liquidator muss das laufende Geschäft beendigen.",
    .all [relevant, task .finishPending], none⟩,
   ⟨"receivable-must-be-collected", [collectSource, dispensableSource], f.subject,
    "Der Liquidator muss die für Befriedigung oder Verteilung erforderliche Forderung einziehen.",
    .all [relevant, task .collectReceivable, needed], none⟩,
   ⟨"assets-must-be-converted", [cashSource, dispensableSource], f.subject,
    "Der Liquidator muss das für Befriedigung oder Verteilung erforderliche Vermögen in Geld umsetzen.",
    .all [relevant, task .convertAssets, needed], none⟩,
   ⟨"creditor-must-be-satisfied", [paySource], f.subject, "Der Liquidator muss den bezeichneten Gläubiger befriedigen.",
    .all [relevant, task .payCreditor], none⟩,
   ⟨"surplus-must-be-transferred", [surplusSource], f.subject,
    "Die Ausantwortung des Überschusses an die Anfallberechtigten gehört zu den Aufgaben der Liquidation.",
    .all [relevant, task .transferSurplus], none⟩,
   ⟨"new-business-permitted-for-completion", [newBusinessSource], f.subject,
    "Der Liquidator kann das neue Geschäft zur Beendigung des schwebenden Geschäfts eingehen.",
    .all [relevant, task .enterNewBusiness,
      .fact "Das neue Geschäft dient der Beendigung eines bestimmten schwebenden Geschäfts"
        f.servesEndingPendingBusiness [newBusinessSource]], none⟩,
   ⟨"collection-or-conversion-may-be-omitted", [dispensableSource], f.subject,
    "Die bezeichnete Einziehung oder Umsetzung in Geld darf im geprüften Umfang unterbleiben.",
    .all [relevant, .any [task .collectReceivable, task .convertAssets], .deny needed], none⟩,
   ⟨"association-deemed-to-continue-for-purpose", [deemedContinuedSource], f.subject,
    "Der Verein besteht für diese Angelegenheit bis zum Ende der Liquidation fiktiv fort.",
    .all [scope, .fact "Der Liquidationszweck erfordert für dieses Geschäft den Fortbestand"
      f.associationNeededForPurpose [deemedContinuedSource]], none⟩]

inductive CharterPaper where
  | designated (paper : String) | noDesignation | discontinued | unknown | disputed
  deriving Repr

structure Medium where
  association : String
  charter : CharterPaper := .unknown
  paperForSeatCourt : Option String := none
  deriving Repr

def Medium.expected (f : Medium) : Option String :=
  match f.charter with
  | .designated paper => if paper.isEmpty then none else some paper
  | .noDesignation | .discontinued => f.paperForSeatCourt.filter (!·.isEmpty)
  | .unknown | .disputed => none

def Medium.matches (f : Medium) (paper : String) : Guard :=
  match f.expected with
  | some expected => .fact s!"Einrückung im maßgeblichen Bekanntmachungsblatt {expected}"
      (if expected == paper then .yes else .no) [paperSource, substitutePaperSource]
  | none => .fact "Maßgebliches Blatt für Bekanntmachungen ist ermittelt"
      (match f.charter with | .disputed => .disputed | _ => .unknown) [paperSource, substitutePaperSource]

def publicationMediumRules (f : Medium) : List (Branch String) :=
  let s := f.association
  let expected := (f.expected).getD "offen"
  [⟨"use-charter-publication-paper", [paperSource], s, s!"Das von der Satzung bestimmte Blatt {expected} ist maßgeblich.",
    .all [.check "Verein identifiziert" (!s.isEmpty), match f.charter with
      | .designated paper => .check "Das Blatt erscheint und ist eindeutig bezeichnet" (!paper.isEmpty)
      | .unknown => .fact "Wirksam bestimmtes Satzungsblatt belegt" .unknown [paperSource]
      | .disputed => .fact "Wirksam bestimmtes Satzungsblatt widerspruchsfrei" .disputed [paperSource]
      | _ => .bottom], none⟩,
   ⟨"use-substitute-court-paper", [substitutePaperSource], s,
    s!"Bekanntmachungen sind im Bekanntmachungsblatt {expected} des Amtsgerichts des Vereinssitzes zu veröffentlichen.",
    .all [.check "Verein identifiziert" (!s.isEmpty), match f.charter with
      | .noDesignation | .discontinued => .fact "Ersatzblatt des Sitzgerichts ist festgestellt"
          (if f.expected.isSome then .yes else .unknown) [substitutePaperSource]
      | .unknown => .fact "Fehlen oder Einstellung des Satzungsblatts belegt" .unknown [substitutePaperSource]
      | .disputed => .fact "Lage des Satzungsblatts widerspruchsfrei" .disputed [substitutePaperSource]
      | .designated _ => .bottom], none⟩]

structure Publication where
  firstInsertion : Date
  paper : String
  appliesToEndEvent : Evidence := .unknown
  byLiquidators : Evidence := .unknown
  asksCreditorsToRegister : Evidence := .unknown
  deriving Repr

structure AnnouncementCase where
  medium : Medium
  asOfDay : Date
  endingDay : Option Date := none
  endingEstablished : Evidence := .unknown
  liquidationAfterEnding : Evidence := .unknown
  enrolledPublication : Record Publication := {}
  namedCreditor : String := ""
  creditorKnown : Evidence := .unknown
  separateInvitationSent : Evidence := .unknown
  deriving Repr

def onOrBefore (day last : Date) : Bool := compare day last != .gt

def AnnouncementCase.scope (f : AnnouncementCase) : Guard := .all [
  .check "Verein identifiziert" (!f.medium.association.isEmpty),
  .fact "Auflösung oder Entziehung der Rechtsfähigkeit festgestellt" f.endingEstablished [publishSource],
  .fact "Für dieses Ereignis findet eine Liquidation statt" f.liquidationAfterEnding [AssociationDissolution.liquidationSource],
  match f.endingDay with
  | some day => .check "Bezeichnetes Ereignis liegt vor oder am Bewertungsdatum" (onOrBefore day f.asOfDay)
  | none => .fact "Kalendertag der Auflösung oder Entziehung ist bekannt" .unknown [publishSource]]

def Publication.announcementLastDay (p : Publication) : Date := p.firstInsertion.addDays 2

def Publication.firstAfterWaitingYear (p : Publication) : Option Date :=
  match Deadlines.periodEnd p.announcementLastDay .event (.years 1) with
  | .ok bound => some (bound.lastDay.addDays 1)
  | .error _ => none

def AnnouncementCase.publicationFits (f : AnnouncementCase) (p : Publication) : Guard := .all [
  f.medium.matches p.paper,
  .fact "Die Einrückung betrifft den bezeichneten Auflösungs- oder Entziehungsfall" p.appliesToEndEvent [publishSource],
  .fact "Die Liquidatoren veranlassen die Veröffentlichung" p.byLiquidators [publishSource],
  .fact "Bekanntmachung fordert Gläubiger zur Anmeldung ihrer Ansprüche auf" p.asksCreditorsToRegister [inviteSource],
  match f.endingDay with
  | some day => .check "Die erste Einrückung liegt ab dem maßgeblichen Ereignis" (onOrBefore day p.firstInsertion)
  | none => .fact "Zeit der ersten Einrückung gegenüber dem maßgeblichen Ereignis festgestellt" .unknown [effectSource]]

def AnnouncementCase.yearElapsed (f : AnnouncementCase) : Guard :=
  f.enrolledPublication.guard "Für das Sperrjahr maßgebliche Bekanntmachung" [waitingYearSource] fun p => .all [
    f.publicationFits p,
    match p.firstAfterWaitingYear with
    | some first => .check s!"Sperrjahr abgelaufen. Erste zulässige Zeitmarke {dateText first}"
        (onOrBefore first f.asOfDay)
    | none => .fact "Ablauf des gesetzlichen Sperrjahrs kalendarisch bestimmt" .unknown [waitingYearSource]]

def announcementRules (f : AnnouncementCase) : List (Branch String) :=
  let s := f.medium.association
  let scope := f.scope
  let yearSources := [waitingYearSource, effectSource, Deadlines.scopeSource,
    Deadlines.eventSource, Deadlines.monthsSource, Deadlines.clipSource]
  let separate := Guard.all [scope, .check "Bekannter Gläubiger konkret bezeichnet" (!f.namedCreditor.isEmpty),
    .fact "Der bezeichnete Gläubiger ist den Liquidatoren bekannt" f.creditorKnown [knownCreditorSource]]
  let effective := f.enrolledPublication.guard "Maßgebliche erste Einrückung" [effectSource] fun p => .all [
    f.publicationFits p,
    .check s!"Der Ablauf des zweiten Tages ({dateText p.announcementLastDay}) liegt vor der Bewertung"
      (compare p.announcementLastDay f.asOfDay == .lt)]
  publicationMediumRules f.medium ++
  [⟨"liquidators-must-publish-ending", [publishSource], s,
    "Die Liquidatoren müssen die Auflösung oder Entziehung öffentlich bekanntmachen.", scope, none⟩,
   ⟨"publication-must-invite-claims", [inviteSource], s,
    "Die Bekanntmachung muss die Gläubiger zur Anmeldung ihrer Ansprüche auffordern.", scope, none⟩,
   ⟨"publication-deemed-effective", [effectSource], s,
    "Die Bekanntmachung gilt mit Ablauf des zweiten Tages nach der ersten Einrückung als bewirkt.",
    .all [scope, effective], none⟩,
   ⟨"known-creditor-needs-individual-invitation", [knownCreditorSource], f.namedCreditor,
    "Dieser bekannte Gläubiger muss zusätzlich gesondert zur Anmeldung aufgefordert werden.", separate, none⟩,
   ⟨"known-creditor-invited", [knownCreditorSource], f.namedCreditor,
    "Die besondere Aufforderung an den bekannten Gläubiger liegt vor.",
    .all [separate, .fact "Erforderliche Mitteilung dem konkreten Gläubiger erteilt"
      f.separateInvitationSent [knownCreditorSource]], none⟩,
   ⟨"waiting-year-blocks-distribution", yearSources, s,
    "Der Ablauf des Sperrjahrs liegt im geprüften Sachverhalt noch nicht vor. Die Ausantwortung ist zeitlich gesperrt.",
    .all [scope, .deny f.yearElapsed], none⟩,
   ⟨"waiting-year-lapsed", yearSources, s, "Das Sperrjahr ist abgelaufen.",
    .all [scope, f.yearElapsed], none⟩]

structure CreditorSafeguard where
  phase : LiquidationCase
  creditor : String
  creditorKnown : Evidence := .unknown
  debtCaseIdentified : Evidence := .unknown
  debtExists : Evidence := .unknown
  didRegister : Evidence := .unknown
  entitledToDeposit : Evidence := .unknown
  debtCanCurrentlyBeSatisfied : Evidence := .unknown
  debtDisputed : Evidence := .unknown
  securityGiven : Evidence := .unknown
  deriving Repr

def safeguardRules (f : CreditorSafeguard) : List (Branch String) :=
  let scope := Guard.all [f.phase.active, .check "Gläubiger identifiziert" (!f.creditor.isEmpty),
    .fact "Die bezeichnete Verbindlichkeit ordnet sich diesem Gläubiger zu" f.debtCaseIdentified]
  let debt := Guard.fact "Verbindlichkeit ist belegt" f.debtExists
  let relevant := Guard.all [scope, .any [
    .all [debt, .deny (.fact "Berichtigung der Verbindlichkeit ist derzeit ausführbar"
      f.debtCanCurrentlyBeSatisfied [securitySource])],
    .fact "Verbindlichkeit ist streitig" f.debtDisputed [securitySource]]]
  let secured := Guard.fact "Für diese Verbindlichkeit ist dem Gläubiger wirksam Sicherheit geleistet"
    f.securityGiven [securitySource]
  [⟨"deposit-required-for-silent-creditor", [depositSource], f.creditor,
    "Der geschuldete Betrag ist für den bekannten Gläubiger zu hinterlegen.", .all [scope, debt,
      .fact "Gläubiger ist den Liquidatoren bekannt" f.creditorKnown [depositSource],
      .deny (.fact "Der bekannte Gläubiger hat sich gemeldet" f.didRegister [depositSource]),
      .fact "Rechtlich einschlägige Berechtigung zur Hinterlegung besteht" f.entitledToDeposit [depositSource]], none⟩,
   ⟨"security-required-for-distribution-to-beneficiaries", [securitySource], f.creditor,
    "Die Ausantwortung setzt für diese derzeit nicht erfüllbare oder streitige Verbindlichkeit eine Sicherheit voraus.",
    relevant, none⟩,
   ⟨"distribution-blocked-by-lack-of-security", [securitySource], f.creditor,
    "Die Ausantwortung ist wegen fehlender Sicherheitsleistung für diese Verbindlichkeit gesperrt.",
    .all [relevant, .deny secured], none⟩,
   ⟨"security-condition-for-this-creditor-met", [securitySource], f.creditor,
    "Die Sicherheitsvoraussetzung für diese Verbindlichkeit ist erfüllt.", .all [relevant, secured], none⟩]

inductive LiabilityBasis where
  | insolvencyPetition | publicAnnouncement | creditorNotice | waitingYear (announcement : AnnouncementCase)
  | deposit | security | distributedBeforePayingCreditors | other
  deriving Repr

def LiabilityBasis.sources : LiabilityBasis → List String
  | .insolvencyPetition => [AssociationDissolution.petitionDutySource]
  | .publicAnnouncement => [publishSource, inviteSource]
  | .creditorNotice => [knownCreditorSource]
  | .waitingYear _ => [waitingYearSource]
  | .deposit => [depositSource]
  | .security => [securitySource]
  | .distributedBeforePayingCreditors => [paySource]
  | .other => []

structure LiquidatorLoss where
  association : String
  actor : String
  creditor : String
  asOf : Tick
  basis : LiabilityBasis
  wrongfulEvent : Occurrence
  calendarDayOfBreach : Option Date := none
  wasLiquidator : Evidence := .unknown
  qualifyingActOrOmission : Evidence := .unknown
  fault : Evidence := .unknown
  creditorDamage : Record Occurrence := {}
  causedByWrongdoing : Evidence := .unknown
  deriving Repr

def LiquidatorLoss.statutoryBreach (f : LiquidatorLoss) : Guard :=
  let event := Guard.fact "Die konkret bezeichnete Handlung oder Unterlassung verwirklicht den ausgewählten Tatbestand"
    f.qualifyingActOrOmission f.basis.sources
  match f.basis with
  | .other => .bottom
  | .waitingYear announcement => .all [
      .fact "Vermögensausantwortung an Anfallberechtigte tatsächlich erfolgt"
        f.qualifyingActOrOmission [waitingYearSource],
      .check "Ausantwortung betrifft denselben Verein" (announcement.medium.association == f.association),
      match f.calendarDayOfBreach with
      | some day => .check "Sperrjahr am tatsächlichen Tag der Ausantwortung bewertet" (day == announcement.asOfDay)
      | none => .fact "Kalendertag der Ausantwortung festgestellt" .unknown [waitingYearSource],
      announcement.scope, .deny announcement.yearElapsed]
  | _ => event

def liabilityRules (f : LiquidatorLoss) : List (Branch String) :=
  [⟨"liquidator-jointly-liable-to-creditor", [liquidatorLiabilitySource, liquidatorJointSource] ++ f.basis.sources,
    f.actor, s!"Der Liquidator haftet {f.creditor} als Gesamtschuldner für den verursachten Gläubigerschaden.",
    .all [.check "Verein, Liquidator und Gläubiger identifiziert"
        (!f.association.isEmpty && !f.actor.isEmpty && !f.creditor.isEmpty),
      f.wrongfulEvent.observed f.asOf "Maßgeblicher Verletzungsvorgang" [liquidatorLiabilitySource],
      f.statutoryBreach,
      .fact "Der Handelnde war bei der Pflichtverletzung Liquidator" f.wasLiquidator [liquidatorLiabilitySource],
      .fact "Dem konkreten Liquidator fällt Verschulden zur Last" f.fault [liquidatorLiabilitySource],
      f.creditorDamage.guard "Schaden des konkret bezeichneten Gläubigers" [liquidatorLiabilitySource] fun loss => .all [
        loss.observed f.asOf "Gläubigerschaden" [liquidatorLiabilitySource],
        .check "Schaden liegt frühestens bei der Pflichtverletzung" (f.wrongfulEvent.atTime ≤ loss.atTime)],
      .fact "Der Schaden wird durch die Pflichtverletzung verursacht" f.causedByWrongdoing [liquidatorLiabilitySource]],
    f.creditorDamage.selected.map (·.atTime)⟩]

structure AssociationWithoutPersonality where
  association : String
  hasEconomicPurpose : Evidence := .unknown
  registeredWithPersonality : Evidence := .unknown
  grantedPersonality : Evidence := .unknown
  derivesPersonalityOtherwise : Evidence := .unknown
  deriving Repr

def AssociationWithoutPersonality.scope (f : AssociationWithoutPersonality) : Guard := .all [
  .check "Vereinigung als Verein zugeordnet und identifiziert" (!f.association.isEmpty),
  .deny (.fact "Eintragung mit Rechtspersönlichkeit" f.registeredWithPersonality [nonEconomicSource]),
  .deny (.fact "Staatliche Verleihung mit Rechtspersönlichkeit" f.grantedPersonality [economicSource]),
  .deny (.fact "Der Verein hat anderweitig Rechtspersönlichkeit erlangt" f.derivesPersonalityOtherwise)]

def governingLawRules (f : AssociationWithoutPersonality) : List (Branch String) :=
  let economic := Guard.fact "Der Vereinszweck ist auf einen wirtschaftlichen Geschäftsbetrieb gerichtet"
    f.hasEconomicPurpose [nonEconomicSource, economicSource]
  [⟨"association-provisions-apply-analogously", [nonEconomicSource], f.association,
    "Für den bezeichneten Verein gelten die §§ 24 bis 53 entsprechend.", .all [f.scope, .deny economic], none⟩,
   ⟨"partnership-provisions-apply-analogously", [economicSource], f.association,
    "Für den bezeichneten Verein gelten die Vorschriften über die Gesellschaft entsprechend.", .all [f.scope, economic], none⟩]

structure Actor where
  name : String
  actedInNameAtTransaction : Evidence := .unknown
  deriving Repr

structure ThirdPartyTransaction where
  organizer : AssociationWithoutPersonality
  transaction : Occurrence
  asOf : Tick
  thirdParty : String
  isThirdParty : Evidence := .unknown
  actors : List Actor := []
  actorsComplete : Evidence := .unknown
  deriving Repr

def transactionRules (f : ThirdPartyTransaction) : List (Branch String) :=
  let names := f.actors.map (·.name)
  let scope := Guard.all [f.organizer.scope,
    .check "Dritter identifiziert" (!f.thirdParty.isEmpty),
    .fact "Das Rechtsgeschäft wird gegenüber diesem Dritten vorgenommen" f.isThirdParty [actorSource],
    f.transaction.observed f.asOf "Rechtsgeschäft" [actorSource],
    .fact "Handelnde sind eindeutig und nur einmal erfasst"
      (if names.eraseDups.length == names.length && names.all (!·.isEmpty) then .yes else .disputed)]
  let actorProof (person : Actor) := Guard.fact
    s!"{person.name} nimmt dieses Rechtsgeschäft im Namen des Vereins vor" person.actedInNameAtTransaction [actorSource]
  f.actors.flatMap fun person =>
    let active := Guard.all [scope, actorProof person]
    let others := f.actors.filter (fun other => other.name != person.name)
    let moreActors := Guard.any (others.map actorProof ++ [
      .fact "Weitere Handelnde im Namen des Vereins sind möglich"
        (if f.actorsComplete == .yes then .no else evidenceOfComplete f.actorsComplete) [actorsJointSource]])
    [⟨"actor-personally-liable-for-transaction", [actorSource], person.name,
      s!"Die handelnde Person haftet {f.thirdParty} aus diesem Rechtsgeschäft persönlich.", active, some f.transaction.atTime⟩,
     ⟨"actors-jointly-liable-for-transaction", [actorsJointSource], person.name,
      s!"Die handelnde Person haftet {f.thirdParty} zusammen mit den anderen Handelnden als Gesamtschuldner.",
      .all [active, moreActors], some f.transaction.atTime⟩]

private def actual (event : String) (time : Tick) : Occurrence := ⟨event, time, .yes⟩

private def only (event : α) : Record α := ⟨some event, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

private def phase : LiquidationCase := {
  association := "Verein V", asOf := 60, legallyDue := .yes,
  beginning := actual "Beginn der Liquidation" 10, completion := absent }

private def office : LiquidatorOffice := {
  phase, boardEntitled := .yes, separateAppointment := absent, actorIsLiquidator := .yes,
  positionLimitedByPurpose := .no, liquidators := ⟨["Ada", "Ben"], .yes⟩,
  jointRepresentationVaried := .no, unanimityVaried := .no,
  representatives := ⟨["Ada", "Ben"], .yes⟩, consentingLiquidators := ⟨["Ada", "Ben"], .yes⟩ }

private def additionalAppointment : LiquidatorOffice := { office with
  separateAppointment := only (actual "Bestellung eines weiteren Liquidators" 12),
  appointmentRuleSatisfied := .yes, appointmentDisplacesBoard := .no }

private def business : LiquidationTask := {
  phase, task := .collectReceivable, subject := "Geschäft A", actorIsLiquidator := .yes,
  existsInThisPhase := .yes, neededForCreditors := .no, neededForAllocation := .yes,
  servesEndingPendingBusiness := .yes, associationNeededForPurpose := .yes }

private def calendar := Std.Time.PlainDate.ofYearMonthDayClip

private def publication : Publication := {
  firstInsertion := calendar 2024 2 27, paper := "Satzungsblatt", appliesToEndEvent := .yes,
  byLiquidators := .yes, asksCreditorsToRegister := .yes }

private def announcement : AnnouncementCase := {
  medium := { association := "Verein V", charter := .designated "Satzungsblatt" },
  asOfDay := calendar 2024 3 1, endingDay := some (calendar 2024 2 20), endingEstablished := .yes,
  liquidationAfterEnding := .yes, enrolledPublication := only publication, namedCreditor := "G",
  creditorKnown := .yes, separateInvitationSent := .no }

private def yearLast : AnnouncementCase := { announcement with asOfDay := calendar 2025 2 28 }

private def yearLapsed : AnnouncementCase := { announcement with asOfDay := calendar 2025 3 1 }

private def substituteAnnouncement : AnnouncementCase := { announcement with
  medium := { announcement.medium with charter := .discontinued, paperForSeatCourt := some "Amtsgerichtsblatt" },
  enrolledPublication := only { publication with paper := "Amtsgerichtsblatt" } }

private def creditor : CreditorSafeguard := {
  phase, creditor := "G", creditorKnown := .yes, debtCaseIdentified := .yes, debtExists := .yes,
  didRegister := .no, entitledToDeposit := .yes, debtCanCurrentlyBeSatisfied := .no,
  debtDisputed := .no, securityGiven := .no }

private def loss : LiquidatorLoss := {
  association := "Verein V", actor := "Ada", creditor := "G", asOf := 60, basis := .waitingYear yearLast,
  wrongfulEvent := actual "Ausantwortung an Anfallberechtigte" 30, calendarDayOfBreach := some yearLast.asOfDay,
  wasLiquidator := .yes, qualifyingActOrOmission := .yes, fault := .yes,
  creditorDamage := only (actual "Schaden des G" 40), causedByWrongdoing := .yes }

private def independentAssociation : AssociationWithoutPersonality := {
  association := "Verein V", hasEconomicPurpose := .no, registeredWithPersonality := .no,
  grantedPersonality := .no, derivesPersonalityOtherwise := .no }

private def transaction : ThirdPartyTransaction := {
  organizer := independentAssociation, transaction := actual "Rechtsgeschäft mit G" 12,
  asOf := 60, thirdParty := "G", isThirdParty := .yes, actors := [⟨"Ada", .yes⟩, ⟨"Ben", .yes⟩],
  actorsComplete := .yes }

private def result (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? fun b => b.id == id).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

theorem appointmentAndLiquidatorsDecisionRulesAreSeparate :
    result (officeRules office) "board-conducts-liquidation" = some .yes ∧
    result (officeRules additionalAppointment) "separate-appointment-effective" = some .yes ∧
    result (officeRules additionalAppointment) "board-conducts-liquidation" = some .yes ∧
    result (officeRules { additionalAppointment with appointmentDisplacesBoard := .yes })
      "board-conducts-liquidation" = some .no ∧
    result (officeRules { additionalAppointment with appointmentRuleSatisfied := .no }) "separate-appointment-effective" = some .no ∧
    result (officeRules { office with positionLimitedByPurpose := .yes })
      "liquidator-holds-board-position-for-matter" = some .no ∧
    result (officeRules { office with representatives := ⟨["Ada"], .yes⟩ }) "joint-representation-satisfied" = some .no ∧
    result (officeRules { office with consentingLiquidators := ⟨["Ada"], .no⟩ }) "unanimity-satisfied" = some .unknown ∧
    result (officeRules { office with jointRepresentationVaried := .yes }) "unanimity-satisfied" = some .yes := by decide

theorem windingUpTasksUseTheirDistinctPurposes :
    result (taskRules { business with task := .finishPending }) "pending-business-must-end" = some .yes ∧
    result (taskRules business) "receivable-must-be-collected" = some .yes ∧
    result (taskRules { business with task := .convertAssets }) "assets-must-be-converted" = some .yes ∧
    result (taskRules { business with neededForAllocation := .no }) "collection-or-conversion-may-be-omitted" = some .yes ∧
    result (taskRules { business with neededForAllocation := .no }) "receivable-must-be-collected" = some .no ∧
    result (taskRules { business with neededForAllocation := .unknown }) "collection-or-conversion-may-be-omitted" = some .unknown ∧
    result (taskRules { business with task := .payCreditor }) "creditor-must-be-satisfied" = some .yes ∧
    result (taskRules { business with task := .transferSurplus }) "surplus-must-be-transferred" = some .yes ∧
    result (taskRules { business with task := .enterNewBusiness }) "new-business-permitted-for-completion" = some .yes ∧
    result (taskRules { business with task := .enterNewBusiness, servesEndingPendingBusiness := .no })
      "new-business-permitted-for-completion" = some .no ∧
    result (taskRules { business with phase := { phase with completion := only (actual "Abschluss" 40) } })
      "association-deemed-to-continue-for-purpose" = some .no := by decide

theorem announcementRequiresTheCorrectPaperAndElapsedPublicationDays :
    result (announcementRules announcement) "publication-deemed-effective" = some .yes ∧
    result (announcementRules { announcement with asOfDay := calendar 2024 2 29 })
      "publication-deemed-effective" = some .no ∧
    result (announcementRules substituteAnnouncement) "publication-deemed-effective" = some .yes ∧
    result (announcementRules substituteAnnouncement) "use-substitute-court-paper" = some .yes ∧
    result (announcementRules { substituteAnnouncement with enrolledPublication := only publication })
      "publication-deemed-effective" = some .no ∧
    result (announcementRules { announcement with enrolledPublication := only { publication with asksCreditorsToRegister := .no } })
      "publication-deemed-effective" = some .no ∧
    result (announcementRules announcement) "known-creditor-needs-individual-invitation" = some .yes ∧
    result (announcementRules announcement) "known-creditor-invited" = some .no ∧
    result (announcementRules { announcement with separateInvitationSent := .yes }) "known-creditor-invited" = some .yes := by decide

theorem waitingYearUsesTheEndOfTheSecondDay :
    (publication.firstAfterWaitingYear.map dateText) = some "2025-03-01" ∧
    result (announcementRules yearLast) "waiting-year-blocks-distribution" = some .yes ∧
    result (announcementRules yearLapsed) "waiting-year-lapsed" = some .yes ∧
    result (announcementRules { yearLapsed with enrolledPublication := absent }) "waiting-year-blocks-distribution" = some .yes ∧
    result (announcementRules { yearLapsed with enrolledPublication := {} }) "waiting-year-lapsed" = some .unknown := by decide

theorem creditorSecurityCanAttachToADisputedDebt :
    result (safeguardRules creditor) "deposit-required-for-silent-creditor" = some .yes ∧
    result (safeguardRules { creditor with didRegister := .yes }) "deposit-required-for-silent-creditor" = some .no ∧
    result (safeguardRules { creditor with entitledToDeposit := .unknown }) "deposit-required-for-silent-creditor" = some .unknown ∧
    result (safeguardRules { creditor with debtExists := .unknown, debtDisputed := .yes })
      "distribution-blocked-by-lack-of-security" = some .yes ∧
    result (safeguardRules { creditor with debtExists := .unknown, debtDisputed := .yes, securityGiven := .yes })
      "security-condition-for-this-creditor-met" = some .yes ∧
    result (safeguardRules { creditor with debtCanCurrentlyBeSatisfied := .yes })
      "security-required-for-distribution-to-beneficiaries" = some .no := by decide

theorem liabilityNeedsListedBreachFaultAndCausalLoss :
    result (liabilityRules loss) "liquidator-jointly-liable-to-creditor" = some .yes ∧
    result (liabilityRules { loss with fault := .no }) "liquidator-jointly-liable-to-creditor" = some .no ∧
    result (liabilityRules { loss with causedByWrongdoing := .unknown })
      "liquidator-jointly-liable-to-creditor" = some .unknown ∧
    result (liabilityRules { loss with basis := .distributedBeforePayingCreditors })
      "liquidator-jointly-liable-to-creditor" = some .yes ∧
    result (liabilityRules { loss with basis := .other }) "liquidator-jointly-liable-to-creditor" = some .no ∧
    result (liabilityRules { loss with basis := .waitingYear yearLapsed, calendarDayOfBreach := some yearLapsed.asOfDay })
      "liquidator-jointly-liable-to-creditor" = some .no ∧
    result (liabilityRules { loss with creditorDamage := only (actual "Früherer Schaden" 20) })
      "liquidator-jointly-liable-to-creditor" = some .no := by decide

theorem correspondingLawAndExternalActorLiabilityAreDistinct :
    result (governingLawRules independentAssociation) "association-provisions-apply-analogously" = some .yes ∧
    result (governingLawRules { independentAssociation with hasEconomicPurpose := .yes })
      "partnership-provisions-apply-analogously" = some .yes ∧
    result (governingLawRules { independentAssociation with registeredWithPersonality := .yes })
      "association-provisions-apply-analogously" = some .no ∧
    result (transactionRules transaction) "actors-jointly-liable-for-transaction" = some .yes ∧
    result (transactionRules { transaction with actors := [⟨"Ada", .yes⟩, ⟨"Ben", .no⟩] })
      "actors-jointly-liable-for-transaction" = some .no ∧
    result (transactionRules { transaction with actors := [⟨"Ada", .yes⟩, ⟨"Ben", .no⟩] })
      "actor-personally-liable-for-transaction" = some .yes ∧
    result (transactionRules { transaction with isThirdParty := .no }) "actor-personally-liable-for-transaction" = some .no := by decide

private def demo (id description : String) (findings : List (Branch String)) (asOf : Option Tick := some 60) : PackageCase :=
  { id := s!"aliq-{id}", description, findings, asOf }

def package : Package := {
  id := "association-liquidation", title := "Vereinsliquidation und Vereine ohne Rechtspersönlichkeit",
  cases := [
    demo "board" "Der Vorstand führt die Liquidation. Beide festgestellten Liquidatoren vertreten gemeinschaftlich und beschließen einstimmig."
      (officeRules office),
    demo "appointment" "Ein weiterer Liquidator ist nach den Bestellungsregeln bestellt und ergänzt den Vorstand in diesem Aufgabenbereich."
      (officeRules additionalAppointment),
    demo "appointment-in-lieu" "Die Bestellung eines gesonderten Liquidators verdrängt den Vorstand für den bezeichneten Aufgabenbereich."
      (officeRules { additionalAppointment with appointmentDisplacesBoard := .yes }),
    demo "position-limited" "Die Aufgabe liegt im Liquidationsverfahren. Sein Zweck begrenzt die konkrete Rechtsstellung des Liquidators."
      (officeRules { office with positionLimitedByPurpose := .yes }),
    demo "joint-missing" "Die Akte weist allein Adas Mitwirkung bei einer Vertretung durch mehrere Liquidatoren aus."
      (officeRules { office with representatives := ⟨["Ada"], .yes⟩ }),
    demo "unanimity-open" "Nur Adas Zustimmung ist erfasst. Der Stimmnachweis ist unvollständig."
      (officeRules { office with consentingLiquidators := ⟨["Ada"], .no⟩ }),
    demo "representation-varied" "Eine wirksame Bestimmung betrifft die Vertretung. Beide Liquidatoren stimmen dem Beschluss zu."
      (officeRules { office with jointRepresentationVaried := .yes }),
    demo "finish" "Ein laufendes Geschäft gehört zur Liquidation." (taskRules { business with task := .finishPending }),
    demo "collect" "Der Forderungseinzug ist zur Verteilung des Überschusses erforderlich." (taskRules business),
    demo "cash" "Die Umsetzung des Vermögens in Geld ist zur Verteilung erforderlich."
      (taskRules { business with task := .convertAssets }),
    demo "collect-dispensable" "Der Forderungseinzug ist für Gläubigerbefriedigung und Verteilung ausdrücklich entbehrlich."
      (taskRules { business with neededForAllocation := .no }),
    demo "collect-open" "Ob der Forderungseinzug zur Verteilung erforderlich ist, bleibt offen."
      (taskRules { business with neededForAllocation := .unknown }),
    demo "creditors" "Ein festgestellter Gläubiger ist als Liquidationsaufgabe zu befriedigen."
      (taskRules { business with task := .payCreditor }),
    demo "surplus" "Die Liquidation umfasst die Aufgabe, einen vorhandenen Überschuss an die Anfallberechtigten auszuantworten."
      (taskRules { business with task := .transferSurplus }),
    demo "new-business" "Das neue Geschäft dient der Beendigung eines bezeichneten schwebenden Geschäfts."
      (taskRules { business with task := .enterNewBusiness }),
    demo "new-business-unrelated" "Das neue Geschäft betrifft keine Beendigung eines schwebenden Geschäfts."
      (taskRules { business with task := .enterNewBusiness, servesEndingPendingBusiness := .no }),
    demo "liquidation-finished" "Die Liquidation war zur Bewertung bereits beendet."
      (taskRules { business with phase := { phase with completion := only (actual "Abschluss" 40) } }),
    demo "publication" "Erste Einrückung am 27. Februar 2024 im bestimmten Blatt mit Gläubigeraufruf. Bewertung am 1. März."
      (announcementRules announcement) none,
    demo "publication-day2" "Bewertung zu Beginn des 29. Februar. Der Tag der Bekanntmachungsfiktion ist noch nicht abgelaufen."
      (announcementRules { announcement with asOfDay := calendar 2024 2 29 }) none,
    demo "publication-content-missing" "Die Einrückung nennt die Auflösung und enthält ausdrücklich keinen Gläubigeraufruf."
      (announcementRules { announcement with enrolledPublication := only { publication with asksCreditorsToRegister := .no } }) none,
    demo "individual-notice" "Der bekannte Gläubiger ist zusätzlich zur öffentlichen Bekanntmachung gesondert aufgefordert worden."
      (announcementRules { announcement with separateInvitationSent := .yes }) none,
    demo "replacement-paper" "Das Satzungsblatt erscheint nicht mehr. Die Einrückung erfolgt im ermittelten Bekanntmachungsblatt des Sitzgerichts."
      (announcementRules substituteAnnouncement) none,
    demo "replacement-wrong-paper" "Die Einrückung erfolgt im früheren Satzungsblatt. Das Blatt des Sitzgerichts ist inzwischen maßgeblich."
      (announcementRules { substituteAnnouncement with enrolledPublication := only publication }) none,
    demo "replacement-no-designation" "Die Satzung nennt kein Bekanntmachungsblatt. Das Blatt des Sitzgerichts ist bestimmt."
      (announcementRules { substituteAnnouncement with medium := { substituteAnnouncement.medium with charter := .noDesignation } }) none,
    demo "year-last" "Das Sperrjahr beginnt nach der fingierten Bekanntmachung am 29. Februar 2024. Bewertung zu Beginn des 28. Februar 2025."
      (announcementRules yearLast) none,
    demo "year-lapsed" "Bewertung zu Beginn des 1. März 2025 nach Ablauf des Sperrjahrs."
      (announcementRules yearLapsed) none,
    demo "year-open" "Die Akte lässt die wirksame öffentliche Bekanntmachung offen."
      (announcementRules { yearLapsed with enrolledPublication := {} }) none,
    demo "deposit" "Ein bekannter Gläubiger meldet sich ausdrücklich nicht. Die Hinterlegungsberechtigung ist belegt."
      (safeguardRules creditor),
    demo "deposit-registered" "Der bekannte Gläubiger meldet sich."
      (safeguardRules { creditor with didRegister := .yes }),
    demo "debt-dispute" "Ob die streitige Verbindlichkeit besteht, ist offen. Sicherheit ist ausdrücklich nicht geleistet."
      (safeguardRules { creditor with debtExists := .unknown, debtDisputed := .yes }),
    demo "debt-secured" "Für die streitige Verbindlichkeit ist Sicherheit geleistet."
      (safeguardRules { creditor with debtExists := .unknown, debtDisputed := .yes, securityGiven := .yes }),
    demo "liability-within-year" "Ein Liquidator verantwortet die tatsächliche Ausantwortung während des Sperrjahrs. Der kausale Gläubigerschaden ist belegt."
      (liabilityRules loss),
    demo "liability-after-year" "Der Liquidator antwortet erst nach Ablauf des Sperrjahrs aus."
      (liabilityRules { loss with basis := .waitingYear yearLapsed, calendarDayOfBreach := some yearLapsed.asOfDay }),
    demo "liability-before-creditors" "Der Liquidator antwortet das Vermögen schuldhaft vor der Befriedigung der Gläubiger aus."
      (liabilityRules { loss with basis := .distributedBeforePayingCreditors }),
    demo "liability-other" "Ein sonstiger, von § 53 hier nicht genannter Pflichtverstoß wird zugrunde gelegt."
      (liabilityRules { loss with basis := .other }),
    demo "liability-caused-open" "Die Akte lässt offen, ob die Ausantwortung den geltend gemachten Schaden verursacht."
      (liabilityRules { loss with causedByWrongdoing := .unknown }),
    demo "ideal-association" "Ein Verein ohne Rechtspersönlichkeit verfolgt einen nichtwirtschaftlichen Zweck."
      (governingLawRules independentAssociation),
    demo "economic-association" "Ein Verein ohne Rechtspersönlichkeit verfolgt einen wirtschaftlichen Zweck."
      (governingLawRules { independentAssociation with hasEconomicPurpose := .yes }),
    demo "personality-registered" "Der Verein hat Rechtspersönlichkeit durch Eintragung erlangt."
      (governingLawRules { independentAssociation with registeredWithPersonality := .yes }),
    demo "two-actors" "Ada und Ben handeln gegenüber G im Namen des Vereins ohne Rechtspersönlichkeit."
      (transactionRules transaction),
    demo "sole-actor" "Nur Ada handelt für den Verein. Ben war bei dem Geschäft lediglich anwesend."
      (transactionRules { transaction with actors := [⟨"Ada", .yes⟩, ⟨"Ben", .no⟩] })] }

end GermanLegalLean.BGB.AssociationLiquidation
