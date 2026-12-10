import GermanLegalLean.Statutes.HGB.CommercialRegisterFiling

namespace GermanLegalLean.HGB.RegistrationByJudgment

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev judgmentSource := "hgb.16.1.1.court-ruling-as-substitute-for-participation"
abbrev remainingSource := "hgb.16.1.1.filing-by-all-remaining-participants"
abbrev revocationSource := "hgb.16.1.2.record-reversal-at-participants-request"
abbrev prohibitionSource := "hgb.16.2.1.objection-by-holder-of-prohibiting-ruling-bars-entry"

inductive Holding where
  | requiresParticipation | determinesRegistrableRelation | prohibitsRegistration | unrelated | unresolved
  deriving Repr

inductive Enforceability where
  | unconditional (proved : Evidence)
  | uponSecurity (enforceableSubject : Evidence) (securityProvided : Observation)
  | interim (enforceableSubject compliedWithExecutionRequirements : Evidence)
  | costsOnly | absent | unresolved
  deriving Repr

def Enforceability.covers (e : Enforceability) (atTime : Moment) (source : String) : Guard :=
  match e with
  | .unconditional proof => .fact "Vollstreckbarkeit erfasst den Entscheidungsausspruch zum Eintragungsgegenstand" proof [source]
  | .uponSecurity covered security => .all [
    .fact "Vollstreckbarkeit gegen Sicherheitsleistung erfasst den Entscheidungsausspruch" covered [source],
    security.seen atTime "Vorgeschriebene Sicherheit ist geleistet" [source]]
  | .interim covered execution => .all [
    .fact "Vollziehbare einstweilige Verfügung erfasst diesen Eintragungsgegenstand" covered [source],
    .fact "Die Voraussetzungen des Vollzugs der einstweiligen Verfügung sind erfüllt" execution [source]]
  | .costsOnly | .absent => .bottom
  | .unresolved => .fact "Vollstreckbarkeit des Entscheidungsausspruchs zum Eintragungsgegenstand" .unknown [source]

structure JudicialDecision where
  id : String
  court : String
  docket : String
  subjectId : String
  against : String
  obtainedBy : String
  content : Holding
  decided : Observation
  fromTrialCourt : Evidence := .unknown
  authenticated : Evidence := .unknown
  finalAt : Observation := .unknown
  enforceability : Enforceability := .unresolved
  setAsideAt : Observation := .unknown
  deriving Repr

def JudicialDecision.qualifiesAt (d : JudicialDecision) (atTime : Moment) (source : String) : Guard := .all [
  .check "Entscheidung, Prozessgericht und Aktenzeichen sind bezeichnet"
    (!d.id.isEmpty && !d.court.isEmpty && !d.docket.isEmpty),
  .fact "Die Entscheidung stammt vom zuständigen Prozessgericht" d.fromTrialCourt [source],
  .fact "Die für die Prüfung maßgebliche Entscheidung liegt in geeignetem Nachweis vor" d.authenticated [source],
  d.decided.seen atTime "Prozessentscheidung ist ergangen" [source],
  .any [
    d.finalAt.seen atTime "Die Prozessentscheidung ist rechtskräftig" [source],
    d.enforceability.covers atTime source],
  .deny (d.setAsideAt.seen atTime "Die Prozessentscheidung ist bis zum maßgeblichen Zeitpunkt aufgehoben" [source])]

structure EntryMatter where
  assessment : Assessment
  subjectId : String
  registerCourt : String
  participants : List String
  registrable : Evidence := .unknown
  deriving Repr

def EntryMatter.identified (m : EntryMatter) (source : String) : Guard := .all [
  m.assessment.scope source,
  .check "Registergegenstand und zuständiges Registergericht sind bestimmt"
    (!m.subjectId.isEmpty && !m.registerCourt.isEmpty)]

def EntryMatter.scope (m : EntryMatter) (source : String) : Guard := .all [
  m.identified source,
  .fact "Der bezeichnete Gegenstand ist im Handelsregister einzutragen" m.registrable [source]]

structure ParticipantApplication where
  party : String
  subjectId : String
  document : CommercialRegisterFiling.RegisterApplication
  deriving Repr

def ParticipantApplication.matches (f : ParticipantApplication) (m : EntryMatter) (party : String)
    (atTime : Moment) (source : String) : Guard := .all [
  .check "Die Anmeldung betrifft denselben Gegenstand und stammt von der erforderlichen Person"
    (f.party == party && f.subjectId == m.subjectId && f.document.filing.register.collection.keeper == m.registerCourt),
  f.document.electronic, f.document.authenticated,
  f.document.filing.acted.seen atTime "Anmeldung ist formgerecht beim zuständigen Gericht eingegangen" [source]]

structure JudgmentBasedApplication where
  matter : EntryMatter
  judgment : JudicialDecision
  applications : List ParticipantApplication
  otherEntryConditionsMet : Evidence := .unknown
  deriving Repr

def JudgmentBasedApplication.substitutionAt (a : JudgmentBasedApplication) (atTime : Moment) : Guard := .all [
  a.matter.scope judgmentSource,
  .check "Der Entscheidungsausspruch betrifft dieselbe einzutragende Angelegenheit"
    (a.judgment.subjectId == a.matter.subjectId),
  .check "Die Entscheidung erging gegen einen von mehreren bestimmten Anmeldebeteiligten"
    (a.matter.participants.eraseDups.length >= 2 && a.matter.participants.all (!·.isEmpty) &&
      a.matter.participants.contains a.judgment.against),
  a.judgment.qualifiesAt atTime judgmentSource,
  match a.judgment.content with
  | .requiresParticipation | .determinesRegistrableRelation => .top
  | .unresolved => .fact "Ausspruch betrifft Mitwirkungspflicht oder einzutragendes Rechtsverhältnis" .unknown [judgmentSource]
  | _ => .bottom]

def JudgmentBasedApplication.sufficesAt (a : JudgmentBasedApplication) (atTime : Moment) : Guard := .all [
  a.substitutionAt atTime,
  .check "Zeitpunkt liegt spätestens am Bewertungsstichtag" (atTime.noLaterThan a.matter.assessment.asOf),
  let remaining := a.matter.participants.filter (· != a.judgment.against)
  .all (remaining.map fun party =>
    .any (a.applications.map (fun application => application.matches a.matter party atTime remainingSource))),
  .fact "Die sonstigen gesetzlichen Eintragungsvoraussetzungen sind erfüllt"
    a.otherEntryConditionsMet [remainingSource]]

def JudgmentBasedApplication.suffices (a : JudgmentBasedApplication) : Guard :=
  a.sufficesAt a.matter.assessment.asOf

structure ExistingJudgmentEntry where
  application : JudgmentBasedApplication
  entryId : String
  recordedAt : Observation
  doneOnBasisOfDecision : Evidence := .unknown
  indicatedCourt : String
  indicatedDocket : String
  indicatedDate : Option BGB.Deadlines.Date
  deriving Repr

def ExistingJudgmentEntry.existedOnDecision (r : ExistingJudgmentEntry) : Guard := .all [
  .check "Die aufgrund der Prozessentscheidung eingetragene Registerakte ist bezeichnet" (!r.entryId.isEmpty),
  r.application.matter.identified revocationSource,
  .check "Die eingetragene Angelegenheit ist in der aufgehobenen Entscheidung bezeichnet"
    (r.application.judgment.subjectId == r.application.matter.subjectId),
  .fact "Die Eintragung ist aufgrund dieser Entscheidung erfolgt" r.doneOnBasisOfDecision [revocationSource],
  r.recordedAt.seen r.application.matter.assessment.asOf "Auf der Entscheidung beruhende Eintragung" [revocationSource],
  match r.recordedAt.when? with
  | some recorded =>
    r.application.judgment.decided.seen recorded "Die Prozessentscheidung lag bei der Eintragung vor" [revocationSource]
  | none => .fact "Zeitpunkt der ursprünglichen Registereintragung" .unknown [revocationSource]]

def ExistingJudgmentEntry.titleNoted (r : ExistingJudgmentEntry) : Guard := .all [
  r.existedOnDecision,
  .check "Der Vermerk benennt genau das Prozessgericht und das Aktenzeichen"
    (r.indicatedCourt == r.application.judgment.court && r.indicatedDocket == r.application.judgment.docket),
  match r.indicatedDate, r.application.judgment.decided.when? with
  | some date, some decided => .check "Der Vermerk nennt das Datum der Prozessentscheidung" (date == decided.day)
  | _, _ => .fact "Datum der Prozessentscheidung im Registervermerk" .unknown [remainingSource]]

structure RevocationApplication where
  original : ExistingJudgmentEntry
  challengedJudgmentId : String
  filedBy : ParticipantApplication
  subsequentDecisionProved : Evidence := .unknown
  suppliesNoticeInSameColumn : Evidence := .unknown
  deriving Repr

def RevocationApplication.recordRequired (r : RevocationApplication) : Guard :=
  let a := r.original.application
  .all [
    r.original.existedOnDecision,
    .check "Der Antrag betrifft genau die aufgehobene Prozessentscheidung"
      (r.challengedJudgmentId == a.judgment.id),
    .fact "Die Aufhebung dieser Entscheidung ist urkundlich nachgewiesen"
      r.subsequentDecisionProved [revocationSource],
    a.judgment.setAsideAt.seen a.matter.assessment.asOf "Aufhebung der Prozessentscheidung" [revocationSource],
    .check "Der Antrag stammt von einem Beteiligten des Eintragungsvorgangs"
      (a.matter.participants.contains r.filedBy.party),
    r.filedBy.matches a.matter r.filedBy.party a.matter.assessment.asOf revocationSource,
    match r.original.recordedAt.when?, a.judgment.setAsideAt.when?, r.filedBy.document.filing.acted.when? with
    | some recorded, some revoked, some request => .check "Eintragung ging der Aufhebung voraus und der Antrag folgte ihr"
        (recorded.noLaterThan revoked && revoked.noLaterThan request)
    | _, _, _ => .fact "Zeitverhältnis zwischen Eintragung, Aufhebung und Antrag" .unknown [revocationSource]]

def RevocationApplication.correctlyRecorded (r : RevocationApplication) : Guard := .all [
  r.recordRequired,
  .fact "Die Aufhebung ist als Vermerk in derselben Spalte wie die ursprüngliche Eintragung festgehalten"
    r.suppliesNoticeInSameColumn [revocationSource]]

structure ProhibitionObjection where
  matter : EntryMatter
  judgment : JudicialDecision
  objector : String
  referredTo : String
  objectionSubjectId : String
  addressedCourt : String
  objectionReceived : Observation
  entryPlannedAt : Moment
  objectionStillMaintained : Evidence := .unknown
  deriving Repr

def ProhibitionObjection.prohibitingTitle (o : ProhibitionObjection) : Guard := .all [
  o.matter.identified prohibitionSource,
  .check "Die Prozessentscheidung betrifft genau die beabsichtigte Eintragung"
    (o.judgment.subjectId == o.matter.subjectId),
  .check "Die Prüfung liegt im erfassten Beurteilungszeitraum"
    (o.entryPlannedAt.noLaterThan o.matter.assessment.asOf),
  o.judgment.qualifiesAt o.entryPlannedAt prohibitionSource,
  match o.judgment.content with
  | .prohibitsRegistration => .top
  | .unresolved => .fact "Ausspruch über die Unzulässigkeit genau dieser Eintragung" .unknown [prohibitionSource]
  | _ => .bottom]

def ProhibitionObjection.barsRegistration (o : ProhibitionObjection) : Guard := .all [
  o.prohibitingTitle,
  .check "Der Widerspruch betrifft den konkreten Titel, die Eintragung und das zuständige Registergericht"
    (o.referredTo == o.judgment.id && o.objectionSubjectId == o.matter.subjectId &&
      o.addressedCourt == o.matter.registerCourt),
  .check "Die widersprechende Person hat die Entscheidung erwirkt"
    (!o.objector.isEmpty && o.objector == o.judgment.obtainedBy),
  o.objectionReceived.seen o.entryPlannedAt "Widerspruch ist vor oder bei der Eintragung eingegangen" [prohibitionSource],
  match o.objectionReceived.when? with
  | some received => o.judgment.decided.seen received "Die bezeichnete Prozessentscheidung lag beim Widerspruch bereits vor" [prohibitionSource]
  | none => .fact "Zeitverhältnis zwischen Entscheidung und Widerspruch" .unknown [prohibitionSource],
  .fact "Der Widerspruch besteht im Eintragungszeitpunkt fort" o.objectionStillMaintained [prohibitionSource]]

end GermanLegalLean.HGB.RegistrationByJudgment
