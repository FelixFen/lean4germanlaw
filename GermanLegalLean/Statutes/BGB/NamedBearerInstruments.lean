import GermanLegalLean.Statutes.BGB.SmallBearerInstruments
import GermanLegalLean.Statutes.BGB.BearerPaymentStay

namespace GermanLegalLean.BGB.NamedBearerInstruments

open BearerDebtInstruments BearerDebtPerformance BearerPaperCancellation PaperLegitimation
open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open BearerPaymentStay (StayReview)
open LimitationSuspension (ClockInput Episode computeClock)
open Deadlines (Date)

abbrev dischargeSource := "bgb.808.1.1.performance-to-holder-discharges-debtor-on-a-named-creditor-instrument"
abbrev noEntitlementSource := "bgb.808.1.2.possession-alone-does-not-entitle-bearer-to-demand-performance"
abbrev surrenderSource := "bgb.808.2.1.obligation-to-perform-only-against-surrender"
abbrev annulmentSource := "bgb.808.2.2.missing-or-destroyed-named-creditor-instrument-may-be-annulled"
abbrev staysSource := "bgb.808.2.3.payment-ban-suspension-rules-apply-to-the-limitation-period"

structure InstrumentWithNamedCreditor where
  key : Key
  namedCreditor : String
  issued : Occurrence
  subject : PromisedObject
  dueAt : Datum Tick := .unknown
  exactDocumentIdentified : Evidence := .unknown
  creditorReallyNamedInThisDocument : Evidence := .unknown
  dischargeByPerformanceToAnyHolderInThisDocument : Evidence := .unknown
  genuineAndOperativeIssueByDebtor : Evidence := .unknown
  normSetApplies : Evidence := .unknown
  deriving Repr

def InstrumentWithNamedCreditor.bound (doc : InstrumentWithNamedCreditor) (asOf : Tick) (source : String) : Guard :=
  .all [.check "Schuldner, Urkunde, namentlicher Gläubiger und Leistungsgegenstand sind bestimmt"
    (doc.key.identified && !doc.namedCreditor.isEmpty && doc.subject.identified),
    doc.issued.observed asOf "Tatsächliche Ausgabe der bezeichneten Urkunde" [source],
    fact source "Die Vorgänge betreffen genau die im Fall bezeichnete Urkunde" doc.exactDocumentIdentified,
    fact source "Die Person ist in der konkreten Urkunde als Gläubiger benannt" doc.creditorReallyNamedInThisDocument,
    fact source "Die Urkunde bestimmt die mögliche Leistung mit befreiender Wirkung an jeden Inhaber"
      doc.dischargeByPerformanceToAnyHolderInThisDocument,
    fact source "Der bezeichnete Schuldner hat diese Urkunde tatsächlich und rechtlich wirksam ausgegeben"
      doc.genuineAndOperativeIssueByDebtor,
    fact source "Die geprüfte Gesetzesfassung ist für dieses Inhaberpapier mit namentlichem Gläubiger maßgeblich"
      doc.normSetApplies]

def InstrumentWithNamedCreditor.frame (doc : InstrumentWithNamedCreditor) (asOf : Tick) (source : String) : PaymentFrame :=
  ⟨doc.key,doc.subject,doc.issued,doc.bound asOf source⟩

def InstrumentWithNamedCreditor.paidToHolder (doc : InstrumentWithNamedCreditor) (p : Redemption) (asOf : Tick) : Guard :=
  (doc.frame asOf dischargeSource).paymentOccurred p asOf dischargeSource

def InstrumentWithNamedCreditor.dischargeExtent (doc : InstrumentWithNamedCreditor) (p : Redemption) (asOf : Tick) :
    Guard × Option Nat := (doc.frame asOf dischargeSource).performedAmount p asOf dischargeSource

def InstrumentWithNamedCreditor.noDemandFromPossessionAlone (doc : InstrumentWithNamedCreditor)
    (holder : Holding) (asOf : Tick) : Guard :=
  .all [doc.bound asOf noEntitlementSource,holdsOriginal holder doc.key asOf noEntitlementSource]

inductive RightOrigin where
  | namedCreditor
  | transferred (previousCreditor legalTitle : String)
  | unknown | disputed
  deriving Repr

structure ClaimRight where
  paper : Key
  person : String
  origin : RightOrigin
  assessedAt : Tick
  canEnforceTheRightFromThisDocument : Evidence := .unknown
  deriving Repr

def ClaimRight.qualified (right : ClaimRight) (doc : InstrumentWithNamedCreditor)
    (asOf : Tick) (source : String) : Guard :=
  if right.paper != doc.key || right.person.isEmpty || right.assessedAt != asOf then
    gap source "Berechtigung aus genau dieser Urkunde zur maßgeblichen Zeit"
  else .all [
    match right.origin with
    | .namedCreditor => .check "Die ausgewiesene Person ist die benannte Gläubigerperson" (right.person == doc.namedCreditor)
    | .transferred previous title =>
      .check "Der Rechtsübergang aus genau dieser Urkunde und der frühere Rechtsinhaber sind bezeichnet"
        (!previous.isEmpty && previous != right.person && !title.isEmpty)
    | .unknown => gap source "Ursprüngliche Gläubigerstellung oder konkret festgestellter Rechtsübergang"
    | .disputed => fact source "Die rechtliche Grundlage der Berechtigung aus der Urkunde ist streitig" .disputed,
    fact source "Die konkret bezeichnete Person kann das Recht aus der Urkunde zum maßgeblichen Zeitpunkt geltend machen"
      right.canEnforceTheRightFromThisDocument]

structure DemandByCreditor where
  right : ClaimRight
  applicableSurrender : Redelivery
  surrenderActsForThisEntitledDemand : Evidence := .unknown
  deriving Repr

def DemandByCreditor.dueAgainstSurrender (demand : DemandByCreditor)
    (doc : InstrumentWithNamedCreditor) (asOf : Tick) : Guard :=
  .all [demand.right.qualified doc asOf surrenderSource,
    doc.dueAt.checked "Fälligkeit der in der Urkunde versprochenen Leistung" [surrenderSource]
      (fun date => .check "Zeitpunkt der Leistung ist erreicht" (date ≤ asOf)),
    (doc.frame asOf surrenderSource).handover demand.applicableSurrender asOf surrenderSource,
    fact surrenderSource "Die Aushändigung oder das ordnungsgemäße Angebot wirkt für den Anspruch fort"
      demand.applicableSurrender.remainsAssignedToThisDemandAtAssessment,
    fact surrenderSource "Die Aushändigung ist dem Begehren der berechtigten Person rechtlich zugeordnet"
      demand.surrenderActsForThisEntitledDemand]

inductive AnnulmentTerms where
  | statute (fullDocumentExamined : Evidence)
  | departure (paper : Key) (clause : String) (operativeExclusion : Evidence)
  | unknown | disputed
  deriving Repr

def AnnulmentTerms.excluded (terms : AnnulmentTerms) (key : Key) : Guard :=
  match terms with
  | .statute complete =>
    fact annulmentSource "Die konkrete Urkunde enthält eine wirksame abweichende Bestimmung"
      (if complete == .no then .unknown else absentEvidence complete)
  | .departure paper clause proof =>
    if paper != key || clause.isEmpty then gap annulmentSource "Ausschluss der Kraftloserklärung in genau der bezeichneten Urkunde"
    else fact annulmentSource "Die Urkunde bestimmt wirksam einen Ausschluss des Aufgebotsverfahrens" proof
  | .unknown => gap annulmentSource "Inhalt der konkret bezeichneten Urkunde zum Aufgebot"
  | .disputed => fact annulmentSource "Abweichende Bestimmung in der Urkunde ist streitig" .disputed

structure DocumentLoss where
  paper : Key
  act : Occurrence
  kind : LossKind
  concernsTheSpecificOriginal : Evidence := .unknown
  followsIssueIfAtSameTime : Evidence := .unknown
  laterLocation : LaterLocation := .unknown
  deriving Repr

def InstrumentWithNamedCreditor.maySeekAnnulment (doc : InstrumentWithNamedCreditor)
    (loss : DocumentLoss) (terms : AnnulmentTerms) (asOf : Tick) : Guard :=
  if loss.paper != doc.key then gap annulmentSource "Abhandenkommen oder Vernichtung genau der erfassten Urkunde"
  else .all [
    doc.bound asOf annulmentSource,
    loss.act.observed asOf (match loss.kind with
      | .missing => "Abhandenkommen dieser konkreten Originalurkunde"
      | .destroyed => "Vernichtung dieser konkreten Originalurkunde") [annulmentSource],
    followedBy doc.issued loss.act loss.followsIssueIfAtSameTime annulmentSource,
    fact annulmentSource "Der Verlust oder die Vernichtung betrifft das konkret bezeichnete Original"
      loss.concernsTheSpecificOriginal,
    loss.laterLocation.continues doc.key loss.act loss.kind asOf annulmentSource,
    .deny (terms.excluded doc.key)]

/-- § 483 FamFG refers to state provisions on notices and the public-notice
    period. Their application remains a separately identified case finding. -/
inductive NoticeLaw where
  | federal (state : String) (noApplicableDeviationForPublicationAndPeriod : Evidence)
  | local (state provision : String) (sameLegalPeriodAndProcedure : Evidence)
  | unknown | disputed
  deriving Repr

def NoticeLaw.appliedTo (law : NoticeLaw) (state : String) : Guard :=
  match law with
  | .federal place proof =>
    if state.isEmpty || place != state then gap annulmentSource "Anwendbare Verfahrensregeln des maßgeblichen Landes"
    else fact annulmentSource "Maßgebliche Abweichungen bei Bekanntmachung oder Aufgebotsfrist sind nach Prüfung ausgeschlossen"
      (if proof == .no then .unknown else proof)
  | .local place provision proof =>
    if state.isEmpty || place != state || provision.isEmpty then
      gap annulmentSource "Konkret belegte Landesvorschrift zu Bekanntmachung oder Aufgebotsfrist"
    else fact annulmentSource "Die bezeichnete landesrechtliche Regel betrifft die Bekanntmachung oder Frist in genau diesem Verfahren"
      (if proof == .no then .unknown else proof)
  | .unknown => gap annulmentSource "Rechtliche Zuordnung der Bekanntmachungs- und Aufgebotsfristregeln nach § 483 FamFG"
  | .disputed => fact annulmentSource "Maßgebliche Bekanntmachungs- oder Aufgebotsfristregeln sind streitig" .disputed

structure NoticeFile where
  paper : Key
  proceeding : String
  state : String
  applicantsRight : ClaimRight
  alreadyReceivedByResponsibleCourt : Evidence := .unknown
  legalScope : NoticeLaw
  publicationAndNoticePeriodMet : Evidence := .unknown
  deriving Repr

def NoticeFile.procedurallyConfirmed (file : NoticeFile) (app : Application)
    (doc : InstrumentWithNamedCreditor) (asOf : Tick) : Guard :=
  if file.paper != doc.key || app.key != doc.key || file.proceeding != app.proceeding ||
    app.court.isEmpty || file.proceeding.isEmpty || app.applicant != file.applicantsRight.person then
    gap annulmentSource "Aufgebotsakte, vorausgehender Antrag und Berechtigung genau zur geprüften Urkunde"
  else .all [app.submitted.observed asOf "Tatsächlich eingeleitetes Aufgebotsverfahren" [annulmentSource],
    file.applicantsRight.qualified doc app.submitted.atTime annulmentSource,
    fact annulmentSource "Zuständigkeit, ordnungsgemäße Einleitung und amtlicher Eingang sind für diese Urkunde festgestellt"
      file.alreadyReceivedByResponsibleCourt,
    file.legalScope.appliedTo file.state,
    fact annulmentSource "Die tatsächlich einschlägigen Bekanntmachungen und die Aufgebotsfrist sind erfüllt"
      file.publicationAndNoticePeriodMet]

def NoticeFile.annulmentBasis (file : NoticeFile) (app : Application) (doc : InstrumentWithNamedCreditor)
    (loss : DocumentLoss) (terms : AnnulmentTerms) (asOf : Tick) : Guard :=
  .all [doc.maySeekAnnulment loss terms asOf,file.procedurallyConfirmed app doc asOf,
    followedBy loss.act app.submitted app.followsLossIfAtSameTime annulmentSource]

private def InstrumentWithNamedCreditor.orderedAfterIssue (doc : InstrumentWithNamedCreditor)
    (order : Occurrence) (operative : Guard) (sameTime : Evidence) (source : String) : Guard :=
  let sequence :=
    if operative.established && order.atTime < doc.issued.atTime then
      fact source "Die als wirksam bezeichnete gerichtliche Anordnung liegt vor der belegten Ausgabe dieser Urkunde" .disputed
    else followedBy doc.issued order sameTime source
  .all [operative,sequence]

def InstrumentWithNamedCreditor.effectiveAnnulment (doc : InstrumentWithNamedCreditor) (app : Application)
    (decision : Annulment) (asOf : Tick) (afterIssueIfAtSameTime : Evidence := .unknown) : Guard :=
  let courtAct := decision.effectiveForKey app doc.key asOf annulmentSource
  .all [doc.bound asOf annulmentSource,doc.orderedAfterIssue decision.decision courtAct afterIssueIfAtSameTime annulmentSource]

structure LimitationReview where
  paper : Key
  applicant : String
  assessedAt : Tick
  asOf : Date
  clock : ClockInput
  calendarBasisEstablished : Evidence := .unknown
  otherLimitationsOnTheSameClaim : List Episode := []
  banFollowsDocumentIssueIfAtSameTime : Evidence := .unknown
  deriving Repr

def LimitationReview.caseScope (review : LimitationReview) (doc : InstrumentWithNamedCreditor)
    (stay : StayReview) : Guard :=
  if review.paper != doc.key || review.clock.claim != doc.key.promise || review.applicant.isEmpty ||
    stay.key != doc.key || stay.applicant != review.applicant || stay.asOfTick > review.assessedAt ||
    compare stay.asOf review.asOf == .gt then
    gap staysSource "Verjährung derselben Urkunde, derselbe Antragsteller und abgeglichener Aktenhorizont"
  else doc.bound review.assessedAt staysSource

def LimitationReview.operativeStay (review : LimitationReview) (doc : InstrumentWithNamedCreditor)
    (stay : StayReview) : Guard :=
  doc.orderedAfterIssue stay.ban.issued (stay.startForKey doc.key) review.banFollowsDocumentIssueIfAtSameTime staysSource

def LimitationReview.suspends (review : LimitationReview) (doc : InstrumentWithNamedCreditor)
    (stay : StayReview) : Guard :=
  .all [review.caseScope doc stay,review.operativeStay doc stay]

def LimitationReview.endBoundary (review : LimitationReview) (doc : InstrumentWithNamedCreditor)
    (stay : StayReview) : Guard × Option Date :=
  let context := Guard.all [review.caseScope doc stay,
    fact staysSource "Anfang, unmodifizierte Fristgrenze und Stichtag sind für dieses Versprechen kalendarisch eingeordnet"
      (if review.calendarBasisEstablished == .no then .unknown else review.calendarBasisEstablished)]
  if !context.established then (context,none)
  else if review.otherLimitationsOnTheSameClaim.any (fun episode => episode.start.subject != doc.key.promise) then
    (gap staysSource "Übrige Hemmungsereignisse müssen demselben Anspruch zugeordnet sein",none)
  else
    let raw := stay.asEpisodeForKey doc.key
    let episode := {raw with start.guard := review.operativeStay doc stay}
    match computeClock review.clock (episode :: review.otherLimitationsOnTheSameClaim) with
    | .closed _ complete => (context,some complete)
    | .openClock issue _ => (gap staysSource s!"Hier verbleibt eine Frage zum Ablauf der Verjährung: {reprStr issue}",none)

end GermanLegalLean.BGB.NamedBearerInstruments
