import GermanLegalLean.Statutes.BGB.LeaseObligationsAndRentReduction
import GermanLegalLean.Statutes.BGB.AssignmentDebtorProtection

namespace GermanLegalLean.BGB.LeaseDefectRemediesAndNotice

open LeaseObligationsAndRentReduction (LeaseRef LeaseContext Defect DefectRef Handover ReductionReview ClauseRef LeaseDefectClause)
open PerformanceBreach (Occurrence Record)

abbrev initialDamageSource := "bgb.536a.1.1.damages-for-initial-defect"
abbrev laterDamageSource := "bgb.536a.1.1.damages-for-attributable-later-defect"
abbrev delayDamageSource := "bgb.536a.1.1.damages-for-cure-delay"
abbrev unaffectedRentSource := "bgb.536a.1.1.without-prejudice-to-section-536"
abbrev selfDelaySource := "bgb.536a.2.1.self-remedy-on-cure-delay"
abbrev selfUrgentSource := "bgb.536a.2.2.urgent-self-remedy-for-lease-property"
abbrev formationKnowledgeSource := "bgb.536b.1.known-at-contract-conclusion"
abbrev negligentIgnoranceSource := "bgb.536b.2.grossly-negligent-ignorance"
abbrev fraudulentConcealmentSource := "bgb.536b.2.fraudulent-concealment-exception"
abbrev acceptanceSource := "bgb.536b.3.accepted-with-knowledge-and-without-reservation"
abbrev noticeDefectSource := "bgb.536c.1.1.prompt-notice-of-apparent-defect"
abbrev noticeDangerSource := "bgb.536c.1.1.prompt-notice-of-unforeseen-danger"
abbrev noticeThirdSource := "bgb.536c.1.2.prompt-notice-of-third-party-claim"
abbrev landlordDamageSource := "bgb.536c.2.1.landlord-damages-caused-by-omission"
abbrev noticeReductionSource := "bgb.536c.2.2.1.rent-rights-barred-where-cure-prevented"
abbrev noticeDamageSource := "bgb.536c.2.2.2.damages-under-first-subsection-barred"
abbrev noticeTerminationSource := "bgb.536c.2.2.3.termination-without-reasonable-cure-period-barred"
abbrev clauseFraudSource := "bgb.536d.1.landlord-cannot-rely-on-agreement-after-fraudulent-concealment"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def emit (id : String) (refs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"lease-defects-" ++ id,refs,subject,outcome,g,if g.established then time else none⟩

structure Matter where
  lease : LeaseContext
  defect : Defect
  eliminatingObligation : String
  deriving Repr

def Matter.subject (m : Matter) : String := m.lease.key.subject ++ " · " ++ m.defect.ref.id

def Matter.context (m : Matter) (time : Tick) (src : String) : Guard := .all [
  m.lease.contract time src,m.defect.identified m.lease src,
  .check "Eigenständige Pflicht zur Prüfung der Beseitigung genau dieses Mangels bezeichnet" !m.eliminatingObligation.isEmpty]

inductive DisclosureContext where
  | atLeaseFormation (lease : LeaseRef)
  | whenAgreeingClause (clause : ClauseRef)
  deriving BEq, Repr

structure FraudFinding where
  defect : DefectRef
  concealingParty : String
  omittedDisclosure : Occurrence
  legalContext : DisclosureContext
  foundFraudulentConcealmentOfThisDefect : Evidence := .unknown
  deriving Repr

def FraudFinding.scope (d : FraudFinding) (m : Matter) (pertinent : DisclosureContext) (atTime : Tick) (src : String) : Guard :=
  if d.defect != m.defect.ref || d.concealingParty != m.lease.key.landlord || d.legalContext != pertinent then
    gap src "Befund über arglistiges Verschweigen muss diesen Mangel, Vermieter und Vorgang betreffen"
  else .all [d.omittedDisclosure.observed atTime "Maßgeblicher Aufklärungsvorgang des Vermieters" [src],
    fact src "Der Vermieter hat gerade diesen Mangel bei diesem Vorgang nach rechtlicher Prüfung arglistig verschwiegen"
      d.foundFraudulentConcealmentOfThisDefect]

structure KnowledgeFinding where
  defect : DefectRef
  tenant : String
  atTime : Tick
  knewThisSpecificDefect : Evidence := .unknown
  grosslyNegligentlyIgnorantOfThisDefect : Evidence := .unknown
  deriving Repr

def KnowledgeFinding.readAt (found : Option KnowledgeFinding) (m : Matter) (time : Tick) (src : String)
    (gross : Bool := false) : Guard :=
  let label := if gross then "Grob fahrlässige Unkenntnis des Mieters gerade dieses Mangels" else
      "Kenntnis des Mieters gerade dieses Mangels im maßgeblichen Zeitpunkt"
  match found with
  | some e =>
    if e.defect == m.defect.ref && e.tenant == m.lease.key.tenant && e.atTime == time then
      if e.knewThisSpecificDefect == .yes && e.grosslyNegligentlyIgnorantOfThisDefect == .yes then
        fact src "Kenntnis und grob fahrlässige Unkenntnis sind für denselben Mieter, Mangel und Zeitpunkt widersprüchlich belegt" .disputed
      else fact src label (if gross then e.grosslyNegligentlyIgnorantOfThisDefect else e.knewThisSpecificDefect)
    else gap src (label ++ " anhand eines passenden Befundes")
  | none => gap src label

structure AcceptanceFinding where
  handover : Handover
  defect : DefectRef
  accepted : Occurrence
  legallyAcceptedThisDefectiveThing : Evidence := .unknown
  knewWhenAccepting : Option KnowledgeFinding := none
  rightsReservedWithAcceptance : Evidence := .unknown
  deriving Repr

def AcceptanceFinding.withoutReservation (a : AcceptanceFinding) (m : Matter) (time : Tick) : Guard :=
  let src := acceptanceSource
  .all [m.context time src,a.handover.qualified m.lease time src,
    .check "Annahme derselben mangelhaften Sache liegt bei oder nach Überlassung"
      (a.defect == m.defect.ref && a.handover.event.atTime ≤ a.accepted.atTime),
    a.accepted.observed time "Rechtlich einschlägige Annahme der konkret mangelhaften Mietsache" [src],
    fact src "Die konkret zugeordnete mangelhafte Sache ist rechtlich angenommen worden"
      a.legallyAcceptedThisDefectiveThing,
    KnowledgeFinding.readAt a.knewWhenAccepting m a.accepted.atTime src,
    .deny (fact src "Der Mieter hat sich die Rechte wegen genau dieses Mangels bei dieser Annahme vorbehalten"
      a.rightsReservedWithAcceptance)]

structure TenantKnowledgeReview where
  matter : Matter
  assessedAt : Tick
  atConclusion : Option KnowledgeFinding := none
  deception : Option FraudFinding := none
  attributedAcceptance : Record AcceptanceFinding := {}
  deriving Repr

def TenantKnowledgeReview.knownAtConclusion (r : TenantKnowledgeReview) : Guard := .all [
  r.matter.context r.assessedAt formationKnowledgeSource,
  KnowledgeFinding.readAt r.atConclusion r.matter r.matter.lease.formation.atTime formationKnowledgeSource]

def TenantKnowledgeReview.grossIgnoranceAtConclusion (r : TenantKnowledgeReview) : Guard := .all [
  r.matter.context r.assessedAt negligentIgnoranceSource,
  .deny (KnowledgeFinding.readAt r.atConclusion r.matter r.matter.lease.formation.atTime negligentIgnoranceSource),
  KnowledgeFinding.readAt r.atConclusion r.matter r.matter.lease.formation.atTime negligentIgnoranceSource true]

def TenantKnowledgeReview.arglistAtConclusion (r : TenantKnowledgeReview) : Guard :=
  let src := fraudulentConcealmentSource
  match r.deception with
  | none => gap src "Arglistiges Verschweigen durch den Vermieter vor oder bei Abschluss des Mietvertrags"
  | some report => report.scope r.matter (.atLeaseFormation r.matter.lease.key) r.matter.lease.formation.atTime src

def TenantKnowledgeReview.grossIgnoranceBars (r : TenantKnowledgeReview) : Guard :=
  .all [r.grossIgnoranceAtConclusion,.deny r.arglistAtConclusion]

def TenantKnowledgeReview.knowledgeAtAcceptanceBars (r : TenantKnowledgeReview) : Guard := .all [
  r.matter.context r.assessedAt acceptanceSource,
  r.attributedAcceptance.guard "Annahme trotz Kenntnis ohne Rechtsvorbehalt im Fallhorizont" [acceptanceSource]
    (·.withoutReservation r.matter r.assessedAt)]

def TenantKnowledgeReview.bars (r : TenantKnowledgeReview) : Guard :=
  .any [r.knownAtConclusion,r.grossIgnoranceBars,r.knowledgeAtAcceptanceBars]

def TenantKnowledgeReview.findings (r : TenantKnowledgeReview) : List (Branch String) :=
  let f := r.matter
  [emit "536b-actual-knowledge-at-conclusion-bars-rights" [formationKnowledgeSource] f.subject
    "Die festgestellte Mangelkenntnis bei Vertragsschluss schließt die Rechte des Mieters aus §§ 536 und 536a aus."
    r.knownAtConclusion (some f.lease.formation.atTime),
   emit "536b-grossly-negligent-ignorance-bars-rights-without-fraud" [negligentIgnoranceSource,fraudulentConcealmentSource] f.subject
    "Bei grob fahrlässiger Unkenntnis und fehlendem arglistigen Verschweigen sind die Rechte aus §§ 536 und 536a für diesen Mangel ausgeschlossen."
    r.grossIgnoranceBars (some f.lease.formation.atTime),
   emit "536b-fraudulent-concealment-excepted-from-gross-ignorance" [fraudulentConcealmentSource] f.subject
    "Arglistiges Verschweigen sperrt den Ausschlussgrund grob fahrlässiger Unkenntnis für den konkret bezeichneten Mangel."
    (.all [r.grossIgnoranceAtConclusion,r.arglistAtConclusion]) (some f.lease.formation.atTime),
   emit "536b-acceptance-with-known-defect-and-no-reservation-bars-rights" [acceptanceSource] f.subject
    "Die Annahme der mangelhaften Sache bei Mangelkenntnis ohne Rechtsvorbehalt sperrt die Geltendmachung dieser Rechte."
    r.knowledgeAtAcceptanceBars]

structure NoticeRef where
  lease : LeaseRef
  id : String
  deriving BEq, Repr

inductive NoticeCause where
  | shownDefect (defect : DefectRef) (becomesApparentToTenant : Evidence)
  | unexpectedDanger (danger : String) (thisDangerWasUnforeseen requiredProtectiveMeasure : Evidence)
  | thirdPartyClaimsRight (thirdParty right : String) (actualAssertionOfRight : Evidence)
  | unknown | disputed
  deriving Repr

def NoticeCause.source : NoticeCause → String
  | .shownDefect .. => noticeDefectSource | .unexpectedDanger .. => noticeDangerSource
  | .thirdPartyClaimsRight .. => noticeThirdSource | _ => noticeDefectSource

def NoticeCause.applies (c : NoticeCause) (f : LeaseContext) : Guard :=
  let src := c.source
  match c with
  | .shownDefect defect e => .all [
    .check "Sich zeigender Mangel betrifft diese konkrete Mietsache" (defect.lease == f.key && !defect.id.isEmpty),
    fact src "Der bezeichnete Mangel hat sich dem Mieter in der Mietzeit tatsächlich gezeigt" e]
  | .unexpectedDanger danger unanticipated applies => .all [
    .check "Gefahr ist bestimmt" !danger.isEmpty,
    fact src "Gefahr für die Mietsache war nicht vorhergesehen" unanticipated,
    fact src "Zum Schutz gegen diese konkrete Gefahr wurde eine Maßnahme erforderlich" applies]
  | .thirdPartyClaimsRight third right e => .all [
    .check "Dritter und angemaßtes Recht sind bestimmt"
      (!third.isEmpty && third != f.key.landlord && third != f.key.tenant && !right.isEmpty),
    fact src "Dritter hat sich des genau bezeichneten Rechts an der Mietsache tatsächlich angemaßt" e]
  | .unknown => gap src "Tatsächlicher und rechtlich bestimmter Anlass der mietrechtlichen Anzeige"
  | .disputed => fact src "Anlass der Anzeige ist streitig" .disputed

structure NoticeRequirement where
  reference : NoticeRef
  cause : NoticeCause
  triggered : Occurrence
  dutyStillRequiresNoticeForThisSituation : Evidence := .unknown
  deriving Repr

def NoticeRequirement.obliges (r : NoticeRequirement) (f : LeaseContext) (time : Tick) : Guard :=
  let src := r.cause.source
  .all [f.during r.triggered.atTime src,
    .check "Auslöser und Anzeige gehören zum selben Mietverhältnis und zur bezeichneten Sache"
      (r.reference.lease == f.key && !r.reference.id.isEmpty),
    r.triggered.observed time "Der bezeichnete Anzeigeanlass ist tatsächlich eingetreten" [src],
    r.cause.applies f,
    fact src "Eine Anzeige des Mieters ist für diesen Anlass unter Berücksichtigung der rechtlich erheblichen Kenntnis- und Empfangslage erforderlich"
      r.dutyStillRequiresNoticeForThisSituation]

structure TenantNotice where
  ref : NoticeRef
  fromTenant : String
  addressee : String
  reached : Occurrence
  isLegallyAdequateNotificationOfThisEvent : Evidence := .unknown
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

def TenantNotice.timely (n : TenantNotice) (r : NoticeRequirement) (f : LeaseContext) (time : Tick) : Guard :=
  let src := r.cause.source
  .all [.check "Mitteilung benennt denselben Anzeigeanlass und den richtigen Absender und Empfänger"
      (n.ref == r.reference && n.fromTenant == f.key.tenant && n.addressee == f.key.landlord &&
        r.triggered.atTime ≤ n.reached.atTime),
    n.reached.observed time "Dem Vermieter tatsächlich zugeordnete Anzeige" [src],
    fact src "Der Mitteilungsvorgang genügt rechtlich als Anzeige genau dieses Anlasses"
      n.isLegallyAdequateNotificationOfThisEvent,
    fact src "Die Anzeige geschah für diesen konkreten Anlass unverzüglich" n.withoutCulpableDelay]

structure NoticeReview where
  lease : LeaseContext
  requirement : NoticeRequirement
  observedThrough : Tick
  submissions : List TenantNotice := []
  allRelevantCommunicationsRecorded : Evidence := .unknown
  endOfReasonableOpportunityToNotify : Option Occurrence := none
  deriving Repr

def NoticeReview.notifiedBy (r : NoticeReview) (time : Tick) : Guard :=
  let src := r.requirement.cause.source
  let completeness := if time ≤ r.observedThrough && r.observedThrough ≤ r.lease.asOf then
      absentEvidence r.allRelevantCommunicationsRecorded else .unknown
  .any (r.submissions.map (·.timely r.requirement r.lease time) ++
    [fact src "Eine weitere rechtlich einschlägige unverzügliche Anzeige bis zum Bezugspunkt kommt in Betracht" completeness])

def NoticeReview.omitted (r : NoticeReview) (time : Tick) : Guard :=
  let src := r.requirement.cause.source
  .all [r.requirement.obliges r.lease time,
    (if time ≤ r.lease.asOf then .top else gap src "Der Mietfallhorizont reicht bis zum Prüfpunkt der Unterlassung"),
    (match r.endOfReasonableOpportunityToNotify with
     | some endOfOpportunity => .all [
       .check "Ende der rechtlich maßgeblichen Gelegenheit liegt frühestens beim konkreten Anzeigeanlass"
         (r.requirement.triggered.atTime ≤ endOfOpportunity.atTime),
       endOfOpportunity.observed time "Rechtlich bestimmtes Ende der Gelegenheit zur unverzüglichen Anzeige" [src]]
     | none => gap src "Ende der rechtlich maßgeblichen Gelegenheit zur unverzüglichen Anzeige"),
    .deny (r.notifiedBy time)]

def NoticeReview.findings (r : NoticeReview) : List (Branch String) :=
  let due := r.requirement
  let src := due.cause.source
  let subject := due.reference.lease.subject ++ " · " ++ due.reference.id
  [emit "536c-tenant-owes-prompt-notification" [src] subject
    "Der Mieter hat den festgestellten Anlass unverzüglich dem Vermieter anzuzeigen."
    (due.obliges r.lease r.observedThrough) (some due.triggered.atTime),
   emit "536c-timely-notice-observed" [src] subject
    "Zum Bezugspunkt ist eine rechtlich einschlägige unverzügliche Anzeige des konkreten Anlasses festgestellt."
    (r.notifiedBy r.observedThrough) (some r.observedThrough)]

structure LandlordLoss where
  notice : NoticeRef
  id : String
  injured : String
  lossAt : Occurrence
  actualLoss : Evidence := .unknown
  causesLossByOmissionInThatExtent : Evidence := .unknown
  deriving Repr

def LandlordLoss.compensable (d : LandlordLoss) (r : NoticeReview) (time : Tick) : Guard :=
  let src := landlordDamageSource
  .all [r.omitted d.lossAt.atTime,
    .check "Kausalschaden ist dem Vermieter, dem konkreten Anzeigeanlass und dem Fallhorizont zugeordnet"
      (d.notice == r.requirement.reference && d.injured == r.lease.key.landlord && !d.id.isEmpty && time ≤ r.lease.asOf),
    d.lossAt.observed time "Tatsächlicher Eintritt des Schadens beim Vermieter" [src],
    fact src "Ein Schaden des Vermieters ist konkret festgestellt" d.actualLoss,
    fact src "Gerade die Unterlassung dieser geschuldeten Anzeige verursachte diesen Vermieterschaden"
      d.causesLossByOmissionInThatExtent]

def landlordLossRule (d : LandlordLoss) (r : NoticeReview) (time : Tick) : Branch String :=
  emit "536c-omitted-notification-causes-landlord-damages" [landlordDamageSource] (r.lease.key.subject ++ " · " ++ d.id)
    "Der Mieter schuldet Ersatz des nachgewiesenen Schadens, der aus der konkreten Unterlassung entstanden ist."
    (d.compensable r time) (some d.lossAt.atTime)

inductive RestrictedRight where
  | rentRelief | tenantDamages | immediateTerminationWithoutCurePeriod | selfRemedyExpenses
  deriving BEq, Repr

def RestrictedRight.source : RestrictedRight → String
  | .rentRelief => noticeReductionSource | .tenantDamages => noticeDamageSource
  | .immediateTerminationWithoutCurePeriod => noticeTerminationSource
  | .selfRemedyExpenses => selfDelaySource

structure LostCureOpportunity where
  notice : NoticeRef
  defect : DefectRef
  reviewing : NoticeReview
  relevantRight : RestrictedRight
  legalExtent : String
  remedyAssessment : Occurrence
  lackOfNoticeForeclosedAbhilfeInThisExtent : Evidence := .unknown
  deriving Repr

def LostCureOpportunity.restricts (a : LostCureOpportunity) (m : Matter) (right : RestrictedRight)
    (legalExtent : String) (t : Tick) : Guard :=
  let src := right.source
  if right == .selfRemedyExpenses then .bottom else .all [
    m.context t src,
    .check "Unterlassungs- und Abhilfebefund decken denselben Mangel, Lebenssachverhalt, Rechtszweig und Wirkungsumfang"
      (a.defect == m.defect.ref && a.notice == a.reviewing.requirement.reference && a.notice.lease == m.lease.key &&
       a.reviewing.lease.key == m.lease.key && a.reviewing.lease.formation.name == m.lease.formation.name &&
       a.reviewing.lease.formation.atTime == m.lease.formation.atTime && a.relevantRight == right && !a.legalExtent.isEmpty && a.legalExtent == legalExtent),
    a.remedyAssessment.observed t "Konkrete Prüfung der vereitelten Abhilfe" [src],
    a.reviewing.omitted a.remedyAssessment.atTime,
    fact src "Der Vermieter konnte gerade wegen dieser ausgelassenen Anzeige im konkret untersuchten Umfang keine Abhilfe schaffen"
      a.lackOfNoticeForeclosedAbhilfeInThisExtent]

def omissionRestrictionRule (a : LostCureOpportunity) (m : Matter) (time : Tick) : Branch String :=
  let right := a.relevantRight
  let description := match right with
    | .rentRelief => "Rechte aus § 536 sind im bezeichneten Umfang vereitelter Abhilfe ausgeschlossen."
    | .tenantDamages => "Schadensersatz nach § 536a Abs. 1 ist im bezeichneten Umfang vereitelter Abhilfe ausgeschlossen."
    | .immediateTerminationWithoutCurePeriod => "Der Mieter kann wegen dieses Mangels nicht ohne Bestimmung einer angemessenen Abhilfefrist kündigen."
    | .selfRemedyExpenses => "Die ausbleibende Anzeige bildet hier eine Sperre für Aufwendungsersatz aus § 536a Abs. 2."
  emit "536c-notification-omission-bar-in-this-scope" [right.source] (m.subject ++ " · " ++ a.legalExtent)
    description (a.restricts m right a.legalExtent time) (some a.remedyAssessment.atTime)

structure RightReview where
  knowledge : TenantKnowledgeReview
  checkedNoticeBars : List LostCureOpportunity := []
  closedForNoticeBarInThisContext : Evidence := .unknown
  deriving Repr

def RightReview.noticeBars (r : RightReview) (m : Matter) (right : RestrictedRight) (extent : String) (time : Tick) : Guard :=
  if right == .selfRemedyExpenses then .bottom else
    .any (r.checkedNoticeBars.map (·.restricts m right extent time) ++
      [fact right.source "Ein weiterer nach der konkret geprüften Akte relevanter Ausfall der Abhilfe kommt in Betracht"
        (absentEvidence r.closedForNoticeBarInThisContext)])

def RightReview.remainsAvailable (r : RightReview) (m : Matter) (right : RestrictedRight) (extent : String)
    (time : Tick) : Guard := .all [
  .check "Die Prüfung der Kenntnis und Annahme erfasst denselben Vertrag, Mangel und Zeitpunkt"
    (r.knowledge.matter.defect.ref == m.defect.ref && r.knowledge.matter.lease.key == m.lease.key &&
      r.knowledge.matter.lease.formation.name == m.lease.formation.name &&
      r.knowledge.matter.lease.formation.atTime == m.lease.formation.atTime &&
      r.knowledge.assessedAt == time && !extent.isEmpty),
  .deny r.knowledge.bars,.deny (r.noticeBars m right extent time)]

def reductionWithCheckedTenantRights (r : ReductionReview) (a : RightReview) (m : Matter) : List (Branch String) :=
  let connection := Guard.check "Minderung und Rechtssperren betreffen dieselbe Mietsache, denselben Mangel und denselben Bezugspunkt"
    (r.lease.key == m.lease.key && r.defect.ref == m.defect.ref && r.lease.formation.name == m.lease.formation.name &&
      r.lease.formation.atTime == m.lease.formation.atTime)
  let cleared := a.remainsAvailable m .rentRelief r.impairment.component r.time
  [emit "536b-c-total-rent-exemption-remains-available" [formationKnowledgeSource,noticeReductionSource] m.subject
     "Der geprüfte Fall trägt Mietbefreiung bei vollständigem Gebrauchsausfall nach Prüfung der hier bezeichneten Kenntnis- und Anzeigesperren."
     (.all [connection,r.exemption,cleared]) (some r.time),
   emit "536b-c-partial-rent-relief-remains-available" [formationKnowledgeSource,noticeReductionSource] m.subject
     "Der geprüfte Fall trägt Teilminderung nach Prüfung der hier bezeichneten Kenntnis- und Anzeigesperren."
     (.all [connection,r.partial,cleared]) (some r.time)]

structure InitialDefectEvidence where
  ref : DefectRef
  constitutedAt : Tick
  alreadyPresentWhenContractConcluded : Evidence := .unknown
  deriving Repr

def InitialDefectEvidence.qualifies (e : InitialDefectEvidence) (m : Matter) (t : Tick) : Guard := .all [
  m.context t initialDamageSource,
  .check "Mangelfeststellung betrifft den konkret bezeichneten Mietvertrag bei Vertragsschluss"
    (e.ref == m.defect.ref && e.constitutedAt == m.lease.formation.atTime),
  fact initialDamageSource "Der Mietmangel lag nach rechtlicher Prüfung schon bei diesem Vertragsschluss vor"
    e.alreadyPresentWhenContractConcluded]

structure LaterDefectEvidence where
  ref : DefectRef
  appeared : Occurrence
  afterConclusionAtSharedTime : Evidence := .unknown
  landlordCausedUnderAttributableCircumstances : Evidence := .unknown
  deriving Repr

def LaterDefectEvidence.qualifies (e : LaterDefectEvidence) (m : Matter) (t : Tick) : Guard :=
  let src := laterDamageSource
  .all [m.context t src,
    .check "Späterer Mangel ist dem konkret geprüften Mietverhältnis zugeordnet" (e.ref == m.defect.ref),
    AssignmentDebtorProtection.precedes m.lease.formation.atTime e.appeared.atTime e.afterConclusionAtSharedTime
      "Mangel entstand nach Vertragsschluss" src,
    e.appeared.observed t "Konkretes späteres Entstehen des Mietmangels" [src],
    fact src "Der konkrete Mangel entstand wegen eines vom Vermieter zu vertretenden Umstands"
      e.landlordCausedUnderAttributableCircumstances]

inductive DelayProof where
  | establishedSeparately (effectiveCureDelayOnTheSpecifiedDate : Evidence)
  | fromGeneralDefault (facts : PerformanceBreach.Facts)
  | unknown | disputed
  deriving Repr

structure EliminationDelay where
  ref : DefectRef
  obligation : String
  atTime : Tick
  proof : DelayProof := .unknown
  deriving Repr

def EliminationDelay.qualifies (r : EliminationDelay) (m : Matter) (time : Tick) (src : String) : Guard := .all [
  m.context time src,
  .check "Verzugsbefund betrifft genau die Beseitigungspflicht dieses Mangels und den maßgeblichen Zeitpunkt"
    (r.ref == m.defect.ref && r.obligation == m.eliminatingObligation && r.atTime == time),
  match r.proof with
  | .establishedSeparately e => fact src "Tatsächlicher Verzug des Vermieters mit der bezeichneten Mangelbeseitigung und seine Fortdauer zum relevanten Zeitpunkt sind geprüft" e
  | .fromGeneralDefault p =>
    if p.obligation == m.eliminatingObligation && p.creditor == m.lease.key.tenant &&
        p.debtor == m.lease.key.landlord && time ≤ p.asOf && p.asOf ≤ m.lease.asOf then
      .any (PerformanceBreach.triggers.map (p.defaultBy · time))
    else gap src "Herkunftsakte des § 286 muss dieselbe Beseitigungspflicht, Parteien und denselben Zeitraum betreffen"
  | .unknown => gap src "Verzug des Vermieters mit der Beseitigung dieses Mangels"
  | .disputed => fact src "Beseitigungsverzug ist streitig" .disputed]

structure TenantLoss where
  ref : DefectRef
  id : String
  injured : String
  lossAt : Occurrence
  actualDamage : Evidence := .unknown
  causedByThisDefect : Evidence := .unknown
  causedByDelayInElimination : Evidence := .unknown
  deriving Repr

def TenantLoss.causal (d : TenantLoss) (m : Matter) (time : Tick) (src : String) : Guard := .all [
  m.context time src,
  .check "Betroffener Mieter und konkrete Schadensakte betreffen genau den geprüften Mangel"
    (d.ref == m.defect.ref && d.injured == m.lease.key.tenant && !d.id.isEmpty),
  d.lossAt.observed time "Konkreter Schaden beim Mieter eingetreten" [src],
  fact src "Der konkret bezeichnete Schaden ist rechtlich festgestellt" d.actualDamage,
  fact src "Dieser Schaden geht in dem geprüften Umfang auf den konkret bezeichneten Mangel zurück" d.causedByThisDefect]

structure DamageReview where
  matter : Matter
  damage : TenantLoss
  initial : Option InitialDefectEvidence := none
  later : Option LaterDefectEvidence := none
  eliminationDelay : Option EliminationDelay := none
  rights : RightReview
  extent : String
  time : Tick
  deriving Repr

def DamageReview.initialRoute (r : DamageReview) : Guard := .all [
  r.damage.causal r.matter r.time initialDamageSource,
  (match r.initial with
   | some finding => finding.qualifies r.matter r.damage.lossAt.atTime
   | none => gap initialDamageSource "Vorliegen dieses Mangels bei Vertragsschluss ist gesondert geprüft"),
  r.rights.remainsAvailable r.matter .tenantDamages r.extent r.time]

def DamageReview.laterRoute (r : DamageReview) : Guard := .all [
  r.damage.causal r.matter r.time laterDamageSource,
  (match r.later with
   | some finding => finding.qualifies r.matter r.damage.lossAt.atTime
   | none => gap laterDamageSource "Späterer Mangel aufgrund eines konkreten zurechenbaren Umstands"),
  r.rights.remainsAvailable r.matter .tenantDamages r.extent r.time]

def DamageReview.delayRoute (r : DamageReview) : Guard := .all [
  r.damage.causal r.matter r.time delayDamageSource,
  (match r.eliminationDelay with
   | some delay => delay.qualifies r.matter r.damage.lossAt.atTime delayDamageSource
   | none => gap delayDamageSource "Verzug bei der Beseitigung dieses Mangels im schädigenden Zeitraum"),
  fact delayDamageSource "Gerade die verzögerte Beseitigung verursachte den konkret geprüften Schaden"
    r.damage.causedByDelayInElimination,
  r.rights.remainsAvailable r.matter .tenantDamages r.extent r.time]

def DamageReview.findings (r : DamageReview) : List (Branch String) :=
  let subject := r.matter.subject ++ " · " ++ r.damage.id
  let date := some r.damage.lossAt.atTime
  [emit "536a-damages-on-defect-existing-at-formation" [initialDamageSource,unaffectedRentSource] subject
    "Der Mieter kann wegen des bei Vertragsschluss vorhandenen Mangels den nachgewiesenen Schaden nach § 536a Abs. 1 verlangen."
    r.initialRoute date,
   emit "536a-damages-on-attributable-subsequent-defect" [laterDamageSource,unaffectedRentSource] subject
    "Der Mieter kann wegen des später aus einem zurechenbaren Umstand entstandenen Mangels den nachgewiesenen Schaden verlangen."
    r.laterRoute date,
   emit "536a-damages-on-delay-in-elimination" [delayDamageSource,unaffectedRentSource] subject
    "Der Mieter kann wegen Verzugs mit der konkret bezeichneten Mangelbeseitigung den nachgewiesenen Schaden verlangen."
    r.delayRoute date]

structure UrgentRepair where
  ref : DefectRef
  id : String
  requiredAt : Tick
  immediateIsNecessary : Evidence := .unknown
  neededToPreserveOrRestoreExistenceOfThisThing : Evidence := .unknown
  deriving Repr

def UrgentRepair.qualifies (u : UrgentRepair) (f : Matter) (procedure : String) (time : Tick) : Guard := .all [
  f.context time selfUrgentSource,
  .check "Dringlichkeitsbefund betrifft genau die benannte Maßnahme und den untersuchten Mangel"
    (u.ref == f.defect.ref && u.id == procedure && u.requiredAt == time),
  fact selfUrgentSource "Umgehende Beseitigung ist für genau diese Maßnahme notwendig" u.immediateIsNecessary,
  fact selfUrgentSource "Die umgehende konkrete Beseitigung dient der notwendigen Erhaltung oder Wiederherstellung des Bestands gerade der Mietsache"
    u.neededToPreserveOrRestoreExistenceOfThisThing]

structure TenantRepairExpense where
  ref : DefectRef
  action : String
  incurredBy : String
  incurred : Occurrence
  id : String
  actuallyNecessaryForThisSelfRemedy : Evidence := .unknown
  deriving Repr

def TenantRepairExpense.reimbursable (p : TenantRepairExpense) (m : Matter) (id : String) (src : String)
    (performed : Occurrence) (cutoff : Tick) : Guard := .all [
  .check "Der Mieter hat die zugeordnete Aufwendung für gerade diese Selbstbeseitigung des Mangels getätigt"
    (p.ref == m.defect.ref && p.action == id && p.incurredBy == m.lease.key.tenant && !p.id.isEmpty),
  p.incurred.observed cutoff "Konkret getätigte Aufwendung des Mieters" [src],
  performed.observed cutoff "Tatsächlich durchgeführte Selbstbeseitigungsmaßnahme" [src],
  fact src "Der Ausgabenposten ist im rechtlich eingeschlägigen Umfang für genau diese gebotene Selbstbeseitigung erforderlich"
    p.actuallyNecessaryForThisSelfRemedy]

structure SelfRemedyReview where
  matter : Matter
  actionId : String
  decisionAt : Tick
  causedByActualDelay : Option EliminationDelay := none
  exigency : Option UrgentRepair := none
  performed : Option Occurrence := none
  expenses : Option TenantRepairExpense := none
  rights : RightReview
  extent : String
  asOf : Tick
  deriving Repr

def SelfRemedyReview.common (r : SelfRemedyReview) (src : String) : Guard := .all [
  r.matter.context r.decisionAt src,
  .check "Selbstbeseitigung ist als eigenständige Maßnahme bezeichnet und liegt im ausgewiesenen Prüfzeitraum"
    (!r.actionId.isEmpty && r.decisionAt ≤ r.asOf && r.asOf ≤ r.matter.lease.asOf),
  r.rights.remainsAvailable r.matter .selfRemedyExpenses r.extent r.asOf]

def SelfRemedyReview.byDelay (r : SelfRemedyReview) : Guard := .all [
  r.common selfDelaySource,
  match r.causedByActualDelay with
  | some d => d.qualifies r.matter r.decisionAt selfDelaySource
  | none => gap selfDelaySource "Vermieterverzug gerade bei Beginn der Selbstbeseitigung"]

def SelfRemedyReview.byExigency (r : SelfRemedyReview) : Guard := .all [
  r.common selfUrgentSource,
  match r.exigency with
  | some u => u.qualifies r.matter r.actionId r.decisionAt
  | none => gap selfUrgentSource "Bestandserhaltende oder bestandswiederherstellende Dringlichkeit"]

def SelfRemedyReview.expenseRecovery (r : SelfRemedyReview) (byUrgency : Bool) : Guard :=
  let src := if byUrgency then selfUrgentSource else selfDelaySource
  .all [if byUrgency then r.byExigency else r.byDelay,
    match r.expenses,r.performed with
    | some costs,some actual => .all [
      .check "Tatsächliche Selbstbeseitigung folgt auf die Entscheidung zur konkreten Maßnahme" (r.decisionAt ≤ actual.atTime),
      (if costs.incurred.atTime ≥ r.decisionAt then .top else
        gap src "Rechtliche Zurechnung einer früheren Aufwendung zum später eingeleiteten Selbstbeseitigungsvorgang"),
      costs.reimbursable r.matter r.actionId src actual r.asOf]
    | _,_ => gap src "Selbstbeseitigung und konkreter erforderlicher Aufwand sind eigenständige Tatsachen"]

def SelfRemedyReview.findings (r : SelfRemedyReview) : List (Branch String) :=
  let subject := r.matter.subject ++ " · " ++ r.actionId
  let when := some r.decisionAt
  [emit "536a-self-remedy-permitted-after-landlord-cure-delay" [selfDelaySource] subject
    "Bei Beseitigungsverzug des Vermieters kann der Mieter den Mangel selbst beseitigen."
    r.byDelay when,
   emit "536a-self-remedy-permitted-for-urgent-preservation" [selfUrgentSource] subject
    "Der Mieter kann den Mangel wegen notwendiger umgehender Erhaltung oder Wiederherstellung selbst beseitigen."
    r.byExigency when,
   emit "536a-self-remedy-costs-recoverable-after-delay" [selfDelaySource] subject
    "Der Mieter kann die erforderlichen Aufwendungen der beurteilten Selbstbeseitigung bei Beseitigungsverzug ersetzen lassen."
    (r.expenseRecovery false) (r.expenses.map (·.incurred.atTime)),
   emit "536a-self-remedy-costs-recoverable-for-urgent-preservation" [selfUrgentSource] subject
    "Der Mieter kann die erforderlichen Aufwendungen der umgehend notwendigen Selbstbeseitigung ersetzen lassen."
    (r.expenseRecovery true) (r.expenses.map (·.incurred.atTime))]

structure ClauseRelianceReview where
  subject : Matter
  clause : LeaseDefectClause
  raisedBy : String
  reliedOn : Occurrence
  concealment : Option FraudFinding := none
  asOf : Tick
  deriving Repr

def ClauseRelianceReview.barred (r : ClauseRelianceReview) : Guard :=
  let src := clauseFraudSource
  .all [r.subject.context r.asOf src,r.clause.applies r.subject.lease r.subject.defect r.reliedOn.atTime src,
    .check "Vermieter beruft sich auf den konkret bezeichneten Ausschluss oder die Beschränkung"
      (r.raisedBy == r.subject.lease.key.landlord),
    r.reliedOn.observed r.asOf "Die konkret untersuchte Berufung auf die Vertragsbestimmung" [src],
    match r.concealment with
    | some evidence => evidence.scope r.subject (.whenAgreeingClause r.clause.ref) r.clause.agreed.atTime src
    | none => gap src "Arglistiges Verschweigen gerade dieses Mangels im Zusammenhang mit der geprüften Vereinbarung"]

def ClauseRelianceReview.finding (r : ClauseRelianceReview) : Branch String :=
  emit "536d-landlord-cannot-rely-on-agreement-after-fraudulent-concealment" [clauseFraudSource]
    (r.subject.subject ++ " · " ++ r.clause.ref.id ++ " · " ++ r.clause.ref.version)
    "Der Vermieter kann sich wegen des arglistigen Verschweigens nicht auf die konkret geprüfte Ausschluss- oder Beschränkungsabrede berufen."
    r.barred (some r.reliedOn.atTime)

theorem timelyDisclosureExcludesOmissionAtTheSameTime (r : NoticeReview) (t : Tick)
    (notice : (r.notifiedBy t).established = true) : (r.omitted t).established false = true := by
  simp [NoticeReview.omitted, Guard.all, Guard.established, Guard.deny, notice]

namespace Examples

open LeaseObligationsAndRentReduction (RentalCondition Impairment AgreedRent)

private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def key : LeaseRef := ⟨"Vereinbarung V","Mieträume R","Eva","Kai"⟩
private def lease : LeaseContext := ⟨key,event "Wirksamer Vertragsschluss" 10,⟨20,some 100,110,.yes⟩,110,.residential,.yes,.yes,.yes⟩
private def commercial : LeaseContext := {lease with kind := .nonResidentialRooms}
private def sharedMatter (f : LeaseContext) (d : Defect) : Matter := ⟨f,d,"Instandsetzung Auftrag R"⟩
private def delivered : Handover := ⟨key,key.thing,event "Mietsache zum Gebrauch überlassen" 21,.yes⟩
private def initialDefect : Defect := ⟨⟨key,"Ursprünglicher Heizungsschaden U"⟩,.atHandover delivered .yes,.yes⟩
private def laterDefect : Defect := ⟨⟨key,"Späterer Rohrleitungsdefekt R"⟩,.duringTenancy (event "Leitungsdefekt entstand" 30),.yes⟩
private def initialMatter := sharedMatter lease initialDefect
private def laterMatter := sharedMatter lease laterDefect
private def otherDefect : DefectRef := ⟨key,"Unabhängige Lüftungsstörung L"⟩

private def knows (m : Matter) (t : Tick) (actual gross : Evidence) : KnowledgeFinding :=
  ⟨m.defect.ref,m.lease.key.tenant,t,actual,gross⟩
private def fraud (m : Matter) (act : DisclosureContext) (t : Tick) (verified : Evidence) : FraudFinding :=
  ⟨m.defect.ref,m.lease.key.landlord,event "Konkret geprüfter Aufklärungsvorgang" t,act,verified⟩
private def knowledge (m : Matter) (now : Tick) : TenantKnowledgeReview :=
  ⟨m,now,some (knows m m.lease.formation.atTime .no .no),none,⟨none,.yes⟩⟩
private def knownFromStart : TenantKnowledgeReview := {
  knowledge initialMatter 85 with atConclusion := some (knows initialMatter 10 .yes .no) }
private def grossAtStart : TenantKnowledgeReview := {
  knowledge initialMatter 85 with
  atConclusion := some (knows initialMatter 10 .no .yes),
  deception := some (fraud initialMatter (.atLeaseFormation key) 10 .no) }
private def fraudException : TenantKnowledgeReview := {
  grossAtStart with deception := some (fraud initialMatter (.atLeaseFormation key) 10 .yes) }
private def conflictingKnowledge : TenantKnowledgeReview := {
  grossAtStart with atConclusion := some (knows initialMatter 10 .yes .yes) }
private def accepted (reserved : Evidence) : AcceptanceFinding := ⟨delivered,initialDefect.ref,event "Rechtliche Annahme" 21,.yes,
  some (knows initialMatter 21 .yes .no),reserved⟩
private def takes (reserved : Evidence) : TenantKnowledgeReview := {
  knowledge initialMatter 85 with attributedAcceptance := ⟨some (accepted reserved),.yes⟩ }

private def noticeKey : NoticeRef := ⟨key,"Anzeige zum Rohrleitungsdefekt"⟩
private def displayed : NoticeRequirement := ⟨noticeKey,.shownDefect laterDefect.ref .yes,event "Mieter erkennt das Leck" 32,.yes⟩
private def mustProtect : NoticeRequirement := ⟨⟨key,"Einsturzsicherung P"⟩,
  .unexpectedDanger "Unvorhergesehene Einsturzgefahr" .yes .yes,event "Schutzmaßnahme erforderlich" 33,.yes⟩
private def assertedThirdClaim : NoticeRequirement := ⟨⟨key,"Rechtsanmaßung F"⟩,
  .thirdPartyClaimsRight "Leo" "Behauptetes Recht auf alleine Nutzung der Zugänge" .yes,
  event "Dritter maßt sich ein Recht an" 35,.yes⟩
private def filed : TenantNotice := ⟨noticeKey,"Kai","Eva",event "Mitteilung über das Leck erhalten" 33,.yes,.yes⟩
private def noticeDocket (requirement : NoticeRequirement) : NoticeReview :=
  ⟨lease,requirement,90,[],.yes,some (event "Rechtlich maßgebliche Gelegenheit abgelaufen" 37)⟩
private def absentNotice := noticeDocket displayed
private def actualNotice : NoticeReview := {absentNotice with submissions := [filed]}
private def uncertainNotice : NoticeReview := {absentNotice with allRelevantCommunicationsRecorded := .unknown}
private def loss : LandlordLoss := ⟨noticeKey,"Mehraufwand für Wasserschaden W","Eva",event "Schaden des Vermieters festgestellt" 51,.yes,.yes⟩
private def impaired (right : RestrictedRight) (extent : String := "Konkret geprüfter Teil Z") : LostCureOpportunity :=
  ⟨noticeKey,laterDefect.ref,absentNotice,right,extent,event "Kausaler Verlust der Abhilfe" 55,.yes⟩

private def unblocked (m : Matter) (time : Tick := 85) : RightReview where
  knowledge := knowledge m time
  closedForNoticeBarInThisContext := .yes
private def oneNoticeBarr (m : Matter) (r : RestrictedRight) (t : Tick := 85) : RightReview :=
  {unblocked m t with checkedNoticeBars := [impaired r]}

private def initialEvidence : InitialDefectEvidence := ⟨initialDefect.ref,10,.yes⟩
private def laterEvidence : LaterDefectEvidence := ⟨laterDefect.ref,event "Entstehen des Leitungsdefekts" 30,.unknown,.yes⟩
private def damage (m : Matter) (t : Tick := 70) : TenantLoss :=
  ⟨m.defect.ref,"Mieterschaden S",m.lease.key.tenant,event "Schaden des Mieters festgestellt" t,.yes,.yes,.yes⟩
private def delay (m : Matter) (time : Tick) (e : Evidence := .yes) : EliminationDelay :=
  ⟨m.defect.ref,m.eliminatingObligation,time,.establishedSeparately e⟩
private def defaultProof : PerformanceBreach.Facts where
  asOf := 85
  obligation := laterMatter.eliminatingObligation
  creditor := key.tenant
  debtor := key.landlord
  aroseAt := 30
  textApplicable := .yes
  ordinaryRegime := .yes
  obligationExists := .yes
  dutyExists := .yes
  due := ⟨some 31,.yes,.yes⟩
  performance := {fromTime := 31,state := .omitted,outstandingForDefault := .yes}
  impediment := ⟨none,.yes⟩
  delay := {attributableNonperformance := .yes,calendarDue := ⟨some ⟨some 40,.yes⟩,.yes⟩,deviation := ⟨none,.yes⟩}
private def initialLoss : DamageReview := ⟨initialMatter,damage initialMatter,some initialEvidence,none,
  some (delay initialMatter 70 .no),unblocked initialMatter,"Konkret geprüfter Teil Z",85⟩
private def laterLoss : DamageReview := ⟨laterMatter,damage laterMatter,none,some laterEvidence,
  some (delay laterMatter 70 .no),unblocked laterMatter,"Konkret geprüfter Teil Z",85⟩
private def defaultLoss : DamageReview := {laterLoss with
  later := some {laterEvidence with landlordCausedUnderAttributableCircumstances := .no},
  eliminationDelay := some ⟨laterDefect.ref,laterMatter.eliminatingObligation,70,.fromGeneralDefault defaultProof⟩}
private def urgent : UrgentRepair := ⟨laterDefect.ref,"Sofortmaßnahme S",62,.yes,.yes⟩
private def cost : TenantRepairExpense := ⟨laterDefect.ref,"Sofortmaßnahme S","Kai",event "Notwendige Aufwendungen getätigt" 63,
  "Rechnung R",.yes⟩
private def prompt : SelfRemedyReview := ⟨laterMatter,urgent.id,62,some (delay laterMatter 62 .no),some urgent,
    some (event "Selbstbeseitigung tatsächlich ausgeführt" 64),some cost,unblocked laterMatter,"Konkret geprüfter Teil Z",85⟩
private def remedyOnDefault : SelfRemedyReview := {prompt with
  causedByActualDelay := some (delay laterMatter 62),exigency := some {urgent with immediateIsNecessary := .no}}

private def clause : LeaseDefectClause := ⟨⟨key,"Haftungseinschränkung H","Textfassung A"⟩,laterDefect.ref,
  event "Haftungsausschluss als separate Vereinbarung abgegeben" 43,⟨43,some 96,110,.yes⟩,.yes,.yes,.yes⟩
private def reliance : ClauseRelianceReview := ⟨sharedMatter commercial laterDefect,clause,"Eva",
  event "Berufung auf Haftungsausschluss" 65,some (fraud (sharedMatter commercial laterDefect) (.whenAgreeingClause clause.ref) 43 .yes),85⟩

private def reduction : ReductionReview :=
  let t := 85
  let use : RentalCondition := ⟨key,key.thing,t,"Vereinbarter Wohngebrauch",.yes⟩
  let condition : Impairment := ⟨laterDefect.ref,"Konkret geprüfter Teil Z",⟨30,some 99,110,.yes⟩,use,.stoppedUse .yes,.yes⟩
  ⟨lease,laterDefect,condition,t,none,none⟩

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def supported (guards : List (Branch String)) : Bool := guards.any Branch.supported

theorem relevantKnowledgeHasDifferentTimesAndAnIndependentFraudException :
    knownFromStart.knownAtConclusion.established = true ∧
    knownFromStart.grossIgnoranceBars.established false = true ∧
    grossAtStart.grossIgnoranceBars.established = true ∧
    fraudException.grossIgnoranceBars.established false = true ∧
    fraudException.bars.established false = true ∧
    unresolved ({grossAtStart with deception := none} : TenantKnowledgeReview).grossIgnoranceBars = true ∧
    unresolved conflictingKnowledge.bars = true ∧ conflictingKnowledge.bars.gaps.any (·.evidence == .disputed) = true ∧
    (takes .no).knowledgeAtAcceptanceBars.established = true ∧
    (takes .yes).knowledgeAtAcceptanceBars.established false = true ∧
    unresolved (takes .unknown).knowledgeAtAcceptanceBars = true ∧
    (takes .no).knownAtConclusion.established false = true := by decide

theorem notificationGroundsAndActualCommunicationHaveSeparateRequirements :
    (displayed.obliges lease 45).established = true ∧
    (mustProtect.obliges lease 45).established = true ∧
    (assertedThirdClaim.obliges lease 45).established = true ∧
    (({mustProtect with cause := .unexpectedDanger "Einsturzgefahr" .no .yes} : NoticeRequirement).obliges lease 45).established false = true ∧
    (actualNotice.notifiedBy 40).established = true ∧ (actualNotice.omitted 40).established false = true ∧
    (absentNotice.omitted 40).established = true ∧ (absentNotice.omitted 36).established false = true ∧
    unresolved (uncertainNotice.omitted 40) = true := by decide

theorem landlordDamagesRequireActualLossWithSpecificCausationAfterOpportunity :
    (loss.compensable absentNotice 77).established = true ∧
    (loss.compensable actualNotice 77).established false = true ∧
    (({loss with causesLossByOmissionInThatExtent := .no} : LandlordLoss).compensable absentNotice 77).established false = true ∧
    (({loss with lossAt := event "Schaden vor Ende der Gelegenheit" 36} : LandlordLoss).compensable absentNotice 77).established false = true ∧
    unresolved (({loss with causesLossByOmissionInThatExtent := .unknown} : LandlordLoss).compensable absentNotice 77) = true := by decide

theorem omissionOnlyRestrictsTheIdentifiedRightAndCausallyLostOpportunity :
    ((impaired .rentRelief).restricts laterMatter .rentRelief "Konkret geprüfter Teil Z" 85).established = true ∧
    ((impaired .tenantDamages).restricts laterMatter .tenantDamages "Konkret geprüfter Teil Z" 85).established = true ∧
    ((impaired .immediateTerminationWithoutCurePeriod).restricts laterMatter .immediateTerminationWithoutCurePeriod "Konkret geprüfter Teil Z" 85).established = true ∧
    ((impaired .selfRemedyExpenses).restricts laterMatter .selfRemedyExpenses "Konkret geprüfter Teil Z" 85).established false = true ∧
    ((impaired .rentRelief).restricts laterMatter .rentRelief "Anderer hiervon getrennter Umfang" 85).established false = true ∧
    (({impaired .tenantDamages with lackOfNoticeForeclosedAbhilfeInThisExtent := .no}
      : LostCureOpportunity).restricts laterMatter .tenantDamages "Konkret geprüfter Teil Z" 85).established false = true := by decide

theorem statutoryTenantDamageRoutesRequireAnActualDamageAndTheCorrectReason :
    initialLoss.initialRoute.established = true ∧
    laterLoss.laterRoute.established = true ∧ laterLoss.delayRoute.established false = true ∧
    defaultLoss.delayRoute.established = true ∧ defaultLoss.laterRoute.established false = true ∧
    ({defaultLoss with damage := {defaultLoss.damage with causedByDelayInElimination := .no}} : DamageReview).delayRoute.established false = true ∧
    ({initialLoss with damage := {initialLoss.damage with actualDamage := .no}} : DamageReview).initialRoute.established false = true ∧
    ({laterLoss with later := some {laterEvidence with appeared := event "Frühere Existenz schon vor Vertrag" 9}} : DamageReview).laterRoute.established false = true ∧
    unresolved ({defaultLoss with eliminationDelay := some ⟨laterDefect.ref,laterMatter.eliminatingObligation,70,
      .fromGeneralDefault {defaultProof with obligation := "Fremde Pflicht"}⟩} : DamageReview).delayRoute = true := by decide

theorem selfRepairAndNecessaryExpensesCanSurviveAnOmissionBarOnDamages :
    prompt.byExigency.established = true ∧ prompt.byDelay.established false = true ∧
    (prompt.expenseRecovery true).established = true ∧
    remedyOnDefault.byDelay.established = true ∧ (remedyOnDefault.expenseRecovery false).established = true ∧
    ({remedyOnDefault with rights := oneNoticeBarr laterMatter .tenantDamages} : SelfRemedyReview).byDelay.established = true ∧
    ({laterLoss with rights := oneNoticeBarr laterMatter .tenantDamages} : DamageReview).laterRoute.established false = true ∧
    ({prompt with expenses := some {cost with actuallyNecessaryForThisSelfRemedy := .no}} : SelfRemedyReview).byExigency.established = true ∧
    (({prompt with expenses := some {cost with actuallyNecessaryForThisSelfRemedy := .no}} : SelfRemedyReview).expenseRecovery true).established false = true ∧
    unresolved (({prompt with expenses := none} : SelfRemedyReview).expenseRecovery true) = true := by decide

theorem relativeClauseBarDoesNotRequireHousingButDoesRequireTheSameVersion :
    reliance.barred.established = true ∧
    (reliance.clause.ineffectiveForResidentialLease commercial laterDefect 65).established false = true ∧
    ({reliance with concealment := some (fraud reliance.subject (.whenAgreeingClause clause.ref) 43 .no)} : ClauseRelianceReview).barred.established false = true ∧
    unresolved ({reliance with concealment := some (fraud reliance.subject (.whenAgreeingClause {clause.ref with version := "Fremde Fassung B"}) 43 .yes)} : ClauseRelianceReview).barred = true ∧
    unresolved ({reliance with concealment := none} : ClauseRelianceReview).barred = true := by decide

theorem actualRentReliefCrossCheckUsesTheSameDefectAndHistoricalConnection :
    supported (reductionWithCheckedTenantRights reduction (unblocked laterMatter) laterMatter) = true ∧
    supported (reductionWithCheckedTenantRights reduction (oneNoticeBarr laterMatter .rentRelief) laterMatter) = false ∧
    supported (reductionWithCheckedTenantRights reduction (oneNoticeBarr laterMatter .tenantDamages) laterMatter) = true ∧
    supported (reductionWithCheckedTenantRights reduction (unblocked initialMatter) laterMatter) = false := by decide

private def demo (id description : String) (time : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨"LD-" ++ id,description,findings,some time,[],[]⟩
private def knowledgeCase (id description : String) (k : TenantKnowledgeReview) :=
  demo id description k.assessedAt k.findings
private def noticeCase (id description : String) (r : NoticeReview) :=
  demo id description r.observedThrough r.findings
private def damageCase (id description : String) (r : DamageReview) := demo id description r.time r.findings
private def selfCase (id description : String) (r : SelfRemedyReview) := demo id description r.asOf r.findings
private def clauseCase (id description : String) (r : ClauseRelianceReview) := demo id description r.asOf [r.finding]
private def lossCase (id description : String) (loss : LandlordLoss) (record : NoticeReview := absentNotice) :=
  demo id description 77 [landlordLossRule loss record 77]
private def omissionCase (id description : String) (a : LostCureOpportunity) :=
  demo id description 85 [omissionRestrictionRule a laterMatter 85]

def cases : List PackageCase := [
  knowledgeCase "KENNTNIS-BEI-VERTRAGSSCHLUSS" "Der Mieter kennt den ursprünglichen konkreten Mangel beim Vertragsschluss." knownFromStart,
  knowledgeCase "GROBE-FAHRLAESSIGKEIT" "Grob fahrlässige Unkenntnis und ausdrücklich kein arglistiges Verschweigen beim Abschluss." grossAtStart,
  knowledgeCase "GROBE-FAHRLAESSIGKEIT-ARG-LIST" "Grob fahrlässige Unkenntnis, aber belegtes arglistiges Verschweigen gerade dieses Mangels." fraudException,
  knowledgeCase "GROBE-FAHRLAESSIGKEIT-ARG-LIST-OFFEN" "Grob fahrlässige Unkenntnis ist belegt. Der Arglistbefund bleibt offen." {grossAtStart with deception := none},
  knowledgeCase "KENNTNIS-BELEGE-STREITIG" "Am selben Zeitpunkt sind Kenntnis und grob fahrlässige Unkenntnis positiv angegeben." conflictingKnowledge,
  knowledgeCase "ANNAHME-OHNE-VORBEHALT" "Bei Vertragsschluss kannte der Mieter den Mangel nicht. Er nimmt die mangelhafte Sache nur später mit Kenntnis und ohne Vorbehalt an." (takes .no),
  knowledgeCase "ANNAHME-MIT-VORBEHALT" "Bei Annahme mit Kenntnis ist ein auf diesen Mangel bezogener Rechtsvorbehalt belegt." (takes .yes),
  knowledgeCase "ANNAHME-VORBEHALT-OFFEN" "Ein möglicher Rechtsvorbehalt bei Annahme mit Kenntnis bleibt offen." (takes .unknown),
  noticeCase "ANZEIGE-MANGEL-ZEIGT-SICH" "Der konkrete Mangel zeigt sich während der Mietzeit. Die vollständige spätere Akte enthält keine Mitteilung." absentNotice,
  noticeCase "ANZEIGE-UNVORHERGESEHENE-GEFAHR" "Wegen nicht vorhergesehener Gefahr wird eine Schutzmaßnahme für das Mietobjekt erforderlich." (noticeDocket mustProtect),
  noticeCase "ANZEIGE-GEFAHR-VORHERGESEHEN" "Der Schutzbedarf geht von einer ausdrücklich vorhergesehenen Gefahr aus." (noticeDocket {mustProtect with cause := .unexpectedDanger "Vorhergesehene Gefahr" .no .yes}),
  noticeCase "ANZEIGE-DRITTER-MASST-RECHT-AN" "Ein Dritter behauptet ein Recht an genau dieser Mietsache. Der Anzeigebefund setzt keinen erfolgreichen Nachweis des Rechts voraus." (noticeDocket assertedThirdClaim),
  noticeCase "ANZEIGE-RECHTZEITIG-ERHALTEN" "Die sachgerechte Anzeige geht der Vermieterin zu und ist nach Rechtsprüfung unverzüglich." actualNotice,
  noticeCase "ANZEIGE-ANDERER-EMPFANG" "Die Mitteilung geht tatsächlich einer anderen Person zu. Weitere Mitteilungen an die Vermieterin sind ausdrücklich ausgeschlossen." {
    absentNotice with submissions := [{filed with addressee := "Unbeteiligte Person"}] },
  lossCase "VERMIETERSCHADEN-KAUSAL" "Der Vermieterin entsteht aus genau der unterlassenen Mängelanzeige ein festgestellter Schaden." loss,
  lossCase "VERMIETERSCHADEN-FRUHER" "Der Schaden entsteht noch vor Ende der rechtlich bestimmten Gelegenheit zur Anzeige." {loss with lossAt := event "Schaden vor Ende der Gelegenheit" 36},
  lossCase "VERMIETERSCHADEN-URSACHE-FREMD" "Bei der konkret beurteilten Unterlassung ist ihre Verursachung dieses Schadens ausdrücklich ausgeschlossen." {loss with causesLossByOmissionInThatExtent := .no},
  lossCase "VERMIETERSCHADEN-URSACHE-OFFEN" "Ob der Schaden gerade durch die unterlassene Anzeige entstanden ist, bleibt offen." {loss with causesLossByOmissionInThatExtent := .unknown},
  lossCase "VERMIETERSCHADEN-ANZEIGEAKTE-OFFEN" "Die Akte über tatsächliche Anzeigekommunikation bleibt unvollständig." loss uncertainNotice,
  omissionCase "VERSAEUMTE-ABHILFE-MINDERUNG" "Fehlende Anzeige vereitelt Abhilfe im konkret benannten Umfang des Minderungsrechts." (impaired .rentRelief),
  omissionCase "VERSAEUMTE-ABHILFE-MIETERSCHADEN" "Fehlende Anzeige vereitelt Abhilfe im konkret benannten Umfang des Schadensersatzes nach § 536a Abs. 1." (impaired .tenantDamages),
  omissionCase "VERSAEUMTE-ABHILFE-KUENDIGUNG-OHNE-FRIST" "Die unterlassene Anzeige vereitelt Abhilfe. Geprüft wird der Kündigungsweg ohne Bestimmung einer angemessenen Abhilfefrist." (impaired .immediateTerminationWithoutCurePeriod),
  omissionCase "ABHILFE-TROTZ-UNTERLASSUNG-MOEGLICH" "Der Vermieterin blieb die Abhilfe ausweislich der Akte trotz unterlassener Anzeige möglich." {impaired .rentRelief with lackOfNoticeForeclosedAbhilfeInThisExtent := .no},
  omissionCase "ABHILFE-URSACHENKETTE-OFFEN" "Die Unterlassung ist belegt. Der kausale Verlust der Abhilfemöglichkeit bleibt offen." {impaired .immediateTerminationWithoutCurePeriod with lackOfNoticeForeclosedAbhilfeInThisExtent := .unknown},
  damageCase "MIETERSCHADEN-URSPRUENGLICHER-MANGEL" "Der rechtlich eingeordnete Mangel bestand bei Vertragsschluss und führt zum späteren tatsächlichen Schaden. Vertretenmüssen ist kein zusätzliches Merkmal dieses Entstehungswegs." initialLoss,
  damageCase "MIETERSCHADEN-SPAETER-ZURECHENBAR" "Ein später entstandener Mangel beruht auf einem rechtlich dem Vermieter zuzurechnenden Umstand und verursacht den bejahten Schaden." laterLoss,
  damageCase "MIETERSCHADEN-SPAETER-ZURECHNUNG-OFFEN" "Der spätere Mangel verursacht Schaden. Seine rechtliche Zurechnung bleibt offen." {laterLoss with later := some {laterEvidence with landlordCausedUnderAttributableCircumstances := .unknown}},
  damageCase "MIETERSCHADEN-AUS-VERZUG" "Die konkret zugeordnete Beseitigungspflicht ist nach § 286 im Schadenzeitpunkt im Verzug und der Verzögerungsschaden ist belegt." defaultLoss,
  damageCase "MIETERSCHADEN-KEIN-VERZUGSSCHADEN" "Verzug mit der Beseitigung ist belegt. Gerade der Verzug verursachte diesen Schaden nicht." {defaultLoss with damage := {defaultLoss.damage with causedByDelayInElimination := .no}},
  damageCase "MIETERSCHADEN-VERZUGSAKTE-FREMD" "Die aufgerufene Verzugsakte betrifft eine fremde Pflicht. Der materielle Beseitigungsverzug bleibt offen." {
    defaultLoss with eliminationDelay := some ⟨laterDefect.ref,laterMatter.eliminatingObligation,70,
      .fromGeneralDefault {defaultProof with obligation := "Fremde Pflicht"}⟩ },
  damageCase "MIETERSCHADEN-GESONDERT-GESPERRT" "Der Schadenstatbestand wäre für sich einschlägig. Der Mieterschaden wird im geprüften Umfang durch unterlassungsbedingt vereitelte Abhilfe ausgeschlossen." {
    laterLoss with rights := oneNoticeBarr laterMatter .tenantDamages },
  selfCase "SELBSTBESEITIGUNG-NOTMASSNAHME" "Bestandserhaltende Sofortmaßnahme ohne Verzug. Mieter führt sie tatsächlich aus und trägt die erforderlichen Aufwendungen." prompt,
  selfCase "SELBSTBESEITIGUNG-VERZUG" "Konkreter Beseitigungsverzug besteht bei Einleitung der Selbstbeseitigung." remedyOnDefault,
  selfCase "SELBSTBESEITIGUNG-AUFWAND-OFFEN" "Dringliche Selbstbeseitigung ist zulässig. Der konkret notwendige Aufwand ist noch nicht belegt." {prompt with expenses := none},
  selfCase "SELBSTBESEITIGUNG-AUFWAND-NICHT-ERFORDERLICH" "Der bezeichnete Aufwand war für die an sich erlaubte Selbstbeseitigung tatsächlich nicht erforderlich." {prompt with expenses := some {cost with actuallyNecessaryForThisSelfRemedy := .no}},
  selfCase "SELBSTBESEITIGUNG-EIGENSTAENDIG-TROTZ-ANZEIGESPERRUNG" "Nichterfüllte Anzeige sperrt im gesondert erfassten Umfang den Mieterschadensersatz nach Abs. 1. Aufwendungsersatz nach Abs. 2 wird in eigener Prüfung gestützt." {
    remedyOnDefault with rights := oneNoticeBarr laterMatter .tenantDamages },
  clauseCase "ARG-LIST-BERUFUNG-GEWERBERAUM" "Bei Gewerberaum beruft sich die Vermieterin auf eine vereinbarte Beschränkung und hat gerade diesen Mangel bei der Vereinbarung arglistig verschwiegen." reliance,
  clauseCase "ARG-LIST-BERUFUNG-KEIN-VERSCHWEIGEN" "Rechtlich geprüftes arglistiges Verschweigen des Mangels ist für die konkrete Klauselfassung ausgeschlossen." {
    reliance with concealment := some (fraud reliance.subject (.whenAgreeingClause clause.ref) 43 .no) },
  clauseCase "ARG-LIST-BERUFUNG-FREMDE-FASSUNG" "Der vorgelegte Befund über arglistiges Verschweigen ist einer anderen Vereinbarungsfassung zugeordnet." {
    reliance with concealment := some (fraud reliance.subject (.whenAgreeingClause {clause.ref with version := "Fremde Fassung B"}) 43 .yes) },
  clauseCase "ARG-LIST-BERUFUNG-OFFEN" "Für die konkrete Klauselfassung ist arglistiges Verschweigen noch nicht festgestellt." {reliance with concealment := none},
  demo "MIETE-KENNTNIS-UND-ANZEIGE-GEPRUEFT" "Der gesetzliche Befreiungstatbestand aus § 536 trägt bei überprüfter Kenntnis und Anzeige." 85
    (reductionWithCheckedTenantRights reduction (unblocked laterMatter) laterMatter),
  demo "MIETE-WEGEN-ABHILFESPERRE-GESPERRT" "Der auf dieselbe Tauglichkeitseinbuße bezogene Mietbefreiungstatbestand unterliegt der Unterlassungssperre wegen vereitelter Abhilfe." 85
    (reductionWithCheckedTenantRights reduction (oneNoticeBarr laterMatter .rentRelief) laterMatter) ]

end Examples

def package : Package where
  id := "lease-defect-remedies-and-notice"
  title := "Mietmängel, Schadensersatz, Selbstbeseitigung und Anzeigen"
  cases := Examples.cases

end GermanLegalLean.BGB.LeaseDefectRemediesAndNotice
