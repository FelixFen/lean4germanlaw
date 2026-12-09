import GermanLegalLean.Statutes.BGB.AdultCarePowerOversight

namespace GermanLegalLean.BGB.AdultCareLibertyProtection

open AdultCareAppointment (CaseRef CaseEvent ExpressArea sameCase)
open AdultCarePowerOversight
open KinshipAndParentage (Event)

private def scopeId := "bgb.1831.1.1.liberty-placement-while-necessary"
private def selfRiskId := "bgb.1831.1.1.1.danger-to-self"
private def treatmentId := "bgb.1831.1.1.2.necessary-medical-measure"
private def approvalId := "bgb.1831.2.1.judicial-approval"
private def emergencyId := "bgb.1831.2.2.urgent-approval-and-follow-up"
private def endId := "bgb.1831.3.1.end-on-loss-of-conditions"
private def reportId := "bgb.1831.3.2.prompt-notice-of-ending"
private def institutionId := "bgb.1831.4.1.corresponding-institutional-measures"
private def proxyId := "bgb.1831.5.1.corresponding-proxy-powers"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def before (source label : String) (a b : Option Tick) (strict : Bool := true) : Guard :=
  match a, b with
  | some x, some y =>
    if strict && x == y then gap source (label ++ " · Reihenfolge an derselben Zeitmarke")
    else .check label (if strict then x < y else x ≤ y)
  | _, _ => gap source label

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"adult-care-liberty-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

inductive Kind where
  | placement | institutionalRestriction | transferForHospitalization
  deriving BEq, Repr

def Kind.assignedArea : Kind → ExpressArea
  | .placement | .transferForHospitalization => .confinement
  | .institutionalRestriction => .libertyRestrictingMeasure

def Kind.form : Kind → Form.Decision
  | .placement => .accommodation1831
  | .institutionalRestriction => .consentToRestriction1831
  | .transferForHospitalization => .placementUnder1832Four

structure MeasureRef where
  docket : String
  person : String
  measure : String
  episode : String
  kind : Kind
  deriving BEq, Repr

def MeasureRef.context (f : MeasureRef) (asOf : Tick) : CaseRef := ⟨f.docket, f.person, asOf⟩

def MeasureRef.identified (f : MeasureRef) : Guard := .all [(f.context 0).identified,
  .check "Konkrete Maßnahme und eigenständiger Verlauf sind bezeichnet" (!f.measure.isEmpty && !f.episode.isEmpty)]

structure AssessmentKey where
  reference : MeasureRef
  atTime : Tick
  deriving BEq, Repr

def AssessmentKey.context (f : AssessmentKey) : CaseRef := f.reference.context f.atTime

inductive Authorization where
  | carer (historicalOffice : AdultCareAppointment.Scope.Facts)
  | proxy (scopedWriting : Form.Review)
  | unknown | disputed
  deriving Repr

def Authorization.holder : Authorization → Option String
  | .carer office => some office.order.holder
  | .proxy power => some power.power.proxy
  | _ => none

def Authorization.qualifies (f : Authorization) (key : AssessmentKey) : Guard :=
  match f with
  | .carer office =>
    if office.order.context != key.context then gap scopeId "Ausdrückliche gerichtliche Bestellung betrifft Person und Stichtag dieser Entscheidung"
    else office.explicitAuthority key.reference.kind.assignedArea
  | .proxy review =>
    if review.power.context != key.context || review.measure != key.reference.measure then
      gap proxyId "Schriftlicher Vollmachtsbefund betrifft diese Person, Maßnahme und diesen Stichtag"
    else .all [.check "Vollmacht erfasst genau die bezeichnete gesetzliche Entscheidungsart"
        (review.exactDecision == key.reference.kind.form), review.formAndScopeSatisfied]
  | .unknown => gap scopeId "Zuständige Person und Umfang ihrer konkreten Entscheidungsbefugnis sind bestimmt"
  | .disputed => fact scopeId "Zuständigkeit für die bezeichnete Maßnahme ist streitig" .disputed

inductive Institution where
  | hospital | careHome | otherInstitution | outside | unknown | disputed
  deriving Repr

def Institution.qualifies (f : Institution) : Guard := fact institutionId
  "Betreuter hält sich in einem Krankenhaus, Heim oder einer sonstigen Einrichtung auf"
  (match f with
   | .hospital | .careHome | .otherInstitution => .yes
   | .outside => .no | .unknown => .unknown | .disputed => .disputed)

inductive RestrictionClass where
  | device | medication | other | unknown | disputed
  deriving Repr

def RestrictionClass.qualifies (f : RestrictionClass) : Guard := fact institutionId
  "Die rechtlich bezeichnete Vorrichtung, Medikation oder andere Maßnahme ist bestimmt"
  (match f with | .device | .medication | .other => .yes | .unknown => .unknown | .disputed => .disputed)

structure MeasureScope where
  key : AssessmentKey
  authority : Authorization
  actuallyDeprivesLiberty : Evidence := .unknown
  classificationUnderCurrentText : Evidence := .unknown
  institution : Institution := .unknown
  restrictionClass : RestrictionClass := .unknown
  prolonged : Evidence := .unknown
  regular : Evidence := .unknown
  deriving Repr

def MeasureScope.institutional (f : MeasureScope) : Guard := .all [
  .check "Geprüfte Maßnahme fällt in den Anwendungsweg nach Absatz 4" (f.key.reference.kind == .institutionalRestriction),
  f.institution.qualifies, f.restrictionClass.qualifies,
  .any [fact institutionId "Die Maßnahme ist als länger dauernd rechtlich eingeordnet" f.prolonged,
    fact institutionId "Die Maßnahme ist als regelmäßig wiederkehrend rechtlich eingeordnet" f.regular]]

def MeasureScope.applies (f : MeasureScope) : Guard := .all [f.key.reference.identified,
  f.authority.qualifies f.key,
  fact scopeId "Der beschriebene Vorgang ist rechtlich als Freiheitsentziehung eingeordnet" f.actuallyDeprivesLiberty,
  fact scopeId "Die im Fall geprüfte Fassung gilt für diese Maßnahme und den bezeichneten Zeitpunkt" f.classificationUnderCurrentText,
  match f.key.reference.kind with
  | .placement => .top
  | .institutionalRestriction => f.institutional
  | .transferForHospitalization => .bottom]

structure SelfRisk where
  key : AssessmentKey
  dangerOfSelfCausedDeath : Evidence := .unknown
  dangerOfSelfCausedSubstantialHealthDamage : Evidence := .unknown
  resultingFromStatutoryCondition : Evidence := .unknown
  deriving Repr

def SelfRisk.qualifies (f : SelfRisk) (key : AssessmentKey) : Guard :=
  if f.key != key then gap selfRiskId "Gefahrenbefund ist genau diesem Vorgang und Beurteilungszeitpunkt zugeordnet"
  else .all [fact selfRiskId "Gefahr für die betroffene Person beruht auf einer gesetzlich bezeichneten Krankheit oder Behinderung"
      f.resultingFromStatutoryCondition,
    .any [fact selfRiskId "Gefahr einer Selbsttötung ist im rechtlich geprüften Sinn belegt" f.dangerOfSelfCausedDeath,
      fact selfRiskId "Gefahr eines selbst verursachten erheblichen gesundheitlichen Schadens ist rechtlich belegt"
        f.dangerOfSelfCausedSubstantialHealthDamage]]

structure TreatmentGround where
  key : AssessmentKey
  threatenedSubstantialHealthDamage : Evidence := .unknown
  concreteMeasureNeededToAvert : Evidence := .unknown
  noFeasibleImplementationWithoutPlacement : Evidence := .unknown
  cannotRecognizeNecessity : Evidence := .unknown
  cannotActOnRecognition : Evidence := .unknown
  inabilityCausedByStatutoryCondition : Evidence := .unknown
  deriving Repr

def TreatmentGround.qualifies (f : TreatmentGround) (key : AssessmentKey) : Guard :=
  if f.key != key then gap treatmentId "Behandlungsbezogener Rechtsbefund betrifft genau diese Maßnahme und diesen Zeitpunkt"
  else .all [fact treatmentId "Der betroffenen Person droht erheblicher gesundheitlicher Schaden" f.threatenedSubstantialHealthDamage,
    fact treatmentId "Die rechtlich einschlägige medizinische Maßnahme ist zur Abwendung dieses Schadens notwendig"
      f.concreteMeasureNeededToAvert,
    fact treatmentId "Die bezeichnete Maßnahme kann ohne die geprüfte Unterbringung oder entsprechende Freiheitsentziehung nicht stattfinden"
      f.noFeasibleImplementationWithoutPlacement,
    fact treatmentId "Erhebliche Einschränkung beruht gerade auf einer gesetzlich bezeichneten Krankheit oder Behinderung"
      f.inabilityCausedByStatutoryCondition,
    .any [fact treatmentId "Betreuter kann die Notwendigkeit der Unterbringung für die Maßnahme nicht erkennen" f.cannotRecognizeNecessity,
      fact treatmentId "Betreuter kann in der konkreten Angelegenheit nicht nach dieser Einsicht handeln" f.cannotActOnRecognition]]

structure SubstantiveReview where
  scope : MeasureScope
  necessaryForSpecifiedProtectivePurpose : Evidence := .unknown
  selfRisk : SelfRisk
  treatmentGround : TreatmentGround
  deriving Repr

def SubstantiveReview.necessary (f : SubstantiveReview) : Guard := .all [f.scope.applies,
  fact scopeId "Genau diese Freiheitsentziehung bleibt im bewerteten Zeitpunkt zur Erreichung des Schutzzwecks erforderlich"
    f.necessaryForSpecifiedProtectivePurpose]

def SubstantiveReview.selfRoute (f : SubstantiveReview) : Guard :=
  .all [f.necessary, f.selfRisk.qualifies f.scope.key]

def SubstantiveReview.treatmentRoute (f : SubstantiveReview) : Guard :=
  .all [f.necessary, f.treatmentGround.qualifies f.scope.key]

def SubstantiveReview.substantive (f : SubstantiveReview) : Guard := .any [f.selfRoute, f.treatmentRoute]

inductive CourtEffect where
  | finality (finalOrder : CaseEvent)
  | immediate (ordered : Evidence) (timeRecorded : Evidence) (qualifiedRecipient : String) (effectEvent : CaseEvent)
      (recipientAndProcedureQualified : Evidence)
  | unknown | disputed
  deriving Repr

structure Approval where
  reference : MeasureRef
  court : String
  id : String
  issued : CaseEvent := {}
  exactMeasureApproved : Evidence := .unknown
  effect : CourtEffect := .unknown
  bindingUntil : Option Tick := none
  terminalBoundaryLegallyDetermined : Evidence := .unknown
  remainedOperativeAtAssessment : Evidence := .unknown
  deriving Repr

def Approval.issuedFor (a : Approval) (key : AssessmentKey) : Guard :=
  if a.reference != key.reference then gap approvalId "Gerichtliche Genehmigung betrifft genau diese Maßnahme und diesen Verlauf"
  else .all [a.issued.forSubject key.context a.court a.id approvalId "Der zugeordnete Genehmigungsbeschluss wurde erlassen" key.atTime,
    fact approvalId "Der Inhalt der Beschlussformel genehmigt diese konkrete Maßnahme" a.exactMeasureApproved]

def Approval.effectEvent (a : Approval) : Option CaseEvent :=
  match a.effect with | .finality e | .immediate _ _ _ e _ => some e | _ => none

def Approval.procedurallyEffective (a : Approval) (key : AssessmentKey) : Guard :=
  let established := fun (e : CaseEvent) => .all [
    e.forSubject key.context a.court a.id approvalId "Rechtlich maßgebliches Wirksamkeitsereignis dieses Beschlusses ist belegt" key.atTime,
    before approvalId "Wirksamkeitsereignis liegt bei oder nach Erlass desselben Beschlusses" a.issued.event.time e.event.time false]
  .all [a.issuedFor key,
    match a.effect with
    | .finality e => established e
    | .immediate ordered _ recipient e legal => .all [established e, e.forRecipient recipient approvalId,
      fact approvalId "Sofortige Wirksamkeit dieses Beschlusses ist angeordnet" ordered,
      fact approvalId "Bekanntgabe, Mitteilung oder Übergabe erfolgte an genau den verfahrensrechtlich zulässigen Empfänger" legal]
    | .unknown => gap approvalId "Rechtskraft oder rechtlich wirksame sofortige Anordnung ist belegt"
    | .disputed => fact approvalId "Wirksamkeitsweg des Beschlusses ist streitig" .disputed]

def Approval.immediateRecordingOwed (a : Approval) (key : AssessmentKey) : Guard :=
  match a.effect with
  | .immediate .. => a.procedurallyEffective key
  | .finality _ => .bottom
  | .unknown => gap approvalId "Sofortige Wirksamkeit dieses Beschlusses ist festgestellt"
  | .disputed => fact approvalId "Wirkungspfad dieses Beschlusses ist streitig" .disputed

def Approval.immediateTimeRecorded (a : Approval) (key : AssessmentKey) : Guard :=
  .all [a.immediateRecordingOwed key,
    match a.effect with
    | .immediate _ correctTimeRecord _ _ _ => fact approvalId
        "Der rechtlich bestimmte Zeitpunkt der Sofortwirkung ist auf genau diesem Beschluss zutreffend vermerkt"
        correctTimeRecord
    | _ => .bottom]

def Approval.current (a : Approval) (key : AssessmentKey) : Guard := .all [a.procedurallyEffective key,
  fact approvalId "Der wirksame Beschluss bestand für genau diese Maßnahme im Bewertungszeitpunkt fort" a.remainedOperativeAtAssessment,
  match a.bindingUntil with
  | some boundary => .all [fact approvalId "Die erste Zeitmarke nach dem rechtlich bestimmten Genehmigungsende ist festgestellt"
        a.terminalBoundaryLegallyDetermined,
      before approvalId "Das vorgegebene Genehmigungsende liegt nach dem Wirksamkeitsereignis"
        (a.effectEvent.bind (·.event.time)) (some boundary),
      .check "Rechtlich bestimmtes Genehmigungsende ist beim Bewertungszeitpunkt noch nicht erreicht" (key.atTime < boundary)]
  | none => gap approvalId "Zeitliche Geltungsgrenze der Genehmigung ist bestimmt"]

inductive ApprovalDossier where
  | recorded (approval : Approval) (completeForThisMeasure : Evidence)
  | reviewedAbsent (complete : Evidence)
  | unknown | disputed
  deriving Repr

def ApprovalDossier.current (f : ApprovalDossier) (key : AssessmentKey) : Guard :=
  match f with
  | .recorded a complete =>
    if a.reference != key.reference then gap approvalId "Gerichtliche Genehmigung betrifft genau diese Maßnahme und diesen Verlauf"
    else
      let current := a.current key
      if current.established || complete == .yes then current
      else .any [current, fact approvalId "Weitere maßgebliche Beschlüsse dieser Maßnahme sind geprüft"
          (if complete == .disputed then .disputed else .unknown)]
  | .reviewedAbsent .yes => fact approvalId "Zum Bewertungszeitpunkt liegt keine wirksame Genehmigung für diese Maßnahme vor" .no
  | .reviewedAbsent .disputed | .disputed => fact approvalId "Wirksame Genehmigung ist streitig" .disputed
  | _ => gap approvalId "Wirksame Genehmigung genau dieser Maßnahme ist aufgeklärt"

structure Review where
  substantive : SubstantiveReview
  approval : ApprovalDossier := .unknown
  specificallyDangerousToDelay : Evidence := .unknown
  deriving Repr

def Review.key (f : Review) : AssessmentKey := f.substantive.scope.key

def Review.permissionWithOrder (f : Review) : Guard := .all [f.substantive.substantive, f.approval.current f.key]

def Review.emergencyAtStart (f : Review) : Guard := .all [f.substantive.substantive, .deny (f.approval.current f.key),
  fact emergencyId "Bei diesem zeitlich bestimmten Beginn ist mit dem Aufschub Gefahr verbunden" f.specificallyDangerousToDelay]

def Review.permissionAtStart (f : Review) : Guard := .any [f.permissionWithOrder, f.emergencyAtStart]

def Review.findings (f : Review) : List (Branch String) :=
  let subject := f.key.reference.measure
  let proxy := match f.substantive.scope.authority with | .proxy _ => [proxyId] | _ => []
  let institutional := if f.key.reference.kind == .institutionalRestriction then [institutionId] else []
  let results := [branch subject "self-danger-route" ([scopeId, selfRiskId] ++ institutional ++ proxy)
    "Die Freiheitsentziehung ist im Prüfzeitpunkt wegen der gesetzlich bezeichneten Selbstgefährdung materiell erforderlich."
    f.substantive.selfRoute,
   branch subject "treatment-route" ([scopeId, treatmentId] ++ institutional ++ proxy)
    "Die Freiheitsentziehung ist im Prüfzeitpunkt wegen der rechtlich eingeordneten notwendigen medizinischen Maßnahme materiell erforderlich."
    f.substantive.treatmentRoute,
   branch subject "requires-judicial-approval" ([approvalId] ++ institutional ++ proxy)
    "Die konkrete Maßnahme fällt in den Anwendungsbereich des gerichtlichen Genehmigungserfordernisses."
    f.substantive.scope.applies,
   branch subject "permission-under-operative-order" ([approvalId] ++ institutional ++ proxy)
    "Materielle Voraussetzungen und wirksame gerichtliche Genehmigung für den Prüfzeitpunkt sind belegt."
    f.permissionWithOrder,
   branch subject "dangerous-to-delay" ([emergencyId] ++ institutional ++ proxy)
    "Im materiell geprüften Fall greift die eng begrenzte gesetzliche Ausnahme bei Gefahr durch Aufschub."
    f.emergencyAtStart]
  results ++ (match f.approval with
    | .recorded a _ =>
      match a.effect with
      | .immediate .. => [branch subject "immediate-time-recording-owed" ([approvalId] ++ institutional ++ proxy)
          "Der Zeitpunkt der eingetretenen Sofortwirksamkeit ist auf diesem Beschluss zu vermerken."
          (a.immediateRecordingOwed f.key) (a.effectEvent.bind (·.event.time)),
        branch subject "immediate-time-record-confirmed" ([approvalId] ++ institutional ++ proxy)
          "Ein zutreffender Vermerk zu genau diesem sofort wirksamen Beschluss ist belegt."
          (a.immediateTimeRecorded f.key)]
      | _ => []
    | _ => [])

structure Episode where
  startReview : Review
  currentReview : Review
  court : String
  actuallyBegun : CaseEvent := {}
  ended : CaseEvent := {}
  noEndThroughAssessment : Evidence := .unknown
  continuedEmergencyQualified : Evidence := .unknown
  followUpApplication : CaseEvent := {}
  applicationWithoutCulpableDelay : Evidence := .unknown
  endingNotice : CaseEvent := {}
  authorityAtNotice : Option Authorization := none
  noticeWithoutCulpableDelay : Evidence := .unknown
  deriving Repr

def Episode.continuesSameMeasure (f : Episode) : Guard := .all [
  .check "Zeitvergleich betrifft genau dieselbe Maßnahme und denselben Verlauf" (f.startReview.key.reference == f.currentReview.key.reference),
  .check "Bezeichneter Beginn liegt vor oder bei der aktuellen Bewertung" (f.startReview.key.atTime ≤ f.currentReview.key.atTime)]

def Episode.begun (f : Episode) : Guard := .all [f.continuesSameMeasure,
  match f.startReview.substantive.scope.authority.holder with
  | some actor => .all [f.actuallyBegun.forSubject f.currentReview.key.context actor f.currentReview.key.reference.episode scopeId
      "Beginn genau dieser Maßnahme durch die damals zugeordnete Person ist belegt" f.currentReview.key.atTime,
    .check "Rechtliche Prüfung des Beginns gehört genau zum dokumentierten Anfangszeitpunkt"
      (f.actuallyBegun.event.time == some f.startReview.key.atTime)]
  | none => gap scopeId "Damals zuständiger Betreuer oder Bevollmächtigter ist bestimmt"]

def Episode.followUpOwed (f : Episode) : Guard := .all [f.begun, f.startReview.emergencyAtStart]

def Episode.promptFollowUp (f : Episode) : Guard := .all [f.followUpOwed,
  match f.startReview.substantive.scope.authority.holder with
  | some actor => .all [f.followUpApplication.forSubject f.currentReview.key.context actor f.currentReview.key.reference.episode emergencyId
      "Nachholung der Genehmigung ist für die konkrete Maßnahme gerichtlich veranlasst" f.currentReview.key.atTime,
    f.followUpApplication.forRecipient f.court emergencyId,
    before emergencyId "Nachholungsbemühung liegt frühestens beim Beginn in der akuten Lage"
      f.actuallyBegun.event.time f.followUpApplication.event.time false,
    fact emergencyId "Nachholung wurde für genau diese Lage rechtlich unverzüglich veranlasst" f.applicationWithoutCulpableDelay]
  | none => gap emergencyId "Zur Nachholung verpflichtete Person ist bekannt"]

def Episode.followedByEffectiveApproval (f : Episode) : Guard := .all [f.followUpOwed,
  match f.currentReview.approval with
  | .recorded a _ => .all [a.current f.currentReview.key,
    before emergencyId "Nachgeholte Genehmigung wird nach dem Beginn wirksam"
      f.actuallyBegun.event.time (a.effectEvent.bind (·.event.time))]
  | .reviewedAbsent .yes => .bottom
  | .reviewedAbsent .disputed | .disputed => fact emergencyId "Nachgeholte Genehmigung ist streitig" .disputed
  | _ => gap emergencyId "Nachgeholte Genehmigung ist für die konkrete Maßnahme belegt"]

def Episode.currentPermission (f : Episode) : Guard := .any [f.currentReview.permissionWithOrder,
  .all [f.startReview.emergencyAtStart, f.currentReview.emergencyAtStart,
    fact emergencyId "Die vorläufige Ausnahme bleibt trotz laufender Nachholung beim konkreten Verlauf rechtlich anwendbar"
      f.continuedEmergencyQualified]]

def Episode.endOwed (f : Episode) : Guard := .all [f.begun, f.startReview.permissionAtStart,
  f.currentReview.substantive.scope.applies,
  fact endId "Keine frühere Beendigung des konkreten Verlaufs bis zum gegenwärtigen Prüfstand" f.noEndThroughAssessment,
  .deny f.currentPermission]

def Episode.endedInFact (f : Episode) : Guard := .all [f.begun,
  f.ended.forSubject f.currentReview.key.context f.ended.actor f.currentReview.key.reference.episode reportId
    "Die konkrete Maßnahme wurde tatsächlich beendet" f.currentReview.key.atTime,
  before reportId "Beendigung liegt nach Beginn desselben Verlaufs" f.actuallyBegun.event.time f.ended.event.time]

def Episode.noticeOwed (f : Episode) : Guard := .all [f.endedInFact, f.startReview.substantive.scope.applies]

def Episode.promptNotice (f : Episode) : Guard := .all [f.noticeOwed,
  match f.authorityAtNotice, f.endingNotice.event.time with
  | some authority, some atTime => .all [authority.qualifies ⟨f.currentReview.key.reference, atTime⟩,
    .check "Anzeige wurde beim bezeichneten Vorgang durch die genau zuständige Person erklärt"
      (authority.holder == some f.endingNotice.actor),
    f.endingNotice.forSubject f.currentReview.key.context f.endingNotice.actor f.currentReview.key.reference.episode reportId
      "Die zuständige Vertretung hat die konkrete Beendigung dem Gericht angezeigt" f.currentReview.key.atTime,
    f.endingNotice.forRecipient f.court reportId,
    before reportId "Anzeige liegt bei oder nach tatsächlicher Beendigung" f.ended.event.time f.endingNotice.event.time false,
    fact reportId "Die Anzeige dieser Beendigung ist rechtlich unverzüglich" f.noticeWithoutCulpableDelay]
  | _, _ => gap reportId "Für die Anzeige zuständige Person ist bestimmt"]

def Episode.findings (f : Episode) : List (Branch String) :=
  let subject := f.currentReview.key.reference.episode
  [branch subject "approval-follow-up-owed" [emergencyId]
    "Nach Beginn bei Gefahr durch Aufschub ist die Genehmigung unverzüglich nachzuholen."
    f.followUpOwed f.actuallyBegun.event.time,
   branch subject "prompt-approval-follow-up" [emergencyId]
    "Die Nachholung genau für diese Maßnahme wurde rechtlich unverzüglich veranlasst."
    f.promptFollowUp f.followUpApplication.event.time,
   branch subject "effective-approval-after-urgent-start" [emergencyId]
    "Gerichtliche Genehmigung für denselben Verlauf wurde nach Beginn der dringlichen Maßnahme wirksam."
    f.followedByEffectiveApproval,
   branch subject "end-when-conditions-cease" [endId]
    "Die belegt begonnene Maßnahme ist wegen Wegfalls der Voraussetzungen zu beenden."
    f.endOwed,
   branch subject "ending-notice-owed" [reportId]
    "Die konkret beendete Maßnahme ist dem Betreuungsgericht unverzüglich anzuzeigen."
    f.noticeOwed f.ended.event.time,
   branch subject "prompt-ending-notice-established" [reportId]
    "Rechtzeitige gerichtliche Anzeige der konkreten Beendigung ist belegt."
    f.promptNotice f.endingNotice.event.time]

namespace Examples

private def atReview : Tick := 116
private def placement : MeasureRef := ⟨"Betreuungsakte L22", "Mila", "Maßnahme L2", "Verlauf D2", .placement⟩
private def institution : MeasureRef := { placement with measure := "Maßnahme M6", episode := "Verlauf D6", kind := .institutionalRestriction }
private def carer := "Aki"
private def court := "Betreuungsgericht H"
private def event (ref : MeasureRef) (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ref.docket, ref.person, id, actor, recipient, subject, Event.known time, .yes⟩
private def carerAt (key : AssessmentKey) (holder : String := carer)
    (assignment : Option ExpressArea := none) (firstNotice : Tick := 30) : Authorization :=
  let reference := "BESTELLUNG A7"
  let order : AdultCareAppointment.CourtOrder := {
    context := key.context, court := court, reference := reference, holder := holder,
    issued := event key.reference "ERLASS A7" court "Akte" reference 25,
    appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event key.reference "BEKANNTGABE A7" court holder reference firstNotice) }
  .carer {
    order := order,
    assignments := [⟨.express (assignment.getD key.reference.kind.assignedArea), .yes, .yes⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨key.reference.context 25, court, reference, order.issued.eventId, some 49, .yes⟩,
    stillOperativeInThisCase := .yes }
private def proxyAt (key : AssessmentKey) (decision : Form.Decision) (written : Evidence := .yes) : Authorization :=
  let power : Power := ⟨key.context, "Bea", "VOLLMACHT V3",
    event key.reference "ERTEILUNG V3" key.reference.person "Bea" "VOLLMACHT V3" 30, .yes⟩
  .proxy ⟨power, decision, key.reference.measure, .yes, some ⟨power, written, [decision], .yes⟩⟩
private def substantive (ref : MeasureRef) (atTime : Tick) : SubstantiveReview :=
  let key : AssessmentKey := ⟨ref, atTime⟩
  let selected : MeasureScope := ⟨key, carerAt key, .yes, .yes, .careHome, .other, .no, .yes⟩
  ⟨selected, .yes, ⟨key, .yes, .no, .yes⟩, ⟨key, .no, .no, .no, .no, .no, .no⟩⟩
private def onlyMedical : SubstantiveReview :=
  let f := substantive placement atReview
  { f with
    selfRisk := ⟨f.scope.key, .no, .no, .no⟩,
    treatmentGround := ⟨f.scope.key, .yes, .yes, .yes, .no, .yes, .yes⟩ }
private def noTreatmentCause : SubstantiveReview := { onlyMedical with treatmentGround := {
  onlyMedical.treatmentGround with inabilityCausedByStatutoryCondition := .no } }
private def medicalWithoutPlacement : SubstantiveReview := { onlyMedical with treatmentGround := {
  onlyMedical.treatmentGround with noFeasibleImplementationWithoutPlacement := .no } }
private def approval (ref : MeasureRef) : Approval := ⟨ref, court, "GENEHMIGUNG G4",
  event ref "ERLASS G4" court "Akte" "GENEHMIGUNG G4" 70, .yes,
  .finality (event ref "RECHTSKRAFT G4" court "Akte" "GENEHMIGUNG G4" 87), some 130, .yes, .yes⟩
private def immediate (timeRecorded : Evidence := .yes) : Approval := { approval placement with
  effect := .immediate .yes timeRecorded carer (event placement "SOFORTWIRKUNG G4" court carer "GENEHMIGUNG G4" 75) .yes }
private def ordinary : Review := ⟨substantive placement atReview, .recorded (approval placement) .yes, .no⟩
private def futureApproval : Review := ⟨substantive placement 77, .recorded (approval placement) .yes, .no⟩
private def faultyApproval : Review := { ordinary with approval := .recorded { approval placement with
  effect := .finality (event placement "RECHTSKRAFT G4" court "Akte" "GENEHMIGUNG G4" 66) } .yes }
private def urgent : Review := ⟨substantive placement 53, .reviewedAbsent .yes, .yes⟩
private def ceased : Review := { ordinary with substantive := { ordinary.substantive with necessaryForSpecifiedProtectivePurpose := .no } }
private def urgentEpisode : Episode := {
  startReview := urgent, currentReview := ordinary, court := court,
  actuallyBegun := event placement "BEGINN D2" carer "Akte" placement.episode 53,
  noEndThroughAssessment := .yes,
  followUpApplication := event placement "NACHHOLUNG N4" carer court placement.episode 57,
  applicationWithoutCulpableDelay := .yes }
private def ended : Episode := { urgentEpisode with
  currentReview := { ceased with substantive := { ceased.substantive with scope := { ceased.substantive.scope with actuallyDeprivesLiberty := .no } } },
  noEndThroughAssessment := .no,
  ended := event placement "ENDE D2" carer "Akte" placement.episode 102,
  endingNotice := event placement "ANZEIGE A32" carer court placement.episode 108,
  authorityAtNotice := some (carerAt ⟨placement, 108⟩), noticeWithoutCulpableDelay := .yes }
private def noEstablishedProlongation : Episode := { urgentEpisode with
  currentReview := { ordinary with approval := .reviewedAbsent .yes, specificallyDangerousToDelay := .yes },
  continuedEmergencyQualified := .unknown }
private def regularInstitution : Review := ⟨substantive institution atReview, .recorded (approval institution) .yes, .no⟩
private def oneOffInstitution : Review := { regularInstitution with substantive := { regularInstitution.substantive with
  scope := { regularInstitution.substantive.scope with regular := .no } } }
private def outsideInstitution : Review := { regularInstitution with substantive := { regularInstitution.substantive with
  scope := { regularInstitution.substantive.scope with institution := .outside } } }
private def wrongCourtArea : Review := { regularInstitution with substantive := { regularInstitution.substantive with
  scope := { regularInstitution.substantive.scope with authority := carerAt regularInstitution.key carer (some .confinement) } } }
private def asProxy (f : Review) (kind : Form.Decision) (written : Evidence := .yes) : Review := {
  f with substantive := { f.substantive with scope := { f.substantive.scope with authority := proxyAt f.key kind written } } }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem danger_and_treatment_supply_independent_statutory_routes :
  yes ordinary.substantive.selfRoute ∧ no ordinary.substantive.treatmentRoute ∧
  no onlyMedical.selfRoute ∧ yes onlyMedical.treatmentRoute ∧
  no noTreatmentCause.substantive ∧ no medicalWithoutPlacement.substantive ∧
  no ({ ordinary.substantive with selfRisk := { ordinary.substantive.selfRisk with
    resultingFromStatutoryCondition := .no } } : SubstantiveReview).substantive ∧
  openBy ({ ordinary.substantive with selfRisk := onlyMedical.selfRisk, treatmentGround := {
    onlyMedical.treatmentGround with noFeasibleImplementationWithoutPlacement := .unknown } } : SubstantiveReview).substantive := by decide

theorem independent_court_effect_and_the_urgent_followup_are_time_bound :
  yes ordinary.permissionWithOrder ∧ no futureApproval.permissionWithOrder ∧ no faultyApproval.permissionWithOrder ∧
  yes (immediate.current ⟨placement, 78⟩) ∧ no (immediate.current ⟨placement, 74⟩) ∧
  yes urgent.emergencyAtStart ∧ yes urgentEpisode.followUpOwed ∧ yes urgentEpisode.promptFollowUp ∧
  yes urgentEpisode.followedByEffectiveApproval ∧
  no ({ ordinary with approval := .recorded (approval placement) .yes, specificallyDangerousToDelay := .yes } : Review).emergencyAtStart ∧
  openBy ({ urgent with approval := .recorded (approval institution) .yes } : Review).emergencyAtStart := by decide

theorem immediate_effect_and_recording_its_time_are_separate :
  yes ((immediate .no).current ⟨placement, 78⟩) ∧
  yes ((immediate .no).immediateRecordingOwed ⟨placement, 78⟩) ∧
  no ((immediate .no).immediateTimeRecorded ⟨placement, 78⟩) ∧
  openBy ((immediate .unknown).immediateTimeRecorded ⟨placement, 78⟩) ∧
  yes ((immediate .yes).immediateTimeRecorded ⟨placement, 78⟩) := by decide

theorem loss_of_conditions_and_notification_do_not_share_one_status :
  yes ({ urgentEpisode with currentReview := ceased } : Episode).endOwed ∧
  no urgentEpisode.endOwed ∧ openBy noEstablishedProlongation.endOwed ∧
  yes ended.noticeOwed ∧ yes ended.promptNotice ∧ no ended.endOwed ∧
  openBy ({ ended with authorityAtNotice := none } : Episode).promptNotice ∧
  no ({ ended with endingNotice := { ended.endingNotice with recipient := "Fremdes Gericht" } } : Episode).promptNotice := by decide

theorem confined_and_institutional_routes_require_their_own_assigned_power :
  yes regularInstitution.permissionWithOrder ∧ no oneOffInstitution.permissionWithOrder ∧
  no outsideInstitution.permissionWithOrder ∧ no wrongCourtArea.permissionWithOrder ∧
  yes (asProxy regularInstitution .consentToRestriction1831).permissionWithOrder ∧
  no (asProxy regularInstitution .accommodation1831).permissionWithOrder ∧
  no (asProxy regularInstitution .consentToRestriction1831 .no).permissionWithOrder := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"FREIHEITSSCHUTZ-" ++ id, description, findings, some atReview, [], []⟩

private def rowAt (id description : String) (r : Review) : PackageCase :=
  ⟨"FREIHEITSSCHUTZ-" ++ id, description, r.findings, some r.key.atTime, [], []⟩

def cases : List PackageCase := [
  rowAt "SELF-RISK-CURRENT-COURT-APPROVAL" "Die gesetzlich eingeordnete Selbstgefährdung und das Fortbestehen der Schutzvoraussetzungen sind belegt. Der genau zugeordnete Gerichtsbeschluss ist wirksam und gilt fort." ordinary,
  rowAt "MEDICAL-GROUND-WITH-FESTSTELLUNGEN" "Das vorgegebene Behandlungserfordernis ist mit dem erheblichen Schadensrisiko verknüpft. Eine Durchführung ohne die konkrete Maßnahme ist ausgeschlossen."
    { ordinary with substantive := onlyMedical },
  rowAt "IMPAIRMENT-WITHOUT-STATUTORY-CAUSE" "Der Befund einer fehlenden Fähigkeit, nach der Einsicht zu handeln, ist vorhanden. Eine gesetzlich bestimmte Ursache ist verneint."
    { ordinary with substantive := noTreatmentCause },
  rowAt "PROTECTIVE-MEASURE-CAN-TAKE-PLACE-WITHOUT-PLACEMENT" "Die rechtlich bezeichnete Behandlung kann nach dem Fallbefund ohne die Unterbringung stattfinden."
    { ordinary with substantive := medicalWithoutPlacement },
  rowAt "APPROVAL-STILL-FUTURE" "Der gerichtliche Beschluss wurde erlassen. Das für seinen Wirksamkeitsweg maßgebliche Ereignis liegt für diesen Stichtag in der Zukunft." futureApproval,
  rowAt "IMMEDIATE-OPERATIVE-APPROVAL" "Die verfahrensrechtlich qualifizierte sofortige Wirksamkeit ist angeordnet und beim tatsächlichen Bekanntgabeereignis t75 vermerkt."
    { ordinary with approval := .recorded immediate .yes },
  rowAt "IMMEDIATE-OPERATIVE-WITH-REQUIRED-NOTATION-MISSING" "Die Sofortanordnung ist bei t75 wirksam bekannt gegeben. Der Zeitpunkt ist auf dem Beschluss nachweislich noch nicht vermerkt."
    { ordinary with approval := .recorded (immediate .no) .yes },
  rowAt "URGENT-START" "Im Zeitpunkt des Beginns bei t53 ist der Aufschub konkret gefährlich. Eine wirksame gerichtliche Genehmigung liegt zu diesem Zeitpunkt nachweislich noch nicht vor." urgent,
  row "PROMPT-APPLICATION-AND-LATER-OPERATIVE-ORDER" "Die Maßnahme begann t53 bei Gefahr durch Aufschub. Die Nachholung wurde bei t57 unverzüglich veranlasst. Bei t87 wurde die spätere Genehmigung wirksam."
    urgentEpisode.findings,
  row "CONTINUED-PROVISIONAL-PROTECTION-OPEN" "Der Beginn ohne Genehmigung war qualifiziert dringlich. Die verfahrensrechtlich zulässige Dauer der vorläufigen Ausnahme am späteren Bewertungszeitpunkt ist offen."
    noEstablishedProlongation.findings,
  row "CONDITIONS-CEASED" "Die Maßnahme besteht tatsächlich fort. Ihre Erforderlichkeit ist zwischenzeitlich rechtlich entfallen."
    ({ urgentEpisode with currentReview := ceased } : Episode).findings,
  row "ACTUAL-ENDING-AND-PROMPT-NOTICE" "Beendigung bei t102 und unverzügliche Anzeige an dasselbe Gericht bei t108 sind getrennt dokumentiert."
    ended.findings,
  row "ENDING-NOTICE-SENT-TO-OTHER-COURT" "Die Maßnahme endete bei t102. Das dokumentierte Schreiben betraf denselben Verlauf, ging aber an ein fremdes Gericht."
    ({ ended with endingNotice := { ended.endingNotice with recipient := "Fremdes Gericht" } } : Episode).findings,
  rowAt "REGULAR-RESTRICTION-IN-AN-INSTITUTION" "Die konkret eingeordnete freiheitsentziehende Maßnahme ist regelmäßig und betrifft eine Einrichtung. Die ausdrückliche gerichtliche Aufgabenzuordnung ist belegt." regularInstitution,
  rowAt "SINGLE-BRIEF-RESTRICTION" "Eine einmalige und rechtlich nicht länger dauernde Maßnahme ist belegt."
    oneOffInstitution,
  rowAt "OUTSIDE-AN-INSTITUTION" "Der Betroffene hält sich während der konkret geprüften Maßnahme außerhalb der von Absatz 4 erfassten Einrichtungen auf." outsideInstitution,
  rowAt "WRONG-EXPRESS-COURT-ASSIGNMENT" "Mitgeteilt wird allein der ausdrückliche Aufgabenbereich zur Unterbringung. Geprüft wird eine andere freiheitsentziehende Maßnahme nach Absatz 4." wrongCourtArea,
  rowAt "PROXY-AUTHORIZED" "Die schriftliche Vollmacht erfasst ausdrücklich die Entscheidung zu genau der freiheitsentziehenden Maßnahme."
    (asProxy regularInstitution .consentToRestriction1831),
  rowAt "PROXY-FOR-DIFFERENT-KIND" "Die dem Fall zugeordnete schriftliche Vollmacht enthält nur den anderen gesetzlichen Entscheidungsbereich."
    (asProxy regularInstitution .accommodation1831)]

end Examples

def package : Package := ⟨"adult-care-liberty-protection", "Freiheitsentziehende Unterbringung und Maßnahmen nach § 1831 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareLibertyProtection
