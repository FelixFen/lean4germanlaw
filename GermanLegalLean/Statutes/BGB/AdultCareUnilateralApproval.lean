import GermanLegalLean.Statutes.BGB.AdultCareApprovalProcedure

namespace GermanLegalLean.BGB.AdultCareUnilateralApproval

open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareApprovalProcedure (ProcedureDeal ProcedureRef ProcedureHistory CaseFile CourtDecision DecisionDirection
  CaretakerAtEvent TransactionForm before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareDutiesAndWishes (Matter)
open AdultCareTransactionApprovals (ReviewedTransaction fact gap report)
open KinshipAndParentage (Event)

abbrev invalidId := "bgb.1858.1.1.unilateral-act-invalid-without-required-prior-approval"
abbrev objectionId := "bgb.1858.2.1.immediate-rejection-for-missing-presentation"
abbrev authorityLaterId := "bgb.1858.3.1.later-approval-for-unilateral-act-before-authority"
abbrev authorityEffectId := "bgb.1858.3.2.approval-effective-on-finality"
abbrev suspensionId := "bgb.1858.3.3.statutory-deadline-suspended-during-approval-proceeding"
abbrev endSuspensionId := "bgb.1858.3.4.suspension-ends-with-final-approval"
abbrev authorityNoticeId := "bgb.1858.3.5.court-notification-of-final-approval-or-refusal"

structure ApprovalPresentation where
  reference : ProcedureRef
  order : String
  presented : CaseEvent := {}
  legalPresentationOfThisApproval : Evidence := .unknown
  deriving Repr

def ApprovalPresentation.proved (f : ApprovalPresentation) (d : ProcedureDeal) (order : CourtDecision) : Guard :=
  if f.reference != d.reference || order.reference != d.reference || f.order != order.order then
    gap objectionId "Die Vorlage betrifft genau die gerichtliche Genehmigung der konkret bezeichneten Erklärung"
  else .all [
    (verifiedEvent f.presented).forSubject d.context d.matterAtAct.office.order.holder order.order objectionId
      "Die zugeordnete vorherige Genehmigung ist dem anderen Teil vorgelegt worden" d.assessedAt,
    f.presented.forRecipient d.recipient objectionId,
    before objectionId "Vorlage liegt beim oder vor dem für diese Erklärung maßgeblichen Zeitpunkt"
      (verifiedAt f.presented) (some d.actAt) true,
    fact objectionId "Die Vorlegung ist für das konkret betrachtete einseitige Rechtsgeschäft rechtlich ausreichend"
      f.legalPresentationOfThisApproval]

structure PromptRejection where
  reference : ProcedureRef
  delivered : CaseEvent := {}
  receivingCaretaker : CaretakerAtEvent
  afterActAtCommonTime : Evidence := .unknown
  becauseApprovalNotPresented : Evidence := .unknown
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

def PromptRejection.established (f : PromptRejection) (d : ProcedureDeal) : Guard :=
  if f.reference != d.reference then gap objectionId "Die Zurückweisung betrifft genau die bezeichnete einseitige Erklärung"
  else .all [
    (verifiedEvent f.delivered).forSubject d.context d.recipient d.declaration objectionId
      "Der Erklärungsempfänger hat die genau bezeichnete Erklärung zurückgewiesen" d.assessedAt,
    f.delivered.forRecipient f.receivingCaretaker.person objectionId, f.receivingCaretaker.verified d f.delivered objectionId,
    (match verifiedAt f.delivered with
    | some atTime => if atTime == d.actAt then fact objectionId "Die Zurückweisung folgt bei gleichem Zeitwert auf die Vornahme"
        f.afterActAtCommonTime else .check "Die Zurückweisung folgte auf die Vornahme der Erklärung" (d.actAt < atTime)
    | none => gap objectionId "Zeitpunkt der zugegangenen Zurückweisung ist festgestellt"),
    fact objectionId "Der andere Teil hat gerade wegen der fehlenden Vorlage der Genehmigung zurückgewiesen"
      f.becauseApprovalNotPresented,
    fact objectionId "Unverzüglichkeit der genau zugeordneten Zurückweisung ist rechtlich festgestellt" f.withoutCulpableDelay]

inductive DeadlineKind where
  | statutory | setByCourt | other | unknown | disputed
  deriving Repr

structure DeadlineReview where
  reference : ProcedureRef
  proceeding : String
  kind : DeadlineKind
  legalPeriodAppliesToThisAct : Evidence := .unknown
  firstTimeAfterOriginalExpiry : Option Tick := none
  legallyDeterminedStartAndEnd : Evidence := .unknown
  deriving Repr

structure ApprovalProceeding where
  reference : ProcedureRef
  id : String
  started : CaseEvent := {}
  requestingPerson : String
  legallyOpenedForThisAct : Evidence := .unknown
  underWayAtAssessment : Evidence := .unknown
  deriving Repr

def ApprovalProceeding.opened (f : ApprovalProceeding) (d : ProcedureDeal) : Guard :=
  if f.reference != d.reference || f.id.isEmpty then gap suspensionId "Das eröffnete Genehmigungsverfahren gehört gerade zu dieser Erklärung"
  else .all [
    (verifiedEvent f.started).forSubject d.context f.requestingPerson d.declaration suspensionId
      "Die Einleitung des Genehmigungsverfahrens für die Erklärung ist belegt" d.assessedAt,
    f.started.forRecipient d.matterAtAct.office.order.court suspensionId,
    fact suspensionId "Das zuständige Betreuungsgericht befasst sich im konkret zugeordneten Verfahren mit der Genehmigung"
      f.legallyOpenedForThisAct]

def DeadlineReview.canBeSuspended (f : DeadlineReview) (p : ApprovalProceeding) (d : ProcedureDeal) : Guard :=
  if f.reference != d.reference || f.proceeding != p.id then gap suspensionId "Die Frist ist genau diesem Verfahren und dieser Erklärung zugeordnet"
  else .all [
    (match f.kind with
    | .statutory => .top
    | .setByCourt | .other => .bottom
    | .unknown => gap suspensionId "Einordnung der Frist als gesetzliche Frist ist geprüft"
    | .disputed => fact suspensionId "Einordnung der einschlägigen Frist als gesetzliche Frist ist streitig" .disputed),
    fact suspensionId "Die gesetzliche Frist betrifft genau diese Erklärung" f.legalPeriodAppliesToThisAct,
    fact suspensionId "Die gesetzliche Frist und ihre ursprüngliche Ablaufgrenze sind fallbezogen bestimmt"
      f.legallyDeterminedStartAndEnd,
    match verifiedAt p.started, f.firstTimeAfterOriginalExpiry with
    | some start, some cutoff => .check "Das einschlägige Verfahren wurde vor der ersten Zeitmarke nach dem ursprünglichen Fristablauf eingeleitet"
        (start < cutoff)
    | _, _ => gap suspensionId "Verfahrenseinleitung und gesetzlich bestimmter ursprünglicher Fristablauf sind zugeordnet"]

structure CourtNoticeToAuthority where
  reference : ProcedureRef
  order : String
  direction : DecisionDirection
  notified : CaseEvent := {}
  deriving Repr

def CourtNoticeToAuthority.proved (f : CourtNoticeToAuthority) (o : CourtDecision) (d : ProcedureDeal) : Guard :=
  if f.reference != d.reference || o.reference != d.reference || f.order != o.order || f.direction != o.direction then
    gap authorityNoticeId "Mitteilung betrifft genau die zugeordnete Entscheidung und das beteiligte Gericht oder die Behörde"
  else .all [o.finalFor d authorityNoticeId,
    (verifiedEvent f.notified).forSubject d.context d.matterAtAct.office.order.court o.order authorityNoticeId
      "Das Betreuungsgericht hat den konkreten rechtskräftigen Beschluss mitgeteilt" d.assessedAt,
    f.notified.forRecipient d.recipient authorityNoticeId,
    before authorityNoticeId "Die gerichtliche Mitteilung liegt beim oder nach Eintritt der Rechtskraft"
      (verifiedAt o.becameFinal) (verifiedAt f.notified) true]

structure UnilateralHistory where
  procedure : ProcedureHistory
  presentation : CaseFile ApprovalPresentation := .unknown
  objection : CaseFile PromptRejection := .unknown
  proceeding : CaseFile ApprovalProceeding := .unknown
  deadline : CaseFile DeadlineReview := .unknown
  courtNotice : CaseFile CourtNoticeToAuthority := .unknown
  deriving Repr

def UnilateralHistory.privateInvalidWithoutPriorApproval (f : UnilateralHistory) : Guard :=
  let d := f.procedure.deal
  .all [f.procedure.requiredAtAct invalidId,
    .any [d.form.is .privateDeclaration invalidId, d.form.is .unilateralWithoutRecipient invalidId],
    .deny f.procedure.priorApproval]

def UnilateralHistory.presented (f : UnilateralHistory) : Guard :=
  f.presentation.check objectionId "Rechtlich erhebliche Vorlage der zugeordneten Genehmigung ist belegt" fun presented =>
    f.procedure.court.check objectionId "Die vorgelegte Genehmigung ist der zugeordneten gerichtlichen Entscheidung zu entnehmen" fun decision =>
      presented.proved f.procedure.deal decision

def UnilateralHistory.rejectedForMissingPresentation (f : UnilateralHistory) : Guard :=
  let d := f.procedure.deal
  .all [f.procedure.requiredAtAct objectionId, d.form.is .privateDeclaration objectionId, f.procedure.priorApproval,
    .deny f.presented,
    f.objection.check objectionId "Eine einschlägige unverzügliche Zurückweisung ist belegt" (·.established d)]

def UnilateralHistory.authorityRoute (f : UnilateralHistory) : Guard :=
  let d := f.procedure.deal
  .all [f.procedure.requiredAtAct authorityLaterId,
    .any [d.form.is .beforeCourt authorityLaterId, d.form.is .beforeAgency authorityLaterId], .deny f.procedure.priorApproval]

def UnilateralHistory.finalDirection (f : UnilateralHistory) (direction : DecisionDirection) (src : String) : Guard :=
  let d := f.procedure.deal
  f.procedure.court.check src "Die zugeordnete nachträgliche Entscheidung ist rechtskräftig" fun decision =>
    let declared := decision.declaredDirection d direction
    if declared.established then .all [declared, decision.finalFor d src,
      before src "Die Entscheidung wurde nach Vornahme des einseitigen Rechtsgeschäfts rechtskräftig"
        (some d.actAt) (verifiedAt decision.becameFinal)]
    else declared

def UnilateralHistory.effectOnFinalGrant (f : UnilateralHistory) : Guard := .all [
  f.authorityRoute, f.finalDirection .approves authorityEffectId]

def UnilateralHistory.suspensionBasis (f : UnilateralHistory) : Guard :=
  let d := f.procedure.deal
  .all [f.authorityRoute,
    f.proceeding.check suspensionId "Das zugeordnete Genehmigungsverfahren ist eingeleitet" fun proceeding => .all [
      proceeding.opened d,
      f.deadline.check suspensionId "Die im konkreten Genehmigungsverfahren hemmbare gesetzliche Frist ist festgestellt"
        (·.canBeSuspended proceeding d)]]

def UnilateralHistory.deadlineSuspended (f : UnilateralHistory) : Guard :=
  let active := f.proceeding.check suspensionId "Das eröffnete Genehmigungsverfahren dauert zum geprüften Zeitpunkt an"
    (fun p => fact suspensionId "Der zugeordnete Antrag auf Genehmigung ist beim Betreuungsgericht noch anhängig" p.underWayAtAssessment)
  let ended := Guard.any [f.finalDirection .approves suspensionId, f.finalDirection .refuses suspensionId]
  .all [f.suspensionBasis,
    if ended.established then
      if active.established then fact suspensionId "Erklärte Anhängigkeit und nachgewiesene Rechtskraft der Entscheidung widersprechen sich" .disputed
      else .bottom
    else active]

def UnilateralHistory.suspensionEndsWithGrant (f : UnilateralHistory) : Guard := .all [f.suspensionBasis,
  f.finalDirection .approves endSuspensionId]

def UnilateralHistory.noticeOwed (f : UnilateralHistory) : Guard := .all [f.authorityRoute,
  .any [f.finalDirection .approves authorityNoticeId, f.finalDirection .refuses authorityNoticeId]]

def UnilateralHistory.noticeDelivered (f : UnilateralHistory) : Guard := .all [f.noticeOwed,
  f.courtNotice.check authorityNoticeId "Mitteilung durch das Betreuungsgericht an die zuständige Stelle ist festgestellt" fun notice =>
    f.procedure.court.check authorityNoticeId "Gerichtliche Entscheidung zur Mitteilung ist belegt" fun decision =>
      notice.proved decision f.procedure.deal]

def UnilateralHistory.findings (f : UnilateralHistory) : List (Branch String) :=
  let d := f.procedure.deal
  let emit := report "adult-care-unilateral-approval" d.transaction.id
  let finalTime := f.procedure.court.data?.bind (verifiedAt ·.becameFinal)
  [emit "unilateral-invalid-without-approval" [invalidId]
    "Das einseitige Rechtsgeschäft ist im geprüften Verfahrensweg wegen fehlender vorheriger Genehmigung unwirksam."
    f.privateInvalidWithoutPriorApproval (some d.actAt),
   emit "invalid-on-rejection" [objectionId]
    "Die wirksam genehmigte einseitige Erklärung ist wegen unverzüglicher Zurückweisung aus dem Grund fehlender Vorlage unwirksam."
    f.rejectedForMissingPresentation (f.objection.data?.bind (verifiedAt ·.delivered)),
   emit "authority-later-approval" [authorityLaterId]
    "Die ohne vorherige Genehmigung vorgenommene einseitige Erklärung gegenüber Gericht oder Behörde hängt von nachträglicher Genehmigung ab."
    f.authorityRoute (some d.actAt),
   emit "authoritative-grant-final" [authorityEffectId]
    "Die einseitige Erklärung wird im geprüften Genehmigungsumfang mit Rechtskraft des Genehmigungsbeschlusses wirksam."
    f.effectOnFinalGrant finalTime,
   emit "statutory-expiry-suspended" [suspensionId]
    "Der Ablauf der gesetzlichen Frist ist während des für dieses Geschäft eingeleiteten Genehmigungsverfahrens gehemmt."
    f.deadlineSuspended (f.proceeding.data?.bind (verifiedAt ·.started)),
   emit "suspension-ended-by-final-grant" [endSuspensionId]
    "Die Hemmung endet mit Rechtskraft der konkret zugeordneten gerichtlichen Genehmigung."
    f.suspensionEndsWithGrant finalTime,
   emit "court-notice-owed" [authorityNoticeId]
    "Das Betreuungsgericht hat die rechtskräftige Genehmigung oder Versagung der mit der Erklärung befassten Stelle mitzuteilen."
    f.noticeOwed finalTime,
   emit "court-notice-delivered" [authorityNoticeId]
    "Das Betreuungsgericht hat der zuständigen Stelle den Ausgang des Genehmigungsverfahrens mitgeteilt."
    f.noticeDelivered (f.courtNotice.data?.bind (verifiedAt ·.notified))]

namespace Examples
open AdultCareAssetNotices (ActionOccurrence)

private def ctx : CaseRef := ⟨"AG C · XVII 94", "Kaya Fink", 35⟩
private def court := "Betreuungsgericht C"
private def caretaker := "Marin Klein"
private def bank := "Anlagebank H8"
private def mainCourt := "Nachlassgericht B"
private def area : Area := .ordinary "Vermögens- und Erbschaftsangelegenheiten"
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩
private def matter (question : String) : Matter :=
  let order : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, holder := caretaker, reference := "BESTELLUNG C94",
    issued := event "ERLASS C94" court "Akte" "BESTELLUNG C94" 10, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE C94" court caretaker "BESTELLUNG C94" 15) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := order, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 10 }, court, order.reference, order.issued.eventId, some 50, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office, area, question, "", .yes⟩
private def deal (id : String) (form : TransactionForm) (receiver : String) : ProcedureDeal :=
  let m := matter id
  let action : ActionOccurrence := ⟨event ("ERKLÄRUNG " ++ id) caretaker receiver m.question 35,id⟩
  ⟨m,⟨id,.performed action,.yes⟩,action.event.eventId,receiver,form,92⟩
private def privateAct := deal "Kündigung Anlage K92" .privateDeclaration bank
private def noApproval : UnilateralHistory := {
  procedure := ⟨privateAct,.assessed privateAct.reference .assetDisposition .yes,.absentAfterReview,.unknown⟩,
  presentation := .absentAfterReview, objection := .absentAfterReview }
private def unknownPrior : UnilateralHistory := { noApproval with procedure := { noApproval.procedure with court := .unknown } }
private def noApprovalNeeded : UnilateralHistory := { noApproval with procedure := { noApproval.procedure with
  requirement := .assessed privateAct.reference .assetDisposition .no } }
private def role (d : ProcedureDeal) (atTime : Tick) : CaretakerAtEvent := ⟨d.reference,caretaker,some atTime,.yes⟩
private def courtDecision (d : ProcedureDeal) (id : String) (orientation : DecisionDirection)
    (issued declared final : Tick) : CourtDecision := {
  reference := d.reference, order := id, direction := orientation,
  issued := event ("ERLASS " ++ id) court "Akte" id issued,
  declared := event ("ERKLÄRUNG " ++ id) court caretaker id declared, addressee := role d declared,
  becameFinal := event ("RECHTSKRAFT " ++ id) court "Akte" id final, directionCertified := .yes }
private def earlier := courtDecision privateAct "BESCHLUSS AL92" .approves 19 24 31
private def afterPrivate := courtDecision privateAct "BESCHLUSS AL92" .approves 45 49 57
private def latePrivateOrder : UnilateralHistory := { noApproval with
  procedure := { noApproval.procedure with court := .documented afterPrivate .yes } }
private def approved : UnilateralHistory := { noApproval with procedure := {noApproval.procedure with court := .documented earlier .yes} }
private def objection : PromptRejection := ⟨privateAct.reference,
  event "ZURÜCKWEISUNG AL92" bank caretaker privateAct.declaration 38,role privateAct 38,.unknown,.yes,.yes⟩
private def rejected : UnilateralHistory := { approved with objection := .documented objection .yes }
private def presented : ApprovalPresentation := ⟨privateAct.reference,earlier.order,
  event "VORLAGE AL92" caretaker bank earlier.order 35,.yes⟩
private def presentedAndRejected : UnilateralHistory := { rejected with presentation := .documented presented .yes }
private def onlyNotPresented : UnilateralHistory := { rejected with objection := .absentAfterReview }
private def lateObjection : UnilateralHistory := { rejected with objection := .documented {objection with withoutCulpableDelay := .no} .yes }
private def otherGround : UnilateralHistory := { rejected with objection := .documented {objection with becauseApprovalNotPresented := .no} .yes }
private def presentationOpen : UnilateralHistory := { rejected with presentation := .unknown }
private def chronologyPlaceholder : UnilateralHistory :=
  let unconfirmed := { objection with delivered := {objection.delivered with event := ⟨.unknown,some 180⟩} }
  { rejected with objection := .documented unconfirmed .yes }

private def publicAct := deal "Erbausschlagung E1" .beforeCourt mainCourt
private def started : ApprovalProceeding := ⟨publicAct.reference,"Genehmigungsverfahren E1",
  event "VERFAHRENSBEGINN E1" caretaker court publicAct.declaration 42,caretaker,.yes,.yes⟩
private def statutory : DeadlineReview := ⟨publicAct.reference,started.id,.statutory,.yes,some 57,.yes⟩
private def pending : UnilateralHistory := {
  procedure := ⟨publicAct,.assessed publicAct.reference .inheritance .yes,.absentAfterReview,.unknown⟩,
  proceeding := .documented started .yes, deadline := .documented statutory .yes }
private def courtSetDeadline : UnilateralHistory := { pending with deadline := .documented {statutory with kind := .setByCourt} .yes }
private def expiredBeforeProceeding : UnilateralHistory :=
  let alreadyExpired := {statutory with firstTimeAfterOriginalExpiry := some 40}
  { pending with deadline := .documented alreadyExpired .yes }
private def unverifiedStart : UnilateralHistory :=
  let unconfirmed := { started with started := {started.started with event := ⟨.unknown,some 142⟩} }
  { pending with proceeding := .documented unconfirmed .yes }
private def differentDeadline : UnilateralHistory :=
  let unrelated := { statutory with proceeding := "Andere Verfahrenskennung" }
  { pending with deadline := .documented unrelated .yes }
private def finalGrant := courtDecision publicAct "BESCHLUSS E1" .approves 48 52 68
private def finalRefusal := courtDecision publicAct "BESCHLUSS E1" .refuses 48 52 68
private def completedGrant : UnilateralHistory := { pending with
  procedure := {pending.procedure with court := .documented finalGrant .yes},
  proceeding := .documented {started with underWayAtAssessment := .no} .yes }
private def completedRefusal : UnilateralHistory := { completedGrant with
  procedure := {pending.procedure with court := .documented finalRefusal .yes} }
private def finalDirectionUnconfirmed : UnilateralHistory := { completedRefusal with procedure := { pending.procedure with
  court := .documented {finalRefusal with directionCertified := .unknown} .yes } }
private def approvalFinalityOpen : UnilateralHistory :=
  let unconfirmed := { finalGrant with becameFinal := {finalGrant.becameFinal with event := ⟨.unknown,some 168⟩} }
  { pending with procedure := {pending.procedure with court := .documented unconfirmed .yes} }
private def contradictoryProcess : UnilateralHistory := { completedGrant with proceeding := .documented started .yes }
private def officialDelivery (r : CourtDecision) : CourtNoticeToAuthority := ⟨publicAct.reference,r.order,r.direction,
  event "GERICHTSMITTEILUNG E1" court mainCourt r.order 75⟩
private def sentGrant := {completedGrant with courtNotice := .documented (officialDelivery finalGrant) .yes}
private def sentRefusal := {completedRefusal with courtNotice := .documented (officialDelivery finalRefusal) .yes}
private def misdirectedNotice : UnilateralHistory :=
  let notice := officialDelivery finalGrant
  let misdirected := { notice with notified := {notice.notified with recipient := "Anderes Gericht"} }
  { completedGrant with courtNotice := .documented misdirected .yes }
private def earlyCourtNotice : UnilateralHistory :=
  let notice := officialDelivery finalGrant
  let premature := { notice with notified := {notice.notified with event := Event.known 62} }
  { completedGrant with courtNotice := .documented premature .yes }
private def agencyRoute : UnilateralHistory :=
  let act := deal "Kündigung K7 bei zuständiger Behörde" .beforeAgency "Verwaltungsbehörde A"
  { pending with procedure := ⟨act,.assessed act.reference .otherEstablishedRule .yes,.absentAfterReview,.unknown⟩ }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem private_invalidation_reacts_to_prior_approval_and_material_scope :
  yes noApproval.privateInvalidWithoutPriorApproval ∧ no approved.privateInvalidWithoutPriorApproval ∧
  yes latePrivateOrder.privateInvalidWithoutPriorApproval ∧ no latePrivateOrder.authorityRoute ∧
  openBy unknownPrior.privateInvalidWithoutPriorApproval ∧ no noApprovalNeeded.privateInvalidWithoutPriorApproval ∧
  no pending.privateInvalidWithoutPriorApproval := by decide

theorem nonpresentation_by_itself_does_not_establish_prompt_rejection :
  yes rejected.rejectedForMissingPresentation ∧ no presentedAndRejected.rejectedForMissingPresentation ∧
  no onlyNotPresented.rejectedForMissingPresentation ∧ no lateObjection.rejectedForMissingPresentation ∧
  no otherGround.rejectedForMissingPresentation ∧ openBy presentationOpen.rejectedForMissingPresentation ∧
  openBy chronologyPlaceholder.rejectedForMissingPresentation := by decide

theorem court_or_agency_route_can_be_completed_by_final_grant :
  yes pending.authorityRoute ∧ yes agencyRoute.authorityRoute ∧ no pending.effectOnFinalGrant ∧
  openBy approvalFinalityOpen.effectOnFinalGrant ∧ yes completedGrant.effectOnFinalGrant ∧ no completedRefusal.effectOnFinalGrant ∧
  openBy finalDirectionUnconfirmed.effectOnFinalGrant ∧ openBy finalDirectionUnconfirmed.noticeOwed := by decide

theorem suspension_requires_applicable_statutory_deadline_and_active_proceeding :
  yes pending.deadlineSuspended ∧ no courtSetDeadline.deadlineSuspended ∧ no expiredBeforeProceeding.deadlineSuspended ∧
  openBy unverifiedStart.deadlineSuspended ∧ openBy differentDeadline.deadlineSuspended ∧
  no completedGrant.deadlineSuspended ∧ yes completedGrant.suspensionEndsWithGrant ∧
  no completedRefusal.suspensionEndsWithGrant ∧ openBy contradictoryProcess.deadlineSuspended := by decide

theorem final_approval_effect_and_court_notice_are_independent :
  yes completedGrant.effectOnFinalGrant ∧ yes completedGrant.noticeOwed ∧ openBy completedGrant.noticeDelivered ∧
  yes sentGrant.noticeDelivered ∧ yes sentRefusal.noticeDelivered ∧
  no misdirectedNotice.noticeDelivered ∧ yes misdirectedNotice.effectOnFinalGrant ∧ no earlyCourtNotice.noticeDelivered := by decide

private def row (id description : String) (f : UnilateralHistory) : PackageCase :=
  ⟨"EINSEITIGE-GENEHMIGUNG-" ++ id,description,f.findings,some f.procedure.deal.assessedAt,[],[]⟩

def cases : List PackageCase := [
  row "PRIVATE-DECLARATION-NO-PRIOR-APPROVAL" "Die Anlagekündigung gegenüber der Bank bedarf einer vorherigen Genehmigung. Deren Fehlen ist festgestellt." noApproval,
  row "PRIVATE-LATE-APPROVAL" "Die einseitige Erklärung gegenüber der Bank wurde ohne erforderliche Genehmigung vorgenommen. Erst später wurde eine Genehmigung rechtskräftig." latePrivateOrder,
  row "PRIVATE-PRIOR-APPROVAL-UNKNOWN" "Ob die wirksame gerichtliche Genehmigung vorlag, ist offen." unknownPrior,
  row "PRIVATE-NO-APPROVAL-REQUIREMENT" "Eine Genehmigungspflicht besteht nach der zugeordneten Prüfung für diese Erklärung nicht." noApprovalNeeded,
  row "APPROVAL-NOT-PRESENTED-AND-PROMPT-REJECTION" "Die frühere Genehmigung wurde nicht vorgelegt. Die Bank weist die Kündigung gerade aus diesem Grund unverzüglich zurück." rejected,
  row "APPROVAL-PRESENTED-DESPITE-REJECTION" "Die Bank hat zurückgewiesen, obwohl die zugeordnete Genehmigung rechtlich ausreichend vorgelegt war." presentedAndRejected,
  row "APPROVAL-NOT-PRESENTED-ALONE" "Die Genehmigung wurde nicht vorgelegt. Eine Zurückweisung ist nach abgeschlossener Prüfung nicht erfolgt." onlyNotPresented,
  row "LATE-REJECTION-FOR-NONPRESENTATION" "Die Bank weist wegen fehlender Vorlage zurück, aber nach der Fallprüfung nicht unverzüglich." lateObjection,
  row "REJECTION-FOR-OTHER-GROUND" "Die Bank weist aus einem ausdrücklich anderen Grund zurück." otherGround,
  row "PRESENTATION-STATUS-OPEN" "Die Bank hat wegen fehlender Vorlage unverzüglich zurückgewiesen. Ob die Vorlage tatsächlich erfolgt war, bleibt offen." presentationOpen,
  row "REJECTION-TIMESTAMP-WITHOUT-EVENT" "In der Akte ist ein Zeitwert eingetragen. Zugang der Zurückweisung ist noch ungeklärt." chronologyPlaceholder,
  row "DECLARATION-BEFORE-COURT-PENDING" "Die Erbausschlagung gegenüber dem Nachlassgericht hängt mangels vorheriger Genehmigung von der Nachgenehmigung ab. Das Verfahren ist vor Fristablauf eingeleitet worden." pending,
  row "DECLARATION-BEFORE-AGENCY-PENDING" "Eine im Fall ausdrücklich genehmigungsbedürftige einseitige Erklärung wird gegenüber der zuständigen Behörde abgegeben." agencyRoute,
  row "COURT-SET-DEADLINE" "Die betrachtete Frist wurde nur durch das Gericht gesetzt." courtSetDeadline,
  row "PROCEEDING-BEGAN-AFTER-ORIGINAL-DEADLINE" "Das Genehmigungsverfahren ist erst nach der rechtlich bestimmten ursprünglichen Ablaufgrenze eingeleitet worden." expiredBeforeProceeding,
  row "PROCEEDING-START-NOT-CONFIRMED" "Zur Einleitung des Genehmigungsverfahrens ist ein Platzhalterdatum eingetragen. Ob das Verfahren eröffnet wurde, ist ungeklärt." unverifiedStart,
  row "DEADLINE-OF-ANOTHER-PROCEEDING" "Der Fristbeleg betrifft ein anderes Genehmigungsverfahren." differentDeadline,
  row "FINAL-APPROVAL-NOTICE-OPEN" "Für die Erbausschlagung ist die zugeordnete Genehmigung rechtskräftig. Ob das Nachlassgericht danach eine Mitteilung erhalten hat, ist offen." completedGrant,
  row "APPROVAL-FINALITY-OPEN" "Der zuständige Betreuer hat die Erklärung des Beschlusses erhalten. Ob Rechtskraft eingetreten ist, ist ungeklärt." approvalFinalityOpen,
  row "FINAL-COURT-DIRECTION-UNCONFIRMED" "Die Akte bezeichnet den Beschluss als rechtskräftige Versagung. Inhalt des Beschlusses ist noch nicht sicher festgestellt." finalDirectionUnconfirmed,
  row "PROCEEDING-STATE-CONFLICTS-WITH-FINALITY" "Die Gerichtsgenehmigung ist rechtskräftig. Zugleich bezeichnet der Aktenbefund das Verfahren als weiterhin anhängig." contradictoryProcess,
  row "FINAL-APPROVAL-NOTIFIED-TO-AUTHORITY" "Das Betreuungsgericht teilt dem Nachlassgericht die rechtskräftige Genehmigung mit." sentGrant,
  row "FINAL-REFUSAL-NOTIFIED-TO-AUTHORITY" "Das Betreuungsgericht teilt dem Nachlassgericht die rechtskräftige Versagung mit." sentRefusal,
  row "NOTICE-TO-OTHER-COURT" "Der Genehmigungsbeschluss ist rechtskräftig. Die gerichtliche Nachricht ging an ein anderes Gericht." misdirectedNotice,
  row "NOTICE-BEFORE-FINALITY" "Die gerichtliche Nachricht ging vor Rechtskraft bei der anderen Stelle ein." earlyCourtNotice]

end Examples

def package : Package := ⟨"adult-care-unilateral-approval", "Einseitige Rechtsgeschäfte und Genehmigungsverfahren nach § 1858 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareUnilateralApproval
