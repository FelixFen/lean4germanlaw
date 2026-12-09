import GermanLegalLean.Statutes.BGB.AdultCareAppointment

namespace GermanLegalLean.BGB.AdultCarePowerOversight

open AdultCareAppointment

private def notifyPowerId := "bgb.1820.1.1.notify-court-of-held-power"
private def courtCopyId := "bgb.1820.1.2.court-can-demand-copy"
private def writingId := "bgb.1820.2.1.written-power-and-express-coverage"
private def medicalConsentId := "bgb.1820.2.1.1.special-form-for-1829-decisions"
private def libertyScopeId := "bgb.1820.2.1.2.special-form-for-1831-decisions"
private def coerciveScopeId := "bgb.1820.2.1.3.special-form-for-1832-decisions"
private def controlAppointmentId := "bgb.1820.3.1.appoint-control-carer-when-required"
private def cannotExerciseRightsId := "bgb.1820.3.1.1.inability-to-exercise-rights-toward-proxy"
private def reliableIndicationsId := "bgb.1820.3.1.2.concrete-indicia-of-contrary-management"
private def suspensionId := "bgb.1820.4.1.court-can-suspend-and-order-delivery"
private def dangerId := "bgb.1820.4.1.1.urgent-risk-to-person-or-assets"
private def obstructionId := "bgb.1820.4.1.2.obstruction-of-appointed-carer"
private def liftId := "bgb.1820.4.2.lift-unneeded-suspension"
private def returnId := "bgb.1820.4.2.return-document-if-power-subsists"
private def guardedRevocationId := "bgb.1820.5.1.protected-revocation-requires-risk-and-no-milder-means"
private def approvalId := "bgb.1820.5.2.court-approval-of-revocation"
private def approveDocumentId := "bgb.1820.5.3.court-may-order-handover-with-approval"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)
private def onTime (source label : String) (first second : Option Tick) (strict : Bool := true) : Guard :=
  match first, second with
  | some a, some b => if strict && a == b then gap source (label ++ " · Reihenfolge an derselben Zeitmarke ist offen")
    else .check label (if strict then a < b else a ≤ b)
  | _, _ => gap source (label ++ " · Ereigniszeitpunkte sind belegt")

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"power-oversight-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

namespace Notice

structure Facts where
  holder : Selection.DocumentHolder
  procedureOpened : CaseEvent := {}
  noticeToCourt : CaseEvent := {}
  notifiedWithoutUndueDelay : Evidence := .unknown
  copyDemand : CaseEvent := {}
  copySubmitted : CaseEvent := {}
  deriving Repr

def Facts.procedureVerified (f : Facts) (source : String) : Guard :=
  let h := f.holder
  f.procedureOpened.forSubject h.context h.court h.procedureReference source
    "Das konkret bezeichnete Betreuungsverfahren ist eröffnet" h.context.asOf

def Facts.noticeOwed (f : Facts) : Guard := .all [f.holder.trigger .authorization notifyPowerId,
  match f.procedureOpened.event.occurred with
  | .yes => .all [f.procedureVerified notifyPowerId,
    onTime notifyPowerId "Kenntnis von der Einleitung liegt beim oder nach dem konkret belegten Verfahrensbeginn"
      f.procedureOpened.event.time f.holder.knowledge.event.time false]
  | .no => fact notifyPowerId "Behauptete Kenntnis widerspricht der ausdrücklich ausgebliebenen Verfahrenseinleitung" .disputed
  | .unknown => .top
  | .disputed => fact notifyPowerId "Der für die Kenntnis maßgebliche Verfahrensbeginn ist streitig" .disputed]

def Facts.noticePerformed (f : Facts) : Guard :=
  let h := f.holder
  .all [f.noticeOwed,
    f.noticeToCourt.forSubject h.context h.holder h.document notifyPowerId
      "Der Inhaber hat das Betreuungsgericht über genau diese Bevollmächtigung unterrichtet" h.context.asOf,
    f.noticeToCourt.forRecipient h.court notifyPowerId,
    onTime notifyPowerId "Unterrichtung folgt der festgestellten Kenntnis" h.knowledge.event.time f.noticeToCourt.event.time false,
    fact notifyPowerId "Die Unterrichtung wurde unter den festgestellten Umständen unverzüglich erstattet"
      f.notifiedWithoutUndueDelay]

def Facts.courtMayDemandCopy (f : Facts) : Guard :=
  let h := f.holder
  .all [f.procedureVerified courtCopyId,
    .check "Genau dieses Dokument und sein Inhaber sind bestimmt" (!h.document.isEmpty && !h.holder.isEmpty),
    fact courtCopyId "Das Verfahren betrifft die rechtlich volljährige Person" h.personWasAdultForProceeding,
    fact courtCopyId "Der bezeichnete Inhaber besitzt das Dokument" h.possessesDocument,
    fact courtCopyId "Dokument enthält eine rechtlich zugeordnete Bevollmächtigung dieser Person" h.representsPersonsLegalDeclaration,
    fact courtCopyId "Gerichtliches Verlangen betrifft ein Vollmachtsdokument"
      (match h.kind with | .authorization => .yes | .directive => .no | .unknown => .unknown | .disputed => .disputed)]

def Facts.copyDemanded (f : Facts) : Guard :=
  let h := f.holder
  .all [f.courtMayDemandCopy,
    f.copyDemand.forSubject h.context h.court h.document courtCopyId "Gericht verlangt eine Abschrift genau dieser Vollmacht" h.context.asOf,
    f.copyDemand.forRecipient h.holder courtCopyId,
    onTime courtCopyId "Abschriftenverlangen liegt beim oder nach der konkreten Verfahrenseinleitung"
      f.procedureOpened.event.time f.copyDemand.event.time false]

def Facts.copyReceived (f : Facts) : Guard :=
  let h := f.holder
  .all [f.copyDemanded, f.copySubmitted.forSubject h.context h.holder h.document courtCopyId
    "Die verlangte Abschrift des genau bezeichneten Dokuments ist eingegangen" h.context.asOf,
    f.copySubmitted.forRecipient h.court courtCopyId,
    onTime courtCopyId "Vorlage folgt dem zugeordneten gerichtlichen Verlangen" f.copyDemand.event.time f.copySubmitted.event.time false]

def Facts.findings (f : Facts) : List (Branch String) :=
  [branch f.holder.document "notice-of-held-power-owed" [notifyPowerId]
    "Der Inhaber muss das Gericht nach der zugeordneten Kenntnis über das Vollmachtsdokument unverzüglich unterrichten."
    f.noticeOwed f.holder.knowledge.event.time,
   branch f.holder.document "held-power-notified-promptly" [notifyPowerId]
    "Das Gericht ist über das konkret bezeichnete Vollmachtsdokument unverzüglich unterrichtet worden."
    f.noticePerformed f.noticeToCourt.event.time,
   branch f.holder.document "court-entitled-to-demand-copy" [courtCopyId]
    "Das zuständige Gericht kann eine Abschrift der in dieser Betreuungssache bezeichneten Vollmacht verlangen."
    f.courtMayDemandCopy,
   branch f.holder.document "court-actually-demanded-copy" [courtCopyId]
    "Das Gericht hat die Abschrift dieses Dokuments verlangt." f.copyDemanded f.copyDemand.event.time,
   branch f.holder.document "requested-copy-received" [courtCopyId]
    "Die verlangte Abschrift des Vollmachtsdokuments ist dem Gericht vorgelegt worden." f.copyReceived f.copySubmitted.event.time]

end Notice

structure Power where
  context : CaseRef
  proxy : String
  id : String
  grant : CaseEvent := {}
  legallyInForceApartFromSpecialRequirements : Evidence := .unknown
  deriving Repr

def Power.identified (f : Power) : Guard := .all [f.context.identified,
  .check "Vollmacht, Bevollmächtigter und Vollmachtgeber sind einzeln bezeichnet"
    (!f.id.isEmpty && !f.proxy.isEmpty && f.proxy != f.context.person)]

def Power.established (f : Power) (source : String) : Guard := .all [f.identified,
  f.grant.forSubject f.context f.context.person f.id source "Erteilung genau dieser Vollmacht ist rechtlich belegt" f.context.asOf,
  f.grant.forRecipient f.proxy source,
  fact source "Die konkrete Vollmacht besteht unabhängig von den gesondert geprüften besonderen Befugnissen fort"
    f.legallyInForceApartFromSpecialRequirements]

def Power.sameFile (a b : Power) : Bool :=
  sameCase a.context b.context && a.id == b.id && a.proxy == b.proxy &&
  a.grant.eventId == b.grant.eventId && a.grant.event.time == b.grant.event.time

namespace Form

inductive Decision where
  | grantConsent1829 | revokeConsent1829 | withholdConsent1829
  | accommodation1831 | consentToRestriction1831
  | consentToCompulsoryMeasure1832 | placementUnder1832Four
  deriving BEq, DecidableEq, Repr

def Decision.source : Decision → String
  | .grantConsent1829 | .revokeConsent1829 | .withholdConsent1829 => medicalConsentId
  | .accommodation1831 | .consentToRestriction1831 => libertyScopeId
  | .consentToCompulsoryMeasure1832 | .placementUnder1832Four => coerciveScopeId

def Decision.description : Decision → String
  | .grantConsent1829 => "Einwilligung nach der Verweisung auf § 1829"
  | .revokeConsent1829 => "Widerruf einer Einwilligung nach der Verweisung auf § 1829"
  | .withholdConsent1829 => "Nichteinwilligung nach der Verweisung auf § 1829"
  | .accommodation1831 => "Unterbringung nach § 1831"
  | .consentToRestriction1831 => "Einwilligung in die Maßnahme nach § 1831 Absatz 4"
  | .consentToCompulsoryMeasure1832 => "Einwilligung in die Maßnahme nach § 1832"
  | .placementUnder1832Four => "Verbringung nach § 1832 Absatz 4"

structure SpecialScope where
  power : Power
  grantWritten : Evidence := .unknown
  clauses : List Decision := []
  clausesCompletelyReviewed : Evidence := .unknown
  deriving Repr

structure Review where
  power : Power
  exactDecision : Decision
  measure : String
  classifiedAsStatutoryDecision : Evidence := .unknown
  recordedSpecialScope : Option SpecialScope := none
  deriving Repr

def Review.specialRuleApplies (f : Review) : Guard := .all [f.power.identified,
  .check "Konkrete Maßnahme ist im geprüften Zeitraum eigenständig bezeichnet" !f.measure.isEmpty,
  fact f.exactDecision.source "Die rechtlich eingeordnete Entscheidung fällt unter die konkret benannte gesetzliche Verweisung"
    f.classifiedAsStatutoryDecision]

def Review.formAndScopeSatisfied (f : Review) : Guard := .all [f.specialRuleApplies, f.power.established writingId,
  match f.recordedSpecialScope with
  | some scope =>
    if f.power.sameFile scope.power && f.power.context.asOf == scope.power.context.asOf then .all [
      fact writingId "Genau diese Vollmacht wurde nach dem zugeordneten Rechtsbefund schriftlich erteilt" scope.grantWritten,
      if scope.clauses.contains f.exactDecision then .top else
        match scope.clausesCompletelyReviewed with
        | .yes => .bottom
        | .disputed => fact f.exactDecision.source "Ausdrücklicher Regelungsumfang des Vollmachtsdokuments ist streitig" .disputed
        | _ => gap f.exactDecision.source "Ausdrückliche Deckung dieser Entscheidung ist durch vollständige Auswertung geprüft"]
    else gap writingId "Schriftform und ausdrücklicher Umfang betreffen dasselbe Erteilungsereignis, dieselbe Vollmacht und denselben Stichtag"
  | none => gap writingId "Schriftform und ausdrückliche Deckung sind für diese Vollmacht festgestellt"]

def Review.findings (f : Review) : List (Branch String) :=
  let subject := f.measure ++ " · " ++ f.exactDecision.description
  [branch subject "specific-decision-requires-written-express-power" [writingId, f.exactDecision.source]
    "Die genau bezeichnete Entscheidung setzt schriftliche Vollmachtserteilung und ausdrückliche Deckung voraus."
    f.specialRuleApplies,
   branch subject "document-meets-statutory-form-and-scope" [writingId, f.exactDecision.source]
    "Die bezeichnete Vollmacht erfüllt diese Form- und Umfangsanforderung. Weitere rechtliche Voraussetzungen der konkreten Maßnahme sind gesondert."
    f.formAndScopeSatisfied]

end Form

namespace Oversight

structure Review where
  power : Power
  control : ControlQualifiers
  assigned : Option Scope.ControlReview := none
  deriving Repr

def Review.exactContext (f : Review) : Guard := .all [f.power.established controlAppointmentId,
  .check "Kontrollbefund gehört zur selben Person, Vollmacht, Stellvertretung und Prüfung"
    (sameCase f.power.context f.control.context && f.power.context.asOf == f.control.context.asOf &&
      f.power.id == f.control.power && f.power.proxy == f.control.proxy)]

def Review.rightsExercisePrevented (f : Review) : Guard := .all [f.exactContext,
  fact cannotExerciseRightsId "Vollmachtgeber kann seine Rechte gegenüber diesem Bevollmächtigten nicht mehr ausüben"
    f.control.inabilityToExerciseOwnRights,
  fact cannotExerciseRightsId "Dieses Unvermögen beruht auf einer Krankheit oder Behinderung" f.control.causedByIllnessOrDisability]

def Review.concreteDepartureIndicated (f : Review) : Guard := .all [f.exactContext,
  fact reliableIndicationsId "Konkrete Anhaltspunkte für die rechtlich eingeordnete Abweichung sind festgestellt" f.control.concreteIndications,
  .any [fact reliableIndicationsId "Besorgung entspricht der Vereinbarung voraussichtlich nicht" f.control.contraryToAgreement,
    fact reliableIndicationsId "Besorgung entspricht dem erklärten Willen voraussichtlich nicht" f.control.contraryToExpressedWill,
    fact reliableIndicationsId "Besorgung entspricht dem mutmaßlichen Willen voraussichtlich nicht" f.control.contraryToPresumedWill]]

def Review.appointmentRequired (f : Review) : Guard := .all [f.exactContext, f.control.qualifies controlAppointmentId]

def Review.exactAssignment (f : Review) : Guard := .all [f.appointmentRequired,
  match f.assigned with
  | some a => .all [
    .check "Übertragene Kontrolle betrifft genau die vorliegende Vollmacht, Prüfung und denselben Bevollmächtigten"
      (sameCase a.control.context f.control.context && a.control.context.asOf == f.control.context.asOf &&
        a.control.power == f.power.id && a.control.proxy == f.power.proxy),
    ({ a with control := f.control } : Scope.ControlReview).proxyRightsAssigned]
  | none => gap controlAppointmentId "Wirksame Bestellung und Zuweisung für diese Kontrollvollmacht sind belegt"]

def Review.findings (f : Review) : List (Branch String) :=
  [branch f.power.id "rights-cannot-be-exercised-by-principal" [cannotExerciseRightsId]
     "Für die zugeordnete Vollmacht kann der Vollmachtgeber seine Rechte gegenüber dem Bevollmächtigten krankheits- oder behinderungsbedingt nicht mehr ausüben."
     f.rightsExercisePrevented,
   branch f.power.id "concrete-grounds-indicate-wrong-management" [reliableIndicationsId]
     "Konkrete Anhaltspunkte lassen im bezeichneten Umfang von einer von Vereinbarung oder Willen abweichenden Besorgung ausgehen."
     f.concreteDepartureIndicated,
   branch f.power.id "control-carer-required-for-power" [controlAppointmentId]
     "Für diese Vollmacht ist bei festgestellter Erforderlichkeit ein Kontrollbetreuer zu bestellen." f.appointmentRequired,
   branch f.power.id "this-power-actually-assigned-for-oversight" [controlAppointmentId]
     "Die gerichtlich wirksame Bestellung erfasst die Kontrolle der genau zugeordneten Vollmacht."
     f.exactAssignment (f.assigned.bind (·.office.effectTime))]

end Oversight

inductive MeasureKind where
  | suspension | liftSuspension | approvalOfRevocation
  deriving BEq, Repr

structure CourtMeasure where
  context : CaseRef
  court : String
  reference : String
  powerId : String
  powerGrant : String
  kind : MeasureKind
  issued : CaseEvent := {}
  effective : CaseEvent := {}
  exactContentAndProcedureEstablished : Evidence := .unknown
  deriving Repr

def CourtMeasure.applies (f : CourtMeasure) (p : Power) (kind : MeasureKind) (source : String) : Guard := .all [
  .check "Gerichtlicher Akt gilt genau der bezeichneten Art, der Vollmacht und ihrem Erteilungsereignis"
    (sameCase f.context p.context && f.powerId == p.id && f.powerGrant == p.grant.eventId && f.kind == kind),
  f.issued.forSubject f.context f.court f.reference source "Der gerichtliche Beschluss wurde für diesen Gegenstand erlassen" f.context.asOf,
  f.effective.forSubject f.context f.court f.reference source "Der gerichtliche Beschluss ist rechtlich wirksam geworden" f.context.asOf,
  onTime source "Rechtliche Wirksamkeit liegt beim oder nach Erlass desselben Beschlusses"
    f.issued.event.time f.effective.event.time false,
  fact source "Verfahrensrechtliche Wirksamkeit und Inhalt sind für genau diesen gerichtlichen Akt rechtlich bestätigt"
    f.exactContentAndProcedureEstablished]

namespace Suspension

structure Grounds where
  context : CaseRef
  urgentDanger : Evidence := .unknown
  fearedConductContraryToWishes : Evidence := .unknown
  thereforeSubstantialRiskToPerson : Evidence := .unknown
  thereforeSubstantialRiskToAssets : Evidence := .unknown
  obstructsAssignedCarerTasks : Evidence := .unknown
  deriving Repr

def Grounds.dangerGround (f : Grounds) : Guard := .all [
  fact dangerId "Gefahr ist im konkreten Fall dringend" f.urgentDanger,
  fact dangerId "Es droht ein den rechtlich festgestellten Wünschen des Vollmachtgebers widersprechendes Verhalten"
    f.fearedConductContraryToWishes,
  .any [fact dangerId "Gerade dadurch wird die Person des Vollmachtgebers erheblich gefährdet" f.thereforeSubstantialRiskToPerson,
    fact dangerId "Gerade dadurch wird das Vermögen des Vollmachtgebers erheblich gefährdet" f.thereforeSubstantialRiskToAssets]]

def Grounds.obstructionGround (f : Grounds) : Guard :=
  fact obstructionId "Bevollmächtigter behindert den Betreuer bei seinen Aufgaben in der konkret zugeordneten Betreuung"
    f.obstructsAssignedCarerTasks

def Grounds.either (f : Grounds) : Guard := .any [f.dangerGround, f.obstructionGround]

structure Review where
  power : Power
  grounds : Grounds
  office : Scope.Facts
  reviewedArea : Area
  relationshipToThisPowerEstablished : Evidence := .unknown
  order : Option CourtMeasure := none
  document : String
  deliveryOfInstrument : CaseEvent := {}
  deriving Repr

def Review.qualifiedRelation (f : Review) : Guard :=
  let c := f.power.context
  .all [f.power.established suspensionId, f.office.active suspensionId, f.office.assignment f.reviewedArea suspensionId,
    .check "Maßgeblicher Gefahrenbefund und bestehende Betreueraufgabe betreffen dieselbe Sache und denselben Zeitpunkt"
      (sameCase c f.grounds.context && c.asOf == f.grounds.context.asOf && sameCase c f.office.order.context &&
        c.asOf == f.office.order.context.asOf && !f.document.isEmpty),
    fact suspensionId "Gerade diese Vollmacht, Urkunde und zugewiesene Aufgabe sind vom gesetzlichen Gefahren- oder Behinderungsbefund erfasst"
      f.relationshipToThisPowerEstablished]

def Review.courtMaySuspend (f : Review) : Guard := .all [f.qualifiedRelation, f.grounds.either]

def Review.suspensionEffective (f : Review) : Guard := .all [f.courtMaySuspend,
  match f.order with
  | some o => .all [o.applies f.power .suspension suspensionId,
    .check "Rechtlich erheblicher Gefahren- oder Behinderungsbefund betrifft den Erlasszeitpunkt"
      (o.issued.event.time == some f.grounds.context.asOf)]
  | none => gap suspensionId "Wirksame gerichtliche Anordnung des Ausübungsverbots und der Urkundenherausgabe ist belegt"]

def Review.instrumentHandedOver (f : Review) : Guard := .all [f.suspensionEffective,
  match f.order with
  | some o => .all [f.deliveryOfInstrument.forSubject o.context f.power.proxy f.document suspensionId
      "Bevollmächtigter hat die Urkunde zu genau dieser Vollmacht herausgegeben" o.context.asOf,
    f.deliveryOfInstrument.forRecipient f.office.order.holder suspensionId,
    onTime suspensionId "Herausgabe liegt beim oder nach Wirksamwerden der gerichtlichen Anordnung"
      o.effective.event.time f.deliveryOfInstrument.event.time false]
  | none => gap suspensionId "Rechtlich zugeordneter Herausgabebeschluss ist belegt"]

def Review.findings (f : Review) : List (Branch String) :=
  [branch f.power.id "urgent-danger-ground" [dangerId]
    "Die dringende Gefahr betrifft ein den Wünschen widersprechendes Verhalten und die dadurch erhebliche Gefährdung."
    (.all [f.qualifiedRelation, f.grounds.dangerGround]),
   branch f.power.id "obstruction-ground" [obstructionId]
    "Der Bevollmächtigte behindert die konkret zugewiesene Betreueraufgabe."
    (.all [f.qualifiedRelation, f.grounds.obstructionGround]),
   branch f.power.id "court-may-suspend-and-demand-instrument" [suspensionId]
    "Das Gericht kann das Ausüben der Vollmacht untersagen und die Herausgabe der Urkunde an den Betreuer anordnen."
    f.courtMaySuspend,
   branch f.power.id "court-suspended-and-ordered-delivery" [suspensionId]
    "Das gerichtliche Ausübungsverbot und die Anordnung der Herausgabe sind für diese Vollmacht wirksam geworden."
    f.suspensionEffective (f.order.bind (·.effective.event.time)),
   branch f.document "instrument-actually-delivered-after-suspension" [suspensionId]
    "Die bezeichnete Vollmachtsurkunde wurde dem zuständigen Betreuer herausgegeben."
    f.instrumentHandedOver f.deliveryOfInstrument.event.time]

structure Lift where
  original : Review
  later : Grounds
  samePowerAndHindranceSituation : Evidence := .unknown
  orderStillActiveBeforeChange : Evidence := .unknown
  powerStillExistsAtReturn : Evidence := .unknown
  lifting : Option CourtMeasure := none
  includesReturnOfOriginal : Evidence := .unknown
  returnDelivery : CaseEvent := {}
  deriving Repr

def Lift.mustLift (f : Lift) : Guard := .all [f.original.suspensionEffective,
  .check "Späterer Befund betrifft dieselbe Person und Betreuungssache"
    (sameCase f.original.power.context f.later.context),
  onTime liftId "Wegfall wird nach dem Wirksamwerden der ausübungshemmenden Anordnung festgestellt"
    (f.original.order.bind (·.effective.event.time)) (some f.later.context.asOf),
  fact liftId "Der spätere Befund betrifft genau diese Vollmacht und dieselbe Ausübungsanordnung"
    f.samePowerAndHindranceSituation,
  fact liftId "Die gerichtliche Anordnung bestand vor der Änderung fort" f.orderStillActiveBeforeChange,
  .deny f.later.either]

def Lift.mustRequireReturn (f : Lift) : Guard := .all [f.mustLift,
  fact returnId "Die von genau dieser Anordnung betroffene Vollmacht ist im maßgeblichen Zeitpunkt nicht erloschen"
    f.powerStillExistsAtReturn]

def Lift.liftEffective (f : Lift) : Guard := .all [f.mustLift,
  match f.lifting with
  | some o => .all [o.applies f.original.power .liftSuspension liftId,
    .check "Aufhebungsbeschluss betrifft den rechtlich geprüften Zeitpunkt des Wegfalls"
      (o.issued.event.time == some f.later.context.asOf)]
  | none => gap liftId "Wirksamer Aufhebungsbeschluss für dieselbe Vollmacht ist belegt"]

def Lift.courtOrderedReturn (f : Lift) : Guard := .all [f.liftEffective, f.mustRequireReturn,
  fact returnId "Die Aufhebung enthält die konkrete Verpflichtung zur Rückgabe an den Bevollmächtigten"
    f.includesReturnOfOriginal]

def Lift.instrumentReturned (f : Lift) : Guard := .all [f.courtOrderedReturn, f.original.instrumentHandedOver,
  match f.lifting with
  | some o => .all [f.returnDelivery.forSubject o.context f.original.office.order.holder f.original.document returnId
      "Der betroffene Betreuer hat die genau bezeichnete Urkunde zurückgegeben" o.context.asOf,
    f.returnDelivery.forRecipient f.original.power.proxy returnId,
    onTime returnId "Rückgabe folgt der wirksamen gerichtlichen Verpflichtung" o.effective.event.time f.returnDelivery.event.time false]
  | none => gap returnId "Die konkrete gerichtliche Rückgabepflicht ist der Rückgabe zeitlich zugeordnet"]

def Lift.findings (f : Lift) : List (Branch String) :=
  let power := f.original.power.id
  [branch power "court-must-lift-when-both-routes-no-longer-apply" [liftId]
    "Das Gericht hat die Anordnung nach dem festgestellten Wegfall der Voraussetzungen aufzuheben."
    f.mustLift (some f.later.context.asOf),
   branch power "suspension-actually-lifted" [liftId] "Die Aufhebung des Ausübungsverbots ist wirksam geworden."
    f.liftEffective (f.lifting.bind (·.effective.event.time)),
   branch power "court-must-require-return-when-power-still-subsists" [returnId]
    "Bei fortbestehender Vollmacht muss das Gericht den Betreuer zur Rückgabe der Vollmachtsurkunde verpflichten."
    f.mustRequireReturn (some f.later.context.asOf),
   branch f.original.document "instrument-returned-after-lift" [returnId]
    "Die konkret bezeichnete Urkunde wurde nach Wirksamwerden der Rückgabeanordnung zurückgegeben."
    f.instrumentReturned f.returnDelivery.event.time]

end Suspension

namespace Revocation

inductive Extent where
  | whole | part (id : String) | unknown | disputed
  deriving BEq, Repr

def Extent.identified (f : Extent) : Guard :=
  match f with
  | .whole => .top
  | .part id => .check "Zu widerrufender Teil der Vollmacht ist eigenständig bezeichnet" !id.isEmpty
  | .unknown => gap guardedRevocationId "Widerrufsgegenstand und Reichweite sind bestimmt"
  | .disputed => fact guardedRevocationId "Widerrufsumfang ist streitig" .disputed

inductive Recipient where
  | privateParty (name : String) (legallyAuthorizedRecipient : Evidence)
      (approvalPresented : Evidence) (promptRefusalForMissingProof : Evidence)
  | publicBody (name : String) (legallyQualifiesUnder1858Three : Evidence)
  | unknown | disputed
  deriving Repr

structure Review where
  power : Power
  office : Scope.Facts
  area : Area
  extent : Extent
  concernsSamePowerAndScope : Evidence := .unknown
  coversPersonalCare : Evidence := .unknown
  coversEssentialAssetCare : Evidence := .unknown
  prospectiveInjurySufficientlyLikely : Evidence := .unknown
  seriousImpactOnPerson : Evidence := .unknown
  seriousImpactOnAssets : Evidence := .unknown
  milderMeansSuitable : Evidence := .unknown
  approval : Option CourtMeasure := none
  approvedExtent : Extent := .unknown
  declarationOffice : Option Scope.Facts := none
  withdrawalDeclared : CaseEvent := {}
  withdrawal : CaseEvent := {}
  receiptMatchesDeclaredRevocation : Evidence := .unknown
  recipient : Recipient := .unknown
  document : String
  deliveryOrderedAlongsideApproval : CaseEvent := {}
  deliveryBindsExactInstrument : Evidence := .unknown
  documentHandedOver : CaseEvent := {}
  deriving Repr

def Review.protectedExtent (f : Review) : Guard := .all [f.extent.identified,
  .any [fact guardedRevocationId "Widerruf erfasst Befugnisse in der Personensorge" f.coversPersonalCare,
    fact guardedRevocationId "Widerruf erfasst einen wesentlichen Bereich der Vermögenssorge" f.coversEssentialAssetCare]]

def Review.canSeekRevocation (f : Review) : Guard := .all [f.power.established guardedRevocationId,
  f.office.active guardedRevocationId, f.office.assignment f.area guardedRevocationId, f.protectedExtent,
  .check "Betreuerzuständigkeit und Risikobefund sind derselben Betreuung und demselben Zeitpunkt zugeordnet"
    (sameCase f.power.context f.office.order.context && f.power.context.asOf == f.office.order.context.asOf),
  fact guardedRevocationId "Die zugewiesene Zuständigkeit und der konkrete Widerruf betreffen dieselbe Vollmacht und ihren bezeichneten Umfang"
    f.concernsSamePowerAndScope,
  fact guardedRevocationId "Bei Fortbestand der Vollmacht droht mit hinreichender Wahrscheinlichkeit eine künftige Rechtsverletzung"
    f.prospectiveInjurySufficientlyLikely,
  .any [fact guardedRevocationId "Die hinreichend wahrscheinliche Verletzung betrifft die Person in erheblicher Schwere" f.seriousImpactOnPerson,
    fact guardedRevocationId "Die hinreichend wahrscheinliche Verletzung betrifft das Vermögen in erheblicher Schwere" f.seriousImpactOnAssets],
  absent guardedRevocationId "Mildere Maßnahmen erscheinen zur Abwehr des konkreten Schadens geeignet" f.milderMeansSuitable]

def Review.approvalRequired (f : Review) : Guard := .all [f.power.identified, f.protectedExtent]

def Review.approvalForExactRevocation (f : Review) : Guard := .all [f.canSeekRevocation,
  match f.approval with
  | some a => .all [a.applies f.power .approvalOfRevocation approvalId,
    f.approvedExtent.identified,
    .check "Genehmigung erfasst genau den zu widerrufenden Teil oder die gesamte geprüfte Vollmacht"
      (f.extent == f.approvedExtent),
    .check "Risikobefund und Gerichtsbeschluss sind für denselben Erlasszeitpunkt festgestellt"
      (a.issued.event.time == some f.power.context.asOf),
    a.effective.forRecipient f.office.order.holder approvalId]
  | none => gap approvalId "Rechtskräftige und gegenüber dem konkreten Betreuer erklärte Genehmigung dieses Widerrufs ist belegt"]

def Review.authorizedAtDeclaration (f : Review) : Guard :=
  let assigned := f.office.order
  .all [onTime approvalId "Abgabe liegt beim oder nach dem Wirksamwerden der zugeordneten Bestellung"
      f.office.effectTime f.withdrawalDeclared.event.time false,
    match f.declarationOffice with
    | some historic =>
      let earlier := historic.order
      .all [.check "Historische Bestellung, Person und Prüfung passen genau zum Erklärenden bei Abgabe"
        (sameCase earlier.context assigned.context && earlier.holder == assigned.holder &&
          earlier.court == assigned.court && earlier.reference == assigned.reference &&
          earlier.issued.eventId == assigned.issued.eventId && earlier.issued.event.time == assigned.issued.event.time &&
          f.withdrawalDeclared.event.time == some earlier.context.asOf),
        historic.active approvalId, historic.assignment f.area approvalId]
    | none => gap approvalId "Amt und Aufgabenbereich des erklärenden Betreuers sind für den Zeitpunkt der Abgabe belegt"]

def Review.declaredInExactExtent (f : Review) (a : CourtMeasure) (recipient : String) : Guard := .all [
  f.authorizedAtDeclaration,
  f.withdrawalDeclared.forSubject a.context f.office.order.holder a.reference approvalId
    "Der Betreuer hat die genau genehmigte Widerrufserklärung abgegeben" a.context.asOf,
  f.withdrawalDeclared.forRecipient recipient approvalId,
  f.withdrawal.forSubject a.context f.office.order.holder a.reference approvalId
    "Rechtlich maßgeblicher Zugang der genau bezeichneten Widerrufserklärung ist belegt" a.context.asOf,
  f.withdrawal.forRecipient recipient approvalId,
  fact approvalId "Zugang betrifft genau die zuvor abgegebene Erklärung in demselben Umfang" f.receiptMatchesDeclaredRevocation,
  onTime approvalId "Zugang liegt bei oder nach der Abgabe der Widerrufserklärung"
    f.withdrawalDeclared.event.time f.withdrawal.event.time false]

private def presentationRequirement (presented refused : Evidence) : Guard :=
  if presented == .yes && refused == .yes then
    fact approvalId "Nachgewiesene Vorlage und festgestellte Zurückweisung gerade wegen fehlender Vorlage widersprechen sich" .disputed
  else .any [fact approvalId "Die gerichtliche Genehmigung ist dem Erklärungsempfänger vorgelegt" presented,
    absent approvalId "Empfänger hat gerade wegen fehlender Vorlage unverzüglich zurückgewiesen" refused]

def Review.privateRevocationEffective (f : Review) : Guard := .all [f.approvalForExactRevocation,
  match f.approval, f.recipient with
  | some a, .privateParty who legallyRecipient presented refused => .all [f.declaredInExactExtent a who,
    fact approvalId "Adressat ist für die rechtlich einschlägige Erklärung nach §§ 167 und 168 BGB wirksam bestimmt"
      legallyRecipient,
    onTime approvalId "Bei einseitiger privater Erklärung liegt die wirksame Genehmigung bereits vor der Abgabe vor"
      a.effective.event.time f.withdrawalDeclared.event.time,
    presentationRequirement presented refused]
  | _, .publicBody .. => .bottom
  | _, .disputed => fact approvalId "Art oder Rolle des Erklärungsempfängers ist streitig" .disputed
  | _, _ => gap approvalId "Empfänger und rechtzeitige Genehmigung der privaten Erklärung sind bestimmt"]

def Review.followingPublicApprovalEffective (f : Review) : Guard := .all [f.approvalForExactRevocation,
  match f.approval, f.recipient with
  | some a, .publicBody who qualifies => .all [f.declaredInExactExtent a who,
    fact approvalId "Die einseitige Erklärung ist gegenüber diesem Gericht oder dieser Behörde rechtlich von § 1858 Absatz 3 erfasst"
      qualifies,
    onTime approvalId "Der ohne vorherige Genehmigung vorgenommene öffentliche Verfahrensakt geht der Rechtskraft voraus"
      f.withdrawal.event.time a.effective.event.time]
  | _, .privateParty .. => .bottom
  | _, .disputed => fact approvalId "Rechtlich einschlägiger Verfahrensempfänger ist streitig" .disputed
  | _, _ => gap approvalId "Öffentlicher Verfahrensempfänger und Zeitpunkt der Rechtskraft sind bestimmt"]

def Review.orderForInstrument (f : Review) : Guard := .all [f.approvalForExactRevocation,
  .check "Vollmachtsurkunde ist eigenständig bezeichnet" !f.document.isEmpty,
  match f.approval with
  | some a => .all [
    f.deliveryOrderedAlongsideApproval.forSubject a.context a.court a.reference approveDocumentId
      "Das Gericht ordnet die Herausgabe mit genau diesem Genehmigungsbeschluss an" a.context.asOf,
    .check "Herausgabeanordnung gehört zum Wirksamwerden derselben Genehmigung"
      (f.deliveryOrderedAlongsideApproval.event.time == a.effective.event.time),
    fact approveDocumentId "Angesprochener Bevollmächtigter und genau die von der Genehmigung betroffene Urkunde sind identifiziert"
      f.deliveryBindsExactInstrument]
  | none => gap approveDocumentId "Wirksamer gemeinsamer Genehmigungs- und Herausgabebeschluss ist belegt"]

def Review.instrumentDelivered (f : Review) : Guard := .all [f.orderForInstrument,
  match f.approval with
  | some a => .all [f.documentHandedOver.forSubject a.context f.power.proxy f.document approveDocumentId
      "Der bezeichnete Bevollmächtigte hat genau die angeordnete Vollmachtsurkunde herausgegeben" a.context.asOf,
    f.documentHandedOver.forRecipient f.office.order.holder approveDocumentId,
    onTime approveDocumentId "Herausgabe liegt bei oder nach der wirksamen gerichtlichen Anordnung"
      f.deliveryOrderedAlongsideApproval.event.time f.documentHandedOver.event.time false]
  | none => gap approveDocumentId "Wirksame gerichtliche Herausgabeanordnung ist belegt"]

def Review.findings (f : Review) : List (Branch String) :=
  [branch f.power.id "substantive-conditions-for-protected-revocation" [guardedRevocationId]
     "Für den bezeichneten geschützten Widerruf sind die erhebliche hinreichend wahrscheinliche Gefahr und das Fehlen geeigneter milderer Maßnahmen belegt."
     f.canSeekRevocation,
   branch f.power.id "court-approval-required-for-this-revocation" [approvalId]
     "Der Widerruf in diesem geschützten Bereich bedarf der betreuungsgerichtlichen Genehmigung."
     f.approvalRequired,
   branch f.power.id "court-approved-this-revocation" [approvalId]
     "Der Beschluss zur genau bezeichneten Genehmigung ist rechtskräftig und für den Betreuer wirksam geworden."
     f.approvalForExactRevocation (f.approval.bind (·.effective.event.time)),
   branch f.power.id "private-revocation-effect" [approvalId]
     "Die private Widerrufserklärung ist für den geprüften Umfang nach zugeordneter Vorabgenehmigung erfolgt."
     f.privateRevocationEffective f.withdrawal.event.time,
   branch f.power.id "public-declaration-becomes-effective-on-later-approval" [approvalId]
     "Im gesondert rechtlich eingeordneten Verfahrenszweig wird der bereits erklärte Widerruf mit Rechtskraft der Genehmigung wirksam."
     f.followingPublicApprovalEffective (f.approval.bind (·.effective.event.time)),
   branch f.document "delivery-ordered-with-approval" [approveDocumentId]
     "Mit der Genehmigung hat das Gericht die Herausgabe der zugeordneten Vollmachtsurkunde an den Betreuer angeordnet."
     f.orderForInstrument f.deliveryOrderedAlongsideApproval.event.time,
   branch f.document "instrument-delivered-under-revocation-order" [approveDocumentId]
     "Die bei Genehmigung des Widerrufs angeforderte Urkunde wurde konkret herausgegeben."
     f.instrumentDelivered f.documentHandedOver.event.time]

end Revocation

namespace Examples
open AdultCareAppointment
open GermanLegalLean.BGB.KinshipAndParentage (Event)

private def ctx : CaseRef := ⟨"Verfahren 7-X", "Kaya", 150⟩
private def atTime (t : Tick) : CaseRef := { ctx with asOf := t }
private def court := "Betreuungsgericht X"
private def carer := "Lina"
private def proxy := "Toni"
private def powerKey := "Vorsorgevollmacht VP9"
private def instrument := "Urkunde U91"
private def area : Area := .proxyOversight powerKey
private def event (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known t, .yes⟩
private def powerAt (t : Tick) : Power :=
  ⟨atTime t, proxy, powerKey, event "Erteilung E4" ctx.person proxy powerKey 15, .yes⟩
private def officeAt (t : Tick) : Scope.Facts := {
  order := {
    context := atTime t, court, reference := "Bestellung B17", holder := carer,
    issued := event "Erlass B17" court "Akte" "Bestellung B17" 42,
    appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "Bekanntgabe B17" court carer "Bestellung B17" 48) },
  assignments := [⟨area, .yes, .yes⟩], completeAssignmentList := .yes,
  effectBasis := .ordinary ⟨atTime 42, court, "Bestellung B17", "Erlass B17", some 49, .yes⟩,
  stillOperativeInThisCase := .yes }
private def measure (id : String) (kind : MeasureKind) (issued effective : Tick) : CourtMeasure := {
  context := ctx, court, reference := id, powerId := powerKey, powerGrant := (powerAt issued).grant.eventId, kind,
  issued := event (id ++ "-ERLASS") court "Akte" id issued,
  effective := event (id ++ "-WIRKSAM") court carer id effective,
  exactContentAndProcedureEstablished := .yes }

private def doc : Selection.DocumentHolder := {
  context := ctx, holder := "Ava", court, document := instrument, procedureReference := "Einleitung E70",
  knowledge := event "Kenntnis K2" "Ava" "Akte" "Einleitung E70" 28,
  kind := .authorization, possessesDocument := .yes,
  representsPersonsLegalDeclaration := .yes, personWasAdultForProceeding := .yes }
private def reported : Notice.Facts := {
  holder := doc, procedureOpened := event "Einleitung E70" court "Akte" doc.procedureReference 25,
  noticeToCourt := event "Unterrichtung H5" doc.holder court doc.document 30,
  notifiedWithoutUndueDelay := .yes,
  copyDemand := event "Abschrift D3" court doc.holder doc.document 33,
  copySubmitted := event "Abschrift S1" doc.holder court doc.document 35 }
private def prematureCommunications : Notice.Facts := { reported with
  holder := { doc with knowledge := event "Kenntnis K2" "Ava" "Akte" "Einleitung E70" 18 },
  noticeToCourt := event "Unterrichtung H5" doc.holder court doc.document 19,
  copyDemand := event "Abschrift D3" court doc.holder doc.document 18,
  copySubmitted := event "Abschrift S1" doc.holder court doc.document 19 }

private def types : List Form.Decision := [.grantConsent1829, .revokeConsent1829, .withholdConsent1829,
  .accommodation1831, .consentToRestriction1831, .consentToCompulsoryMeasure1832, .placementUnder1832Four]
private def written : Form.SpecialScope := ⟨powerAt 78, .yes, types, .yes⟩
private def form (kind : Form.Decision) : Form.Review :=
  ⟨powerAt 78, kind, "Maßnahme R71", .yes, some written⟩
private def onlyConsent : Form.Review := { form .withholdConsent1829 with
  recordedSpecialScope := some { written with clauses := [.grantConsent1829] } }
private def foreignWriting : Form.Review := { form .grantConsent1829 with
  recordedSpecialScope := some { written with power := { written.power with grant := { written.power.grant with eventId := "Zweite Erteilung" } } } }

private def control : ControlQualifiers := {
  context := atTime 42, power := powerKey, proxy, powerStillInForce := .yes,
  inabilityToExerciseOwnRights := .yes, causedByIllnessOrDisability := .yes,
  concreteIndications := .yes, contraryToAgreement := .no, contraryToExpressedWill := .no,
  contraryToPresumedWill := .yes, controlNeeded := .yes }
private def oversight : Oversight.Review := {
  power := powerAt 42, control, assigned := some { office := officeAt 150, control } }

private def original : Suspension.Review := {
  power := powerAt 64, grounds := ⟨atTime 64, .yes, .yes, .no, .yes, .no⟩,
  office := officeAt 64, reviewedArea := area, relationshipToThisPowerEstablished := .yes,
  order := some (measure "Untersagung U7" .suspension 64 66), document := instrument,
  deliveryOfInstrument := event "HERAUSGABE Z3" proxy carer instrument 69 }
private def obstruction : Suspension.Review := { original with grounds := ⟨atTime 64, .no, .no, .no, .no, .yes⟩ }
private def restored : Suspension.Lift := {
  original, later := ⟨atTime 90, .no, .no, .no, .no, .no⟩,
  samePowerAndHindranceSituation := .yes, orderStillActiveBeforeChange := .yes,
  powerStillExistsAtReturn := .yes, lifting := some (measure "Aufhebung A2" .liftSuspension 90 93),
  includesReturnOfOriginal := .yes,
  returnDelivery := event "RÜCKGABE R3" carer proxy instrument 96 }

private def privateWithdrawal : Revocation.Review := {
  power := powerAt 105, office := officeAt 105, area, extent := .part "Personalangelegenheiten", concernsSamePowerAndScope := .yes,
  coversPersonalCare := .yes, coversEssentialAssetCare := .no,
  prospectiveInjurySufficientlyLikely := .yes, seriousImpactOnPerson := .yes, seriousImpactOnAssets := .no,
  milderMeansSuitable := .no,
  approval := some (measure "Genehmigung R7" .approvalOfRevocation 105 109), approvedExtent := .part "Personalangelegenheiten",
  declarationOffice := some (officeAt 112),
  withdrawalDeclared := event "ABGABE W10" carer proxy "Genehmigung R7" 112,
  withdrawal := event "ZUGANG W10" carer proxy "Genehmigung R7" 113,
  receiptMatchesDeclaredRevocation := .yes, recipient := .privateParty proxy .yes .yes .no,
  document := instrument, deliveryOrderedAlongsideApproval := event "Anordnung A4" court "Akte" "Genehmigung R7" 109,
  deliveryBindsExactInstrument := .yes, documentHandedOver := event "Aushändigung A5" proxy carer instrument 115 }
private def earlyPrivate := { privateWithdrawal with
  declarationOffice := some (officeAt 104), withdrawalDeclared := event "ABGABE W10" carer proxy "Genehmigung R7" 104 }
private def submittedToPublicBody : Revocation.Review := { privateWithdrawal with
  declarationOffice := some (officeAt 101),
  withdrawalDeclared := event "ABGABE W7" carer "Behörde Y" "Genehmigung R7" 101,
  withdrawal := event "ZUGANG W7" carer "Behörde Y" "Genehmigung R7" 103,
  recipient := .publicBody "Behörde Y" .yes }
private def submittedBeforeOffice : Revocation.Review := { submittedToPublicBody with
  declarationOffice := some (officeAt 35),
  withdrawalDeclared := event "ABGABE W7" carer "Behörde Y" "Genehmigung R7" 35,
  withdrawal := event "ZUGANG W7" carer "Behörde Y" "Genehmigung R7" 36 }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem notice_duty_and_court_copy_power_use_their_own_trigger :
  yes reported.noticeOwed ∧ yes reported.noticePerformed ∧ yes reported.copyDemanded ∧ yes reported.copyReceived ∧
  openBy ({ reported with holder := { doc with knowledge := {} } } : Notice.Facts).noticeOwed ∧
  yes ({ reported with holder := { doc with knowledge := {} } } : Notice.Facts).courtMayDemandCopy ∧
  no ({ reported with holder := { doc with kind := .directive } } : Notice.Facts).copyDemanded ∧
  no ({ reported with copyDemand := { reported.copyDemand with subject := "Andere Urkunde" } } : Notice.Facts).copyDemanded ∧
  no prematureCommunications.noticeOwed ∧ no prematureCommunications.noticePerformed ∧
  no prematureCommunications.copyDemanded ∧ no prematureCommunications.copyReceived ∧
  no ({ reported with notifiedWithoutUndueDelay := .no } : Notice.Facts).noticePerformed := by decide

theorem statutory_special_form_is_exact_to_grant_and_decision :
  (types.all (fun d => ((form d).formAndScopeSatisfied).established)) = true ∧
  no onlyConsent.formAndScopeSatisfied ∧ openBy foreignWriting.formAndScopeSatisfied ∧
  no ({ form .placementUnder1832Four with recordedSpecialScope := some { written with grantWritten := .no } } : Form.Review).formAndScopeSatisfied ∧
  no ({ form .accommodation1831 with recordedSpecialScope := some { written with clauses := [.consentToRestriction1831] } } : Form.Review).formAndScopeSatisfied ∧
  openBy ({ form .revokeConsent1829 with recordedSpecialScope := some { written with clauses := [], clausesCompletelyReviewed := .no } } : Form.Review).formAndScopeSatisfied ∧
  no ({ form .consentToCompulsoryMeasure1832 with classifiedAsStatutoryDecision := .no } : Form.Review).specialRuleApplies := by decide

theorem oversight_requires_exact_causation_grounds_and_need_before_assignment :
  yes oversight.rightsExercisePrevented ∧ yes oversight.concreteDepartureIndicated ∧ yes oversight.appointmentRequired ∧
  yes oversight.exactAssignment ∧
  no ({ oversight with control := { control with inabilityToExerciseOwnRights := .no } } : Oversight.Review).appointmentRequired ∧
  no ({ oversight with control := { control with controlNeeded := .no } } : Oversight.Review).appointmentRequired ∧
  no ({ oversight with control := { control with power := "Andere Vollmacht derselben Person" } } : Oversight.Review).appointmentRequired ∧
  openBy ({ oversight with control := { control with concreteIndications := .unknown } } : Oversight.Review).appointmentRequired ∧
  openBy ({ oversight with assigned := none } : Oversight.Review).exactAssignment := by decide

theorem suspension_needs_either_ground_and_specific_effective_court_order :
  yes original.courtMaySuspend ∧ yes obstruction.courtMaySuspend ∧ yes original.suspensionEffective ∧ yes original.instrumentHandedOver ∧
  no ({ original with grounds := { original.grounds with urgentDanger := .no } } : Suspension.Review).courtMaySuspend ∧
  openBy ({ original with grounds := { original.grounds with fearedConductContraryToWishes := .unknown } } : Suspension.Review).courtMaySuspend ∧
  openBy ({ original with order := none } : Suspension.Review).suspensionEffective ∧
  no ({ original with order := some (measure "Untersagung F7" .suspension 63 66) } : Suspension.Review).suspensionEffective ∧
  no ({ original with deliveryOfInstrument := { original.deliveryOfInstrument with subject := "Urkunde einer anderen Vollmacht" } } : Suspension.Review).instrumentHandedOver := by decide

theorem lifting_requires_both_routes_to_cease_and_return_requires_continuing_power :
  yes restored.mustLift ∧ yes restored.liftEffective ∧ yes restored.mustRequireReturn ∧ yes restored.instrumentReturned ∧
  yes ({ restored with powerStillExistsAtReturn := .no } : Suspension.Lift).mustLift ∧
  no ({ restored with powerStillExistsAtReturn := .no } : Suspension.Lift).mustRequireReturn ∧
  openBy ({ restored with powerStillExistsAtReturn := .unknown } : Suspension.Lift).mustRequireReturn ∧
  no ({ restored with later := { restored.later with obstructsAssignedCarerTasks := .yes } } : Suspension.Lift).mustLift ∧
  openBy ({ restored with later := { restored.later with obstructsAssignedCarerTasks := .unknown } } : Suspension.Lift).mustLift ∧
  no ({ restored with returnDelivery := event "RÜCKGABE R5" carer proxy instrument 92 } : Suspension.Lift).instrumentReturned := by decide

theorem guarded_revocation_separates_milder_means_approval_receipt_and_delivery :
  yes privateWithdrawal.canSeekRevocation ∧ yes privateWithdrawal.approvalForExactRevocation ∧
  yes privateWithdrawal.privateRevocationEffective ∧ yes privateWithdrawal.orderForInstrument ∧ yes privateWithdrawal.instrumentDelivered ∧
  no earlyPrivate.privateRevocationEffective ∧ yes submittedToPublicBody.followingPublicApprovalEffective ∧
  no submittedBeforeOffice.followingPublicApprovalEffective ∧
  openBy ({ submittedToPublicBody with declarationOffice := none } : Revocation.Review).followingPublicApprovalEffective ∧
  no ({ privateWithdrawal with milderMeansSuitable := .yes } : Revocation.Review).canSeekRevocation ∧
  openBy ({ privateWithdrawal with milderMeansSuitable := .unknown } : Revocation.Review).canSeekRevocation ∧
  no ({ privateWithdrawal with approvedExtent := .part "Vermögensvollmacht" } : Revocation.Review).approvalForExactRevocation ∧
  no ({ privateWithdrawal with recipient := .privateParty proxy .yes .no .yes } : Revocation.Review).privateRevocationEffective ∧
  no ({ submittedToPublicBody with recipient := .publicBody "Behörde Y" .no } : Revocation.Review).followingPublicApprovalEffective ∧
  no ({ privateWithdrawal with deliveryOrderedAlongsideApproval := { privateWithdrawal.deliveryOrderedAlongsideApproval with subject := "Anderer Beschluss" } } : Revocation.Review).orderForInstrument := by decide

private def caseRow (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"VOLLMACHTKONTROLLE-" ++ id, description, findings, some ctx.asOf, [], issues⟩

def cases : List PackageCase := [
  caseRow "DOCUMENT-REPORTED-AND-COPY-DEMANDED" "Die Inhaberin erlangt Kenntnis von der Betreuungssache. Die Mitteilung und das wirksame gerichtliche Abschriftenverlangen sind nachgewiesen."
    reported.findings,
  caseRow "NOTICE-KNOWLEDGE-OPEN-COPY-STILL-POSSIBLE" "Ob die Inhaberin von der Einleitung weiß, bleibt offen. Das Gericht kennt das zugeordnete Dokument in der eröffneten Betreuungssache."
    ({ reported with holder := { doc with knowledge := {} } } : Notice.Facts).findings,
  caseRow "COPY-DEMAND-RELATES-TO-DIFFERENT-DOCUMENT" "Die gerichtliche Abschriftenanordnung betrifft eine andere Urkunde."
    ({ reported with copyDemand := { reported.copyDemand with subject := "Andere Urkunde" } } : Notice.Facts).findings,
  caseRow "COMMUNICATIONS-PREDATE-DOCUMENTED-OPENING" "Kenntnis und Abschriftenverlangen sind bei t18 eingetragen, Unterrichtung und Vorlage bei t19. Dieses Betreuungsverfahren wurde erst t25 eröffnet."
    prematureCommunications.findings,
  caseRow "WRITTEN-GRANT-COVERS-ENUMERATED-DECISIONS" "Die schriftliche Vollmacht umfasst jede der sieben konkret geprüften Entscheidungsformen ausdrücklich."
    (types.flatMap (fun d => (form d).findings)) ["Betrachtet werden die Rechtsanforderungen an Form und Umfang der Vollmacht. Weitere rechtliche Voraussetzungen der konkreten Entscheidung sind gesondert."],
  caseRow "AUTHORIZATION-TO-CONSENT-DOES-NOT-COVER-REFUSAL" "Die ausnahmslos erhobenen Klauseln bezeichnen nur die Einwilligung. Geprüft wird die Nichteinwilligung."
    onlyConsent.findings,
  caseRow "WRITING-BELONGS-TO-ANOTHER-GRANT-EVENT" "Der angeführte Schriftformbeleg stammt aus einem anderen Erteilungsvorgang desselben Namens."
    foreignWriting.findings,
  caseRow "SPECIAL-REQUIREMENT-WRITING-REFUTED" "Für die genau zugeordnete Vollmacht ist schriftliche Erteilung ausgeschlossen."
    ({ form .placementUnder1832Four with recordedSpecialScope := some { written with grantWritten := .no } } : Form.Review).findings,
  caseRow "CONTROL-APPOINTMENT-NEEDED-AND-EFFECTIVE" "Ursächliches Unvermögen, konkrete Anhaltspunkte und rechtlicher Kontrollbedarf sind derselben Vollmacht zugeordnet."
    oversight.findings,
  caseRow "CONTROL-CONCRETE-INDICATIONS-OPEN" "Ob konkrete Anhaltspunkte für die festgestellte Abweichung vorliegen, lässt die Akte offen."
    ({ oversight with control := { control with concreteIndications := .unknown } } : Oversight.Review).findings,
  caseRow "CONTROL-NO-NEED-IN-THIS-CASE" "Der Kontrollbedarf ist für diese Vollmacht nach umfassender rechtlicher Prüfung ausdrücklich verneint."
    ({ oversight with control := { control with controlNeeded := .no } } : Oversight.Review).findings,
  caseRow "COURT-SUSPENDS-FOR-URGENT-RISK" "Dringende Gefahr für Vermögen durch nicht den Wünschen entsprechendes Verhalten ist bestätigt. Die wirksame Anordnung wird später befolgt."
    original.findings,
  caseRow "COURT-SUSPENDS-FOR-OBSTRUCTION" "Der Bevollmächtigte behindert die konkret zugewiesene Aufgabe. Der dringende Gefahrenzweig ist ausdrücklich verneint."
    obstruction.findings,
  caseRow "RISK-RELATION-TO-WISHES-OPEN" "Die rechtlich bestätigte Gefahr ist der Abweichung von festgestellten Wünschen noch nicht zugeordnet."
    ({ original with grounds := { original.grounds with fearedConductContraryToWishes := .unknown } } : Suspension.Review).findings,
  caseRow "SUSPENSION-ORDER-OPEN" "Die Anordnung ist statthaft. Ob das Gericht sie auch tatsächlich wirksam erlassen hat, ist offen."
    ({ original with order := none } : Suspension.Review).findings,
  caseRow "LIFT-AND-RETURN-OF-A-SUBSISTING-POWER" "Beide Aussetzungsgründe sind entfallen. Rückgabe folgt der wirksamen Aufhebung und Verpflichtung bei fortbestehender Vollmacht."
    restored.findings,
  caseRow "LIFT-WHEN-POWER-HAS-ENDED" "Die fortbestehende gerichtliche Anordnung wird nach Wegfall der Voraussetzungen aufgehoben. Die Vollmacht selbst ist bereits erloschen."
    ({ restored with powerStillExistsAtReturn := .no } : Suspension.Lift).findings,
  caseRow "RETURN-DEPENDS-ON-UNCERTAIN-SUBSISTENCE" "Die Umstände für die Aufhebung stehen fest. Der Fortbestand der Vollmacht bleibt offen."
    ({ restored with powerStillExistsAtReturn := .unknown } : Suspension.Lift).findings,
  caseRow "ONE-SUSPENSION-GROUND-REMAINS" "Der erste Grund entfällt, die konkrete Behinderung der Betreueraufgabe dauert an."
    ({ restored with later := { restored.later with obstructsAssignedCarerTasks := .yes } } : Suspension.Lift).findings,
  caseRow "PARTIAL-REVOCATION-AND-PRIOR-APPROVAL" "Erhebliche hinreichend wahrscheinliche Verletzung ist zu erwarten, mildere Maßnahmen erscheinen ungeeignet. Genehmigung t109, Abgabe t112 und Zugang t113 sind getrennt."
    privateWithdrawal.findings,
  caseRow "MILD-MEASURE-ADEQUATE" "Eine mildere Maßnahme erscheint geeignet, den konkret befürchteten Schaden abzuwenden."
    ({ privateWithdrawal with milderMeansSuitable := .yes } : Revocation.Review).findings,
  caseRow "MILD-MEASURE-OPEN" "Ob eine mildere Maßnahme geeignet erscheint, bleibt offen."
    ({ privateWithdrawal with milderMeansSuitable := .unknown } : Revocation.Review).findings,
  caseRow "APPROVAL-OF-ANOTHER-PART" "Der Genehmigungsbeschluss betrifft nur einen anderen Teil der Vollmacht."
    ({ privateWithdrawal with approvedExtent := .part "Vermögensvollmacht" } : Revocation.Review).findings,
  caseRow "PRIVATE-DECLARATION-BEFORE-APPROVAL-BUT-LATER-DELIVERY" "Der privat erklärte Widerruf t104 liegt vor Wirksamwerden der Genehmigung t109. Der Zugang t113 wird getrennt ausgewertet."
    earlyPrivate.findings,
  caseRow "APPROVAL-NOT-PRESENTED-AND-QUALIFIED-REFUSAL" "Der Erklärungsempfänger weist die Erklärung nach ausgebliebener Vorlage aus genau diesem Grund unverzüglich zurück."
    ({ privateWithdrawal with recipient := .privateParty proxy .yes .no .yes } : Revocation.Review).findings,
  caseRow "PUBLIC-DECLARATION-WITH-SUBSEQUENT-APPROVAL" "Die rechtlich von § 1858 Absatz 3 erfasste Erklärung bei der Behörde erreicht diese t103. Genehmigungsbeschluss t105 und Rechtskraft t109 sind gesondert."
    submittedToPublicBody.findings,
  caseRow "PUBLIC-DECLARATION-ANTE-DATES-ACTIVE-OFFICE" "Abgabe t35 und Zugang t36 liegen vor der Bestellung t42 und ihrem Wirksamwerden t48. Die spätere Genehmigung der Erklärung ersetzt den fehlenden Amtsbeleg zum Erklärungszeitpunkt nicht."
    submittedBeforeOffice.findings,
  caseRow "PUBLIC-DECLARATION-HISTORICAL-OFFICE-OPEN" "Die spätere Genehmigung steht fest. Für die Abgabezeit fehlen Angaben zur damals wirksamen Bestellung und Aufgabenübertragung."
    ({ submittedToPublicBody with declarationOffice := none } : Revocation.Review).findings,
  caseRow "DELIVERY-ORDER-ASSIGNED-TO-WRONG-APPROVAL" "Die eigenständige Urkundenanordnung betrifft einen anderen Genehmigungsbeschluss."
    ({ privateWithdrawal with deliveryOrderedAlongsideApproval := { privateWithdrawal.deliveryOrderedAlongsideApproval with subject := "Anderer Beschluss" } } : Revocation.Review).findings]

end Examples

def package : Package := ⟨"adult-care-power-oversight", "Vorsorgevollmacht und Kontrollbetreuung nach § 1820 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCarePowerOversight
