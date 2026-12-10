import GermanLegalLean.Statutes.BGB.AdultCareTermination
import GermanLegalLean.Statutes.BGB.AdultCareConsentReservation

namespace GermanLegalLean.BGB.AdultCareScopeChange

open AdultCareAppointment
open AdultCareJudicialOversight (OfficeKey)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)
open AdultCareConsentReservation (Order OrderRef)
open KinshipAndParentage (Event)

abbrev revokeId := "bgb.1871.1.1.revoke-care-when-prerequisites-cease"
abbrev narrowId := "bgb.1871.1.2.narrow-remaining-office-when-some-prerequisites-cease"
abbrev requestedRevocationId := "bgb.1871.2.1.revoke-request-based-care-on-renewed-request"
abbrev necessaryDespiteRequestId := "bgb.1871.2.1.necessary-care-without-contrary-free-will-exception"
abbrev requestedNarrowingId := "bgb.1871.2.2.apply-request-rule-to-narrowing"
abbrev expandId := "bgb.1871.3.1.enlarge-the-assigned-scope-when-required"
abbrev appointmentRulesId := "bgb.1871.3.2.apply-the-appointment-provisions-to-expansion"
abbrev consentChangesId := "bgb.1871.4.1.corresponding-changes-of-the-consent-reservation"

inductive RequirementReview where
  | ordinary (need : Need)
  | otherPath (norm : String) (qualifyingNeed : Evidence) (opposingFreeWill : Evidence)
  | unknown | disputed
  deriving Repr

structure AssignedTaskNeed where
  office : OfficeKey
  atTime : Tick
  area : Area
  review : RequirementReview
  deriving Repr

def AssignedTaskNeed.required (p : AssignedTaskNeed) (office : Scope.Facts) (area : Area) (src : String) : Guard :=
  if p.office != OfficeKey.of office || p.atTime != office.order.context.asOf || p.area != area then
    gap src "Der aktuelle Bedarf betrifft genau den bezeichneten Aufgabenbereich dieser Bestellung zum Prüfzeitpunkt"
  else
    match p.review with
    | .ordinary need =>
      if need.area != p.area || need.context != office.order.context then
        gap src "Die Bedarfsprüfung nach § 1814 ist demselben Aufgabenbereich und Prüfzeitpunkt zugeordnet"
      else .all [need.required,.deny need.contraryWill]
    | .otherPath norm need opposingWill => .all [
      .check "Die gesetzliche Grundlage des konkret geprüften Betreuungswegs ist benannt" !norm.isEmpty,
      fact src ("Die Voraussetzungen der weiteren Betreuung im bezeichneten Bereich sind nach " ++ norm ++ " belegt") need,
      .deny (fact src "Dem konkret geprüften Umfang steht freier Wille entgegen" opposingWill)]
    | .unknown => gap src "Weitere Erforderlichkeit im konkret bezeichneten Aufgabenkreis ist geprüft"
    | .disputed => fact src "Weitere Erforderlichkeit im konkreten Aufgabenkreis ist streitig" .disputed

structure OriginalAppointmentRequest where
  office : OfficeKey
  reference : String
  lodged : CaseEvent
  appointmentWasBasedOnThisRequest : Evidence := .unknown
  deriving Repr

def OriginalAppointmentRequest.qualifies (p : OriginalAppointmentRequest) (office : Scope.Facts) (src : String) : Guard :=
  if p.office != OfficeKey.of office then gap src "Der ursprüngliche Antrag gehört zu genau dieser Bestellung"
  else .all [
    (verifiedEvent p.lodged).forSubject office.order.context office.order.context.person p.reference src
      "Die betreute Person hat den ursprünglichen Antrag auf Bestellung selbst gestellt" office.order.context.asOf,
    p.lodged.forRecipient office.order.court src,
    before src "Der ursprüngliche Antrag lag spätestens beim Erlass des Bestellungsbeschlusses vor"
      (verifiedAt p.lodged) (verifiedAt office.order.issued) true,
    fact src "Die konkrete Bestellung ging rechtlich auf genau diesen Antrag zurück" p.appointmentWasBasedOnThisRequest]

inductive RequestedChange where
  | endCare
  | removeArea (area : Area)
  deriving BEq, Repr

structure ResidentChangeApplication where
  office : OfficeKey
  kind : RequestedChange
  reference : String
  lodged : CaseEvent
  stillAValidRequestForThisChange : Evidence := .unknown
  reflectsFreeWillForThisChange : Evidence := .unknown
  deriving Repr

def ResidentChangeApplication.qualifies (p : ResidentChangeApplication) (office : Scope.Facts)
    (kind : RequestedChange) (src : String) : Guard :=
  if p.office != OfficeKey.of office then gap src "Der spätere Antrag gehört zu genau dieser Bestellung"
  else .all [
    .check "Der Antrag richtet sich auf die hier geprüfte Aufhebung oder Einschränkung" (p.kind == kind),
    (verifiedEvent p.lodged).forSubject office.order.context office.order.context.person p.reference src
      "Die betreute Person hat die bezeichnete Änderung der Betreuung beantragt" office.order.context.asOf,
    p.lodged.forRecipient office.order.court src,
    before src "Der Änderungsantrag wurde nach dem Wirksamwerden der Bestellung gestellt"
      office.effectTime (verifiedAt p.lodged),
    fact src "Gerade dieser Antrag ist für die begehrte Änderung im Prüfzeitpunkt maßgeblich" p.stillAValidRequestForThisChange]

structure ScopeReview where
  office : Scope.Facts
  care : AdultCareTermination.CareReview
  needByArea : List AssignedTaskNeed := []
  initiallyApplied : CaseFile OriginalAppointmentRequest := .unknown
  applicationForChange : CaseFile ResidentChangeApplication := .unknown
  allScopeOfThisCareRepresentedHere : Evidence := .unknown
  deriving Repr

def ScopeReview.active (r : ScopeReview) (src : String) : Guard :=
  if r.office.order.context != r.care.context || r.office.order.court != r.care.court then
    gap src "Die Bestellung ist der konkret geprüften Betreuung im selben Prüfzeitpunkt zugeordnet"
  else .all [r.care.identified src,r.office.active src]

def ScopeReview.areaNeed (r : ScopeReview) (area : Area) (src : String) : Guard :=
  let entries := r.needByArea.filter fun row => row.area == area
  match entries with
  | [one] => one.required r.office area src
  | [] => gap src s!"Fortbestehende Voraussetzungen für den Aufgabenbereich {area.description} sind geprüft"
  | _ => fact src s!"Mehrdeutige Bedarfsbefunde für den Aufgabenbereich {area.description}" .disputed

def ScopeReview.fullCareScope (r : ScopeReview) (src : String) : Guard := .all [
  r.office.allAreasSpecified,
  fact src "Die beurteilte Aufgabenliste erfasst die gesamte Betreuung, einschließlich anderweitig zugewiesener Teilbereiche"
    (if r.allScopeOfThisCareRepresentedHere == .no then .unknown else r.allScopeOfThisCareRepresentedHere)]

def ScopeReview.anyAreaStillRequired (r : ScopeReview) (src : String) : Guard :=
  let assigned := r.office.assignments.map fun entry => .all [
    r.office.assignment entry.area src,r.areaNeed entry.area src]
  let coverage := r.fullCareScope src
  if coverage.established then .any assigned else
    let status := if coverage.gaps.any (·.evidence == .disputed) then .disputed else .unknown
    .any (assigned ++ [fact src "Weitere Aufgaben der Betreuung sind abschließend beurteilbar" status])

def ScopeReview.mustRevoke (r : ScopeReview) : Guard := .all [r.active revokeId,
  r.fullCareScope revokeId,
  .all (r.office.assignments.map fun entry => .deny (r.areaNeed entry.area revokeId))]

def ScopeReview.areaMustCease (r : ScopeReview) (area : Area) : Guard := .all [r.active narrowId,
  r.office.assignment area narrowId,.deny (r.areaNeed area narrowId)]

def ScopeReview.mustNarrow (r : ScopeReview) (area : Area) : Guard := .all [
  r.areaMustCease area,r.anyAreaStillRequired narrowId]

def ScopeReview.protectedRetention (r : ScopeReview) (kind : RequestedChange) (p : ResidentChangeApplication) : Guard :=
  let src := necessaryDespiteRequestId
  .all [.deny (fact src "Dieser konkrete Aufhebungs- oder Einschränkungsantrag beruht auf freiem Willen"
      p.reflectsFreeWillForThisChange),
    match kind with
    | .endCare => r.anyAreaStillRequired src
    | .removeArea area => r.areaNeed area src]

def ScopeReview.requestBasis (r : ScopeReview) (kind : RequestedChange) (src : String) : Guard := .all [
  r.active src,
  r.initiallyApplied.check src "Die betreffende Betreuung wurde auf eigenen Antrag eingerichtet" (·.qualifies r.office src),
  r.applicationForChange.check src "Ein einschlägiger eigener Änderungsantrag ist für genau diese Betreuung gestellt"
    (·.qualifies r.office kind src),
  match kind with
  | .endCare => .top
  | .removeArea area => .all [r.office.assignment area src,
    .any (r.office.assignments.filterMap fun entry =>
      if entry.area != area then some (r.office.assignment entry.area src) else none)]]

def ScopeReview.requested (r : ScopeReview) (kind : RequestedChange) (src : String) (retention : Bool) : Guard := .all [
  r.requestBasis kind src,
  match r.applicationForChange.data? with
  | some p => if retention then r.protectedRetention kind p else .deny (r.protectedRetention kind p)
  | none => gap src "Rechtliche Bedeutung des konkreten Antrags für die weitere Betreuung ist geprüft"]

structure Extension where
  office : OfficeKey
  proposedArea : Area
  assessment : Eligibility
  outsideLegallyAssignedArea : Evidence := .unknown
  furtherApplicableAppointmentRequirementsSatisfied : Evidence := .unknown
  deriving Repr

def Extension.necessary (p : Extension) (r : ScopeReview) : Guard :=
  if p.office != OfficeKey.of r.office || p.assessment.need.context != r.care.context ||
      p.assessment.court != r.care.court || p.assessment.need.area != p.proposedArea then
    gap expandId "Die Erweiterungsprüfung betrifft genau die neue Aufgabe in derselben Betreuung"
  else .all [r.active expandId,r.office.allAreasSpecified,p.proposedArea.identified expandId,
    .check "Der bezeichnete Bereich steht außerhalb der Liste der bereits zugewiesenen Aufgaben"
      (r.office.assignments.all fun area => area.area != p.proposedArea),
    fact expandId "Der sachliche Umfang der neuen Aufgabe wird von der bisherigen Bestellung nicht bereits erfasst"
      p.outsideLegallyAssignedArea,
    p.assessment.need.required,.deny p.assessment.need.contraryWill]

def Extension.required (p : Extension) (r : ScopeReview) : Guard :=
  let grounds := p.necessary r
  if grounds.established then .all [grounds,p.assessment.appointAdult,
    fact appointmentRulesId "Die weiteren entsprechend einschlägigen Anforderungen an Bestellung und Verfahren sind für die konkrete Erweiterung eingeordnet"
      p.furtherApplicableAppointmentRequirementsSatisfied]
  else grounds

def ScopeReview.findings (r : ScopeReview) : List (Branch String) :=
  let emit := report "adult-care-scope-change" r.care.reference
  let areas := r.office.assignments.flatMap fun entry =>
    let area := entry.area
    let forArea := report "adult-care-scope-change" (r.care.reference ++ " · " ++ area.description)
    [forArea "requirements-ceased-in-this-area" [narrowId]
      "Die Voraussetzungen für die weitere Betreuung in diesem Bereich sind entfallen." (r.areaMustCease area) none,
     forArea "must-narrow-care" [narrowId]
       "Der Aufgabenkreis ist um den entbehrlich gewordenen Bereich einzuschränken. Andere Voraussetzungen bestehen fort."
       (r.mustNarrow area) none,
     forArea "must-narrow-care-on-residents-request" [requestedNarrowingId,necessaryDespiteRequestId]
       "Der Betreueraufgabenkreis ist entsprechend dem wirksamen Antrag einzuschränken."
       (r.requested (.removeArea area) requestedNarrowingId false) none,
     forArea "necessary-retention-of-area-despite-application" [requestedNarrowingId,necessaryDespiteRequestId]
       "Der rechtlich erforderliche Aufgabenbereich fällt unter die Ausnahme vom Antragsgrund."
       (r.requested (.removeArea area) requestedNarrowingId true) none]
  [emit "must-revoke-care" [revokeId]
     "Die Betreuung ist aufzuheben, weil ihre Voraussetzungen vollständig entfallen sind." r.mustRevoke none,
   emit "must-revoke-on-residents-request" [requestedRevocationId]
     "Die auf Antrag eingerichtete Betreuung ist auf den einschlägigen Aufhebungsantrag hin aufzuheben."
     (r.requested .endCare requestedRevocationId false) none,
   emit "necessary-retention-despite-application" [necessaryDespiteRequestId]
     "Fortbestehende Erforderlichkeit und der Befund zum freien Willen tragen die Ausnahme vom Antragsgrund."
     (r.requested .endCare requestedRevocationId true) none] ++ areas

def extensionFindings (r : ScopeReview) (p : Extension) : List (Branch String) :=
  let emit := report "adult-care-scope-change" (r.care.reference ++ " · " ++ p.proposedArea.description)
  [emit "extension-needed" [expandId]
    "Die neu bezeichnete Aufgabe lässt den Bedarf nach einer Erweiterung entstehen." (p.necessary r) none,
   emit "extension-required-with-appointment-standards" [expandId,appointmentRulesId]
    "Der Aufgabenkreis ist unter entsprechender Anwendung der geprüften Bestellungsvoraussetzungen zu erweitern."
    (p.required r) none]

structure ReservationPartNeed where
  order : OrderRef
  part : String
  checkedAt : Tick
  substantialDangerToPerson : Evidence := .unknown
  substantialDangerToAssets : Evidence := .unknown
  restrictionNecessaryToAvoidThisDanger : Evidence := .unknown
  declarationsMayLegallyBeSubjectToConsent : Evidence := .unknown
  freeWillOpposesThisRestriction : Evidence := .unknown
  deriving Repr

def ReservationPartNeed.required (p : ReservationPartNeed) (o : Order) (part : String) (current : Tick) : Guard :=
  if p.order != o.reference || p.part != part || p.checkedAt != current then
    gap consentChangesId "Gefährdung und rechtlicher Bedarf sind für diese Anordnung und denselben Erklärungskreis im aktuellen Zeitpunkt geprüft"
  else .all [
    .check "Der rechtlich abgegrenzte Erklärungskreis ist bezeichnet" !part.isEmpty,
    .any [fact consentChangesId "Eine erhebliche Gefahr für die Person ist im bezeichneten Bereich festgestellt" p.substantialDangerToPerson,
      fact consentChangesId "Eine erhebliche Gefahr für das Vermögen ist im bezeichneten Bereich festgestellt" p.substantialDangerToAssets],
    fact consentChangesId "Der Vorbehalt bleibt für diesen Erklärungskreis zur Abwendung der Gefahr erforderlich"
      p.restrictionNecessaryToAvoidThisDanger,
    fact consentChangesId "Der Erklärungskreis darf nach § 1825 dem Vorbehalt unterworfen werden"
      p.declarationsMayLegallyBeSubjectToConsent,
    .deny (fact consentChangesId "Ein Vorbehalt in genau diesem Umfang widerspricht dem freien Willen des Volljährigen"
      p.freeWillOpposesThisRestriction)]

structure ReservationContinuation where
  originalOrder : OrderRef
  originalNoticeRecipient : String
  currentOffice : OfficeKey
  checkedAt : Tick
  legallyContinuesWithThisSuccessor : Evidence := .unknown
  deriving Repr

def ReservationContinuation.established (p : ReservationContinuation) (o : Order) (office : Scope.Facts) : Guard :=
  if p.originalOrder != o.reference || p.originalNoticeRecipient != o.caretaker ||
      p.currentOffice != OfficeKey.of office || p.checkedAt != office.order.context.asOf then
    gap consentChangesId "Der Befund zur fortbestehenden Anordnung gehört zu diesem Vorbehalt und genau der Nachfolgebestellung"
  else .all [
    before consentChangesId "Der Vorbehalt ist wirksam geworden, bevor die konkrete Nachfolge im Amt begann"
      o.effectTime office.effectTime,
    fact consentChangesId "Die Betreuung und dieser rechtliche Einwilligungsvorbehalt bestehen im Amt der nachfolgenden Person fort"
      p.legallyContinuesWithThisSuccessor]

structure ReservationReview where
  office : Scope.Facts
  order : Order
  existingParts : List String
  exactExistingPartsEstablished : Evidence := .unknown
  orderRemainsInForceAtAssessment : Evidence := .unknown
  currentNeeds : List ReservationPartNeed := []
  continuedThroughReplacement : Option ReservationContinuation := none
  deriving Repr

def ReservationReview.existing (r : ReservationReview) : Guard :=
  let o := r.order
  if !sameCase o.reference.case r.office.order.context || o.reference.court != r.office.order.court then
    gap consentChangesId "Wirksame Bestellung und ursprünglicher Einwilligungsvorbehalt betreffen denselben Fall"
  else .all [
    r.office.active consentChangesId,
    r.office.assignment o.reference.area consentChangesId,
    .check "Die ursprünglich wirksame Anordnung wurde für einen Zeitpunkt spätestens bei der aktuellen Prüfung belegt"
      (o.reference.case.asOf ≤ r.office.order.context.asOf),
    o.inForceBy o.reference.case.asOf,
    if o.caretaker == r.office.order.holder then .top else
      r.continuedThroughReplacement.map (·.established o r.office) |>.getD
        (gap consentChangesId "Fortbestand der Anordnung bei der geprüften Nachfolgebestellung ist rechtlich zugeordnet"),
    fact consentChangesId "Der konkret bezeichnete Einwilligungsvorbehalt ist zum Prüfzeitpunkt noch wirksam"
      r.orderRemainsInForceAtAssessment,
    fact consentChangesId "Seine einzelnen bestehenden Erklärungskreise sind aus diesem Beschluss vollständig abgegrenzt"
      r.exactExistingPartsEstablished,
    if r.existingParts.isEmpty || r.existingParts.any String.isEmpty ||
      r.existingParts.length != r.existingParts.eraseDups.length then
      fact consentChangesId "Die Erklärungskreise des bestehenden Vorbehalts sind unvollständig oder nicht eindeutig bezeichnet" .disputed
    else .top]

def ReservationReview.need (r : ReservationReview) (part : String) : Guard :=
  match r.currentNeeds.filter (·.part == part) with
  | [one] => one.required r.order part r.office.order.context.asOf
  | [] => gap consentChangesId s!"Der Bedarf für den Erklärungskreis {part} ist im Prüfzeitpunkt bestimmt"
  | _ => fact consentChangesId s!"Mehrdeutige Bedarfsbefunde für den Erklärungskreis {part}" .disputed

def ReservationReview.mustRevoke (r : ReservationReview) : Guard := .all [
  r.existing,.all (r.existingParts.map fun part => .deny (r.need part))]

def ReservationReview.mustNarrow (r : ReservationReview) (part : String) : Guard := .all [
  r.existing,
  .check "Der geprüfte Erklärungskreis gehört zum bestehenden Vorbehalt" (r.existingParts.contains part),
  .deny (r.need part),.any (r.existingParts.map (· |> r.need))]

def ReservationReview.mustEnlarge (r : ReservationReview) (p : ReservationPartNeed)
    (legallyOutsideExistingParts : Evidence) : Guard := .all [
  r.existing,
  .check "Der neu geprüfte Erklärungskreis ist vom bestehenden Vorbehalt abgegrenzt" (!r.existingParts.contains p.part),
  fact consentChangesId "Die konkreten Erklärungen waren bisher vom Vorbehalt rechtlich nicht erfasst" legallyOutsideExistingParts,
  p.required r.order p.part r.office.order.context.asOf]

def ReservationReview.findings (r : ReservationReview) (extension : Option (ReservationPartNeed × Evidence) := none) :
    List (Branch String) :=
  let ref := r.order.reference.orderId
  let emit := report "adult-care-scope-change" ref
  let each := r.existingParts.map fun part =>
    report "adult-care-scope-change" (ref ++ " · " ++ part) "must-narrow-consent-reservation" [consentChangesId]
      "Der bisherige Einwilligungsvorbehalt ist um diesen Erklärungskreis einzuschränken." (r.mustNarrow part) none
  [emit "must-revoke-consent-reservation" [consentChangesId]
    "Der Einwilligungsvorbehalt ist vollständig aufzuheben." r.mustRevoke none] ++ each ++
  (extension.toList.map fun (p,added) =>
    report "adult-care-scope-change" (ref ++ " · " ++ p.part) "must-enlarge-consent-reservation" [consentChangesId]
      "Der Vorbehalt ist auf den beurteilten weiteren Erklärungskreis zu erstrecken." (r.mustEnlarge p added) none)

namespace Examples

open AdultCareConsentReservation (IssuanceAge)

private def ctx : CaseRef := ⟨"AG Feld XVII 420","Amal Reimann",200⟩
private def court := "Betreuungsgericht Feld"
private def keeper := "Samir Winter"
private def budget := Area.ordinary "Konto und laufende Zahlungen"
private def medical := Area.ordinary "Gesundheitsangelegenheiten"
private def social := Area.ordinary "Sozialleistungsantrag A5"
private def e (ref actor recipient topic : String) (when : Tick) : CaseEvent :=
  ⟨ctx.docket,ctx.person,ref,actor,recipient,topic,Event.known when,.yes⟩

private def office : Scope.Facts :=
  let appointment : CourtOrder := {
    context := ctx
    court
    holder := keeper
    reference := "Bestellung K35"
    issued := e "Bestellung K35 erlassen" court "Gerichtsakte" "Bestellung K35" 10
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (e "Bestellung K35 bekanntgegeben" court keeper "Bestellung K35" 16)}
  { order := appointment
    assignments := [⟨budget,.yes,.no⟩,⟨medical,.yes,.no⟩]
    completeAssignmentList := .yes
    effectBasis := .ordinary ⟨{ctx with asOf := 10},court,appointment.reference,appointment.issued.eventId,some 71,.yes⟩
    stillOperativeInThisCase := .yes }

private def care : AdultCareTermination.CareReview := ⟨ctx,court,"Betreuung W58",.yes⟩
private def key := OfficeKey.of office

private def need (area : Area) : Need := {
  context := ctx
  area
  inabilityToHandleLegally := .yes
  causedByIllnessOrDisability := .yes
  exclusivelyPhysicalCause := .no
  unableToCommunicateOwnWill := .no
  freeWillOpposes := .no
  proxyFile := .noEquivalentProxyVerified .yes
  support := some ⟨ctx,area,.no,.yes⟩
  otherwiseNotRequired := .no }

private def needRecorded (area : Area) (stillNeedsCare : Evidence) : AssignedTaskNeed :=
  ⟨key,ctx.asOf,area,.ordinary {need area with inabilityToHandleLegally := stillNeedsCare}⟩

private def filedInitially : OriginalAppointmentRequest :=
  ⟨key,"Erstantrag G4",e "Erstantrag eingegangen" ctx.person court "Erstantrag G4" 5,.yes⟩

private def bothNeeded : ScopeReview :=
  ⟨office,care,[needRecorded budget .yes,needRecorded medical .yes],.documented filedInitially .yes,
    .absentAfterReview,.yes⟩
private def partlyNeeded : ScopeReview := {bothNeeded with needByArea := [needRecorded budget .no,needRecorded medical .yes]}
private def entirelyUnneeded : ScopeReview := {partlyNeeded with needByArea := [needRecorded budget .no,needRecorded medical .no]}
private def otherNeedOpen : ScopeReview := {partlyNeeded with needByArea := [needRecorded budget .no]}
private def onlyOneOfficeSurveyed : ScopeReview := {entirelyUnneeded with allScopeOfThisCareRepresentedHere := .no}
private def otherTimeForBudget : ScopeReview := {partlyNeeded with needByArea :=
  [{needRecorded budget .no with atTime := 117},needRecorded medical .yes]}

private def request (kind : RequestedChange) (free : Evidence) : ResidentChangeApplication :=
  ⟨key,kind,"Antrag A8",e "Änderungsantrag eingegangen" ctx.person court "Antrag A8" 170,.yes,free⟩
private def freelyRequestedEnd : ScopeReview := {bothNeeded with
  applicationForChange := .documented (request .endCare .yes) .yes}
private def retentionRequired : ScopeReview := {partlyNeeded with
  applicationForChange := .documented (request .endCare .no) .yes}
private def wishStatusOpen : ScopeReview := {freelyRequestedEnd with
  applicationForChange := .documented (request .endCare .unknown) .yes}
private def proceedingWasExOfficio : ScopeReview := {freelyRequestedEnd with initiallyApplied := .absentAfterReview}
private def onlyOneFieldRequested : ScopeReview := {bothNeeded with
  applicationForChange := .documented (request (.removeArea budget) .yes) .yes}
private def partialRetention : ScopeReview := {bothNeeded with
  applicationForChange := .documented (request (.removeArea budget) .no) .yes}
private def freelyOpposedCare : AssignedTaskNeed :=
  ⟨key,ctx.asOf,medical,.ordinary {need medical with freeWillOpposes := .yes}⟩
private def inConflictWithFreeWill : ScopeReview := {retentionRequired with
  needByArea := [needRecorded budget .no,freelyOpposedCare]}
private def partInConflictWithFreeWill : ScopeReview := {partialRetention with
  needByArea := [needRecorded budget .yes,freelyOpposedCare]
  applicationForChange := .documented (request (.removeArea medical) .no) .yes}

private def eligibility : Eligibility := {
  need := need social
  court
  applicationReference := "Erweiterung Soziales"
  completedAge := some 74
  initiation := .ownMotion (e "Erweiterungsprüfung eingeleitet" court "Akte" "Erweiterung Soziales" 191) }
private def extension : Extension := ⟨key,social,eligibility,.yes,.yes⟩
private def renamedOldArea : Extension := {extension with outsideLegallyAssignedArea := .no}
private def coveredAlready : Extension := ⟨key,budget,{eligibility with need := need budget},.yes,.yes⟩
private def extensionAgainstWill : Extension := {extension with
  assessment := {eligibility with need := {eligibility.need with freeWillOpposes := .yes}}}
private def initiationOpen : Extension := {extension with assessment := {eligibility with initiation := .unknown}}
private def placementReviewOpen : Extension := {extension with furtherApplicableAppointmentRequirementsSatisfied := .unknown}

private def consentOrderAt (observedAt : Tick) : Order :=
  let ref : OrderRef := ⟨{ctx with asOf := observedAt},court,"Vorbehalt V43",budget,"Erklärungen zu Guthaben und Kreditmitteln"⟩
  let issued := e "Vorbehalt erlassen" court "Akte" ref.orderId 20
  let age : IssuanceAge := ⟨ref,issued.eventId,20,some 71,.yes⟩
  ⟨ref,keeper,issued,.yes,some age,.ordinary (e "Vorbehalt bekanntgegeben" court keeper ref.orderId 22),.ordinary⟩

private def consentOrder : Order := consentOrderAt ctx.asOf

private def declarationNeeds (part : String) (danger : Evidence) : ReservationPartNeed :=
  ⟨consentOrder.reference,part,ctx.asOf,.no,danger,.yes,.yes,.no⟩
private def savings := "Verfügungen über Guthaben"
private def loans := "Aufnahme von Darlehen"
private def agreements := "Vertragserklärungen zur Sicherheitenbestellung"
private def reservation : ReservationReview :=
  ⟨office,consentOrder,[savings,loans],.yes,.yes,
    [declarationNeeds savings .yes,declarationNeeds loans .yes],none⟩
private def lapsedPart : ReservationReview := {reservation with
  currentNeeds := [declarationNeeds savings .no,declarationNeeds loans .yes]}
private def whollyLapsed : ReservationReview := {reservation with
  currentNeeds := [declarationNeeds savings .no,declarationNeeds loans .no]}
private def missingRisk : ReservationReview := {reservation with currentNeeds := [declarationNeeds savings .no]}
private def appointedRoleRefuted : ReservationReview := {whollyLapsed with
  office := {office with order := {office.order with appointsThisHolderInThisCase := .no}}}
private def replacementOffice : Scope.Facts :=
  let holder := "Anuk Bode"
  let number := "Nachfolgebestellung N4"
  let order : CourtOrder := {
    office.order with
    holder
    reference := number
    issued := e "Nachfolge erlassen" court "Akte" number 119
    notice := .ordinary (e "Nachfolge bekanntgegeben" court holder number 124)}
  {office with
    order
    effectBasis := .ordinary ⟨{ctx with asOf := 119},court,number,order.issued.eventId,some 71,.yes⟩}
private def archivedConsentOrder := consentOrderAt 97
private def successorNeed (part : String) : ReservationPartNeed :=
  {declarationNeeds part .no with order := archivedConsentOrder.reference}
private def reservationWithSuccessor : ReservationReview := {whollyLapsed with
  office := replacementOffice
  order := archivedConsentOrder
  currentNeeds := [successorNeed savings,successorNeed loans]
  continuedThroughReplacement := some ⟨archivedConsentOrder.reference,keeper,OfficeKey.of replacementOffice,ctx.asOf,.yes⟩}
private def successionUnconfirmed : ReservationReview := {reservationWithSuccessor with continuedThroughReplacement := none}
private def needFromBeforeReplacement : ReservationReview := {reservationWithSuccessor with
  currentNeeds := [{successorNeed savings with checkedAt := 115},successorNeed loans]}
private def addedPart := declarationNeeds agreements .yes
private def excludedAddition : ReservationPartNeed := {addedPart with declarationsMayLegallyBeSubjectToConsent := .no}
private def freelyOpposedAddition : ReservationPartNeed := {addedPart with freeWillOpposesThisRestriction := .yes}

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))
set_option maxRecDepth 4096
set_option maxHeartbeats 9500000

theorem whole_revocation_and_partial_narrowing_require_distinct_evidence :
  yes entirelyUnneeded.mustRevoke ∧ no (entirelyUnneeded.mustNarrow budget) ∧
  no partlyNeeded.mustRevoke ∧ yes (partlyNeeded.mustNarrow budget) ∧ no (partlyNeeded.mustNarrow medical) ∧
  yes (otherNeedOpen.areaMustCease budget) ∧ openBy otherNeedOpen.mustRevoke ∧ openBy (otherNeedOpen.mustNarrow budget) ∧
  openBy onlyOneOfficeSurveyed.mustRevoke ∧ openBy (otherTimeForBudget.areaMustCease budget) := by decide

theorem original_application_current_request_free_will_and_retention_are_bound_to_the_requested_scope :
  yes (freelyRequestedEnd.requested .endCare requestedRevocationId false) ∧
  no (freelyRequestedEnd.requested .endCare requestedRevocationId true) ∧
  yes (retentionRequired.requested .endCare requestedRevocationId true) ∧
  no (retentionRequired.requested .endCare requestedRevocationId false) ∧
  yes (retentionRequired.mustNarrow budget) ∧
  openBy (wishStatusOpen.requested .endCare requestedRevocationId false) ∧
  no (proceedingWasExOfficio.requested .endCare requestedRevocationId false) ∧
  yes (onlyOneFieldRequested.requested (.removeArea budget) requestedNarrowingId false) ∧
  no (onlyOneFieldRequested.requested (.removeArea medical) requestedNarrowingId false) ∧
  yes (partialRetention.requested (.removeArea budget) requestedNarrowingId true) := by decide

theorem independently_established_free_will_blocks_retention_even_after_a_nonfree_request :
  yes inConflictWithFreeWill.mustRevoke ∧
  yes (inConflictWithFreeWill.requested .endCare requestedRevocationId false) ∧
  no (inConflictWithFreeWill.requested .endCare requestedRevocationId true) ∧
  yes (partInConflictWithFreeWill.mustNarrow medical) ∧
  yes (partInConflictWithFreeWill.requested (.removeArea medical) requestedNarrowingId false) ∧
  no (partInConflictWithFreeWill.requested (.removeArea medical) requestedNarrowingId true) := by decide

theorem expansion_uses_the_appointment_standard_for_a_genuinely_new_scope :
  yes (extension.necessary partlyNeeded) ∧ yes (extension.required partlyNeeded) ∧
  no (coveredAlready.required partlyNeeded) ∧ no (renamedOldArea.required partlyNeeded) ∧
  no (extensionAgainstWill.required partlyNeeded) ∧ yes (initiationOpen.necessary partlyNeeded) ∧
  openBy (initiationOpen.required partlyNeeded) ∧ openBy (placementReviewOpen.required partlyNeeded) := by decide

theorem reserve_scope_can_shrink_end_or_grow_with_the_particular_danger_and_legal_coverage :
  yes whollyLapsed.mustRevoke ∧ no (whollyLapsed.mustNarrow savings) ∧
  no lapsedPart.mustRevoke ∧ yes (lapsedPart.mustNarrow savings) ∧
  openBy missingRisk.mustRevoke ∧ yes (reservation.mustEnlarge addedPart .yes) ∧
  no (reservation.mustEnlarge excludedAddition .yes) ∧ no (reservation.mustEnlarge freelyOpposedAddition .yes) ∧
  no (reservation.mustEnlarge addedPart .no) ∧ no appointedRoleRefuted.mustRevoke := by decide

theorem succession_uses_the_original_notice_and_requires_current_need_and_continuity :
  yes reservationWithSuccessor.existing ∧ yes reservationWithSuccessor.mustRevoke ∧
  openBy successionUnconfirmed.existing ∧ openBy successionUnconfirmed.mustRevoke ∧
  openBy needFromBeforeReplacement.mustRevoke := by decide

private def row (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"BETREUUNGSUMFANG-" ++ id,description,branches,some ctx.asOf,[],[]⟩

def cases : List PackageCase := [
  row "NO-CARE-SCOPE-REMAINS" "Die Voraussetzungen bestehen für keinen der vollständig erfassten Aufgabenbereiche fort." entirelyUnneeded.findings,
  row "ONLY-ACCOUNTING-NEED-CEASED" "Für laufende Zahlungen wird die Betreuung entbehrlich. Die Gesundheitsangelegenheiten erfordern sie weiterhin." partlyNeeded.findings,
  row "OTHER-AREA-UNEXAMINED" "Zu laufenden Zahlungen ist der Wegfall belegt. Der Bedarf im anderen Bereich ist offen." otherNeedOpen.findings,
  row "ENTIRE-CARE-SCOPE-UNCONFIRMED" "Die Voraussetzungen in den Akten eines Betreuers sind entfallen. Die weiteren Aufgaben der Betreuung sind noch zu prüfen." onlyOneOfficeSurveyed.findings,
  row "WRONG-REQUIREMENT-DATE" "Die Feststellung zum Wegfall der finanziellen Voraussetzungen stammt von einem anderen Prüfzeitpunkt." otherTimeForBudget.findings,
  row "FREE-APPLICATION-TO-END-CARE" "Die auf Antrag eingerichtete Betreuung soll auf eine frei gebildete und wirksame Bitte der betreuten Person aufgehoben werden." freelyRequestedEnd.findings,
  row "NECESSARY-RETENTION-ON-NONFREE-REQUEST" "Die eine Aufgabe bleibt erforderlich. Der Antrag auf vollständige Aufhebung beruht nach Feststellung nicht auf freiem Willen." retentionRequired.findings,
  row "FREE-WILL-ASSESSMENT-OPEN" "Der aktuelle Antrag ist wirksam eingegangen. Ob er auf einem frei gebildeten Willen beruht, steht offen." wishStatusOpen.findings,
  row "CARE-STARTED-ON-COURTS-INITIATIVE" "Der aktuelle Antrag liegt vor. Die Betreuung wurde von Amts wegen und ohne ursprünglichen eigenen Antrag eingerichtet." proceedingWasExOfficio.findings,
  row "NARROWING-REQUEST-FOR-ONE-AREA" "Die betreute Person beantragt frei gebildet die Einschränkung der auf Antrag eingerichteten Betreuung um den Bereich Zahlungen." onlyOneFieldRequested.findings,
  row "NARROWING-REQUEST-RETENTION-NECESSARY" "Gerade der von der Bitte erfasste Bereich bleibt erforderlich, und der Änderungsantrag beruht erwiesenermaßen nicht auf freiem Willen." partialRetention.findings,
  row "INDEPENDENT-FREE-WILL-BARS-RETENTION" "Der Antrag beruht nicht auf freiem Willen. Die betreute Person lehnt den einzigen noch fachlich erforderlichen Betreuungsbereich in einer eigenständigen Entscheidung mit freiem Willen ab." inConflictWithFreeWill.findings,
  row "INDEPENDENT-FREE-WILL-BARS-RETAINING-REQUESTED-AREA" "Der Änderungsantrag beruht nicht auf freiem Willen. Eine eigenständige freie Entscheidung schließt die Aufrechterhaltung gerade des betroffenen Bereichs aus." partInConflictWithFreeWill.findings,
  row "NEW-INDISPENSABLE-AREA" "Ein bisher fehlender notwendiger Aufgabenbereich ist bezeichnet. Die entsprechend anzuwendenden Bestellungsvoraussetzungen sind belegt." (extensionFindings partlyNeeded extension),
  row "ALREADY-ASSIGNED-AREA" "Der als Erweiterung bezeichnete Aufgabenbereich steht bereits im Bestellungsbeschluss." (extensionFindings partlyNeeded coveredAlready),
  row "RENAMING-EXISTING-SCOPE" "Ein anders formulierter Auftrag ist nach fachlicher Prüfung bereits vom bisherigen sachlichen Umfang erfasst." (extensionFindings partlyNeeded renamedOldArea),
  row "EXPANSION-BARRED-BY-FREE-WILL" "Die betreute Person lehnt die bezeichnete Erweiterung mit freiem Willen ab." (extensionFindings partlyNeeded extensionAgainstWill),
  row "EXPANSION-PROCEDURAL-GROUND-OPEN" "Der zusätzliche Bedarf ist belegt. Die Grundlage der Einleitung für die Erweiterung bleibt offen." (extensionFindings partlyNeeded initiationOpen),
  row "EXPANSION-ADDITIONAL-APPOINTMENT-REVIEW-OPEN" "Die Erforderlichkeit ist festgestellt. Die weiteren entsprechend geltenden Anforderungen an die Bestellung sind noch offen." (extensionFindings partlyNeeded placementReviewOpen),
  row "CONSENT-RESERVATION-WHOLLY-UNNECESSARY" "Die rechtlich erforderliche Gefahr besteht in keinem erfassten Erklärungskreis mehr." whollyLapsed.findings,
  row "CONSENT-RESERVATION-PARTLY-UNNECESSARY" "Die Vermögensgefahr bei Guthabenverfügungen ist entfallen. Für die Darlehensaufnahme bleibt der Vorbehalt erforderlich." lapsedPart.findings,
  row "CONSENT-RISK-OPEN-IN-ONE-PART" "Der Wegfall für Guthabenverfügungen ist belegt. Der Bedarf bei Darlehensaufnahmen steht noch offen." missingRisk.findings,
  row "CONSENT-ORDER-UNPROVED-APPOINTED-ROLE" "Die Änderung wäre ihrem Inhalt nach begründet. Die im Fall behauptete wirksame Betreuerbestellung ist ausdrücklich widerlegt." appointedRoleRefuted.findings,
  row "CONSENT-RESERVATION-FOR-PROVED-SUCCESSOR" "Der Vorbehalt wurde dem damaligen Betreuer bekannt gegeben und gilt in der wirksamen Nachfolgebestellung fort. Beide Erklärungskreise sind aktuell entbehrlich." reservationWithSuccessor.findings,
  row "CONSENT-RESERVATION-CONTINUITY-OPEN" "Der ursprüngliche Vorbehalt und die Nachfolgebestellung sind belegt. Ob der Vorbehalt dabei fortbesteht, bleibt offen." successionUnconfirmed.findings,
  row "CONSENT-NEED-FINDING-PREDATES-SUCCESSION" "Der Vorbehalt besteht in der Nachfolgebestellung fort. Der Bedarfsbefund für den fraglichen Erklärungskreis stammt aus der Zeit davor." needFromBeforeReplacement.findings,
  row "CONSENT-RESERVATION-EXPANSION" "Für einen bisher ausgeschlossenen Erklärungskreis wird ein zusätzlicher Vorbehalt wegen konkreter Gefahr rechtlich erforderlich." (reservation.findings (some (addedPart,.yes))),
  row "CONSENT-EXPANSION-EXCLUDED-DECLARATIONS" "Der vorgeschlagene Erklärungskreis gehört nach rechtlicher Prüfung zu einer von § 1825 ausgeschlossenen Kategorie." (reservation.findings (some (excludedAddition,.yes))),
  row "CONSENT-EXPANSION-OPPOSED-BY-FREE-WILL" "Der neue Erklärungskreis würde gegen den freien Willen der betreuten Person einbezogen." (reservation.findings (some (freelyOpposedAddition,.yes)))]

end Examples

def package : Package := ⟨"adult-care-scope-change", "Aufhebung und Änderung der Betreuung und des Einwilligungsvorbehalts nach § 1871 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareScopeChange
