import GermanLegalLean.Statutes.BGB.AdultCareApprovalProcedure

namespace GermanLegalLean.BGB.AdultCareJudicialOversight

open AdultCareAppointment
open AdultCareDutiesAndWishes
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)
open KinshipAndParentage (Event)

abbrev adviceId := "bgb.1861.1.1.court-advises-on-rights-and-duties"
abbrev inductionId := "bgb.1861.2.1.prompt-oral-induction-for-volunteer-caretaker"
abbrev dutiesId := "bgb.1861.2.1.instruct-the-volunteer-about-assigned-duties"
abbrev offersId := "bgb.1861.2.1.inform-volunteer-about-advice-and-support"
abbrev experiencedId := "bgb.1861.2.2.exception-for-experienced-volunteers"
abbrev oversightId := "bgb.1862.1.1.oversight-of-the-caretakers-entire-activity"
abbrev monitorId := "bgb.1862.1.2.ensure-caretaker-complies-with-duties"
abbrev wishesId := "bgb.1862.1.2.use-wishes-standard-in-supervision"
abbrev hearingId := "bgb.1862.2.1.personal-hearing-when-there-are-indications-of-breach"
abbrev hearingExceptionId := "bgb.1862.2.1.no-hearing-if-unsuitable-or-unnecessary-for-clarification"
abbrev interveneId := "bgb.1862.3.1.intervene-against-breaches-by-suitable-orders-or-prohibitions"
abbrev fineId := "bgb.1862.3.2.coercive-fine-for-compliance-with-an-order"
abbrev noFineId := "bgb.1862.3.3.no-coercive-fine-for-authority-officer-or-association"
abbrev landId := "bgb.1862.4.1.state-law-derogation-for-the-authority-in-listed-domains"

structure OfficeKey where
  docket : String
  person : String
  court : String
  holder : String
  reference : String
  deriving BEq, Repr

def OfficeKey.of (office : Scope.Facts) : OfficeKey :=
  let o := office.order
  ⟨o.context.docket,o.context.person,o.court,o.holder,o.reference⟩

inductive HolderKind where
  | volunteer | otherProfessional | associationCaretaker | authorityCaretaker
  | appointedAssociation | appointedAuthority | other | unknown | disputed
  deriving BEq, Repr

structure HolderReview where
  office : OfficeKey
  asOf : Tick
  kind : HolderKind
  legalQualification : Evidence := .unknown
  deriving Repr

def HolderReview.verified (r : HolderReview) (office : Scope.Facts) (src : String) : Guard :=
  if r.office != OfficeKey.of office || r.asOf != office.order.context.asOf then
    gap src "Die rechtliche Betreuerrolle ist genau für diese Bestellung und den Prüfzeitpunkt bestimmt"
  else match r.kind with
  | .unknown => gap src "Die rechtliche Eigenschaft des Bestellten ist eingeordnet"
  | .disputed => fact src "Die rechtliche Eigenschaft des Bestellten ist streitig" .disputed
  | _ => fact src "Die rechtliche Eigenschaft des konkret bestellten Betreuers ist belegt" r.legalQualification

def HolderReview.isKind (r : HolderReview) (office : Scope.Facts) (kind : HolderKind) (src : String) : Guard :=
  let found := r.verified office src
  if found.established then .check "Die belegte rechtliche Betreuerrolle ist die geprüfte" (r.kind == kind)
  else if found.established false then gap src "Die Rechtseigenschaft ist mit einem zutreffenden Befund zu bestimmen"
  else found

structure AdviceReview where
  office : Scope.Facts
  question : String
  accessToAdviceAtThisTimeRelevant : Evidence := .unknown
  concernsRightsOrDutiesInOffice : Evidence := .unknown
  reply : CaseFile CaseEvent := .unknown
  relevantAdviceGiven : Evidence := .unknown
  deriving Repr

def AdviceReview.owed (r : AdviceReview) : Guard := .all [r.office.active adviceId,
  .check "Der Beratungsgegenstand ist bezeichnet" !r.question.isEmpty,
  fact adviceId "Die Beratung über die betreffende Aufgabe wird im geprüften Zeitpunkt benötigt"
    r.accessToAdviceAtThisTimeRelevant,
  fact adviceId "Es geht um Rechte oder Pflichten bei der Wahrnehmung dieser Betreuungsaufgabe"
    r.concernsRightsOrDutiesInOffice]

def AdviceReview.provided (r : AdviceReview) : Guard := .all [r.owed,
  r.reply.check adviceId "Die Beratung des Betreuers über diese Aufgabe ist erfolgt" fun answer => .all [
    (verifiedEvent answer).forSubject r.office.order.context r.office.order.court r.question adviceId
      "Das Betreuungsgericht hat den konkret bestellten Betreuer zu dieser Frage beraten" r.office.order.context.asOf,
    answer.forRecipient r.office.order.holder adviceId,
    before adviceId "Beratung erfolgte beim oder nach dem Wirksamwerden der Bestellung" r.office.effectTime (verifiedAt answer) false,
    fact adviceId "Das Beratungsgespräch erfasst die einschlägigen Rechte und Pflichten" r.relevantAdviceGiven]]

structure ExperienceEntry where
  appointment : String
  carriedByThisHolder : Evidence := .unknown
  activeAtAssessment : Evidence := .unknown
  ledInLegalTwoYearsBeforeThisAppointment : Evidence := .unknown
  deriving Repr

structure ExperienceReview where
  office : OfficeKey
  asOf : Tick
  lookbackLegallyDetermined : Evidence := .unknown
  entries : List ExperienceEntry := []
  completeCurrent : Evidence := .unknown
  completeLookback : Evidence := .unknown
  deriving Repr

def ExperienceReview.countSupports (r : ExperienceReview) (office : Scope.Facts) (historic : Bool) : Guard :=
  let k := OfficeKey.of office
  if r.office != k || r.asOf != office.order.context.asOf then
    gap experiencedId "Betreuungserfahrung ist für genau den Ehrenamtlichen und diese Bestellung geprüft"
  else
    let keys := r.entries.map (·.appointment)
    if !(keys.all (fun ref => !ref.isEmpty && ref != k.reference)) || keys.length != keys.eraseDups.length then
      fact experiencedId "Andere Betreuung und Listeneinträge sind nicht eindeutig voneinander abgegrenzt" .disputed
    else
      let evidence := fun (e : ExperienceEntry) => Guard.all [
        fact experiencedId s!"Die Betreuung {e.appointment} wird oder wurde von demselben Betreuer geführt" e.carriedByThisHolder,
        fact experiencedId (if historic then s!"Betreuung {e.appointment} fällt in den rechtlich bestimmten Zweijahreszeitraum"
          else s!"Betreuung {e.appointment} ist am Prüfzeitpunkt aktiv")
          (if historic then e.ledInLegalTwoYearsBeforeThisAppointment else e.activeAtAssessment)]
      let evaluated := r.entries.map evidence
      let threshold := if historic then 2 else 1
      let complete := if historic then r.completeLookback else r.completeCurrent
      let count := (evaluated.filter (·.established)).length
      let statutoryCount : Evidence := if threshold ≤ count then .yes
        else if evaluated.any (fun g => g.gaps.any (·.evidence == .disputed)) || complete == .disputed then .disputed
        else if complete == .yes && ((evaluated.filter fun g => !(g.established false)).length < threshold) then .no
        else .unknown
      .all [if historic then fact experiencedId "Die zwei Jahre vor der Bestellung sind rechtlich bestimmt" r.lookbackLegallyDetermined else .top,
        fact experiencedId (if historic then "Mehr als eine andere Betreuung wurde in den letzten zwei Jahren geführt"
          else "Neben der neuen Betreuung führt der Ehrenamtliche mindestens eine weitere Betreuung") statutoryCount]

structure OpeningMeeting where
  conversation : CaseEvent
  promptInTheseCircumstances : Evidence := .unknown
  orallyCommitted : Evidence := .unknown
  dutiesExplained : Evidence := .unknown
  toldAvailableAdvice : Evidence := .unknown
  toldAvailableSupport : Evidence := .unknown
  deriving Repr

structure OrientationAtMeeting where
  role : HolderReview
  experience : ExperienceReview
  officeStillOperative : Evidence := .unknown
  deriving Repr

structure OrientationReview where
  office : Scope.Facts
  role : HolderReview
  experience : ExperienceReview
  meeting : CaseFile OpeningMeeting := .unknown
  historicBasis : Option OrientationAtMeeting := none
  deriving Repr

def OrientationAtMeeting.experienced (f : OrientationAtMeeting) (office : Scope.Facts) : Guard := .all [
  office.active experiencedId, f.role.isKind office .volunteer experiencedId,
  .any [f.experience.countSupports office false,f.experience.countSupports office true]]

def OrientationAtMeeting.owed (f : OrientationAtMeeting) (office : Scope.Facts) : Guard := .all [
  office.active inductionId, f.role.isKind office .volunteer inductionId,
  .deny (f.experienced office)]

private def OrientationReview.currentBasis (r : OrientationReview) : OrientationAtMeeting :=
  ⟨r.role,r.experience,r.office.stillOperativeInThisCase⟩

def OrientationReview.experienced (r : OrientationReview) : Guard := r.currentBasis.experienced r.office

def OrientationReview.owed (r : OrientationReview) : Guard := r.currentBasis.owed r.office

def OrientationReview.part (r : OrientationReview) (src : String) (content : OpeningMeeting → Guard) : Guard :=
  r.meeting.check src "Einführungsgespräch für genau diese Bestellung ist erfolgt" fun f => .all [
    (verifiedEvent f.conversation).forSubject r.office.order.context r.office.order.court r.office.order.reference src
      "Das Gericht hat das Einführungsgespräch für diese Bestellung geführt" r.office.order.context.asOf,
    f.conversation.forRecipient r.office.order.holder src,
    before src "Das Gespräch folgt dem Wirksamwerden der Bestellung" r.office.effectTime (verifiedAt f.conversation),
    content f]

def OrientationReview.requiredAtMeeting (r : OrientationReview) : Guard := r.part inductionId fun m =>
  match verifiedAt m.conversation with
  | some t =>
    if t == r.office.order.context.asOf then r.owed
    else match r.historicBasis with
      | some atMeeting =>
        let historicOffice : Scope.Facts := { r.office with
          order := {r.office.order with context := {r.office.order.context with asOf := t}},
          stillOperativeInThisCase := atMeeting.officeStillOperative }
        atMeeting.owed historicOffice
      | none => gap inductionId "Ehrenamt und Erfahrung sind für den tatsächlichen Zeitpunkt des Einführungsgesprächs beurteilt"
  | none => gap inductionId "Tatsächlicher Zeitpunkt des Einführungsgesprächs ist bestimmt"

def OrientationReview.committed (r : OrientationReview) : Guard := r.part inductionId fun f =>
  fact inductionId "Gericht hat den Ehrenamtlichen mündlich verpflichtet" f.orallyCommitted

def OrientationReview.instructed (r : OrientationReview) : Guard := r.part dutiesId fun f =>
  fact dutiesId "Gericht hat den Ehrenamtlichen über die Aufgaben der Bestellung unterrichtet" f.dutiesExplained

def OrientationReview.informed (r : OrientationReview) : Guard := r.part offersId fun f => .all [
  fact offersId "Gericht hat auf Beratungsangebote hingewiesen" f.toldAvailableAdvice,
  fact offersId "Gericht hat auf Unterstützungsangebote hingewiesen" f.toldAvailableSupport]

def OrientationReview.fulfilledAtMeeting (r : OrientationReview) : Guard := .all [r.requiredAtMeeting,
  r.committed,r.instructed,r.informed,
  r.part inductionId fun f => fact inductionId "Das Gespräch erfolgte alsbald nach der Bestellung" f.promptInTheseCircumstances]

inductive OversightDomain where
  | financial | vocationalAgreement | serviceAgreement | employmentAgreement | other
  deriving BEq, Repr

inductive OversightStep where
  | general | monitoringCompliance | evaluatingMeasure | personalHearing | intervention | coercion
  deriving BEq, Repr

inductive State where
  | badenWuerttemberg | bavaria | berlin | brandenburg | bremen | hamburg | hesse | lowerSaxony
  | mecklenburgWesternPomerania | northRhineWestphalia | rhinelandPalatinate | saarland | saxony
  | saxonyAnhalt | schleswigHolstein | thuringia
  deriving BEq, Repr

inductive StateNormSource where
  | archived (sourceId pinpoint : String) (pinnedTextVerified : Evidence)
  | artificialCasePremise (label : String)
  deriving Repr

def StateNormSource.examined (r : StateNormSource) : Guard :=
  match r with
  | .archived id location read => .all [.check "Archivierte Landesquelle und Fundstelle sind eindeutig bezeichnet"
      (!id.isEmpty && !location.isEmpty), fact landId "Der Stand des Landesrechts wurde gegen die archivierte Fundstelle geprüft" read]
  | .artificialCasePremise label => .check "Fiktive Fallannahme ausschließlich für die Prüfung der Bundesnorm ist benannt" !label.isEmpty

structure StateDeparture where
  office : OfficeKey
  assessmentTime : Tick
  question : String
  state : State
  domain : OversightDomain
  excludedSteps : List OversightStep
  basis : StateNormSource
  normApplicableToThisProcedure : Evidence := .unknown
  deriving Repr

structure Supervision where
  office : Scope.Facts
  role : HolderReview
  question : String
  belongsToCaseManagement : Evidence := .unknown
  domain : OversightDomain
  territory : Option State := none
  stateFile : CaseFile StateDeparture := .unknown
  deriving Repr

def Supervision.identified (s : Supervision) (src : String) : Guard := .all [s.office.active src,
  .check "Der konkret beaufsichtigte Vorgang ist bezeichnet" !s.question.isEmpty,
  fact src "Der Vorgang gehört zur Tätigkeit desselben Betreuers in diesem Verfahren" s.belongsToCaseManagement]

def Supervision.landPower (s : Supervision) : Guard := .all [s.identified landId,
  s.role.isKind s.office .appointedAuthority landId,
  .check "Der Vorgang ist vermögensrechtliche Aufsicht oder betrifft den Abschluss eines der bezeichneten Verträge"
    (s.domain != .other)]

def StateDeparture.covers (f : StateDeparture) (s : Supervision) (step : OversightStep) : Guard :=
  if f.office != OfficeKey.of s.office || f.assessmentTime != s.office.order.context.asOf ||
      f.question != s.question || some f.state != s.territory || f.domain != s.domain then
    gap landId "Das Landesrecht ist dem örtlichen, zeitlichen und gegenständlichen Bereich genau dieses Falls zugeordnet"
  else .all [f.basis.examined,
    .check "Die bezeichnete Landesnorm nimmt gerade diese Aufsichtsvorschrift aus" (f.excludedSteps.contains step),
    fact landId "Die Landesnorm ist im bezeichneten Verfahren rechtlich anwendbar" f.normApplicableToThisProcedure]

def Supervision.landException (s : Supervision) (step : OversightStep) : Guard := .all [s.landPower,
  s.stateFile.check landId "Für diese Betreuungsbehörde und Aufsichtsfrage gilt eine abweichende Landesnorm"
    (·.covers s step)]

def Supervision.owedFor (s : Supervision) (step : OversightStep) (src : String) : Guard := .all [s.identified src,
  .deny (s.landException step)]

def Supervision.oversees (s : Supervision) : Guard := s.owedFor .general oversightId

def Supervision.monitorsDuties (s : Supervision) : Guard := s.owedFor .monitoringCompliance monitorId

inductive CourtMeasure where
  | direction | approval | provisionalMeasure1867 | otherSupervision
  deriving BEq, Repr

def CourtMeasure.description : CourtMeasure → String
  | .direction => "bei Gebot oder Verbot im Sinne von Absatz 3"
  | .approval => "bei Erteilung einer Genehmigung"
  | .provisionalMeasure1867 => "bei einer einstweiligen Maßnahme nach § 1867"
  | .otherSupervision => "bei der untersuchten sonstigen Aufsichtsmaßnahme"

inductive WishRoute where
  | ascertainableWish | presumedWill | unreasonablenessToCaretaker
  deriving Repr

structure MeasureReview where
  supervision : Supervision
  measure : CourtMeasure
  wishes : Wishes.Review
  route : WishRoute
  judicialConsideration : Evidence := .unknown
  respectsSelfDirection : Evidence := .unknown
  justifiedUnderRemainingDuties : Evidence := .unknown
  deriving Repr

def MeasureReview.standardOwed (r : MeasureReview) : Guard := r.supervision.owedFor .evaluatingMeasure wishesId

def MeasureReview.substantiveFit (r : MeasureReview) : Guard :=
  match r.route with
  | .ascertainableWish => r.wishes.followableWishSupports
  | .presumedWill => r.wishes.presumedWillSupports
  | .unreasonablenessToCaretaker => .all [r.wishes.unreasonablenessException,
    .deny r.wishes.presumedWillInquiryOwed,
    fact wishesId "Der Umgang mit dem Wunsch ist im genau geprüften Umfang nach den übrigen Betreuungsanforderungen tragfähig"
      r.justifiedUnderRemainingDuties]

def MeasureReview.standardSatisfied (r : MeasureReview) : Guard :=
  if OfficeKey.of r.wishes.matter.office != OfficeKey.of r.supervision.office ||
      r.wishes.matter.question != r.supervision.question ||
      r.wishes.matter.context.asOf != r.supervision.office.order.context.asOf then
    gap wishesId "Wunschprüfung muss dieselbe Bestellung, Maßnahme und Bewertungszeit betreffen"
  else .all [r.standardOwed, r.substantiveFit,
    fact wishesId "Das Gericht hat den festgestellten Willen und die einschlägigen Grenzen in der Erwägung berücksichtigt" r.judicialConsideration,
    fact wishesId "Die Erwägung wahrt im geprüften Umfang die eigenständige Lebensgestaltung des Betreuten" r.respectsSelfDirection]

structure HearingReview where
  supervision : Supervision
  ignoredWishesIndications : Evidence := .unknown
  inappropriateResponseIndications : Evidence := .unknown
  otherBreachAgainstPersonIndications : Evidence := .unknown
  personallySuitableForClarification : Evidence := .unknown
  personallyNecessaryForClarification : Evidence := .unknown
  hearing : CaseFile CaseEvent := .unknown
  actuallyPersonal : Evidence := .unknown
  deriving Repr

def HearingReview.indications (r : HearingReview) : Guard := .any [
  fact hearingId "Konkrete Anhaltspunkte für pflichtwidriges Übergehen der Wünsche sind belegt" r.ignoredWishesIndications,
  fact hearingId "Konkrete Anhaltspunkte für pflichtwidrig ungeeignete Berücksichtigung der Wünsche sind belegt" r.inappropriateResponseIndications,
  fact hearingId "Konkrete Anhaltspunkte für eine andere Pflichtverletzung gegenüber der betreuten Person sind belegt"
    r.otherBreachAgainstPersonIndications]

def HearingReview.suitedAndRequired (r : HearingReview) : Guard := .all [
  fact hearingExceptionId "Persönliche Anhörung ist zur Aufklärung dieser Pflichtwidrigkeit geeignet" r.personallySuitableForClarification,
  fact hearingExceptionId "Persönliche Anhörung ist zur Aufklärung dieser Pflichtwidrigkeit erforderlich" r.personallyNecessaryForClarification]

def HearingReview.basis (r : HearingReview) : Guard := .all [r.supervision.owedFor .personalHearing hearingId,r.indications]

def HearingReview.exception (r : HearingReview) : Guard := .all [r.basis,.deny r.suitedAndRequired]

def HearingReview.owed (r : HearingReview) : Guard := .all [r.basis,r.suitedAndRequired]

def HearingReview.performed (r : HearingReview) : Guard := .all [r.owed,
  r.hearing.check hearingId "Das Betreuungsgericht hat die betreute Person persönlich angehört" fun e => .all [
    (verifiedEvent e).forSubject r.supervision.office.order.context r.supervision.office.order.court
      r.supervision.question hearingId "Anhörung betrifft die konkret beaufsichtigte Tätigkeit" r.supervision.office.order.context.asOf,
    e.forRecipient r.supervision.office.order.context.person hearingId,
    before hearingId "Die Anhörung erfolgte beim oder nach Beginn der Betreuung" r.supervision.office.effectTime (verifiedAt e) false,
    fact hearingId "Die Anhörung erfolgte persönlich" r.actuallyPersonal]]

inductive OrderKind where
  | requirement | prohibition | recommendation
  deriving BEq, Repr

structure ComplianceOrder where
  office : OfficeKey
  question : String
  id : String
  kind : OrderKind
  delivered : CaseEvent := {}
  bindingInThisCase : Evidence := .unknown
  suitedToCorrectThisBreach : Evidence := .unknown
  deriving Repr

def ComplianceOrder.suitable (f : ComplianceOrder) (s : Supervision) : Guard :=
  if f.office != OfficeKey.of s.office || f.question != s.question || f.id.isEmpty then
    gap interveneId "Gerichtliche Anordnung ist derselben Bestellung und Pflichtverletzung zugeordnet"
  else .all [.check "Die Anordnung ist ein verbindliches Gebot oder Verbot" (f.kind != .recommendation),
    fact interveneId "Diese Maßnahme ist zum Einschreiten gegen die bezeichnete Pflichtwidrigkeit geeignet" f.suitedToCorrectThisBreach]

def ComplianceOrder.inForce (f : ComplianceOrder) (s : Supervision) : Guard := .all [f.suitable s,
  (verifiedEvent f.delivered).forSubject s.office.order.context s.office.order.court f.id fineId
    "Zugang der bezeichneten Anordnung ist für das konkret beaufsichtigte Verfahren belegt" s.office.order.context.asOf,
  f.delivered.forRecipient s.office.order.holder fineId,
  before fineId "Anordnung wurde beim oder nach Amtsbeginn zugestellt" s.office.effectTime (verifiedAt f.delivered) false,
  fact fineId "Die Anordnung bindet den Betreuer im geprüften Umfang weiterhin" f.bindingInThisCase]

structure InterventionReview where
  supervision : Supervision
  breach : Evidence := .unknown
  order : CaseFile ComplianceOrder := .unknown
  enforcementForOrder : String := ""
  complianceStillToBeCompelled : Evidence := .unknown
  proceduralPreconditionsForCoercion : Evidence := .unknown
  deriving Repr

def InterventionReview.owed (r : InterventionReview) : Guard := .all [r.supervision.owedFor .intervention interveneId,
  fact interveneId "Eine konkrete Pflichtwidrigkeit des Betreuers ist festgestellt" r.breach]

def InterventionReview.ordered (r : InterventionReview) : Guard := .all [r.owed,
  r.order.check interveneId "Das Gericht hat im bezeichneten Fall ein geeignetes Gebot oder Verbot erlassen" fun act =>
    act.inForce r.supervision]

def InterventionReview.excludedRole (r : InterventionReview) : Guard := .all [r.supervision.identified noFineId,
  .any ([HolderKind.appointedAuthority, .authorityCaretaker, .appointedAssociation].map fun k =>
    r.supervision.role.isKind r.supervision.office k noFineId)]

def InterventionReview.coercionPermitted (r : InterventionReview) : Guard := .all [
  r.supervision.owedFor .coercion fineId, .deny r.excludedRole,
  r.order.check fineId "Ein verbindliches Gebot oder Verbot zur Vollstreckung liegt vor" fun act =>
    if r.enforcementForOrder != act.id then gap fineId "Das angestrebte Zwangsgeld bezieht sich auf genau die zugestellte Anordnung"
    else .all [act.inForce r.supervision,
      fact fineId "Es geht um die ausstehende Befolgung genau dieser gerichtlichen Anordnung" r.complianceStillToBeCompelled,
      fact fineId "Die einschlägigen Vollstreckungsvoraussetzungen sind geprüft" r.proceduralPreconditionsForCoercion]]

def AdviceReview.findings (r : AdviceReview) : List (Branch String) :=
  let emit := report "adult-care-judicial-oversight" r.question
  [emit "advice-owed" [adviceId] "Das Gericht berät den Betreuer über seine Rechte und Pflichten bei genau dieser Betreuungsaufgabe." r.owed none,
   emit "advice-provided" [adviceId] "Das Gericht hat die einschlägige Beratung erteilt." r.provided (r.reply.data?.bind verifiedAt)]

def OrientationReview.findings (r : OrientationReview) : List (Branch String) :=
  let emit := report "adult-care-judicial-oversight" r.office.order.reference
  let atMeeting := r.meeting.data?.bind (verifiedAt ·.conversation)
  [emit "experienced-volunteer" [experiencedId] "Für den bereits erfahrenen Ehrenamtlichen entfällt die gesetzliche Pflicht zur Einführung nach § 1861 Absatz 2." r.experienced none,
   emit "orientation-owed" [inductionId,dutiesId,offersId] "Im bewerteten Fall muss das Gericht den ehrenamtlichen Betreuer alsbald verpflichten, unterrichten und auf Angebote hinweisen." r.owed none,
   emit "orientation-owed-at-meeting" [inductionId,experiencedId] "Zum belegten Gesprächszeitpunkt bestand die gesetzliche Einführungspflicht." r.requiredAtMeeting atMeeting,
   emit "orientation-fulfilled-at-meeting" [inductionId,dutiesId,offersId] "Das belegte Gespräch erfüllte die zu diesem Zeitpunkt bestehende Einführungspflicht rechtzeitig und vollständig." r.fulfilledAtMeeting atMeeting,
   emit "oral-commitment" [inductionId] "Die mündliche Verpflichtung ist für diese Bestellung belegt." r.committed atMeeting,
   emit "duties-explained" [dutiesId] "Das Gericht hat die Aufgaben für genau diese Bestellung erläutert." r.instructed atMeeting,
   emit "offers-explained" [offersId] "Beratungs- und Unterstützungsangebote wurden bekanntgemacht." r.informed atMeeting]

def Supervision.findings (s : Supervision) : List (Branch String) :=
  let emit := report "adult-care-judicial-oversight" s.question
  [emit "general-oversight" [oversightId] "Die bezeichnete Tätigkeit unterliegt der Aufsicht des Betreuungsgerichts." s.oversees none,
   emit "monitor-compliance" [monitorId] "Das Gericht muss auf die Einhaltung der betreuungsrechtlichen Pflichten achten." s.monitorsDuties none,
   emit "land-authorization" [landId] "Der geprüfte Aufsichtsbereich fällt unter die Ermächtigung zur landesrechtlichen Regelung für eine Betreuungsbehörde." s.landPower none,
   emit "land-exception" [landId] "Eine wirksame Landesregel des maßgeblichen Geltungsbereichs schließt die bezeichnete allgemeine Aufsichtsvorschrift aus."
      (s.landException .general) none]

def MeasureReview.findings (r : MeasureReview) : List (Branch String) :=
  let emit := report "adult-care-judicial-oversight" r.supervision.question
  [emit "wishes-standard-owed" [wishesId] s!"Das Betreuungsgericht beachtet {r.measure.description} den Maßstab des § 1821 Absätze 2 bis 4."
    r.standardOwed none,
   emit "wishes-standard-observed" [wishesId] "Die Anordnung, Genehmigung oder einstweilige Maßnahme berücksichtigt im geprüften Umfang den festgestellten Willen."
    r.standardSatisfied none]

def HearingReview.findings (r : HearingReview) : List (Branch String) :=
  let emit := report "adult-care-judicial-oversight" r.supervision.question
  [emit "hearing-exception" [hearingExceptionId] "Wegen fehlender Eignung oder fehlender Erforderlichkeit zur Aufklärung entfällt die persönliche Anhörung."
    r.exception none,
   emit "personal-hearing-owed" [hearingId] "Aufgrund der festgestellten Anhaltspunkte muss das Gericht die betreute Person persönlich anhören." r.owed none,
   emit "personal-hearing-conducted" [hearingId] "Die persönliche Anhörung des Betreuten wurde im bezeichneten Fall durchgeführt."
    r.performed (r.hearing.data?.bind verifiedAt)]

def InterventionReview.findings (r : InterventionReview) : List (Branch String) :=
  let emit := report "adult-care-judicial-oversight" r.supervision.question
  [emit "intervention-owed" [interveneId] "Das Gericht muss gegen die erwiesene Pflichtwidrigkeit durch geeignete Gebote oder Verbote einschreiten." r.owed none,
   emit "suitable-order-made" [interveneId] "Das Gericht hat gegen die Pflichtwidrigkeit ein geeignetes Gebot oder Verbot wirksam erlassen."
    r.ordered (r.order.data?.bind (verifiedAt ·.delivered)),
   emit "coercion-eligible" [fineId] "Das Gericht kann die Befolgung der genau bezeichneten Anordnung im geprüften Umfang durch Zwangsgeld durchsetzen."
    r.coercionPermitted none,
   emit "coercion-role-excluded" [noFineId] "Gegen den bestellten Betreuer wird wegen seiner rechtlichen Rolle kein Zwangsgeld festgesetzt."
    r.excludedRole none]

namespace Examples

private def ctx : CaseRef := ⟨"AG Nord · XVII 4060", "Dana Ngo", 120⟩
private def court := "Betreuungsgericht Nord"
private def caretaker := "Marcel Ito"
private def area : Area := .ordinary "Vermögensangelegenheiten"
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩
private def office : Scope.Facts :=
  let order : CourtOrder := {
    context := ctx, court := court, holder := caretaker, reference := "BESTELLUNG N7",
    issued := event "ERLASS N7" court "Akte" "BESTELLUNG N7" 6, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE N7" court caretaker "BESTELLUNG N7" 9) }
  { order := order, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 6 }, court, order.reference, order.issued.eventId, some 54, .yes⟩,
    stillOperativeInThisCase := .yes }
private def key := OfficeKey.of office
private def role (kind : HolderKind) : HolderReview := ⟨key,ctx.asOf,kind,.yes⟩
private def advice : AdviceReview := ⟨office,"Gehör im Betreuungsverfahren",.yes,.yes,
  .documented (event "BERATUNG N9" court caretaker "Gehör im Betreuungsverfahren" 82) .yes,.yes⟩
private def adviceOutside : AdviceReview := {advice with
  question := "Private steuerrechtliche Gestaltung des Marcel Ito",
  concernsRightsOrDutiesInOffice := .no, reply := .absentAfterReview}
private def adviceWaiting : AdviceReview := {advice with reply := .unknown}
private def exp : ExperienceReview := ⟨key,ctx.asOf,.yes,[],.yes,.yes⟩
private def welcome : OpeningMeeting := ⟨event "MÜNDLICHE EINFÜHRUNG N7" court caretaker key.reference 11,.yes,.yes,.yes,.yes,.yes⟩
private def introductoryFacts : OrientationAtMeeting := ⟨{ (role .volunteer) with asOf := 11 },{exp with asOf := 11},.yes⟩
private def volunteer : OrientationReview := ⟨office,role .volunteer,exp,.documented welcome .yes,some introductoryFacts⟩
private def withExperience (entries : List ExperienceEntry) : OrientationReview := {volunteer with
  experience := {exp with entries := entries},
  historicBasis := some {introductoryFacts with experience := {introductoryFacts.experience with entries := entries}}}
private def twoCurrent := withExperience [⟨"Betreuung P31",.yes,.yes,.no⟩]
private def twoFormer := withExperience [⟨"Betreuung P31",.yes,.no,.yes⟩,⟨"Betreuung P62",.yes,.no,.yes⟩]
private def oneFormer := withExperience [⟨"Betreuung P31",.yes,.no,.yes⟩]
private def historyOpen : OrientationReview := {volunteer with
  experience := {exp with completeLookback := .unknown},historicBasis := none}
private def oralOpen : OrientationReview := {volunteer with meeting := .documented {welcome with orallyCommitted := .unknown} .yes}
private def missingAdviceOffer : OrientationReview := {volunteer with meeting := .documented {welcome with toldAvailableAdvice := .no} .yes}
private def appointmentProfessional : OrientationReview := {volunteer with
  role := role .otherProfessional,meeting := .absentAfterReview,historicBasis := none}
private def lateWelcome : OrientationReview := {volunteer with meeting := .documented {welcome with promptInTheseCircumstances := .no} .yes}
private def laterExperienced : OrientationReview := {twoCurrent with historicBasis := some introductoryFacts}
private def pastExperienceOpen : OrientationReview := {laterExperienced with historicBasis := none}
private def pastExperienceCertain := twoCurrent
private def unverifiedWelcome : OrientationReview := {volunteer with meeting := .documented {welcome with
  conversation := {welcome.conversation with event := ⟨.unknown,some 8⟩}} .yes}

private def s : Supervision := ⟨office,role .volunteer,"Verwaltung Anlagefonds N8",.yes,.financial,some .bremen,.absentAfterReview⟩
private def beyondArea : Supervision := {s with question := "Eigenmächtige rechtsgeschäftliche Handlung außerhalb des Aufgabenkreises",domain := .other}
private def m : Matter := ⟨office,area,s.question,"",.yes⟩
private def clearWish : Wishes.Declared := ⟨.supportsQuestion,event "WUNSCH N8" ctx.person caretaker s.question 43,.yes,.no⟩
private def reviewed : Wishes.Review := ⟨m,.declared clearWish,⟨.no,.no,.unknown,.unknown,.unknown,.no⟩,none,.no⟩
private def measure : MeasureReview := ⟨s,.approval,reviewed,.ascertainableWish,.yes,.yes,.unknown⟩
private def opposed : MeasureReview := {measure with
  measure := .direction,
  wishes := {reviewed with wishes := .declared {clearWish with position := .opposesQuestion}}}
private def presumedWill : Wishes.Presumed := ⟨.supportsQuestion,event "MUTMASSLICHER WILLE N8" caretaker court s.question 56,
  [⟨.previousExpression,"Dossier N8 Q4",s.question,.yes⟩],.yes,.yes,.yes,.yes⟩
private def provisional : MeasureReview := {measure with
  measure := .provisionalMeasure1867, route := .presumedWill,
  wishes := {reviewed with wishes := .cannotAscertain .yes,presumed := some presumedWill}}
private def foreignWishes : MeasureReview := {measure with wishes := {reviewed with matter := {m with question := "Fremde Anlage"}}}
private def wishesUnknown : MeasureReview := {measure with wishes := {reviewed with wishes := .unknown}}

private def hearing : HearingReview := ⟨s,.yes,.no,.no,.yes,.yes,
  .documented (event "ANHÖRUNG N8" court ctx.person s.question 72) .yes,.yes⟩
private def justDifferentDuty : HearingReview := {hearing with ignoredWishesIndications := .no,otherBreachAgainstPersonIndications := .yes}
private def unnecessary : HearingReview := {hearing with personallyNecessaryForClarification := .no,hearing := .absentAfterReview}
private def unsuitable : HearingReview := {hearing with personallySuitableForClarification := .no,hearing := .absentAfterReview}
private def suitableOpen : HearingReview := {hearing with personallySuitableForClarification := .unknown}
private def byTelephone : HearingReview := {hearing with actuallyPersonal := .no}

private def command : ComplianceOrder := ⟨key,s.question,"GEBOT N8",.requirement,
  event "ZUGESTELLT N8" court caretaker "GEBOT N8" 75,.yes,.yes⟩
private def breach : InterventionReview := ⟨s,.yes,.documented command .yes,command.id,.yes,.yes⟩
private def suspicionOnly : InterventionReview := {breach with breach := .unknown, order := .unknown}
private def recommendation : InterventionReview := {breach with order := .documented {command with kind := .recommendation} .yes}
private def withRole (kind : HolderKind) : InterventionReview := {breach with supervision := {s with role := role kind}}
private def wrongOrder : InterventionReview := {breach with enforcementForOrder := "FREMDES GEBOT"}
private def requestWrongRecipient : InterventionReview := {breach with
  order := .documented {command with delivered := {command.delivered with recipient := "Andere Person"}} .yes}

private def landEvidence : StateDeparture := ⟨key,ctx.asOf,s.question,.bremen,.financial,[.general],
  .artificialCasePremise "Fiktive Fallannahme für § 1862 Abs. 4",.yes⟩
private def land : Supervision := {s with role := role .appointedAuthority,stateFile := .documented landEvidence .yes}
private def otherState : Supervision := {land with territory := some .berlin}
private def agencyEmployee : Supervision := {land with role := role .authorityCaretaker}
private def alienDomain : Supervision := {land with domain := .other}
private def sameDomainOtherQuestion : Supervision := {land with question := "Andere Vermögensposition"}
private def employment : Supervision := {land with domain := .employmentAgreement, stateFile := .absentAfterReview}
private def training : Supervision := {land with domain := .vocationalAgreement, stateFile := .absentAfterReview}
private def service : Supervision := {land with domain := .serviceAgreement, stateFile := .absentAfterReview}

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem advice_and_initial_orientation_are_separate_and_require_recognisable_events :
  yes advice.owed ∧ yes advice.provided ∧ no adviceOutside.owed ∧ openBy adviceWaiting.provided ∧
  yes volunteer.owed ∧ yes volunteer.committed ∧ yes volunteer.instructed ∧ yes volunteer.informed ∧
  no appointmentProfessional.owed ∧ yes lateWelcome.committed ∧ no lateWelcome.fulfilledAtMeeting ∧ openBy unverifiedWelcome.committed ∧
  openBy oralOpen.committed ∧ yes oralOpen.instructed ∧ no missingAdviceOffer.informed ∧ yes missingAdviceOffer.committed := by decide

theorem currently_and_previously_led_guardianships_have_different_thresholds :
  yes twoCurrent.experienced ∧ no twoCurrent.owed ∧ yes twoFormer.experienced ∧
  no oneFormer.experienced ∧ yes oneFormer.owed ∧ openBy historyOpen.experienced ∧ openBy historyOpen.owed := by decide

theorem later_experience_does_not_refute_prior_orientation_or_decide_its_historic_duty :
  yes laterExperienced.experienced ∧ no laterExperienced.owed ∧ yes laterExperienced.committed ∧
  yes laterExperienced.requiredAtMeeting ∧ yes laterExperienced.fulfilledAtMeeting ∧
  yes pastExperienceOpen.committed ∧ openBy pastExperienceOpen.requiredAtMeeting ∧
  yes pastExperienceCertain.committed ∧ no pastExperienceCertain.requiredAtMeeting := by decide

theorem supervision_and_wishes_standard_attach_to_specific_court_measures :
  yes s.oversees ∧ yes s.monitorsDuties ∧ yes beyondArea.oversees ∧
  yes measure.standardOwed ∧ yes measure.standardSatisfied ∧ yes opposed.standardOwed ∧ no opposed.standardSatisfied ∧
  yes provisional.standardSatisfied ∧ openBy foreignWishes.standardSatisfied ∧ openBy wishesUnknown.standardSatisfied := by decide

theorem indications_trigger_personal_hearing_before_a_breach_has_been_established :
  yes hearing.owed ∧ yes hearing.performed ∧ yes justDifferentDuty.owed ∧ openBy suspicionOnly.owed ∧
  yes unnecessary.exception ∧ no unnecessary.owed ∧ yes unsuitable.exception ∧ no unsuitable.owed ∧
  openBy suitableOpen.owed ∧ yes byTelephone.owed ∧ no byTelephone.performed := by decide

theorem coercion_requires_an_order_and_preserves_statutory_role_exclusions :
  yes breach.owed ∧ yes breach.ordered ∧ yes breach.coercionPermitted ∧
  yes recommendation.owed ∧ no recommendation.ordered ∧ no recommendation.coercionPermitted ∧
  yes (withRole .associationCaretaker).coercionPermitted ∧
  yes (withRole .appointedAssociation).excludedRole ∧ no (withRole .appointedAssociation).coercionPermitted ∧
  yes (withRole .authorityCaretaker).excludedRole ∧ no (withRole .authorityCaretaker).coercionPermitted ∧
  yes (withRole .appointedAuthority).excludedRole ∧ no (withRole .appointedAuthority).coercionPermitted ∧
  openBy wrongOrder.coercionPermitted ∧ no requestWrongRecipient.coercionPermitted := by decide

theorem artificial_state_law_example_restricts_only_annotated_scope_for_the_appointed_authority :
  yes land.landPower ∧ yes (land.landException .general) ∧ no land.oversees ∧ yes land.monitorsDuties ∧
  yes agencyEmployee.oversees ∧ yes alienDomain.oversees ∧ openBy otherState.oversees ∧ openBy sameDomainOtherQuestion.oversees ∧
  yes employment.landPower ∧ yes training.landPower ∧ yes service.landPower := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"BETREUUNGSAUFSICHT-" ++ id,description,findings,some ctx.asOf,[],[]⟩

def cases : List PackageCase := [
  row "ADVICE-DURING-OFFICE" "Das Betreuungsgericht hat den Betreuer bei laufender Betreuung über Pflichten im Betreuungsverfahren beraten." advice.findings,
  row "ADVICE-OUTSIDE-THE-OFFICE" "Ein Betreuer bittet um allgemeine Steuerberatung für seine eigenen privaten Geschäfte." adviceOutside.findings,
  row "ADVICE-STILL-UNRECORDED" "Die benötigte Beratung ist als Aufgabe des Gerichts eingeordnet. Ob die Beratung erfolgt ist, bleibt offen." adviceWaiting.findings,
  row "FIRST-VOLUNTEER-APPOINTMENT" "Eine ehrenamtliche Betreuung wird auf eine bestätigte Erstbestellung aufgenommen. Die alsbaldige mündliche Verpflichtung und beide Arten der Unterrichtung sind bestätigt." volunteer.findings,
  row "EXPERIENCED-IN-ONGOING-APPOINTMENTS" "Der Ehrenamtliche führt die neue sowie eine bereits aktive andere Betreuung." twoCurrent.findings,
  row "TWO-APPOINTMENTS-IN-THE-LAST-TWO-YEARS" "Zwei andere abgeschlossene Betreuungen liegen im rechtlich bestimmten Zweijahreszeitraum vor der neuen Bestellung." twoFormer.findings,
  row "ONLY-ONE-EARLIER-APPOINTMENT" "Der Ehrenamtliche führt nur die neue Betreuung. Im Zweijahreszeitraum ist eine andere Betreuung vollständig erfasst." oneFormer.findings,
  row "APPOINTMENT-HISTORY-OPEN" "Der Ehrenamtliche führt keine andere laufende Betreuung. Die Akten zu früheren Betreuungen sind unvollständig." historyOpen.findings,
  row "ORAL-COMMITMENT-OPEN" "Unterrichtung und Hinweise sind nachgewiesen. Die mündliche Verpflichtung bleibt offen." oralOpen.findings,
  row "NO-ADVICE-OFFER" "Die Einführung umfasste Unterstützungsangebote. Beratungsangebote wurden ausdrücklich nicht genannt." missingAdviceOffer.findings,
  row "PROFESSIONAL-APPOINTMENT" "Bestellt wurde ein beruflicher Betreuer. Hier geht es um die Einführungspflicht speziell für Ehrenamtliche." appointmentProfessional.findings,
  row "LATE-INDUCTION" "Das dokumentierte Einführungsgespräch war nach rechtlicher Einordnung verspätet." lateWelcome.findings,
  row "SECOND-APPOINTMENT-AFTER-INDUCTION" "Das erste Einführungsgespräch und die damals bestehende Pflicht sind belegt. Der Ehrenamtliche hat erst danach eine weitere Betreuung übernommen." laterExperienced.findings,
  row "PAST-EXPERIENCE-AT-MEETING-OPEN" "Die frühere mündliche Verpflichtung und eine heute geführte weitere Betreuung sind belegt. Die Erfahrung zum Zeitpunkt des Gesprächs lässt sich aus der Akte nicht bestimmen." pastExperienceOpen.findings,
  row "ALREADY-EXPERIENCED-AT-MEETING" "Die ehrenamtliche Person führte beim damaligen belegten Gespräch bereits eine weitere Betreuung. Eine Pflicht zur Einführung bestand zu diesem Zeitpunkt nicht." pastExperienceCertain.findings,
  row "ORIENTATION-TIMESTAMP-WITHOUT-VERIFICATION" "Die Akte enthält einen vorläufigen Zeitwert für das Einführungsgespräch. Der Vorgang selbst ist unbekannt." unverifiedWelcome.findings,
  row "GENERAL-OVERSIGHT" "Das Gericht beaufsichtigt die bezeichnete Vermögensanlage und überwacht die Einhaltung der Betreuerpflichten." s.findings,
  row "ACT-BEYOND-ASSIGNMENT" "Das Gericht überprüft eine Handlung, die der Betreuer bei der Amtsführung außerhalb des Aufgabenkreises vorgenommen hat." beyondArea.findings,
  row "APPROVAL-WISH-RESPECTED" "Die festgestellte Bitte und ihre rechtlichen Grenzen wurden bei der Genehmigung der konkret geprüften Maßnahme berücksichtigt." measure.findings,
  row "DIRECTION-OPPOSES-CONFIRMED-WISH" "Ein geplanter gerichtlicher Eingriff richtet sich gegen den zu beachtenden Wunsch zur selben Maßnahme." opposed.findings,
  row "PROVISIONAL-MEASURE-WITH-PRESUMED-WILL" "Der Wunsch bleibt nach angemessener Aufklärung unbekannt. Die konkret begründete Feststellung des mutmaßlichen Willens trägt die einstweilige Maßnahme." provisional.findings,
  row "WISHES-OF-ANOTHER-MEASURE" "Dokumentiert wurde eine Wunschprüfung für eine andere Vermögensposition." foreignWishes.findings,
  row "WISHES-MISSING" "Ermittlung der Wünsche und Prüfung des mutmaßlichen Willens bleiben offen." wishesUnknown.findings,
  row "INDICATIONS-REQUIRE-HEARING" "Anhaltspunkte für ein pflichtwidriges Übergehen der Wünsche lösen die persönliche Anhörung aus. Ein Pflichtverstoß ist noch nicht erwiesen."
    (hearing.findings ++ suspicionOnly.findings),
  row "HEARING-FOR-OTHER-BREACH" "Konkrete Anhaltspunkte deuten auf die Verletzung anderer Pflichten gegenüber der betreuten Person hin." justDifferentDuty.findings,
  row "NEED-FOR-HEARING-ABSENT" "Die persönliche Anhörung ist nach Prüfung zur Aufklärung nicht erforderlich." unnecessary.findings,
  row "PERSONAL-HEARING-UNSUITABLE" "Die persönliche Anhörung ist zur Aufklärung des konkreten Pflichtverstoßes ungeeignet." unsuitable.findings,
  row "PERSONAL-HEARING-SUITABILITY-OPEN" "Ob eine persönliche Anhörung ihren Aufklärungszweck erfüllen kann, ist offen." suitableOpen.findings,
  row "TELEPHONE-ONLY" "Eine persönliche Anhörung ist erforderlich. Das Gericht hat nur telefonisch Kontakt aufgenommen." byTelephone.findings,
  row "BREACH-AND-COERCION" "Der Pflichtverstoß ist festgestellt. Das zuständige Gericht hat ein passendes bindendes Gebot erlassen, dessen Befolgung aussteht." breach.findings,
  row "NO-BINDING-ORDER" "Das Gericht hat zu dem Pflichtverstoß nur eine Empfehlung abgegeben." recommendation.findings,
  row "COERCION-AGAINST-ASSOCIATION-CARETAKER" "Bestellter ist der einzelne Vereinsbetreuer. Die Voraussetzungen für die Befolgung des bindenden Gebots sind geprüft." (withRole .associationCaretaker).findings,
  row "NO-COERCION-AGAINST-ASSOCIATION" "Bestellt wurde der Betreuungsverein selbst." (withRole .appointedAssociation).findings,
  row "NO-COERCION-AGAINST-AGENCY-CARETAKER" "Betreuer ist der konkret bestellte Behördenbetreuer." (withRole .authorityCaretaker).findings,
  row "NO-COERCION-AGAINST-AGENCY" "Bestellte Betreuerin ist eine Betreuungsbehörde." (withRole .appointedAuthority).findings,
  row "COERCION-FOR-ANOTHER-ORDER" "Das in Betracht gezogene Zwangsgeld ist einem anderen Gebot zugeordnet." wrongOrder.findings,
  row "ORDER-DELIVERED-TO-WRONG-RECIPIENT" "Das einzige dokumentierte Gebot wurde einer anderen Person zugestellt." requestWrongRecipient.findings,
  row "ARTIFICIAL-STATE-LAW-EXCEPTION" "Eine ausdrücklich fiktive Landesregel nimmt im Test für diese Betreuungsbehörde eine genau bezeichnete vermögensrechtliche Aufsichtsvorschrift aus." land.findings,
  row "STATE-EXCEPTION-WRONG-STATE" "Der vorgelegte fiktive Text gilt nach der Fallannahme in einem anderen Bundesland. Die einschlägige Landeslage bleibt offen." otherState.findings,
  row "STATE-EXCEPTION-WRONG-QUESTION" "Die fiktive Landesregel ist einem anderen Vermögensvorgang zugeordnet." sameDomainOtherQuestion.findings,
  row "STATE-EXCEPTION-WRONG-ROLE" "Der persönliche Behördenbetreuer beruft sich auf eine fiktive Regel für die Betreuungsbehörde selbst." agencyEmployee.findings,
  row "STATE-EXCEPTION-OUTSIDE-LISTED-AREA" "Eine Prüffrage außerhalb der vermögensrechtlichen Aufsicht und der genannten Vertragsschlüsse fällt nicht unter die Ermächtigung." alienDomain.findings,
  row "STATE-POWERS-FOR-NAMED-CONTRACTS" "Das Gesetz nennt den Abschluss von Arbeits-, Ausbildungs- und Dienstverträgen. Im Fall wird daraus allein die Befugnis abgeleitet, Landesrecht für diese Aufsichtsfragen zu erlassen."
    (employment.findings ++ training.findings ++ service.findings)]

end Examples

def package : Package := ⟨"adult-care-judicial-oversight", "Gerichtliche Beratung und Aufsicht nach §§ 1861–1862 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareJudicialOversight
