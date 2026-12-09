import GermanLegalLean.Statutes.BGB.AdultCareRolesAndAcceptance

namespace GermanLegalLean.BGB.AdultCareSpecialConsent

open AdultCareAppointment (CaseEvent CaseRef)
open AdultCareRolesAndAcceptance
open KinshipAndParentage (Event)

private def legalScopeId := "bgb.1830.1.1.special-consent-prerequisites"
private def naturalWillId := "bgb.1830.1.1.1.natural-will"
private def durableIncapacityId := "bgb.1830.1.1.2.permanent-inability-to-consent"
private def pregnancyId := "bgb.1830.1.1.3.anticipated-pregnancy-without-measure"
private def hazardId := "bgb.1830.1.1.4.protected-health-interest-and-no-reasonable-aversion"
private def otherMeansId := "bgb.1830.1.1.5.no-other-reasonable-means"
private def approvalId := "bgb.1830.2.1.judicial-approval"
private def waitingId := "bgb.1830.2.2.two-weeks-after-effective-approval"
private def preferenceId := "bgb.1830.2.3.preference-for-refertilization"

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
  ⟨"adult-care-special-consent-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

structure MatterKey where
  case : CaseRef
  measure : String
  statedConsentId : String
  consentingAppointee : String
  declaredAt : Option Tick
  deriving BEq, Repr

def MatterKey.identified (f : MatterKey) : Guard := .all [f.case.identified,
  .check "Maßnahme, konkrete Einwilligung und besonderer Betreuer sind eigenständig bezeichnet"
    (!f.measure.isEmpty && !f.statedConsentId.isEmpty && !f.consentingAppointee.isEmpty)]

structure ConsentMatter where
  case : CaseRef
  measure : String
  consent : CaseEvent := {}
  specificAppointmentAtConsent : Option Multiple.SpecialDecision := none
  exactlyThisStatutoryConsent : Evidence := .unknown
  inabilityToConsentAtDeclaration : Evidence := .unknown
  deriving Repr

def ConsentMatter.key (f : ConsentMatter) : MatterKey :=
  ⟨f.case, f.measure, f.consent.eventId, f.consent.actor, f.consent.event.time⟩

def ConsentMatter.appointeeAuthorized (f : ConsentMatter) : Guard :=
  match f.specificAppointmentAtConsent, f.consent.event.time with
  | some history, some atTime =>
    if history.context != { f.case with asOf := atTime } ||
      (history.special.map (·.office.order.holder)) != some f.consent.actor then
      gap legalScopeId "Besonderer Betreuer ist für die Person, Entscheidung und den tatsächlichen Einwilligungszeitpunkt belegt"
    else .all [history.hasSeparateHolder,
      match history.special with
      | some holder => holder.specialJustification legalScopeId
      | none => gap legalScopeId "Stellung des besonders bestellten Betreuers ist für diese Entscheidung belegt"]
  | _, _ => gap legalScopeId "Besonderer Betreuer ist im Zeitpunkt der Einwilligung wirksam bestellt"

def ConsentMatter.recorded (f : ConsentMatter) : Guard := .all [f.key.identified, f.appointeeAuthorized,
  f.consent.forSubject f.case f.consent.actor f.measure legalScopeId
    "Genau diese Einwilligung des besonderen Betreuers ist dokumentiert" f.case.asOf,
  fact legalScopeId "Die konkrete Einwilligung ist der gesetzlich bezeichneten Sonderentscheidung rechtlich zugeordnet"
    f.exactlyThisStatutoryConsent,
  fact legalScopeId "Der Betreute kann im maßgeblichen Zeitpunkt in diese Maßnahme nicht selbst einwilligen"
    f.inabilityToConsentAtDeclaration]

inductive ThreatKind where
  | life | seriousPhysicalHealth | seriousMentalHealth | different | unknown | disputed
  deriving Repr

def ThreatKind.applicable (f : ThreatKind) : Guard := fact hazardId
  "Gefahr betrifft Leben oder schwerwiegende körperliche oder seelische Gesundheitsbeeinträchtigung"
  (match f with
   | .life | .seriousPhysicalHealth | .seriousMentalHealth => .yes
   | .different => .no | .unknown => .unknown | .disputed => .disputed)

structure ThreatAssessment where
  key : MatterKey
  kind : ThreatKind
  fromAnticipatedPregnancy : Evidence := .unknown
  expected : Evidence := .unknown
  canBeAvertedReasonably : Evidence := .unknown
  deriving Repr

def ThreatAssessment.qualifies (f : ThreatAssessment) (key : MatterKey) : Guard :=
  if f.key != key then gap hazardId "Gefahr und zumutbare Abwendung betreffen dieselbe Schwangerschaftsprognose und Einwilligung"
  else .all [f.kind.applicable,
    fact hazardId "Gefahr wäre gerade infolge der bezeichneten Schwangerschaft zu erwarten" f.fromAnticipatedPregnancy,
    fact hazardId "Gefahr ist für die bezeichnete Schwangerschaft rechtlich festgestellt" f.expected,
    .deny (fact hazardId "Genau diese Gefahr kann auf zumutbare Weise abgewendet werden" f.canBeAvertedReasonably)]

structure LegalAssessment where
  matter : ConsentMatter
  assessed : MatterKey
  correspondsToNaturalWill : Evidence := .unknown
  cannotConsentPermanently : Evidence := .unknown
  pregnancyWouldBeExpectedWithoutMeasure : Evidence := .unknown
  threats : List ThreatAssessment := []
  allRelevantThreatsReviewed : Evidence := .unknown
  otherReasonableMeansPreventPregnancy : Evidence := .unknown
  deriving Repr

def LegalAssessment.attached (f : LegalAssessment) : Guard :=
  if f.assessed == f.matter.key then f.matter.recorded
  else gap legalScopeId "Alle materiellen Bewertungsbefunde betreffen genau die Einwilligung und ihren Zeitpunkt"

def LegalAssessment.naturalWill (f : LegalAssessment) : Guard := .all [f.attached,
  fact naturalWillId "Die bezeichnete Maßnahme entspricht dem natürlichen Willen der betreuten Person" f.correspondsToNaturalWill]

def LegalAssessment.durableIncapacity (f : LegalAssessment) : Guard := .all [f.attached,
  fact durableIncapacityId "Dauerhaft fehlende Einwilligungsfähigkeit zur bezeichneten Maßnahme wird rechtlich prognostiziert"
    f.cannotConsentPermanently]

def LegalAssessment.expectedPregnancy (f : LegalAssessment) : Guard := .all [f.attached,
  fact pregnancyId "Ohne die bezeichnete Maßnahme wäre nach rechtlich eingeordneter Prognose mit einer Schwangerschaft zu rechnen"
    f.pregnancyWouldBeExpectedWithoutMeasure]

def LegalAssessment.threat (f : LegalAssessment) : Guard := .all [f.attached,
  let found := Guard.any (f.threats.map (·.qualifies f.matter.key))
  if found.established || f.allRelevantThreatsReviewed == .yes then found
  else .any [found, fact hazardId "Die einschlägigen Gefahren und ihre zumutbare Abwendung sind vollständig geprüft"
    (if f.allRelevantThreatsReviewed == .no then .unknown else f.allRelevantThreatsReviewed)]]

def LegalAssessment.otherMeansUnavailable (f : LegalAssessment) : Guard := .all [f.attached,
  .deny (fact otherMeansId "Die Schwangerschaft kann durch andere zumutbare Mittel verhindert werden" f.otherReasonableMeansPreventPregnancy)]

def LegalAssessment.consentSubstantivelyPermitted (f : LegalAssessment) : Guard := .all [f.naturalWill,
  f.durableIncapacity, f.expectedPregnancy, f.threat, f.otherMeansUnavailable]

def LegalAssessment.findings (f : LegalAssessment) : List (Branch String) :=
  let subject := f.matter.measure
  [branch subject "natural-will-in-agreement" [naturalWillId]
    "Die bezeichnete Maßnahme entspricht dem festgestellten natürlichen Willen." f.naturalWill,
   branch subject "durable-inability" [durableIncapacityId]
    "Dauerhaft fehlende Einwilligungsfähigkeit ist für diese Entscheidung als Rechtsbefund prognostiziert." f.durableIncapacity,
   branch subject "pregnancy-prognosis" [pregnancyId]
    "Schwangerschaft wäre ohne die bezeichnete Maßnahme nach dem rechtlich eingeordneten Sachverhalt zu erwarten." f.expectedPregnancy,
   branch subject "severe-hazard-cannot-be-reasonably-averted" [hazardId]
    "Die konkrete schwerwiegende Gefahr ist schwangerschaftsbedingt und kann nach dem Fallbefund nicht auf zumutbare Weise abgewendet werden." f.threat,
   branch subject "no-reasonable-other-means" [otherMeansId]
    "Andere zumutbare Mittel zur Verhinderung der Schwangerschaft sind ausgeschlossen." f.otherMeansUnavailable,
   branch subject "substantive-conditions-of-consent" [legalScopeId, naturalWillId, durableIncapacityId, pregnancyId, hazardId, otherMeansId]
    "Die materiellen Voraussetzungen der bezeichneten Einwilligung sind im Modell nachgewiesen. Die Genehmigung wird gesondert geprüft."
    f.consentSubstantivelyPermitted f.matter.consent.event.time,
   branch subject "requires-judicial-approval" [approvalId]
    "Die Einwilligung des besonderen Betreuers bedarf der Genehmigung des Betreuungsgerichts." f.matter.recorded]

structure ApprovalKey where
  matter : MatterKey
  court : String
  caseOrder : String
  deriving BEq, Repr

inductive AdditionalRecipient where
  | proceduralGuardian (person : String) (appointed : Evidence) (notice : CaseEvent)
  | authorizedRepresentative (person : String) (authorized : Evidence) (noGuardianAppointed : Evidence) (notice : CaseEvent)
  | unknown | disputed
  deriving Repr

def AdditionalRecipient.time : AdditionalRecipient → Option Tick
  | .proceduralGuardian _ _ n | .authorizedRepresentative _ _ _ n => n.event.time
  | _ => none

structure Approval where
  key : ApprovalKey
  issued : CaseEvent := {}
  exactConsentApproved : Evidence := .unknown
  noticeToSpecialAppointee : CaseEvent := {}
  authorityAtAppointeeNotice : Option Multiple.SpecialDecision := none
  otherRecipient : AdditionalRecipient := .unknown
  deriving Repr

def Approval.recorded (f : Approval) (matter : ConsentMatter) : Guard :=
  if f.key.matter != matter.key then gap approvalId "Beschluss ist genau der geprüften Einwilligung zugeordnet"
  else .all [f.issued.forSubject matter.case f.key.court f.key.caseOrder approvalId
    "Gerichtliche Genehmigung genau dieser Einwilligung ist erlassen" matter.case.asOf,
    fact approvalId "Die Beschlussformel genehmigt gerade die bezeichnete Einwilligung" f.exactConsentApproved]

def Approval.notice (f : Approval) (m : ConsentMatter) (to : String) (n : CaseEvent) : Guard := .all [
  n.forSubject m.case f.key.court f.key.caseOrder approvalId "Rechtlich maßgebliche Bekanntgabe desselben Beschlusses" m.case.asOf,
  n.forRecipient to approvalId,
  before approvalId "Bekanntgabe erfolgt nach oder beim Erlass der zugeordneten Entscheidung" f.issued.event.time n.event.time false]

def Approval.noticeAtSpecialAppointee (f : Approval) (m : ConsentMatter) : Guard :=
  let recipient := f.noticeToSpecialAppointee.recipient
  let description := "Besondere Bestellungsbefugnis des konkreten Empfängers ist zum Bekanntgabezeitpunkt belegt"
  match f.authorityAtAppointeeNotice, f.noticeToSpecialAppointee.event.time with
  | some h, some atTime =>
    if h.context != { m.case with asOf := atTime } || h.special.map (·.office.order.holder) != some recipient then
      gap approvalId description
    else .all [h.hasSeparateHolder, f.notice m recipient f.noticeToSpecialAppointee,
      match h.special with
      | some holder => holder.specialJustification approvalId
      | none => gap approvalId "Besondere Bestellungsrolle des konkreten Empfängers ist belegt"]
  | _, _ => gap approvalId description

def Approval.effective (f : Approval) (m : ConsentMatter) : Guard := .all [f.recorded m,
  f.noticeAtSpecialAppointee m,
  match f.otherRecipient with
  | .proceduralGuardian person appointed n => .all [f.notice m person n,
    .check "Verfahrenspfleger und besonderer Betreuer sind verschiedene bezeichnete Empfänger" (person != f.noticeToSpecialAppointee.recipient),
    fact approvalId "Empfänger ist in genau diesem gerichtlichen Verfahren Verfahrenspfleger" appointed]
  | .authorizedRepresentative person authorized noGuardian n => .all [f.notice m person n,
    .check "Verfahrensbevollmächtigter und besonderer Betreuer sind verschiedene bezeichnete Empfänger" (person != f.noticeToSpecialAppointee.recipient),
    fact approvalId "Empfänger ist der geeignete Verfahrensbevollmächtigte in diesem Verfahren" authorized,
    fact approvalId "In diesem Verfahren wurde kein Verfahrenspfleger bestellt" noGuardian]
  | .unknown => gap approvalId "Weitere erforderliche wirksame Bekanntgabe an Verfahrenspfleger oder Verfahrensbevollmächtigten ist belegt"
  | .disputed => fact approvalId "Weitere verfahrensrechtlich erforderliche Bekanntgabe ist streitig" .disputed]

def Approval.effectAt (f : Approval) (m : ConsentMatter) : Option Tick :=
  if (f.effective m).established then do
    let first ← f.noticeToSpecialAppointee.event.time
    let second ← f.otherRecipient.time
    return max first second
  else none

structure PeriodFinding where
  approval : ApprovalKey
  effectiveAt : Tick
  firstPermittedAt : Tick
  legallyDeterminedAsTwoWeeksAfterEffect : Evidence := .unknown
  deriving Repr

def PeriodFinding.elapsed (f : PeriodFinding) (a : Approval) (m : ConsentMatter) : Guard := .all [a.effective m,
  if f.approval != a.key || a.effectAt m != some f.effectiveAt then
    gap waitingId "Fristbeurteilung verwendet genau den tatsächlichen Wirkungsbeginn dieses Beschlusses"
  else .all [fact waitingId "Erste zulässige Zeitmarke nach der rechtlich bestimmten Zweiwochenfrist ist belegt"
        f.legallyDeterminedAsTwoWeeksAfterEffect,
    .check "Wartefrist beginnt mit dem Wirksamwerden der Genehmigung und endet danach" (f.effectiveAt < f.firstPermittedAt),
    .check "Die rechtlich bestimmte Wartefrist der konkreten Genehmigung ist abgelaufen" (f.firstPermittedAt ≤ m.case.asOf)]]

structure CourtReview where
  substantive : LegalAssessment
  approval : Approval
  period : Option PeriodFinding := none
  deriving Repr

def CourtReview.waitingPeriodOver (f : CourtReview) : Guard :=
  match f.period with
  | some period => period.elapsed f.approval f.substantive.matter
  | none => .all [f.approval.effective f.substantive.matter,
    gap waitingId "Die gesetzliche Mindestwartefrist ist für genau diese wirksame Genehmigung bestimmt"]

def CourtReview.timingAllows (f : CourtReview) : Guard := .all [f.substantive.consentSubstantivelyPermitted, f.waitingPeriodOver]

def CourtReview.timingEarliest (f : CourtReview) : Option Tick := do
  let consentAt ← f.substantive.matter.consent.event.time
  let firstPermittedAt ← f.period.map (·.firstPermittedAt)
  return max consentAt firstPermittedAt

def CourtReview.findings (f : CourtReview) : List (Branch String) :=
  let m := f.substantive.matter
  [branch m.measure "approval-pronounced" [approvalId]
    "Die Genehmigung der konkret bezeichneten Einwilligung wurde erlassen." (f.approval.recorded m) f.approval.issued.event.time,
   branch m.measure "approval-effective" [approvalId]
    "Die Genehmigung wurde nach den vorgesehenen Bekanntgaben wirksam." (f.approval.effective m) (f.approval.effectAt m),
   branch m.measure "waiting-time-elapsed" [waitingId]
    "Die Zweiwochenfrist nach Wirksamwerden genau dieser Genehmigung ist am Stichtag abgelaufen."
    f.waitingPeriodOver (f.period.map (·.firstPermittedAt)),
   branch m.measure "substantive-and-timing-conditions" [legalScopeId, approvalId, waitingId]
    "Die geprüften materiellen, Genehmigungs- und Wartefristvoraussetzungen sind belegt."
    f.timingAllows f.timingEarliest]

structure PreferenceFinding where
  subject : ConsentMatter
  key : MatterKey
  choice : String
  chosenAllowsRefertilization : Evidence := .unknown
  otherReversibleChoiceAvailable : Evidence := .unknown
  deriving Repr

def PreferenceFinding.attached (f : PreferenceFinding) : Guard :=
  if f.key != f.subject.key then gap preferenceId "Methodenvorrang betrifft genau die bezeichnete Entscheidung und ihren Zeitpunkt"
  else .all [f.subject.recorded, .check "Ausgewertete Option ist eigenständig bezeichnet" !f.choice.isEmpty]

def PreferenceFinding.preferenceApplies (f : PreferenceFinding) : Guard := f.attached

def PreferenceFinding.preferredChoice (f : PreferenceFinding) : Guard := .all [f.preferenceApplies,
  fact preferenceId "Die gewählte Option lässt nach rechtlich eingeordnetem Befund eine Refertilisierung zu" f.chosenAllowsRefertilization]

def PreferenceFinding.preferredChoiceOverlooked (f : PreferenceFinding) : Guard := .all [f.preferenceApplies,
  .deny (fact preferenceId "Gewählte Option lässt Refertilisierung zu" f.chosenAllowsRefertilization),
  fact preferenceId "Eine andere Option mit festgestellter Möglichkeit der Refertilisierung steht zur Wahl" f.otherReversibleChoiceAvailable]

def PreferenceFinding.findings (f : PreferenceFinding) : List (Branch String) :=
  [branch f.choice "mandatory-preference" [preferenceId]
    "Die gesetzliche Vorgabe verlangt Vorrang für die Option, die Refertilisierung zulässt." f.preferenceApplies,
   branch f.choice "chosen-option-qualifies-for-preference" [preferenceId]
    "Die beurteilte Option weist das gesetzliche Vorrangmerkmal auf." f.preferredChoice,
   branch f.choice "available-preferred-option-overlooked" [preferenceId]
    "Die belegte Wahl lässt eine verfügbare, vom Gesetz bevorzugte Option unberücksichtigt." f.preferredChoiceOverlooked]

namespace Examples

private def ctx : CaseRef := ⟨"Betreuungsakte PS8", "Vic", 140⟩
private def court := "Betreuungsgericht H"
private def special := "Bea"
private def caseOrder := "Sonderbeschluss SB2"
private def measure := "Bezeichnete Maßnahme M8"
private def event (name actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, name, actor, recipient, subject, Event.known time, .yes⟩
private def appointment (holder : String) (time : Tick) (firstNotice : Tick := 28)
    (role : Role := .distinctConsent) : Multiple.SpecialDecision :=
  let c := { ctx with asOf := time }
  let o : AdultCareAppointment.CourtOrder := {
    context := c, court := court, reference := "BESTELLUNG BB8", holder := holder,
    issued := event "ERLASS BB8" court "Akte" "BESTELLUNG BB8" 20, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE BB8" court holder "BESTELLUNG BB8" firstNotice) }
  let scope : AdultCareAppointment.Scope.Facts := {
    order := o, assignments := [⟨specialConsentArea, .yes, .yes⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 20 }, court, o.reference, o.issued.eventId, some 38, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨c, .yes, "Allgemeine Betreuung X9", some ⟨scope, .natural .yes, role, .yes⟩⟩
private def matter : ConsentMatter := ⟨ctx, measure, event "EINWILLIGUNG E3" special "Akte" measure 64,
  some (appointment special 64), .yes, .yes⟩
private def threat : ThreatAssessment := ⟨matter.key, .seriousPhysicalHealth, .yes, .yes, .no⟩
private def substantive : LegalAssessment := ⟨matter, matter.key, .yes, .yes, .yes, [threat], .yes, .no⟩
private def lifeRisk : LegalAssessment := { substantive with threats := [{ threat with kind := .life }] }
private def seriousMental : LegalAssessment := { substantive with threats := [{ threat with kind := .seriousMentalHealth }] }
private def noAffirmativeWill : LegalAssessment := { substantive with correspondsToNaturalWill := .no }
private def openWill : LegalAssessment := { substantive with correspondsToNaturalWill := .unknown }
private def noDurableIncapacity : LegalAssessment := { substantive with cannotConsentPermanently := .no }
private def noPregnancyExpected : LegalAssessment := { substantive with pregnancyWouldBeExpectedWithoutMeasure := .no }
private def avoidable : LegalAssessment := { substantive with threats := [{ threat with canBeAvertedReasonably := .yes }] }
private def otherMeans := { substantive with otherReasonableMeansPreventPregnancy := .yes }
private def foreignThreat : LegalAssessment := { substantive with threats :=
  [{ threat with key := { matter.key with measure := "Fremde Maßnahme" } }] }
private def delayed : LegalAssessment := { substantive with matter := {
  matter with specificAppointmentAtConsent := some (appointment special 64 68) } }
private def regularOnly : LegalAssessment := { substantive with matter := {
  matter with specificAppointmentAtConsent := some (appointment special 64 28 .regular) } }
private def noHistoricalOffice : LegalAssessment := { substantive with matter := {
  matter with specificAppointmentAtConsent := some (appointment special ctx.asOf) } }
private def approvalKey : ApprovalKey := ⟨matter.key, court, caseOrder⟩
private def orderIssued := event "ERLASS SB2" court "Akte" caseOrder 79
private def specialNotice := event "ZUGANG SB2-B" court special caseOrder 81
private def processNotice := event "ZUGANG SB2-P" court "Verfahrenspfleger P6" caseOrder 91
private def approval : Approval := ⟨approvalKey, orderIssued, .yes, specialNotice, some (appointment special 81),
  .proceduralGuardian "Verfahrenspfleger P6" .yes processNotice⟩
private def approvalAlternative : Approval := { approval with
  otherRecipient := .authorizedRepresentative "Zara" .yes .yes
    (event "ZUGANG SB2-V" court "Zara" caseOrder 93) }
private def unsettledAlternative : Approval := { approvalAlternative with
  otherRecipient := .authorizedRepresentative "Zara" .yes .unknown
    (event "ZUGANG SB2-V" court "Zara" caseOrder 93) }
private def foreignNotice : Approval := { approval with
  otherRecipient := .proceduralGuardian "Verfahrenspfleger P6" .yes
    { processNotice with subject := "Fremder Beschluss" } }
private def noticeAuthorityOpen : Approval := { approval with authorityAtAppointeeNotice := some (appointment special 64) }
private def period : PeriodFinding := ⟨approvalKey, 91, 109, .yes⟩
private def courtReview : CourtReview := ⟨substantive, approval, some period⟩
private def waitingStill : CourtReview := { courtReview with period := some { period with firstPermittedAt := 155 } }
private def wrongStartingPoint : CourtReview := { courtReview with period := some { period with effectiveAt := 81 } }
private def laterConsent : CourtReview :=
  let later : ConsentMatter := { matter with
    consent := { matter.consent with event := Event.known 120 },
    specificAppointmentAtConsent := some (appointment special 120) }
  let key := { approvalKey with matter := later.key }
  ⟨{ substantive with matter := later, assessed := later.key, threats := [{ threat with key := later.key }] },
    { approval with key := key }, some { period with approval := key }⟩
private def choice : PreferenceFinding := ⟨matter, matter.key, "Abstrakte Option O3", .yes, .unknown⟩
private def ignoredChoice : PreferenceFinding := { choice with chosenAllowsRefertilization := .no, otherReversibleChoiceAvailable := .yes }
private def choiceOpen : PreferenceFinding := { ignoredChoice with otherReversibleChoiceAvailable := .unknown }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem natural_will_and_durable_incapacity_require_distinct_positive_evidence :
  yes substantive.consentSubstantivelyPermitted ∧ no noAffirmativeWill.consentSubstantivelyPermitted ∧
  openBy openWill.consentSubstantivelyPermitted ∧ no noDurableIncapacity.consentSubstantivelyPermitted ∧
  no ({ substantive with matter := { matter with inabilityToConsentAtDeclaration := .no } } : LegalAssessment).consentSubstantivelyPermitted ∧
  no delayed.consentSubstantivelyPermitted ∧ no regularOnly.consentSubstantivelyPermitted ∧
  openBy noHistoricalOffice.consentSubstantivelyPermitted := by decide

theorem forecast_threat_and_unavailable_alternatives_are_separate_conditions :
  yes lifeRisk.consentSubstantivelyPermitted ∧ yes seriousMental.consentSubstantivelyPermitted ∧
  no noPregnancyExpected.consentSubstantivelyPermitted ∧ no avoidable.consentSubstantivelyPermitted ∧
  no otherMeans.consentSubstantivelyPermitted ∧ openBy foreignThreat.consentSubstantivelyPermitted := by decide

theorem waiting_runs_after_effective_delivery_to_both_qualified_recipients :
  yes (approval.recorded matter) ∧ approval.effectAt matter = some 91 ∧
  yes (approvalAlternative.effective matter) ∧ approvalAlternative.effectAt matter = some 93 ∧
  openBy (unsettledAlternative.effective matter) ∧ no (foreignNotice.effective matter) ∧
  openBy (noticeAuthorityOpen.effective matter) ∧ yes courtReview.timingAllows ∧
  no waitingStill.timingAllows ∧ openBy wrongStartingPoint.timingAllows := by decide

theorem joint_timing_consequence_waits_for_the_actual_consent :
  yes laterConsent.timingAllows ∧
  (laterConsent.findings.find? (·.id == "adult-care-special-consent-waiting-time-elapsed")).bind (·.eventAt) = some 109 ∧
  (laterConsent.findings.find? (·.id == "adult-care-special-consent-substantive-and-timing-conditions")).bind (·.eventAt) = some 120 := by decide

theorem method_preference_only_uses_qualified_legal_selection_findings :
  yes choice.preferredChoice ∧ no choice.preferredChoiceOverlooked ∧
  no ignoredChoice.preferredChoice ∧ yes ignoredChoice.preferredChoiceOverlooked ∧
  openBy choiceOpen.preferredChoiceOverlooked := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"BESONDERE-EINWILLIGUNG-" ++ id, description, findings, some ctx.asOf, [], []⟩

def cases : List PackageCase := [
  row "DEFINED-PREREQUISITES" "Alle rechtlich bestimmten Voraussetzungen der besonderen Einwilligung liegen im beschriebenen synthetischen Fall vor."
    substantive.findings,
  row "NO-POSITIVE-NATURAL-WILL" "Die jeweils zuständige Person hat eine Übereinstimmung mit dem natürlichen Willen für genau diese Maßnahme verneint."
    noAffirmativeWill.findings,
  row "NATURAL-WILL-OPEN" "Der natürliche Wille ist für die bezeichnete Maßnahme noch nicht beurteilt."
    openWill.findings,
  row "PRESENT-BUT-NOT-DURABLE-INCAPACITY" "Einwilligungsunfähigkeit bei Abgabe ist belegt. Eine dauerhaft fehlende Einwilligungsfähigkeit wird nach dem eingeordneten Sachverhalt nicht angenommen."
    noDurableIncapacity.findings,
  row "NO-PREGNANCY-FORECAST" "Die erforderliche positive Prognose für den Fall ohne die Maßnahme ist verneint."
    noPregnancyExpected.findings,
  row "LIFE-THREAT" "Die gesetzlich bezeichnete Gefahrenalternative betrifft das Leben und die Abwendung ist rechtlich als unzumutbar eingeordnet."
    lifeRisk.findings,
  row "SERIOUS-MENTAL-HEALTH-THREAT" "Die gesetzlich bezeichnete Gefahrenalternative betrifft schwerwiegende seelische Gesundheitsbeeinträchtigung."
    seriousMental.findings,
  row "AVERTIBLE-THREAT" "Die einschlägige Gefahr könnte nach dem rechtlich festgestellten Sachverhalt auf zumutbare Weise abgewendet werden."
    avoidable.findings,
  row "OTHER-REASONABLE-MEANS" "Rechtlich betrachtet sind andere zumutbare Mittel vorhanden, die Schwangerschaft zu verhindern."
    otherMeans.findings,
  row "THREAT-FOR-DIFFERENT-CASE" "Der qualifizierte Gefahrenbefund ist einer anderen Maßnahme zugeordnet."
    foreignThreat.findings,
  row "OFFICE-BEGINS-AFTER-CONSENT" "Bei Einwilligung t64 lag der Beginn der besonderen Bestellung erst bei t68."
    delayed.findings,
  row "GENERAL-APPOINTEE-IS-NOT-SPECIAL" "Eine wirksame allgemeine Bestellung liegt vor. Die eigene Bestellung für die besondere Einwilligung ist im Amtstyp verneint."
    regularOnly.findings,
  row "FIRST-LAWFUL-WAITING-DATE-ELAPSED" "Zugänge bei der besonders bestellten Person t81 und beim Verfahrenspfleger t91. Die ab t91 rechtlich bestimmte Wartefrist nach dem wirksamen Beschluss ist am Stichtag abgelaufen."
    (substantive.findings ++ courtReview.findings),
  row "LAWYER-INSTEAD-OF-PROCEDURAL-GUARDIAN" "Die zweite Bekanntgabe erreicht mangels bestellten Verfahrenspflegers den konkret bevollmächtigten Verfahrensvertreter bei t93."
    ({ courtReview with approval := approvalAlternative, period := none } : CourtReview).findings,
  row "WAITING-PERIOD-ONGOING" "Beide Bekanntgaben sind nachgewiesen. Die rechtlich bestimmte Mindestwartefrist ist am Stichtag noch nicht abgelaufen."
    waitingStill.findings,
  row "EARLIER-NOTICE-IS-WRONG-START" "Die vorgelegte Fristberechnung knüpft an t81 an. Der Beschluss ist nach dem maßgeblichen zweiten Zugang erst t91 wirksam geworden."
    wrongStartingPoint.findings,
  row "EFFECTIVE-CONSENT-THAT-FOLLOWS-THE-WAITING-PERIOD"
    "Die rechtliche Zuordnung des Beschlusses zur konkret später abgegebenen Einwilligung ist gegeben. Wartefristende liegt bei t109, Einwilligung erst bei t120."
    laterConsent.findings,
  row "PRECEDENCE-FEATURE-PRESENT" "Die ausgewertete Option erfüllt das rechtlich eingeordnete Merkmal der gesetzlichen Vorrangentscheidung."
    choice.findings,
  row "PREFERRED-AVAILABLE-OPTION-OVERLOOKED" "Das gesetzliche Vorrangmerkmal ist bei der gewählten Option verneint. Es ist bei einer verfügbaren Alternative belegt."
    ignoredChoice.findings,
  row "PREFERRED-OPTION-AVAILABILITY-OPEN" "Das Vorrangmerkmal dieser Option ist verneint. Die Verfügbarkeit einer einschlägigen anderen Option ist offen."
    choiceOpen.findings]

end Examples

def package : Package := ⟨"adult-care-special-consent", "Besondere Einwilligung, gerichtliche Genehmigung und Wartefrist nach § 1830 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareSpecialConsent
