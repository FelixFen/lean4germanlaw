import GermanLegalLean.Statutes.BGB.AdultCareLibertyProtection
import GermanLegalLean.Statutes.BGB.AdultCarePatientDirectives

namespace GermanLegalLean.BGB.AdultCareClinicalProtection

open AdultCareAppointment (CaseRef CaseEvent)
open AdultCareDutiesAndWishes (Matter)
open AdultCarePowerOversight
open AdultCareLibertyProtection (AssessmentKey ApprovalDossier TreatmentGround)
open KinshipAndParentage (Event)

private def scopeId := "bgb.1832.1.1.coercive-clinical-consent"
private def needId := "bgb.1832.1.1.1.impending-substantial-health-harm"
private def abilityId := "bgb.1832.1.1.2.causal-inability"
private def willId := "bgb.1832.1.1.3.patient-will-under-section-1827"
private def persuasionId := "bgb.1832.1.1.4.prior-unpressured-attempt"
private def leastBurdenId := "bgb.1832.1.1.5.no-less-burdensome-alternative"
private def proportionalityId := "bgb.1832.1.1.6.clear-overweight-of-benefit"
private def hospitalId := "bgb.1832.1.1.7.inpatient-hospital-and-care"
private def interimId := "bgb.1832.1.2.emergency-court-caretaker-prevented"
private def approvalId := "bgb.1832.2.1.judicial-approval"
private def withdrawId := "bgb.1832.3.1.withdraw-consent-on-loss"
private def reportId := "bgb.1832.3.2.prompt-notice-of-withdrawal"
private def transferId := "bgb.1832.4.1.corresponding-transfer-protection"
private def proxyId := "bgb.1832.5.1.corresponding-special-proxy-power"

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
  ⟨"adult-care-clinical-protection-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

abbrev CivilDate := Std.Time.PlainDate

def decisionDate : CivilDate := Std.Time.PlainDate.ofYearMonthDayClip 2024 11 26

def legislativeDeadline : CivilDate := Std.Time.PlainDate.ofYearMonthDayClip 2026 12 31

structure MeasureRef where
  docket : String
  person : String
  measure : String
  episode : String
  kind : AdultCarePatientDirectives.MeasureKind
  deriving BEq, Repr

def MeasureRef.context (f : MeasureRef) (atTime : Tick) : CaseRef := ⟨f.docket, f.person, atTime⟩

def MeasureRef.identified (f : MeasureRef) : Guard := .all [(f.context 0).identified,
  .check "Maßnahme und konkreter Verlauf sind eigenständig bezeichnet" (!f.measure.isEmpty && !f.episode.isEmpty),
  f.kind.covered]

structure Key where
  subject : MeasureRef
  atTime : Tick
  deriving BEq, Repr

def Key.context (f : Key) : CaseRef := f.subject.context f.atTime

inductive Successor where
  | noneEffectiveThroughAssessment (officialStatusVerified : Evidence)
  | effectiveOn (start : CivilDate) (enactment : String) (officialStartVerified : Evidence)
  | unknown | disputed
  deriving Repr

structure NormWindow where
  key : Key
  assessedDate : CivilDate
  dateForThisAssessment : Evidence := .unknown
  earlierTextOtherwiseApplies : Evidence := .unknown
  successor : Successor := .unknown
  deriving Repr

def NormWindow.calendarKnown (f : NormWindow) (key : Key) : Guard :=
  if f.key != key then gap hospitalId "Rechtliche Datierung und Normstand betreffen genau diese Maßnahme am Bewertungszeitpunkt"
  else fact hospitalId "Das gesetzlich relevante Datum entspricht diesem Bewertungszeitpunkt" f.dateForThisAssessment

def NormWindow.afterDecision (f : NormWindow) (key : Key) : Guard := .all [f.calendarKnown key,
  .check "Betrachteter rechtlicher Stichtag liegt bei oder nach dem Urteil vom 26. November 2024"
    ((compare decisionDate f.assessedDate).isLE)]

def NormWindow.pastLegislativeDeadline (f : NormWindow) (key : Key) : Guard := .all [f.calendarKnown key,
  .check "Betrachteter rechtlicher Stichtag liegt nach Ablauf der Neuregelungsfrist am 31. Dezember 2026"
    (compare legislativeDeadline f.assessedDate == .lt)]

def NormWindow.earlierRuleApplies (f : NormWindow) (key : Key) : Guard := .all [f.calendarKnown key,
  fact hospitalId "Frühere gesetzliche Fassung ist im Übrigen für diese Maßnahme und diesen Zeitpunkt einschlägig"
    f.earlierTextOtherwiseApplies,
  match f.successor with
  | .noneEffectiveThroughAssessment status => fact hospitalId "Keine einschlägige Neuregelung war am maßgeblichen Stichtag in Kraft"
      (if status == .no then .unknown else status)
  | .effectiveOn start enactment .yes => .all [
    .check "Einschlägige Neuregelung ist mit Verkündungsreferenz bezeichnet" !enactment.isEmpty,
    fact hospitalId "Inkrafttreten der einschlägigen Neuregelung ist aus amtlicher Quelle bestimmt" .yes,
    .check "Am maßgeblichen Datum war die einschlägige Neuregelung noch nicht in Kraft"
      (compare f.assessedDate start == .lt)]
  | .effectiveOn _ _ .disputed | .disputed => fact hospitalId "Inkrafttreten einer einschlägigen Neuregelung ist streitig" .disputed
  | .effectiveOn .. | .unknown => gap hospitalId "Inkrafttreten einer einschlägigen Neuregelung am maßgeblichen Stichtag ist geprüft"]

def NormWindow.successorApplies (f : NormWindow) (key : Key) : Guard := .all [f.calendarKnown key,
  match f.successor with
  | .effectiveOn start enactment .yes => .all [
    .check "Einschlägige Neuregelung ist mit Verkündungsreferenz bezeichnet" !enactment.isEmpty,
    .check "Einschlägige Neuregelung ist im betrachteten Zeitpunkt bereits in Kraft" ((compare start f.assessedDate).isLE)]
  | .noneEffectiveThroughAssessment .yes => .bottom
  | .noneEffectiveThroughAssessment .disputed | .effectiveOn _ _ .disputed | .disputed =>
    fact hospitalId "Inkrafttreten einer einschlägigen Neuregelung ist streitig" .disputed
  | _ => gap hospitalId "Inkrafttreten der Neuregelung zu diesem Stichtag ist amtlich belegt"]

structure ConstitutionalFacts where
  key : Key
  alreadyPlacedInAlternativeInstitution : Evidence := .unknown
  considerablePhysicalHarmFromNoException : Evidence := .unknown
  someProbabilityOfThatHarm : Evidence := .unknown
  nearlyHospitalStandardForRequiredCare : Evidence := .unknown
  nearlyHospitalStandardIncludingNecessaryAftercare : Evidence := .unknown
  harmCouldBeAvoidedThere : Evidence := .unknown
  harmCouldBeSignificantlyReducedThere : Evidence := .unknown
  comparableOtherPhysicalHarm : Evidence := .unknown
  comparableHarmToOtherProtectedRight : Evidence := .unknown
  deriving Repr

def ConstitutionalFacts.constellation (f : ConstitutionalFacts) (key : Key) : Guard :=
  if f.key != key then gap hospitalId "Verfassungsrechtliche Prüfung ist dieser Maßnahme und ihrem Stichtag zugeordnet"
  else .all [
    fact hospitalId "Betroffener ist in genau der geprüften alternativen Einrichtung bereits untergebracht" f.alreadyPlacedInAlternativeInstitution,
    fact hospitalId "Gerade die ausnahmslose Krankenhausvorgabe droht erhebliche Beeinträchtigung der körperlichen Unversehrtheit auszulösen"
      f.considerablePhysicalHarmFromNoException,
    fact hospitalId "Die bezeichnete Beeinträchtigung droht zumindest mit einiger Wahrscheinlichkeit" f.someProbabilityOfThatHarm,
    fact hospitalId "Die Einrichtung erreicht voraussichtlich nahezu Krankenhausstandard für die konkret erforderliche Versorgung"
      f.nearlyHospitalStandardForRequiredCare,
    fact hospitalId "Der nahezu erreichte Standard umfasst gegebenenfalls die konkret erforderliche Nachversorgung"
      f.nearlyHospitalStandardIncludingNecessaryAftercare,
    .any [fact hospitalId "Die drohende Beeinträchtigung könnte dort vermieden werden" f.harmCouldBeAvoidedThere,
      fact hospitalId "Die drohende Beeinträchtigung könnte dort signifikant reduziert werden" f.harmCouldBeSignificantlyReducedThere],
    .deny (fact hospitalId "Eine andere körperliche Beeinträchtigung vergleichbaren Gewichts droht" f.comparableOtherPhysicalHarm),
    .deny (fact hospitalId "Eine Beeinträchtigung einer anderen grundrechtlich geschützten Position vergleichbaren Gewichts droht"
      f.comparableHarmToOtherProtectedRight)]

inductive Authority where
  | carer (scope : Matter)
  | proxy (power : Form.Review)
  | unknown | disputed
  deriving Repr

def Authority.holder : Authority → Option String
  | .carer m => some m.office.order.holder
  | .proxy r => some r.power.proxy
  | _ => none

def Authority.qualifies (f : Authority) (key : Key) : Guard :=
  match f with
  | .carer m =>
    if m.context != key.context || m.question != key.subject.measure then
      gap scopeId "Amt und Aufgabenbereich betreffen genau diese Maßnahme am konkreten Entscheidungszeitpunkt"
    else m.covered scopeId
  | .proxy r =>
    if r.power.context != key.context || r.measure != key.subject.measure then
      gap proxyId "Schriftlicher Vollmachtsbefund betrifft genau diese Maßnahme und diesen Stichtag"
    else .all [.check "Vollmacht erfasst gerade die besondere Einwilligungsentscheidung"
      (r.exactDecision == .consentToCompulsoryMeasure1832), r.formAndScopeSatisfied]
  | .unknown => gap scopeId "Zuständige Betreuung oder besondere Vollmacht ist geklärt"
  | .disputed => fact scopeId "Zuständigkeit zu genau dieser Entscheidung ist streitig" .disputed

structure ProtectionFacts where
  key : Key
  conflictsWithNaturalWill : Evidence := .unknown
  significantHealthHarmImpends : Evidence := .unknown
  interventionNecessaryToAvert : Evidence := .unknown
  cannotRecognizeNeed : Evidence := .unknown
  cannotActOnRecognition : Evidence := .unknown
  causedByStatutoryCondition : Evidence := .unknown
  lessBurdensomeMeasureCouldAvert : Evidence := .unknown
  benefitsClearlyOutweighImpairment : Evidence := .unknown
  deriving Repr

def ProtectionFacts.bound (f : ProtectionFacts) (k : Key) (source : String) : Guard :=
  if f.key == k then .top else gap source "Rechtliche Beurteilung ist der fraglichen Maßnahme und diesem Zeitpunkt zugeordnet"

structure PriorAttempt where
  key : Key
  byPerson : String
  event : CaseEvent := {}
  serious : Evidence := .unknown
  neededTime : Evidence := .unknown
  impermissiblePressure : Evidence := .unknown
  deriving Repr

def PriorAttempt.qualifies (f : PriorAttempt) (key : Key) : Guard :=
  if f.key != key then gap persuasionId "Versuch ist der konkreten Maßnahme und diesem Entscheidungszeitpunkt zugeordnet"
  else .all [f.event.forSubject key.context f.byPerson key.subject.measure persuasionId
      "Nachweis eines Versuchs zur Überzeugung von der Notwendigkeit genau dieser ärztlichen Maßnahme" key.atTime,
    f.event.forRecipient key.subject.person persuasionId,
    before persuasionId "Qualifizierter Versuch liegt vor Einwilligungsentscheidung" f.event.event.time (some key.atTime),
    fact persuasionId "Versuch wurde ernsthaft unternommen" f.serious,
    fact persuasionId "Für den Versuch wurde der nötige Zeitaufwand aufgebracht" f.neededTime,
    .deny (fact persuasionId "Beim Versuch wurde unzulässiger Druck ausgeübt" f.impermissiblePressure)]

structure CareSetting where
  key : Key
  inpatientInHospital : Evidence := .unknown
  necessaryMedicalCareSecured : Evidence := .unknown
  necessaryFollowUpCareSecured : Evidence := .unknown
  deriving Repr

def CareSetting.hospitalRequirement (f : CareSetting) (key : Key) : Guard :=
  if f.key != key then gap hospitalId "Stationärer Aufenthalt und Sicherstellung der Versorgung sind dieser Maßnahme zugeordnet"
  else .all [fact hospitalId "Durchführung der Maßnahme ist im Rahmen eines stationären Krankenhausaufenthalts vorgesehen" f.inpatientInHospital,
    fact hospitalId "Die konkret gebotene medizinische Versorgung ist sichergestellt" f.necessaryMedicalCareSecured,
    fact hospitalId "Soweit Nachbehandlung erforderlich ist, ist sie sichergestellt" f.necessaryFollowUpCareSecured]

structure Assessment where
  key : Key
  window : NormWindow
  authority : Authority
  protection : ProtectionFacts
  patientWill : AdultCarePatientDirectives.Review
  attempt : Option PriorAttempt := none
  setting : CareSetting
  constitutional : Option ConstitutionalFacts := none
  deriving Repr

def Assessment.applies (f : Assessment) : Guard := .all [f.key.subject.identified, f.window.earlierRuleApplies f.key,
  f.authority.qualifies f.key, f.protection.bound f.key scopeId,
  fact scopeId "Genau diese Maßnahme widerspricht dem natürlichen Willen des Betreuten" f.protection.conflictsWithNaturalWill]

def Assessment.necessary (f : Assessment) : Guard := .all [f.protection.bound f.key needId,
  fact needId "Erheblicher gesundheitlicher Schaden droht" f.protection.significantHealthHarmImpends,
  fact needId "Genau die geprüfte Maßnahme ist zur Abwendung dieses Schadens erforderlich" f.protection.interventionNecessaryToAvert]

def Assessment.causalInability (f : Assessment) : Guard := .all [f.protection.bound f.key abilityId,
  fact abilityId "Fehlende Einsicht oder Fähigkeit zum Handeln nach Einsicht beruht auf einem gesetzlich bezeichneten Grund"
    f.protection.causedByStatutoryCondition,
  .any [fact abilityId "Notwendigkeit der ärztlichen Maßnahme kann rechtlich nicht erkannt werden" f.protection.cannotRecognizeNeed,
    fact abilityId "Der Betreute kann nicht nach dieser Einsicht handeln" f.protection.cannotActOnRecognition]]

def Assessment.willSupports (f : Assessment) : Guard :=
  let situation := f.patientWill.situation
  if situation.key.case != f.key.context || situation.key.measure != f.key.subject.measure ||
    situation.key.kind != f.key.subject.kind || situation.role.person != f.authority.holder then
    gap willId "Befund zum Willen nach § 1827 betrifft genau diese Person, Maßnahme, Vertretung und diesen Stichtag"
  else .any [f.patientWill.directives.governs situation .consent, f.patientWill.fallbackDirection .consent]

def Assessment.priorAttempt (f : Assessment) : Guard :=
  match f.attempt with | some a => a.qualifies f.key | none => gap persuasionId "Vorangehender Versuch ist belegt"

def Assessment.leastBurdensome (f : Assessment) : Guard := .all [f.protection.bound f.key leastBurdenId,
  .deny (fact leastBurdenId "Drohendem erheblichen Schaden kann durch eine andere weniger belastende Maßnahme begegnet werden"
    f.protection.lessBurdensomeMeasureCouldAvert)]

def Assessment.clearPreponderance (f : Assessment) : Guard := .all [f.protection.bound f.key proportionalityId,
  fact proportionalityId "Zu erwartender Nutzen überwiegt die zu erwartenden Beeinträchtigungen deutlich"
    f.protection.benefitsClearlyOutweighImpairment]

def Assessment.exceptSetting (f : Assessment) : Guard := .all [f.applies, f.necessary, f.causalInability,
  f.willSupports, f.priorAttempt, f.leastBurdensome, f.clearPreponderance]

def Assessment.canConsent (f : Assessment) : Guard := .all [f.exceptSetting, f.setting.hospitalRequirement f.key]

def Assessment.incompatibleConstellation (f : Assessment) : Guard := .all [f.applies, f.window.afterDecision f.key,
  match f.constitutional with
  | some grounds => grounds.constellation f.key
  | none => gap hospitalId "Die verfassungsrechtlichen Randbedingungen zu genau diesem Einzelfall sind erhoben"]

def Assessment.findings (f : Assessment) : List (Branch String) :=
  let subject := f.key.subject.measure
  let proxy := match f.authority with | .proxy _ => [proxyId] | _ => []
  let statutory := [scopeId, needId, abilityId, willId, persuasionId, leastBurdenId, proportionalityId, hospitalId]
  [branch subject "substantive-conditions" (statutory ++ proxy)
      "Die gesetzlichen Voraussetzungen für die besondere Einwilligung nach der hier geprüften bisherigen Fassung sind erfüllt." f.canConsent,
   branch subject "hospital-requirement" [hospitalId]
      "Die Voraussetzung des stationären Aufenthalts und der konkret gebotenen Versorgung einschließlich Nachversorgung ist belegt."
      (.all [f.window.earlierRuleApplies f.key, f.setting.hospitalRequirement f.key]),
   branch subject "decision-constellation" [hospitalId]
      "Diese Tatsachen tragen die im verkündeten Tenor 1 BvL 1/24 beschriebene Unvereinbarkeitskonstellation."
      f.incompatibleConstellation,
   branch subject "continuing-earlier-rule" [hospitalId]
      "Die bisherige Krankenhausvorgabe gilt nach Nr. 2 des veröffentlichten Tenors am eingeordneten Stichtag fort."
      (.all [f.window.afterDecision f.key, f.window.earlierRuleApplies f.key]),
   branch subject "legislative-deadline-elapsed" [hospitalId]
      "Die dem Gesetzgeber in Nr. 3 gesetzte Frist bis zum Ablauf des 31. Dezember 2026 liegt vor dem betrachteten Stichtag."
      (f.window.pastLegislativeDeadline f.key),
   branch subject "successor-text-outside-model" [hospitalId]
      "Die festgestellte Nachfolgefassung gilt am Stichtag. Ihre Voraussetzungen benötigen eine gesonderte Formalisierung."
      (f.window.successorApplies f.key)]

inductive CaretakerAvailability where
  | appointedAndPrevented | appointedAndAvailable | noCaretakerAppointed | unknown | disputed
  deriving Repr

structure InterimReview where
  key : Key
  window : NormWindow
  availability : CaretakerAvailability
  assessedDuty : Evidence := .unknown
  urgentJudicialActionNeeded : Evidence := .unknown
  requirementsOfSection1867OtherwiseMet : Evidence := .unknown
  deriving Repr

def InterimReview.section1867Applies (f : InterimReview) : Guard := .all [f.key.subject.identified, f.window.earlierRuleApplies f.key,
  fact interimId "Betreuungsgericht ist wegen eines dringend erforderlichen konkreten Schritts zu befassen" f.urgentJudicialActionNeeded,
  fact interimId "Die übrigen rechtlich einschlägigen Voraussetzungen des § 1867 sind fallbezogen belegt" f.requirementsOfSection1867OtherwiseMet,
  fact interimId "Verhinderung betrifft gerade die konkrete Betreuungspflicht dieser Maßnahme" f.assessedDuty,
  fact interimId "Bestellter Betreuer ist an der Erfüllung seiner Pflichten verhindert"
    (match f.availability with
     | .appointedAndPrevented => .yes
     | .appointedAndAvailable | .noCaretakerAppointed => .no
     | .unknown => .unknown | .disputed => .disputed)]

def InterimReview.findings (f : InterimReview) : List (Branch String) :=
  [branch f.key.subject.measure "interim-court-competence-prerequisite" [interimId]
    "Die besondere Zugangsvoraussetzung für gerichtliches Tätigwerden nach § 1867 ist für den bezeichneten Vorgang belegt."
    f.section1867Applies]

structure Consent where
  assessment : Assessment
  declaration : CaseEvent := {}
  legallyQualifiedConsent : Evidence := .unknown
  deriving Repr

def Consent.recorded (f : Consent) : Guard :=
  match f.assessment.authority.holder with
  | some actor => .all [f.assessment.applies,
    f.declaration.forSubject f.assessment.key.context actor f.assessment.key.subject.measure approvalId
      "Einwilligung der für diese konkrete Maßnahme zuständigen Person ist dokumentiert" f.assessment.key.atTime,
    .check "Einwilligung und dazugehörige materielle Prüfung sind am selben Entscheidungszeitpunkt festgestellt"
      (f.declaration.event.time == some f.assessment.key.atTime),
    fact approvalId "Rechtsakt ist als Einwilligung in genau diese Maßnahme eingeordnet" f.legallyQualifiedConsent]
  | none => gap approvalId "Einwilligende Person und ihre konkrete Befugnis sind festgestellt"

inductive ImmediateRecipient where
  | affectedPerson
  | proceduralGuardian (person : String) (appointedInThisProcedure : Evidence)
  | caretaker (person : String) (authorizedAtThisNotice : Evidence)
  | proxy (person : String) (qualifiesUnderSection1814 : Evidence)
  | commissionedThirdParty (person : String) (communicationToExecuteThisOrder : Evidence)
  | courtOffice (office : String) (handoffForNoticeOfThisOrder : Evidence)
  | unknown | disputed
  deriving Repr

def ImmediateRecipient.qualified (f : ImmediateRecipient) (target : Key) (notice : CaseEvent) : Guard :=
  match f with
  | .affectedPerson => notice.forRecipient target.subject.person approvalId
  | .proceduralGuardian person appointed => .all [notice.forRecipient person approvalId,
      fact approvalId "Bekanntgabeempfänger ist in genau diesem Verfahren als Verfahrenspfleger bestellt" appointed]
  | .caretaker person authorized => .all [notice.forRecipient person approvalId,
      fact approvalId "Bekanntgabeempfänger ist für diesen Fall zum Empfangszeitpunkt zuständiger Betreuer" authorized]
  | .proxy person qualifies => .all [notice.forRecipient person approvalId,
      fact approvalId "Bekanntgabeempfänger ist konkret Bevollmächtigter im Sinne des § 1814 Absatz 3 Satz 2 Nummer 1" qualifies]
  | .commissionedThirdParty person specific => .all [notice.forRecipient person approvalId,
      fact approvalId "Empfänger erhält die konkrete Mitteilung zum Vollzug gerade dieses Beschlusses" specific]
  | .courtOffice office specific => .all [notice.forRecipient office approvalId,
      fact approvalId "Übergabe an die konkret zuständige Geschäftsstelle erfolgt zum Zweck der Bekanntgabe dieses Beschlusses" specific]
  | .unknown => gap approvalId "Bekanntgabe, Mitteilung oder Übergabe hat den im einschlägigen Weg bestimmten Empfänger"
  | .disputed => fact approvalId "Wirksamkeitsbegründender Empfänger oder Übergabezweck sind streitig" .disputed

inductive ClinicalApprovalEffect where
  | finality (record : CaseEvent)
  | immediate (ordered : Evidence) (timeRecorded : Evidence) (recipient : ImmediateRecipient) (delivery : CaseEvent)
  | unknown | disputed
  deriving Repr

def ClinicalApprovalEffect.record : ClinicalApprovalEffect → Option CaseEvent
  | .finality e | .immediate _ _ _ e => some e
  | _ => none

structure ClinicalApproval where
  subject : MeasureRef
  consentId : String
  consentAt : Option Tick
  court : String
  orderId : String
  issued : CaseEvent := {}
  effect : ClinicalApprovalEffect := .unknown
  exactlyApprovesConsent : Evidence := .unknown
  firstInactiveAt : Option Tick := none
  legallyQualifiedEnd : Evidence := .unknown
  stillOperativeAtAssessment : Evidence := .unknown
  deriving Repr

def ClinicalApproval.effectTime (f : ClinicalApproval) : Option Tick := f.effect.record.bind (·.event.time)

def ClinicalApproval.sameTarget (f : ClinicalApproval) (consent : Consent) (target : Key) : Bool :=
  f.subject == consent.assessment.key.subject && f.subject == target.subject &&
    f.consentId == consent.declaration.eventId && f.consentAt == consent.declaration.event.time

def ClinicalApproval.bound (f : ClinicalApproval) (consent : Consent) (target : Key) : Guard :=
  if !f.sameTarget consent target then
    gap approvalId "Gerichtlicher Beschluss betrifft genau diese Maßnahme und konkrete Einwilligung"
  else .all [f.issued.forSubject target.context f.court f.orderId approvalId
      "Gerichtlicher Genehmigungsbeschluss für diese Einwilligung ist erlassen" target.atTime,
    fact approvalId "Der Beschluss genehmigt die bezeichnete konkrete Einwilligung" f.exactlyApprovesConsent]

def ClinicalApproval.effectBy (f : ClinicalApproval) (target : Key) : Guard :=
  let entered := fun (record : CaseEvent) (label : String) => .all [
    record.forSubject target.context f.court f.orderId approvalId label target.atTime,
    before approvalId "Rechtlich qualifizierter Wirkungsbeginn liegt bei oder nach Erlass"
      f.issued.event.time record.event.time false]
  match f.effect with
  | .finality record => entered record "Rechtskraft des konkreten Beschlusses ist gerichtlich dokumentiert"
  | .immediate ordered _ recipient delivery => .all [
    entered delivery "Beschluss und Anordnung der sofortigen Wirksamkeit wurden auf dem rechtlich bezeichneten Weg übermittelt",
    fact approvalId "Gericht hat für diesen Beschluss sofortige Wirksamkeit angeordnet" ordered,
    recipient.qualified target delivery]
  | .unknown => gap approvalId "Rechtskraft oder konkret zugeordnete Sofortanordnung ist festgestellt"
  | .disputed => fact approvalId "Eintritt der Rechtskraft oder Sofortwirksamkeit ist streitig" .disputed

def ClinicalApproval.immediateRecordingOwed (f : ClinicalApproval) (consent : Consent) (target : Key) : Guard :=
  match f.effect with
  | .immediate .. => .all [f.bound consent target, f.effectBy target]
  | .finality _ => .bottom
  | .unknown => gap approvalId "Sofortige Wirksamkeit dieses Beschlusses ist festgestellt"
  | .disputed => fact approvalId "Wirkungspfad dieses Beschlusses ist streitig" .disputed

def ClinicalApproval.immediateTimeRecorded (f : ClinicalApproval) (consent : Consent) (target : Key) : Guard :=
  .all [f.immediateRecordingOwed consent target,
    match f.effect with
    | .immediate _ correctTimeRecord _ _ => fact approvalId
        "Der rechtlich bestimmte Zeitpunkt der Sofortwirkung ist auf genau diesem Beschluss zutreffend vermerkt"
        correctTimeRecord
    | _ => .bottom]

def ClinicalApproval.effective (f : ClinicalApproval) (consent : Consent) (target : Key) : Guard := .all [
  f.bound consent target, f.effectBy target,
  fact approvalId "Der gerichtliche Beschluss besteht im konkreten Stichtag tatsächlich fort" f.stillOperativeAtAssessment,
  match f.firstInactiveAt with
  | some limit => .all [fact approvalId "Gerichtlich maßgebliche zeitliche Geltungsgrenze ist rechtlich bestimmt" f.legallyQualifiedEnd,
    before approvalId "Wirkungsbeginn liegt vor der rechtlich bestimmten Geltungsgrenze" f.effectTime (some limit),
    .check "Gerichtlich bestimmte Geltungsgrenze ist im Zeitpunkt der Prüfung nicht erreicht" (target.atTime < limit)]
  | none => gap approvalId "Gerichtliche Befristung und ihre Geltungsgrenze sind rechtlich bestimmt"]

structure ApprovalReview where
  consent : Consent
  assessed : Key
  approval : Option ClinicalApproval := none
  approvalDossierComplete : Evidence := .unknown
  deriving Repr

def ApprovalReview.operatingApproval (f : ApprovalReview) : Guard :=
  if f.assessed.subject != f.consent.assessment.key.subject then
    gap approvalId "Wirksamkeitsprüfung betrifft genau denselben Maßnahme- und Einwilligungsverlauf"
  else match f.approval with
  | some a =>
    if !a.sameTarget f.consent f.assessed then
      gap approvalId "Vorgelegter Beschluss ist nicht derselben Einwilligung und Maßnahme zugeordnet"
    else
      let g := a.effective f.consent f.assessed
      if g.established || f.approvalDossierComplete == .yes then g
      else .any [g, fact approvalId "Weitere maßgebliche Beschlüsse sind vollständig geprüft"
        (if f.approvalDossierComplete == .disputed then .disputed else .unknown)]
  | none => fact approvalId "Wirksamer Beschluss ist im vollständig erhobenen Bewertungsstand belegt"
      (match f.approvalDossierComplete with | .yes => .no | .disputed => .disputed | _ => .unknown)

def ApprovalReview.basisAtAssessment (f : ApprovalReview) (current : Assessment) : Guard :=
  if current.key != f.assessed then gap approvalId "Materieller Befund und Genehmigung wurden für dieselbe Maßnahme im selben Zeitpunkt geprüft"
  else .all [f.consent.recorded, f.consent.assessment.canConsent, current.canConsent, f.operatingApproval]

def ApprovalReview.findings (f : ApprovalReview) (current : Assessment) : List (Branch String) :=
  let subject := f.assessed.subject.measure
  let pending := [branch subject "approval-required" [approvalId]
    "Die Einwilligung in die für diesen Fall erfasste ärztliche Maßnahme bedarf gerichtlicher Genehmigung."
    f.consent.recorded,
   branch subject "approval-operative" [approvalId]
    "Eine wirksame und gegenwärtig fortgeltende gerichtliche Genehmigung für genau diese Einwilligung ist belegt."
    f.operatingApproval (f.approval.bind (·.effectTime)),
   branch subject "substantive-and-approval-basis" [scopeId, approvalId]
    "Die belegt geprüften materiellen Voraussetzungen und die operative Gerichtsgenehmigung liegen an diesem Stichtag vor."
    (f.basisAtAssessment current)]
  pending ++ (match f.approval with
    | some judgment =>
      match judgment.effect with
      | .immediate .. => [branch subject "immediate-time-recording-owed" [approvalId]
          "Der Zeitpunkt der eingetretenen Sofortwirksamkeit ist auf diesem Beschluss zu vermerken."
          (judgment.immediateRecordingOwed f.consent f.assessed) judgment.effectTime,
        branch subject "immediate-time-record-confirmed" [approvalId]
          "Der zutreffende Vermerk der Sofortwirksamkeit zu diesem Beschluss ist belegt."
          (judgment.immediateTimeRecorded f.consent f.assessed)]
      | _ => []
    | _ => [])

structure Withdrawal where
  consent : Consent
  current : Assessment
  court : String
  notYetWithdrawn : Evidence := .unknown
  withdrawal : CaseEvent := {}
  historicallyAuthorizedAtWithdrawal : Option Authority := none
  notice : CaseEvent := {}
  historicallyAuthorizedAtNotice : Option Authority := none
  promptNotice : Evidence := .unknown
  deriving Repr

def Withdrawal.sameHistory (f : Withdrawal) : Guard := .all [
  .check "Ursprüngliche Einwilligung und aktuelle Prüfung betreffen dieselbe Maßnahme und denselben Verlauf"
    (f.consent.assessment.key.subject == f.current.key.subject),
  .check "Bewertung liegt beim oder nach dem Zeitpunkt der Einwilligung" (f.consent.assessment.key.atTime ≤ f.current.key.atTime),
  f.consent.recorded]

def Withdrawal.owed (f : Withdrawal) : Guard := .all [f.sameHistory, f.consent.assessment.canConsent,
  f.current.window.earlierRuleApplies f.current.key, f.current.authority.qualifies f.current.key,
  fact withdrawId "Die konkret zugeordnete Einwilligung wurde bis zur aktuellen Prüfung nicht widerrufen" f.notYetWithdrawn,
  .deny f.current.canConsent]

def Withdrawal.recorded (f : Withdrawal) : Guard := .all [f.sameHistory,
  (match f.historicallyAuthorizedAtWithdrawal, f.withdrawal.event.time with
   | some auth, some t => .all [auth.qualifies { f.current.key with atTime := t },
     .check "Historisch zuständige Person hat den dokumentierten Widerruf erklärt" (auth.holder == some f.withdrawal.actor)]
   | _, _ => gap reportId "Zuständigkeit der handelnden Person zum Zeitpunkt des Widerrufs ist belegt"),
  f.withdrawal.forSubject f.current.key.context f.withdrawal.actor f.consent.declaration.eventId reportId
    "Der Widerruf der konkret bezeichneten früheren Einwilligung ist erklärt" f.current.key.atTime,
  before reportId "Widerruf wurde nach der konkret zugeordneten Einwilligung erklärt"
    f.consent.declaration.event.time f.withdrawal.event.time]

def Withdrawal.noticeOwed (f : Withdrawal) : Guard := .all [f.current.window.earlierRuleApplies f.current.key, f.recorded]

def Withdrawal.noticeGiven (f : Withdrawal) : Guard := .all [f.noticeOwed,
  match f.historicallyAuthorizedAtNotice, f.notice.event.time with
  | some auth, some t => .all [auth.qualifies { f.current.key with atTime := t },
    .check "Anzeige erklärt die zum historischen Zeitpunkt konkret zuständige Person" (auth.holder == some f.notice.actor),
    f.notice.forSubject f.current.key.context f.notice.actor f.consent.declaration.eventId reportId
      "Anzeige des Widerrufs genau dieser Einwilligung ist dokumentiert" f.current.key.atTime,
    f.notice.forRecipient f.court reportId,
    before reportId "Anzeige liegt frühestens beim tatsächlichen Widerruf" f.withdrawal.event.time f.notice.event.time false,
    fact reportId "Anzeige des konkret bezeichneten Widerrufs ist rechtlich unverzüglich" f.promptNotice]
  | _, _ => gap reportId "Historische Vertretungsbefugnis am Anzeigezeitpunkt ist belegt"]

def Withdrawal.findings (f : Withdrawal) : List (Branch String) :=
  let subject := f.consent.declaration.eventId
  [branch subject "withdrawal-owed" [withdrawId] "Die Einwilligung ist nach dem belegten Wegfall ihrer Voraussetzungen zu widerrufen." f.owed,
   branch subject "withdrawal-notice-owed" [reportId] "Der tatsächliche Widerruf genau dieser Einwilligung ist dem zuständigen Gericht unverzüglich anzuzeigen."
    f.noticeOwed f.withdrawal.event.time,
   branch subject "withdrawal-notice-established" [reportId] "Unverzügliche Anzeige des konkreten Widerrufs bei dem zuständigen Gericht ist belegt."
    f.noticeGiven f.notice.event.time]

structure TransferReview where
  contemplated : Assessment
  route : AssessmentKey
  authority : AdultCareLibertyProtection.Authorization
  clinicalSubject : MeasureRef
  coerciveMeasureActuallyConsidered : Evidence := .unknown
  transferAgainstNaturalWill : Evidence := .unknown
  toInpatientHospital : Evidence := .unknown
  routeNecessary : Evidence := .unknown
  treatmentGround : TreatmentGround
  approval : ApprovalDossier := .unknown
  dangerousDelay : Evidence := .unknown
  deriving Repr

def TransferReview.applies (f : TransferReview) : Guard := .all [
  .check "Verbringung ist ein eigener Vorgang mit derselben betroffenen Person, verbundenen Maßnahme und zugehörigem Stichtag"
    (f.clinicalSubject == f.contemplated.key.subject && f.route.atTime == f.contemplated.key.atTime &&
      f.route.reference.docket == f.contemplated.key.subject.docket && f.route.reference.person == f.contemplated.key.subject.person &&
      f.route.reference.kind == .transferForHospitalization),
  f.route.reference.identified, f.authority.qualifies f.route,
  f.contemplated.window.earlierRuleApplies f.contemplated.key,
  fact transferId "Die konkret zugeordnete ärztliche Zwangsmaßnahme kommt rechtlich in Betracht"
    f.coerciveMeasureActuallyConsidered,
  fact transferId "Die Verbringung selbst widerspricht dem natürlichen Willen der betroffenen Person" f.transferAgainstNaturalWill,
  fact transferId "Die Verbringung dient dem stationären Aufenthalt in einem Krankenhaus" f.toInpatientHospital]

def TransferReview.substantive (f : TransferReview) : Guard := .all [f.applies,
  fact transferId "Die konkret bezeichnete Verbringung ist zum legal bestimmten Schutzzweck erforderlich" f.routeNecessary,
  f.treatmentGround.qualifies f.route]

def TransferReview.withApproval (f : TransferReview) : Guard := .all [f.substantive, f.approval.current f.route]

def TransferReview.urgentAtStart (f : TransferReview) : Guard := .all [f.substantive,
  .deny (f.approval.current f.route), fact transferId "Mit dem Aufschub der konkreten Verbringung ist Gefahr verbunden" f.dangerousDelay]

def TransferReview.findings (f : TransferReview) : List (Branch String) :=
  let subject := f.route.reference.measure
  let sources := match f.authority with | .proxy _ => [transferId, proxyId] | _ => [transferId]
  [branch subject "transfer-support-with-order" sources
    "Materielle Voraussetzungen der Verbringung und deren gesonderte gerichtliche Genehmigung sind belegt." f.withApproval,
   branch subject "transfer-danger-in-delay" sources
    "Für die eigenständige Verbringung greift nach dem belegten Sachverhalt der entsprechende Eilzweig des § 1831 Absatz 2."
    f.urgentAtStart]

structure TransferEpisode where
  started : TransferReview
  current : TransferReview
  actualStart : CaseEvent := {}
  stillContinues : Evidence := .unknown
  qualifiedProvisionalContinuation : Evidence := .unknown
  followUp : CaseEvent := {}
  competentCourt : String
  followUpWithoutCulpableDelay : Evidence := .unknown
  deriving Repr

def TransferEpisode.begun (f : TransferEpisode) : Guard := .all [
  .check "Beide Prüfstände betreffen die identische Verbringung und Verlauf" (f.started.route.reference == f.current.route.reference),
  .check "Verlauf und Zeitpunkt beziehen sich auf den dokumentierten Beginn" (f.actualStart.event.time == some f.started.route.atTime),
  match f.started.authority.holder with
  | some actor => f.actualStart.forSubject f.current.route.context actor f.current.route.reference.episode transferId
      "Genau dieser Verbringungsvorgang hat begonnen" f.current.route.atTime
  | none => gap transferId "Zuständige Person im Zeitpunkt des Beginns ist bestimmt"]

def TransferEpisode.followUpOwed (f : TransferEpisode) : Guard := .all [f.begun, f.started.urgentAtStart]

def TransferEpisode.promptFollowUp (f : TransferEpisode) : Guard := .all [f.followUpOwed,
  match f.started.authority.holder with
  | some actor => .all [f.followUp.forSubject f.current.route.context actor f.current.route.reference.episode transferId
      "Nachholung der Genehmigung für genau die begonnene Verbringung ist veranlasst" f.current.route.atTime,
    f.followUp.forRecipient f.competentCourt transferId,
    before transferId "Nachholung liegt frühestens beim Beginn der dringlichen Verbringung"
      f.actualStart.event.time f.followUp.event.time false,
    fact transferId "Nachholung ist für genau diesen Verlauf rechtlich unverzüglich" f.followUpWithoutCulpableDelay]
  | none => gap transferId "Zur Nachholung zuständige Person ist bekannt"]

def TransferEpisode.ongoingPermission (f : TransferEpisode) : Guard := .any [f.current.withApproval,
  .all [f.started.urgentAtStart, f.current.urgentAtStart,
    fact transferId "Vorläufige Ausnahme bleibt trotz laufender Nachholung rechtlich anwendbar"
      f.qualifiedProvisionalContinuation]]

def TransferEpisode.endOwed (f : TransferEpisode) : Guard := .all [f.begun,
  .any [f.started.withApproval, f.started.urgentAtStart], f.current.authority.qualifies f.current.route,
  f.current.contemplated.window.earlierRuleApplies f.current.contemplated.key,
  fact transferId "Der geprüfte Verlauf dauert tatsächlich an" f.stillContinues,
  .deny f.ongoingPermission]

def TransferEpisode.findings (f : TransferEpisode) : List (Branch String) :=
  let subject := f.current.route.reference.episode
  [branch subject "transfer-follow-up-owed" [transferId]
    "Die Genehmigung ist für die in der Eillage begonnene Verbringung unverzüglich nachzuholen." f.followUpOwed f.actualStart.event.time,
   branch subject "transfer-follow-up-established" [transferId]
    "Die unverzügliche Nachholung der Genehmigung für diesen Verlauf ist veranlasst." f.promptFollowUp f.followUp.event.time,
   branch subject "transfer-ending-owed" [transferId]
    "Die geschützte Maßnahme ist nach belegt weggefallenen Voraussetzungen im entsprechenden Umfang zu beenden." f.endOwed]

namespace Examples

private def date (y : Int) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : CivilDate :=
  Std.Time.PlainDate.ofYearMonthDayClip y m d
private def ref : MeasureRef := ⟨"Betreuungsakte Z20", "Juno", "Maßnahme K2", "Verlauf K6", .treatment⟩
private def carer := "Ira"
private def court := "Betreuungsgericht R"
private def proxy := "Nuri"
private def area : AdultCareAppointment.Area := .ordinary "Gesundheitsangelegenheit K2"
private def event (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨ref.docket, ref.person, id, actor, recipient, subject, Event.known t, .yes⟩
private def office (c : CaseRef) (task : AdultCareAppointment.Area) : AdultCareAppointment.Scope.Facts :=
  let reference := "BESTELLUNG G8"
  let o : AdultCareAppointment.CourtOrder := {
    context := c, court := court, reference := reference, holder := carer,
    issued := event "ERLASS G8" court "Akte" reference 12, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE G8" court carer reference 16) }
  { order := o, assignments := [⟨task, .yes, .yes⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ c with asOf := 12 }, court, reference, o.issued.eventId, some 44, .yes⟩,
    stillOperativeInThisCase := .yes }
private def appointed (key : Key) : Matter := ⟨office key.context area, area, key.subject.measure, "", .yes⟩
private def powerReview (key : Key) (kind : Form.Decision) (written : Evidence := .yes) : Form.Review :=
  let power : Power := ⟨key.context, proxy, "VOLLMACHT V6", event "ERTEILUNG V6" ref.person proxy "VOLLMACHT V6" 32, .yes⟩
  ⟨power, kind, key.subject.measure, .yes, some ⟨power, written, [kind], .yes⟩⟩
private def willFor (key : Key) (role : AdultCarePatientDirectives.DecisionRole)
    (actor : String) : AdultCarePatientDirectives.Review :=
  let d : AdultCarePatientDirectives.DecisionKey := ⟨key.context, key.subject.measure, "Lebens- und Behandlungssituation S8", .treatment⟩
  ⟨⟨d, role, .yes, ""⟩, ⟨[], .yes⟩,
    .treatmentWish ⟨d, event "WILLENSFESTSTELLUNG W6" actor "Akte" key.subject.measure (key.atTime - 2), .consent, .yes⟩⟩
private def approvedDraft (time : Tick) : Assessment :=
  let key : Key := ⟨ref, time⟩
  ⟨key, ⟨key, date 2026 12 9, .yes, .yes, .noneEffectiveThroughAssessment .yes⟩,
    .carer (appointed key), ⟨key, .yes, .yes, .yes, .no, .yes, .yes, .no, .yes⟩,
    willFor key (.carer (appointed key)) carer,
    some ⟨key, carer, event "VORHERIGES GESPRÄCH A2" carer ref.person ref.measure (time - 12), .yes, .yes, .no⟩,
    ⟨key, .yes, .yes, .yes⟩, none⟩
private def initial := approvedDraft 60
private def present := approvedDraft 120
private def initialConsent : Consent := ⟨initial, event "EINWILLIGUNG E6" carer "Akte" ref.measure 60, .yes⟩
private def noNaturalOpposition : Assessment := { initial with protection := { initial.protection with conflictsWithNaturalWill := .no } }
private def insufficientTime : Assessment := { initial with attempt := initial.attempt.map (fun f => { f with neededTime := .no }) }
private def unduePressure : Assessment := { initial with attempt := initial.attempt.map (fun f => { f with impermissiblePressure := .yes }) }
private def contemporaneousAttempt : Assessment := { initial with
  attempt := initial.attempt.map (fun f => { f with event := { f.event with event := Event.known 60 } }) }
private def alternativeAvailable : Assessment := { initial with protection := { initial.protection with lessBurdensomeMeasureCouldAvert := .yes } }
private def proportionalityOpen : Assessment := { initial with protection := { initial.protection with benefitsClearlyOutweighImpairment := .unknown } }
private def noStatutoryCause : Assessment := { initial with protection := { initial.protection with causedByStatutoryCondition := .no } }
private def wishToRefuse : Assessment := { initial with patientWill := { initial.patientWill with
  alternative := .treatmentWish ⟨initial.patientWill.situation.key,
    event "WILLENSFESTSTELLUNG W7" carer "Akte" ref.measure 58, .refuse, .yes⟩ } }
private def meetsTenor : ConstitutionalFacts := ⟨initial.key, .yes, .yes, .yes, .yes, .yes, .no, .yes, .no, .no⟩
private def institutionWithConstitutionalFinding : Assessment := { initial with
  setting := { initial.setting with inpatientInHospital := .no }, constitutional := some meetsTenor }
private def significantCounterHarm : Assessment := { institutionWithConstitutionalFinding with
  constitutional := some { meetsTenor with comparableHarmToOtherProtectedRight := .yes } }
private def standardOpen : Assessment := { institutionWithConstitutionalFinding with
  constitutional := some { meetsTenor with nearlyHospitalStandardIncludingNecessaryAftercare := .unknown } }
private def priorDirectiveAtDate (d : CivilDate) (status : Successor) : Assessment := { initial with
  window := { initial.window with assessedDate := d, successor := status } }
private def hypotheticalContinues := priorDirectiveAtDate (date 2027 1 6) (.noneEffectiveThroughAssessment .yes)
private def hypotheticalReplaced := priorDirectiveAtDate (date 2027 1 6) (.effectiveOn (date 2027 1 1) "Synthetische Nachfolgereferenz" .yes)
private def successorUnresolved := priorDirectiveAtDate (date 2027 1 6) (.effectiveOn (date 2027 1 1) "Synthetische Nachfolgereferenz" .unknown)
private def judicialInterim : InterimReview := ⟨initial.key, initial.window, .appointedAndPrevented, .yes, .yes, .yes⟩
private def noCaretaker : InterimReview := { judicialInterim with availability := .noCaretakerAppointed }
private def approved : ClinicalApproval := ⟨ref, initialConsent.declaration.eventId, some 60, court, "BESCHLUSS B6",
  event "ERLASS B6" court "Akte" "BESCHLUSS B6" 70, .finality (event "RECHTSKRAFT B6" court "Akte" "BESCHLUSS B6" 76),
  .yes, some 134, .yes, .yes⟩
private def approvedCurrent : ApprovalReview := ⟨initialConsent, present.key, some approved, .yes⟩
private def noApproval : ApprovalReview := { approvedCurrent with approval := none }
private def wrongApproval : ApprovalReview := { approvedCurrent with approval := some { approved with consentId := "FREMDE EINWILLIGUNG" } }
private def olderEffect : ApprovalReview := { approvedCurrent with approval := some { approved with
  effect := .finality (event "RECHTSKRAFT B6" court "Akte" "BESCHLUSS B6" 68) } }
private def immediateViaThirdParty (authorized recorded : Evidence) : ApprovalReview := { approvedCurrent with approval := some {
  approved with
  effect := .immediate .yes recorded (.commissionedThirdParty "Empfänger E4" authorized)
    (event "SOFORTMITTEILUNG B6" court "Empfänger E4" "BESCHLUSS B6" 73) } }
private def loss : Assessment := { present with protection := { present.protection with conflictsWithNaturalWill := .no } }
private def owedWithdrawal : Withdrawal := {
  consent := initialConsent, current := loss, court := court, notYetWithdrawn := .yes }
private def notifiedWithdrawal : Withdrawal := { owedWithdrawal with
  notYetWithdrawn := .no,
  withdrawal := event "WIDERRUF D8" carer "Akte" initialConsent.declaration.eventId 105,
  historicallyAuthorizedAtWithdrawal := some (Authority.carer (appointed ⟨ref, 105⟩)),
  notice := event "ANZEIGE D8" carer court initialConsent.declaration.eventId 109,
  historicallyAuthorizedAtNotice := some (Authority.carer (appointed ⟨ref, 109⟩)), promptNotice := .yes }
private def asProxy (kind : Form.Decision) (written : Evidence := .yes) : Assessment :=
  let r := powerReview initial.key kind written
  { initial with authority := .proxy r, patientWill := willFor initial.key (.proxy r.power (.ordinary .yes) .yes) proxy }
private def transferRef : AdultCareLibertyProtection.MeasureRef :=
  ⟨ref.docket, ref.person, "Gesonderte Verbringung T5", "Verlauf V5", .transferForHospitalization⟩
private def transfer (time : Tick) : TransferReview :=
  let k : AssessmentKey := ⟨transferRef, time⟩
  ⟨approvedDraft time, k, .carer (office k.context (.express .confinement)), ref,
    .yes, .yes, .yes, .yes, ⟨k, .yes, .yes, .yes, .yes, .no, .yes⟩, .reviewedAbsent .yes, .yes⟩
private def transferApproval : AdultCareLibertyProtection.Approval := ⟨transferRef, court, "TRANSFERBESCHLUSS T7",
  event "ERLASS T7" court "Akte" "TRANSFERBESCHLUSS T7" 62, .yes,
  .finality (event "RECHTSKRAFT T7" court "Akte" "TRANSFERBESCHLUSS T7" 70), some 140, .yes, .yes⟩
private def permittedTransfer : TransferReview := { transfer 120 with approval := .recorded transferApproval .yes }
private def urgentTransfer := transfer 59
private def endedTransferValue : TransferReview := { permittedTransfer with routeNecessary := .no }
private def transferHistory : TransferEpisode := ⟨urgentTransfer, endedTransferValue,
  event "BEGINN T5" carer "Akte" transferRef.episode 59, .yes, .unknown,
  event "NACHHOLUNG T5" carer court transferRef.episode 61, court, .yes⟩
private def proxyTransfer (kind : Form.Decision) : TransferReview :=
  let t := permittedTransfer
  let r := powerReview ⟨{ ref with measure := transferRef.measure }, t.route.atTime⟩ kind
  { t with authority := .proxy r }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem opposition_patient_will_necessity_and_prior_attempt_are_independent :
  yes initial.canConsent ∧ no noNaturalOpposition.canConsent ∧ no noStatutoryCause.canConsent ∧
  no wishToRefuse.canConsent ∧ no insufficientTime.canConsent ∧ no unduePressure.canConsent ∧
  openBy contemporaneousAttempt.canConsent ∧ no alternativeAvailable.canConsent ∧ openBy proportionalityOpen.canConsent := by decide

theorem tenor_constellation_is_not_a_permission_and_deadline_is_not_commencement :
  yes institutionWithConstitutionalFinding.incompatibleConstellation ∧ no institutionWithConstitutionalFinding.canConsent ∧
  no significantCounterHarm.incompatibleConstellation ∧ openBy standardOpen.incompatibleConstellation ∧
  yes (hypotheticalContinues.window.pastLegislativeDeadline hypotheticalContinues.key) ∧ yes hypotheticalContinues.canConsent ∧
  no hypotheticalReplaced.canConsent ∧ yes (hypotheticalReplaced.window.successorApplies hypotheticalReplaced.key) ∧
  openBy successorUnresolved.canConsent ∧ openBy (successorUnresolved.window.successorApplies successorUnresolved.key) := by decide

theorem court_approval_and_withdrawal_are_bound_to_the_actually_recorded_consent :
  yes (approvedCurrent.basisAtAssessment present) ∧ no (noApproval.basisAtAssessment present) ∧
  openBy (wrongApproval.basisAtAssessment present) ∧ no (olderEffect.basisAtAssessment present) ∧
  yes owedWithdrawal.owed ∧ yes notifiedWithdrawal.noticeOwed ∧ yes notifiedWithdrawal.noticeGiven ∧ no notifiedWithdrawal.owed ∧
  openBy ({ notifiedWithdrawal with historicallyAuthorizedAtWithdrawal := none } : Withdrawal).noticeOwed := by decide

theorem immediate_court_effect_and_its_required_documentation_are_separate :
  yes (immediateViaThirdParty .yes .yes).operatingApproval ∧
  no (immediateViaThirdParty .no .yes).operatingApproval ∧
  openBy (immediateViaThirdParty .unknown .yes).operatingApproval ∧
  yes (immediateViaThirdParty .yes .no).operatingApproval ∧
  yes (immediateViaThirdParty .yes .unknown).operatingApproval ∧
  ((immediateViaThirdParty .yes .no).approval.any (fun o => (o.immediateRecordingOwed initialConsent present.key).established)) = true ∧
  ((immediateViaThirdParty .yes .no).approval.any (fun o => (o.immediateTimeRecorded initialConsent present.key).established false)) = true ∧
  ((immediateViaThirdParty .yes .yes).approval.any (fun o => (o.immediateTimeRecorded initialConsent present.key).established)) = true := by decide

theorem court_replacement_transfer_and_special_powers_keep_separate_legal_scopes :
  yes judicialInterim.section1867Applies ∧ no noCaretaker.section1867Applies ∧
  yes (asProxy .consentToCompulsoryMeasure1832).canConsent ∧ no (asProxy .placementUnder1832Four).canConsent ∧
  no (asProxy .consentToCompulsoryMeasure1832 .no).canConsent ∧ yes permittedTransfer.withApproval ∧
  yes urgentTransfer.urgentAtStart ∧ yes transferHistory.followUpOwed ∧ yes transferHistory.promptFollowUp ∧ yes transferHistory.endOwed ∧
  yes (proxyTransfer .placementUnder1832Four).withApproval ∧ no (proxyTransfer .consentToCompulsoryMeasure1832).withApproval := by decide

private def row (id description : String) (asOf : Tick) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"KLINISCHER-SCHUTZ-" ++ id, description, findings, some asOf, [], issues⟩
private def caseAssessment (id description : String) (f : Assessment) : PackageCase := row id description f.key.atTime f.findings

def cases : List PackageCase := [
  caseAssessment "HOSPITAL-ALL-PREREQUISITES" "Die rechtlichen Voraussetzungen einschließlich Krankenhauskontext, konkret bestimmter Willenslage und vorheriger Bemühung sind für dieselbe Maßnahme im Fall belegt." initial,
  caseAssessment "NO-NATURAL-OPPOSITION" "Die ärztliche Maßnahme widerspricht dem natürlichen Willen der betroffenen Person nach der rechtlichen Einordnung nicht." noNaturalOpposition,
  caseAssessment "INABILITY-WITHOUT-STATUTORY-CAUSE" "Die im Fall festgestellte Einschränkung beruht nach rechtlicher Einordnung nicht auf einer gesetzlich bezeichneten Ursache." noStatutoryCause,
  caseAssessment "PATIENT-WILL-REFUSES" "Der nach § 1827 für genau diese Maßnahme festgestellte Wille widerspricht der geprüften Einwilligung." wishToRefuse,
  caseAssessment "INSUFFICIENT-TIME-FOR-PRIOR-ATTEMPT" "Der zugeordnete vorhergehende Versuch erfüllte nach rechtlicher Einordnung den erforderlichen Zeitaufwand nicht." insufficientTime,
  caseAssessment "UNDUE-PRESSURE" "Im vorherigen Versuch ist unzulässiger Druck als eigener rechtlicher Befund belegt." unduePressure,
  caseAssessment "ALTERNATIVE-AVAILABLE" "Eine andere weniger belastende Maßnahme kann dem konkret drohenden Schaden nach rechtlicher Prognose begegnen." alternativeAvailable,
  caseAssessment "PROPORTIONALITY-OPEN" "Ob der erwartete Nutzen die erwartete Beeinträchtigung deutlich überwiegt, ist offen." proportionalityOpen,
  caseAssessment "TENOR-CONSTELLATION-WITHOUT-HOSPITAL" "Hypothetischer Fall mit vollständig vorgegebenen engen Tenorbedingungen. Stationärer Krankenhausaufenthalt ist für die Maßnahme verneint." institutionWithConstitutionalFinding,
  caseAssessment "COMPARABLE-OTHER-GRUNDRECHTSHARM" "Sämtliche anderen Tenorkriterien sind belegt. Ein anderer Grundrechtseingriff von vergleichbarem Gewicht droht." significantCounterHarm,
  caseAssessment "NEAR-HOSPITAL-FOLLOW-UP-STANDARD-OPEN" "Der für die notwendige Nachversorgung relevante nahezu erreichte Standard ist noch nicht festgestellt." standardOpen,
  caseAssessment "SYNTHETIC-NO-SUCCESSOR-AFTER-DEADLINE" "Rein synthetische Rechtsstandsprämisse für einen hypothetischen Stichtag nach dem 31. Dezember 2026: Es ist noch keine einschlägige Neuregelung in Kraft." hypotheticalContinues,
  caseAssessment "SYNTHETIC-SUCCESSOR-IN-FORCE" "Rein synthetische Rechtsstandsprämisse: Eine einschlägige Neuregelung ist für den späteren Stichtag als in Kraft getreten vorgegeben." hypotheticalReplaced,
  caseAssessment "SUCCESSOR-COMMENCEMENT-OPEN" "Für den hypothetischen Stichtag liegt kein hinreichender amtlicher Inkrafttretensbeleg vor." successorUnresolved,
  row "SECTION-1867-APPOINTED-AND-PREVENTED" "Der bestellte Betreuer ist in genau dieser Angelegenheit verhindert, der konkrete gerichtliche Schritt ist dringend nötig." 60 judicialInterim.findings,
  row "SECTION-1867-APPOINTMENT-MISSING" "Ein Betreuer ist für die betreffende Angelegenheit noch nicht bestellt. Das Merkmal der Verhinderung eines bestellten Betreuers trägt nicht." 60 noCaretaker.findings,
  row "CURRENT-JUDICIAL-APPROVAL" "Rechtskraft und Fortbestand des für die konkrete Einwilligung bestimmten Beschlusses sind zur Bewertung bei t120 belegt." 120 (approvedCurrent.findings present),
  row "NO-COURT-APPROVAL" "Wirksame Genehmigung fehlt im vollständig geprüften Dossier." 120 (noApproval.findings present),
  row "DIFFERENT-CONSENT-APPROVED" "Die vorhandene Gerichtsgenehmigung ist einer anderen Einwilligung zugeordnet." 120 (wrongApproval.findings present),
  row "IMMEDIATE-EFFECT-TO-COMMISSIONED-THIRD-PARTY"
    "Der Zeitpunkt sofortiger Wirksamkeit ist vermerkt. Beschluss und Anordnung gehen einem Dritten zum Vollzug dieses konkreten Beschlusses bei t73 zu."
    120 ((immediateViaThirdParty .yes .yes).findings present),
  row "IMMEDIATE-NOTICE-TO-PERSON-WITHOUT-COMMISSION"
    "Der tatsächliche Empfänger einer sofortigen Mitteilung erhielt sie nach ausdrücklichem Befund ohne Bezug zum Vollzug dieses Beschlusses."
    120 ((immediateViaThirdParty .no .yes).findings present),
  row "IMMEDIATE-EFFECT-WITH-REQUIRED-NOTATION-MISSING"
    "Beschluss und Sofortanordnung wurden zum Vollzug bei t73 wirksam mitgeteilt. Der Zeitpunkt wurde pflichtwidrig auf dem Beschluss nicht vermerkt."
    120 ((immediateViaThirdParty .yes .no).findings present),
  row "WITHDRAWAL-REQUIRED" "Eine Voraussetzung der Einwilligung ist nach aktuellem Fallbefund weggefallen. Der Widerruf wurde bisher nicht erklärt." 120 owedWithdrawal.findings,
  row "WITHDRAWAL-AND-NOTICE" "Die konkret zugeordnete Einwilligung wurde bei t105 widerrufen. Befugnis, unverzügliche Anzeige und gerichtlicher Zugang bei t109 sind belegt." 120 notifiedWithdrawal.findings,
  caseAssessment "PROXY-WITH-EXACT-POWER" "Schriftliche Vollmacht für die konkret bezeichnete Entscheidung liegt vor." (asProxy .consentToCompulsoryMeasure1832),
  caseAssessment "PROXY-ONLY-TRANSFER" "Schriftliche Vollmacht ist allein für die eigenständige Verbringung eingeordnet. Geprüft wird die Einwilligung in die ärztliche Maßnahme." (asProxy .placementUnder1832Four),
  row "TRANSFER-WITH-OWN-APPROVAL" "Eigenständige Verbringung gegen den natürlichen Willen ist den gesetzlichen Voraussetzungen zugeordnet. Eine nur auf diese Verbringung bezogene gerichtliche Genehmigung ist belegt." 120 permittedTransfer.findings,
  row "TRANSFER-URGENT-FOLLOW-UP-AND-ENDING" "Eigenständiger Verbringungsvorgang begann in qualifizierter Eillage bei t59. Nachholung wurde unverzüglich veranlasst. Im späteren Prüfzeitpunkt ist eine Voraussetzung weggefallen." 120 transferHistory.findings,
  row "TRANSFER-PROXY-SPECIFIC" "Die schriftliche Vollmacht erfasst die konkret bezeichnete Verbringung ausdrücklich." 120 (proxyTransfer .placementUnder1832Four).findings]

end Examples

def package : Package := ⟨"adult-care-clinical-protection", "Ärztliche Zwangsmaßnahmen, Verbringung und Fortgeltung nach § 1832 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareClinicalProtection
