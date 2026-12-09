import GermanLegalLean.Statutes.BGB.FoundationConstitutionAndCapital
import GermanLegalLean.Statutes.BGB.AssociationOffices

namespace GermanLegalLean.BGB.FoundationDutiesAndEmergency

open AssociationOffices (ProtectedConduct)
open PerformanceBreach (Occurrence Record)

abbrev mandateSource := "bgb.84a.1.1.corresponding-mandate-rules"
abbrev unpaidSource := "bgb.84a.1.2.unpaid-by-default"
abbrev charterSource := "bgb.84a.1.3.charter-departure"
abbrev careSource := "bgb.84a.2.1.ordinary-manager-care"
abbrev judgmentSource := "bgb.84a.2.2.informed-foundation-interest"
abbrev protectionSource := "bgb.84a.3.1.corresponding-organ-liability"
abbrev protectionCharterSource := "bgb.84a.3.2.charter-limits-protection"
abbrev emergencySource := "bgb.84c.1.1.urgent-vacancy-response"
abbrev temporaryAppointmentSource := "bgb.84c.1.2.temporary-appointment"
abbrev temporarySizeSource := "bgb.84c.1.2.temporary-size-deviation"
abbrev jointPowersSource := "bgb.84c.1.2.temporary-joint-powers"
abbrev paymentSource := "bgb.84c.2.1.remuneration-at-foundation-expense"
abbrev paymentChangeSource := "bgb.84c.2.2.prospective-remuneration-change"

private def fact (source label : String) (evidence : Evidence) : Guard :=
  .fact label evidence [source]

private def named (source label name : String) : Guard :=
  if name.isEmpty then fact source (label ++ " ist konkret bezeichnet") .unknown
  else fact source (label ++ " · " ++ name) .yes

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

structure Activity where
  situation : FoundationConstitutionAndCapital.Situation
  organ : String
  member : String
  task : String
  belongsToThisOrganOffice : Evidence := .unknown
  undertakenForFoundation : Evidence := .unknown
  taskAt : Option Tick := none
  deriving Repr

def Activity.scope (a : Activity) (source : String) : Guard := .all [a.situation.active [source],
  named source "Organ" a.organ, named source "Organmitglied" a.member, named source "Angelegenheit" a.task,
  fact source "Person hat im maßgeblichen Zeitpunkt dieses Organamt für die bezeichnete Aufgabe inne" a.belongsToThisOrganOffice,
  fact source "Der Vorgang ist der Tätigkeit für diese Stiftung zugeordnet" a.undertakenForFoundation]

inductive SurrenderOrigin where
  | givenForExecution | obtainedFromManagement | unknown | disputed
  deriving Repr

/-- Die Auftragsbezüge gelten für eine bezeichnete Organtätigkeit.
    Die Eingaben beurteilen die einzelnen Tatbestandsmerkmale der jeweiligen Anschlussnorm. -/
inductive MandateIssue where
  | executionNondelegable (transferPermitted : Evidence)
  | faultInAuthorizedTransfer (transferPermitted faultInTransfer : Evidence)
  | responsibilityForAssistant (assistantUsed section278Conditions : Evidence)
  | performanceClaimNontransferable (assignmentPermitted : Evidence)
  | departureFromInstruction (expectedInformedApproval : Evidence)
  | noticeAndWaitBeforeDeparture (departureProposed dangerInDelay : Evidence)
  | necessaryUpdates (needed : Evidence)
  | progressInformation (request : Occurrence)
  | accountingAfterExecution (completion : Occurrence)
  | surrender (asset : String) (origin : SurrenderOrigin)
  | interestOnSelfUse (earmarkedForFoundation : Evidence) (use : Occurrence)
  | expenseAdvance (needed : Evidence) (request : Occurrence)
  | expenseReplacement (forExecution reasonablyNecessary : Evidence) (outlay : Occurrence)
  deriving Repr

def MandateIssue.rule (issue : MandateIssue) (time : Tick) : String × String × String × Guard × Option Tick :=
  match issue with
  | .executionNondelegable permitted =>
    let source := "bgb.664.1.1.foundation-transfer-default"
    ("664-personal-execution", source, "Das Organmitglied darf die Ausführung im geprüften Zweifelsfall nicht übertragen.",
      .deny (fact source "Gestattung zur Übertragung der Ausführung" permitted), none)
  | .faultInAuthorizedTransfer permitted culpable =>
    let source := "bgb.664.1.2.foundation-transfer-fault"
    ("664-fault-in-transfer", source, "Bei gestatteter Übertragung beschränkt sich die Verantwortlichkeit in diesem Übertragungsweg auf eigenes Verschulden bei der Übertragung.",
      .all [fact source "Übertragung der Ausführung ist gestattet" permitted,
        fact source "Das Organmitglied trifft ein Verschulden bei dieser Übertragung" culpable], none)
  | .responsibilityForAssistant used fits =>
    let source := "bgb.664.1.3.foundation-assistant-fault"
    ("664-assistant-responsibility", source, "Das Organmitglied hat das Verschulden des bezeichneten Gehilfen nach dem geprüften § 278 zu vertreten.",
      .all [fact source "Die Person wurde als Gehilfe für die Aufgabe eingesetzt" used,
        fact source "Die Voraussetzungen der Zurechnung nach § 278 sind für diesen Vorgang geprüft" fits], none)
  | .performanceClaimNontransferable permitted =>
    let source := "bgb.664.2.1.foundation-performance-claim"
    ("664-personal-performance-claim", source, "Der Anspruch auf Auftragsausführung ist im geprüften Zweifelsfall nicht übertragbar.",
      .deny (fact source "Übertragbarkeit des Anspruchs ist abweichend festgestellt" permitted), none)
  | .departureFromInstruction approval =>
    let source := "bgb.665.1.foundation-departure"
    ("665-departure-from-instruction", source, "Das Organmitglied darf von der bezeichneten Weisung abweichen.",
      fact source "Organmitglied durfte bei Kenntnis der Sachlage die Billigung der Stiftung erwarten" approval, none)
  | .noticeAndWaitBeforeDeparture proposed dangerous =>
    let source := "bgb.665.2.foundation-notice-before-departure"
    ("665-notice-and-wait", source, "Vor der Abweichung muss das Organmitglied Anzeige machen und die Entschließung der Stiftung abwarten.",
      .all [fact source "Abweichung ist konkret beabsichtigt" proposed,
        .deny (fact source "Mit dem Aufschub ist Gefahr verbunden" dangerous)], none)
  | .necessaryUpdates needed =>
    let source := "bgb.666.1.foundation-updates"
    ("666-provide-necessary-updates", source, "Das Organmitglied muss der Stiftung die bezeichnete erforderliche Nachricht geben.",
      fact source "Die bezeichnete Nachricht ist für diese Angelegenheit erforderlich" needed, none)
  | .progressInformation request =>
    let source := "bgb.666.1.foundation-progress"
    ("666-report-progress-on-request", source, "Das Organmitglied muss auf dieses Verlangen über den Stand des Geschäfts Auskunft geben.",
      request.observed time "Verlangen der Stiftung für dieses Geschäft ist belegt" [source], some request.atTime)
  | .accountingAfterExecution completion =>
    let source := "bgb.666.1.foundation-accounting"
    ("666-account-after-execution", source, "Das Organmitglied muss nach Ausführung der bezeichneten Aufgabe Rechenschaft ablegen.",
      completion.observed time "Diese Aufgabe ist abgeschlossen" [source], some completion.atTime)
  | .surrender asset origin =>
    let source := "bgb.667.1.foundation-surrender"
    let ground := match origin with
      | .givenForExecution => fact source "Organmitglied erhielt den Gegenstand zur konkreten Ausführung" .yes
      | .obtainedFromManagement => fact source "Organmitglied erlangte den Gegenstand aus der Geschäftsbesorgung" .yes
      | .unknown => fact source "Herkunft des Erlangten ist rechtlich bestimmt" .unknown
      | .disputed => fact source "Herkunft des Erlangten ist widersprüchlich festgestellt" .disputed
    ("667-surrender-received-property", source, s!"Das Organmitglied hat {asset} an die Stiftung herauszugeben.",
      .all [named source "Erlangter Gegenstand" asset, ground], none)
  | .interestOnSelfUse earmarked use =>
    let source := "bgb.668.1.foundation-interest-on-self-use"
    ("668-interest-from-self-use", source, "Das Organmitglied hat das Geld ab seiner Verwendung für eigene Zwecke zu verzinsen.",
      .all [fact source "Geld war an die Stiftung herauszugeben oder für sie zu verwenden" earmarked,
        use.observed time "Konkrete Geldverwendung für eigene Zwecke" [source]], some use.atTime)
  | .expenseAdvance needed request =>
    let source := "bgb.669.1.foundation-advance"
    ("669-advance-on-request", source, "Die Stiftung muss auf dieses Verlangen Vorschuss für die erforderlichen Aufwendungen leisten.",
      .all [fact source "Aufwendungen sind für diese Aufgabenausführung erforderlich" needed,
        request.observed time "Vorschuss wurde für diese Aufgabe verlangt" [source]], some request.atTime)
  | .expenseReplacement forExecution necessary outlay =>
    let source := "bgb.670.1.foundation-expense-replacement"
    ("670-reimburse-expenses", source, "Die Stiftung muss die bezeichneten Aufwendungen ersetzen.",
      .all [outlay.observed time "Die Aufwendungen wurden tatsächlich gemacht" [source],
        fact source "Die Aufwendungen dienten der Ausführung genau dieser Aufgabe" forExecution,
        fact source "Organmitglied durfte die Aufwendungen nach den Umständen für erforderlich halten" necessary], some outlay.atTime)

structure MandateInquiry where
  issue : MandateIssue
  correspondingApplicationEstablished : Evidence := .unknown
  validCharterDisplacesThisRule : Evidence := .unknown
  deriving Repr

def mandateRules (a : Activity) (inquiry : MandateInquiry) : List (Branch String) :=
  let (id, source, effect, ground, time) := inquiry.issue.rule a.situation.asOf
  let scope := a.scope mandateSource
  let override := fact charterSource "Wirksame Satzungsabweichung erfasst diese Auftragsregel im konkreten Umfang"
    inquiry.validCharterDisplacesThisRule
  [branch "mandate-law-is-referenced" [mandateSource] a.task
      "Die §§ 664–670 sind auf die Tätigkeit des Organmitglieds sinngemäß anzuwenden." scope,
   branch "charter-displaces-particular-mandate-rule" [charterSource, mandateSource, source] a.task
      "Wirksame Satzungsabweichung verdrängt die bezeichnete Auftragsregel in ihrem Bereich." (.all [scope, override]),
   branch id [mandateSource, source] a.task effect
      (.all [scope, .deny override,
        fact source "Die bezeichnete Auftragsregel passt rechtlich zum konkreten Organverhältnis"
          inquiry.correspondingApplicationEstablished, ground]) time]

structure DutyFacts where
  activity : Activity
  charterAuthorizesRemuneration : Evidence := .unknown
  emergencyGrantCoversThisService : Evidence := .unknown
  charterContainsScopedLiabilityLimit : Evidence := .unknown
  changesLiabilityForFutureIntent : Evidence := .unknown
  otherRequirementsOfLiabilityClause : Evidence := .unknown
  handlesBusinessOfFoundation : Evidence := .unknown
  lawsObservedForDecision : Evidence := .unknown
  charterObservedForDecision : Evidence := .unknown
  informationWasAdequate : Evidence := .unknown
  reasonableToActInFoundationsInterest : Evidence := .unknown
  leavingPrescribedCareIndependentlyEstablished : Evidence := .unknown
  deriving Repr

def DutyFacts.managerialScope (f : DutyFacts) : Guard := .all [f.activity.scope careSource,
  fact careSource "Organmitglied führt im geprüften Vorgang die Geschäfte der Stiftung" f.handlesBusinessOfFoundation]

def DutyFacts.informedDecision (f : DutyFacts) : Guard := .all [f.managerialScope,
  fact judgmentSource "Die gesetzlichen Vorgaben wurden für die konkrete Entscheidung beachtet" f.lawsObservedForDecision,
  fact judgmentSource "Die satzungsgemäßen Vorgaben wurden für die konkrete Entscheidung beachtet" f.charterObservedForDecision,
  fact judgmentSource "Der konkreten Entscheidung lagen angemessene Informationen zugrunde" f.informationWasAdequate,
  fact judgmentSource "Organmitglied durfte vernünftigerweise annehmen, zum Wohl der Stiftung zu handeln"
    f.reasonableToActInFoundationsInterest]

def activityRules (f : DutyFacts) : List (Branch String) :=
  let a := f.activity
  let payByCharter := fact charterSource "Satzung lässt Vergütung für diese Tätigkeit zu" f.charterAuthorizesRemuneration
  let payByOrder := fact paymentSource "Wirksame Bewilligung nach § 84c Absatz 2 deckt die konkrete Tätigkeit" f.emergencyGrantCoversThisService
  let limit := fact charterSource "Satzungsregel beschränkt Haftung für diese Pflichtverletzung im geprüften Innenverhältnis"
    f.charterContainsScopedLiabilityLimit
  let waivesIntent := fact charterSource "Die Klausel würde Haftung wegen Vorsatzes im Voraus erlassen" f.changesLiabilityForFutureIntent
  [branch "organ-service-unpaid-by-default" [unpaidSource, charterSource, paymentSource] a.task
      "Die bezeichnete Organtätigkeit ist unentgeltlich." (.all [a.scope unpaidSource, .deny (.any [payByCharter, payByOrder])]),
   branch "charter-allows-remuneration" [charterSource, unpaidSource] a.task
      "Die Satzung lässt im geprüften Umfang eine Vergütung zu." (.all [a.scope charterSource, payByCharter]),
   branch "official-grant-displaces-unpaid-default" [paymentSource, unpaidSource] a.task
      "Die wirksame behördliche Vergütung deckt die bezeichnete Tätigkeit." (.all [a.scope paymentSource, payByOrder]),
   branch "charter-limits-internal-liability" [charterSource] a.task
      "Die vorgegebene wirksame Satzungsregel begrenzt die Haftung im bezeichneten Innenverhältnis."
      (.all [a.scope charterSource, limit, .deny waivesIntent,
        fact charterSource "Alle weiteren Voraussetzungen dieser Satzungsbeschränkung sind geprüft"
          f.otherRequirementsOfLiabilityClause]),
   branch "charter-cannot-waive-future-intent" [charterSource] a.task
      "Ein vorausgreifender Erlass der Haftung für Vorsatz ist im geprüften Umfang nach § 276 Absatz 3 gesperrt."
      (.all [a.scope charterSource, limit, waivesIntent]),
   branch "ordinary-manager-care-required" [careSource] a.task
      "Das Organmitglied muss bei der Geschäftsführung die Sorgfalt eines ordentlichen Geschäftsführers anwenden."
      f.managerialScope,
   branch "informed-foundation-decision-is-no-breach" [judgmentSource] a.task
      "Für diese Geschäftsführungsentscheidung liegt nach dem gesetzlichen Maßstab keine Pflichtverletzung vor."
      f.informedDecision,
   branch "independently-established-organ-breach" [careSource, judgmentSource] a.task
      "Die Abweichung vom Sorgfaltsmaßstab wurde für diesen Vorgang eigenständig rechtlich festgestellt."
      (.all [f.managerialScope, .deny f.informedDecision,
        fact careSource "Eigenständige Prüfung belegt eine Verletzung des einschlägigen Sorgfaltsmaßstabs"
          f.leavingPrescribedCareIndependentlyEstablished])]

structure LiabilityFacts where
  activity : Activity
  conduct : ProtectedConduct
  charterExcludesInternalThreshold : Evidence := .unknown
  charterExcludesInternalBurden : Evidence := .unknown
  charterExcludesExternalRelease : Evidence := .unknown
  deriving Repr

def LiabilityFacts.scope (f : LiabilityFacts) : Guard :=
  let a := f.activity
  let p := f.conduct
  .all [a.scope protectionSource, named protectionSource "Bezeichneter Schaden" p.damage,
    .check "§ 31a-Eingabe betrifft dieses Organmitglied, diese Stiftung und die Bewertung dieser Tätigkeit"
      (p.actor == a.member && p.association == a.situation.foundation && p.asOf == a.situation.asOf),
    p.damageEvent.observed a.situation.asOf "Schadensereignis dieser Haftungsprüfung" [protectionSource],
    p.protectedCompensation protectionSource,
    fact protectionSource "Die schadensbezogene Handlung erfolgte bei Wahrnehmung dieser Organpflichten"
      p.actsWithinOrganDuties]

def liabilityRules (f : LiabilityFacts) : List (Branch String) :=
  let p := f.conduct
  let scope := f.scope
  let threshold := fact protectionCharterSource "Satzung sperrt gerade die interne Haftungsbegrenzung"
    f.charterExcludesInternalThreshold
  let burden := fact protectionCharterSource "Satzung sperrt die Beweislastregel in diesem Innenverhältnis"
    f.charterExcludesInternalBurden
  let release := fact protectionCharterSource "Satzung sperrt die Freistellung in diesem Drittverhältnis"
    f.charterExcludesExternalRelease
  let internal := Guard.all [scope, p.claimantIs .association protectionSource]
  let caused := fact protectionSource "Organmitglied hat gerade diesen Schaden verursacht" p.causedDamage
  let fault := p.elevatedFault protectionSource
  let external := Guard.all [scope, p.claimantIs .externalParty protectionSource, caused,
    fact protectionSource "Organmitglied schuldet einem Dritten bereits Ersatz gerade dieses Schadens"
      p.liableToAnotherForThisDamage]
  let refs := [protectionSource, protectionCharterSource]
  [branch "foundation-organ-internal-threshold" refs p.damage
      "Für den bezeichneten Schaden greift gegenüber der Stiftung die Haftungsbegrenzung auf Vorsatz und grobe Fahrlässigkeit."
      (.all [internal, caused, .deny threshold]),
   branch "foundation-organ-elevated-fault-proved" refs p.damage
      "Das für die Haftungsbegrenzung maßgebliche qualifizierte Verschulden wurde bei dem konkret verursachten Schaden belegt."
      (.all [internal, caused, .deny threshold, fault]),
   branch "foundation-bears-burden-for-elevated-fault" refs p.damage
      "Bei Streit über die qualifizierte Verursachung trägt die Stiftung die Beweislast."
      (.all [internal, .deny threshold, .deny burden,
        fact protectionSource "Qualifizierte Verursachung des Schadens ist streitig" p.elevatedFaultDisputed]),
   branch "foundation-organ-release-from-third-party-debt" refs p.damage
      "Das Organmitglied kann für diese Drittschuld gegen die Stiftung Freistellung beanspruchen."
      (.all [external, .deny release, .deny fault]),
   branch "foundation-organ-release-excluded-by-elevated-fault" refs p.damage
      "Vorsatz oder grobe Fahrlässigkeit schließen den Freistellungsanspruch in dieser Drittbeziehung aus."
      (.all [external, .deny release, fault]),
   branch "charter-may-restrict-corresponding-organ-protection" [protectionCharterSource] f.activity.task
      "Die Satzung kann die Anwendung des § 31a beschränken oder ausschließen."
      (f.activity.scope protectionCharterSource),
   branch "charter-restricts-corresponding-organ-protection" [protectionCharterSource] p.damage
      "Eine geprüfte Satzungsbeschränkung betrifft eine der bezeichneten Schutzfolgen des entsprechend anwendbaren § 31a."
      (.all [scope, .any [threshold, burden, release]])]

structure LegalWindow where
  starts : Tick
  firstExcluded : Tick
  legallyDetermined : Evidence := .unknown
  deriving Repr

def LegalWindow.covers (w : LegalWindow) (t : Tick) (source : String) : Guard := .all [
  fact source "Grenzen des konkreten Geltungszeitraums sind rechtlich bestimmt" w.legallyDetermined,
  .check s!"Zeitpunkt t={t} liegt im Zeitraum [{w.starts}, {w.firstExcluded})"
    (w.starts ≤ t && t < w.firstExcluded)]

structure EmergencyNeed where
  period : LegalWindow
  foundationExistsInThisPeriod : Evidence := .unknown
  necessaryMembersMissing : Evidence := .unknown
  unableBecauseOfAbsence : Evidence := .unknown
  urgent : Evidence := .unknown
  deriving Repr

structure EmergencyRequest where
  filing : Occurrence
  applicant : String
  legitimateInterest : Evidence := .unknown
  receivedByCompetentAuthorityForThisMatter : Evidence := .unknown
  deriving Repr

inductive Initiation where
  | interestedRequest (request : EmergencyRequest)
  | official (established : Evidence)
  | unknown | disputed
  deriving Repr

def Initiation.qualified (route : Initiation) (t : Tick) : Guard := match route with
  | .interestedRequest request => .all [named emergencySource "Antragsteller" request.applicant,
      fact emergencySource "Der Antragsteller hat ein berechtigtes Interesse an dieser Notmaßnahme" request.legitimateInterest,
      request.filing.observed t "Sachlich einschlägiger Antrag liegt vor" [emergencySource],
      fact emergencySource "Antrag ging der für diese Stiftung und Angelegenheit zuständigen Behörde zu"
        request.receivedByCompetentAuthorityForThisMatter]
  | .official established => fact emergencySource "Behörde handelt in dieser Angelegenheit von Amts wegen" established
  | .unknown => fact emergencySource "Verfahrensweg dieser Notmaßnahme ist geklärt" .unknown
  | .disputed => fact emergencySource "Verfahrensweg dieser Notmaßnahme ist widersprüchlich eingegeben" .disputed

inductive MeasureKind where
  | appoint (member : String)
  | varySize (charterCount temporaryCount : Nat)
  | individualJointPowers (member powers : String) (charterReservesJointExercise : Evidence)
  | otherNecessary (description : String)
  deriving Repr

def MeasureKind.source : MeasureKind → String
  | .appoint _ => temporaryAppointmentSource | .varySize _ _ => temporarySizeSource
  | .individualJointPowers _ _ _ => jointPowersSource | .otherNecessary _ => emergencySource

def MeasureKind.guard (kind : MeasureKind) : Guard := match kind with
  | .appoint member => named temporaryAppointmentSource "Befristet bestelltes Organmitglied" member
  | .varySize old updated => .check "Befristet vorgesehene positive Mitgliederzahl weicht von der Satzung ab"
      (old != updated && 0 < updated)
  | .individualJointPowers member powers jointly => .all [named jointPowersSource "Begünstigtes Organmitglied" member,
      named jointPowersSource "Befristet einzeln wahrnehmbare Befugnisse" powers,
      fact jointPowersSource "Gerade diese Befugnisse stehen dem Mitglied nach der Satzung nur gemeinschaftlich zu" jointly]
  | .otherNecessary description => named emergencySource "Weitere notwendige Maßnahme" description

structure EmergencyMeasure where
  order : Occurrence
  foundation : String
  organ : String
  authority : String
  kind : MeasureKind
  restoresAbilityInScope : Evidence := .unknown
  effective : LegalWindow
  deriving Repr

structure EmergencyCase where
  situation : FoundationConstitutionAndCapital.Situation
  organ : String
  authority : String
  competentUnderLandLaw : Evidence := .unknown
  bodyOfThisFoundation : Evidence := .unknown
  need : EmergencyNeed
  initiation : Initiation := .unknown
  measure : Record EmergencyMeasure := {}
  deriving Repr

def EmergencyCase.requirementsAt (f : EmergencyCase) (t : Tick) : Guard := .all [
  f.situation.active [emergencySource], named emergencySource "Organschaft dieser Stiftung" f.organ,
  named emergencySource "Behörde" f.authority,
  .check "Geprüfter Beurteilungszeitpunkt liegt bis zum Bewertungszeitpunkt" (t ≤ f.situation.asOf),
  fact emergencySource "Betroffen ist der Vorstand oder ein anderes Organ genau dieser Stiftung" f.bodyOfThisFoundation,
  fact emergencySource "Diese Behörde ist für den Eingriff nach Landesrecht zuständig" f.competentUnderLandLaw,
  f.need.period.covers t emergencySource,
  fact emergencySource "Die Stiftung bestand in diesem Zeitraum des festgestellten Notfalls" f.need.foundationExistsInThisPeriod,
  fact emergencySource "Notwendige Mitglieder des Organs fehlen" f.need.necessaryMembersMissing,
  fact emergencySource "Gerade deshalb kann das Organ seine Aufgaben nicht wahrnehmen" f.need.unableBecauseOfAbsence,
  fact emergencySource "Der Fall ist rechtlich als dringend eingeordnet" f.need.urgent]

def EmergencyCase.validMeasure (f : EmergencyCase) (m : EmergencyMeasure) : Guard := .all [
  named emergencySource "Entscheidung" m.order.name,
  .check "Entscheidung betrifft dieselbe Stiftung, dasselbe Organ und dieselbe Behörde"
    (m.foundation == f.situation.foundation && m.organ == f.organ && m.authority == f.authority),
  m.order.observed f.situation.asOf "Behörde hat die Maßnahme tatsächlich getroffen" [m.kind.source],
  f.requirementsAt m.order.atTime, f.initiation.qualified m.order.atTime,
  m.kind.guard,
  fact m.kind.source "Die konkrete Maßnahme ist erforderlich und zur Handlungsfähigkeit dieses Organs geeignet"
    m.restoresAbilityInScope,
  fact m.kind.source "Befristete Wirkung der bezeichneten Entscheidung ist rechtlich festgestellt" m.effective.legallyDetermined,
  .check "Geltungszeitraum beginnt ab Entscheidung und endet nach seinem Beginn"
    (m.order.atTime ≤ m.effective.starts && m.effective.starts < m.effective.firstExcluded)]

def EmergencyCase.effectiveMeasure (f : EmergencyCase) (m : EmergencyMeasure) (t : Tick) : Guard := .all [
  f.validMeasure m, .check "Zeitpunkt liegt spätestens bei der Bewertung" (t ≤ f.situation.asOf),
  m.effective.covers t m.kind.source]

def emergencyRules (f : EmergencyCase) : List (Branch String) :=
  let t := f.situation.asOf
  let need := f.requirementsAt t
  let onRequest := match f.initiation with
    | .interestedRequest r => (Initiation.interestedRequest r).qualified t
    | .official _ => Guard.bottom
    | _ => f.initiation.qualified t
  [branch "authority-must-restore-organ-ability" [emergencySource] f.organ
      "Die zuständige Behörde muss in diesem dringenden Vakanzfall notwendige Maßnahmen treffen." need,
   branch "authority-may-proceed-on-its-own-initiative" [emergencySource] f.organ
      "Die zuständige Behörde kann die notwendigen Maßnahmen auch von Amts wegen treffen." need,
   branch "qualified-interested-person-request" [emergencySource] f.organ
      "Ein sachbezogener Antrag eines Beteiligten ist belegt." (.all [need, onRequest])] ++
  (match f.measure.selected with
   | none => [branch "individual-emergency-measure-in-effect" [emergencySource] f.organ
       "Wirksame konkrete Notmaßnahme ist zu prüfen."
       (fact emergencySource "Eine konkrete behördliche Maßnahme ist in der Akte erfasst" (absentEvidence f.measure.closed))]
   | some m => [branch "individual-emergency-order-issued" [emergencySource, m.kind.source] f.organ
       "Die bezeichnete Notmaßnahme für dieses Organ wurde tatsächlich und wirksam getroffen."
       (f.validMeasure m) (some m.order.atTime),
     branch "individual-emergency-measure-in-effect" [emergencySource, m.kind.source] f.organ
       "Die konkret bezeichnete Notmaßnahme wirkt im ausgewiesenen sachlichen und zeitlichen Umfang."
       (f.effectiveMeasure m t) (some m.effective.starts)])

structure PaymentOrder where
  order : Occurrence
  appointmentOrder : String
  foundation : String
  organ : String
  authority : String
  member : String
  service : String
  serviceAt : Tick
  amountInCents : Nat
  lawfullyGranted : Evidence := .unknown
  deriving Repr

inductive PaymentRevisionKind where
  | adjust (newAmountInCents : Nat)
  | withdraw
  deriving Repr

structure PaymentRevision where
  order : Occurrence
  grant : String
  foundation : String
  authority : String
  member : String
  effectStarts : Tick
  kind : PaymentRevisionKind
  lawfullyRevised : Evidence := .unknown
  deriving Repr

structure PaymentCase where
  emergency : EmergencyCase
  member : String
  service : String
  serviceAt : Tick
  wealthJustifies : Evidence := .unknown
  scopeJustifies : Evidence := .unknown
  importanceJustifies : Evidence := .unknown
  reasonableCompensation : Evidence := .unknown
  grant : Record PaymentOrder := {}
  revision : Record PaymentRevision := {}
  deriving Repr

def PaymentCase.appointment (f : PaymentCase) (m : EmergencyMeasure) : Guard := .all [
  f.emergency.validMeasure m, m.effective.covers f.serviceAt paymentSource,
  match m.kind with
  | .appoint member => .check "Vergütung betrifft gerade das von dieser Behörde bestellte Mitglied"
      (!f.member.isEmpty && f.member == member)
  | _ => .bottom]

def PaymentCase.mayGrant (f : PaymentCase) : Guard := .all [
  named paymentSource "Vergütete Tätigkeit" f.service,
  f.emergency.measure.guard "Wirksame behördliche Bestellung für die vergütete Tätigkeit" [paymentSource]
    f.appointment,
  fact paymentSource "Vermögen der Stiftung rechtfertigt die Vergütung zum Bewilligungszeitpunkt" f.wealthJustifies,
  fact paymentSource "Aufgabenumfang rechtfertigt die Vergütung zum Bewilligungszeitpunkt" f.scopeJustifies,
  fact paymentSource "Bedeutung der Aufgabe rechtfertigt die Vergütung zum Bewilligungszeitpunkt" f.importanceJustifies,
  fact paymentSource "Die bezeichnete Vergütung ist zum Bewilligungszeitpunkt angemessen" f.reasonableCompensation]

def PaymentCase.validGrant (f : PaymentCase) (g : PaymentOrder) : Guard := .all [f.mayGrant,
  named paymentSource "Vergütungsentscheidung" g.order.name,
  .check "Bewilligung betrifft dieselbe Bestellung, Stiftung, Behörde, Person und bezeichnete Leistung"
    (g.foundation == f.emergency.situation.foundation && g.organ == f.emergency.organ &&
      g.authority == f.emergency.authority && g.member == f.member &&
      g.service == f.service && g.serviceAt == f.serviceAt),
  g.order.observed f.emergency.situation.asOf "Vergütung tatsächlich bewilligt" [paymentSource],
  .check "Bewilligte Vergütung liegt als positiver Betrag in Cent vor" (0 < g.amountInCents),
  f.emergency.measure.guard "Bewilligung derselben Bestellung zugeordnet" [paymentSource] fun m => .all [
    f.appointment m, .check "Vergütung wurde bei oder nach der zugeordneten Bestellung bewilligt"
      (m.order.name == g.appointmentOrder && m.order.atTime ≤ g.order.atTime)],
  fact paymentSource "Diese Vergütungsbewilligung ist rechtlich wirksam" g.lawfullyGranted]

def PaymentCase.validRevision (f : PaymentCase) (r : PaymentRevision) : Guard :=
  f.grant.guard "Vorherige Vergütungsbewilligung" [paymentChangeSource] fun g => .all [f.validGrant g,
    named paymentChangeSource "Änderungsentscheidung" r.order.name,
    .check "Änderung betrifft genau die frühere Bewilligung dieser Behörde und dieses Mitglieds"
      (r.grant == g.order.name && r.foundation == g.foundation && r.authority == g.authority && r.member == g.member),
    r.order.observed f.emergency.situation.asOf "Vergütung geändert oder aufgehoben" [paymentChangeSource],
    .check "Entscheidung folgt frühestens auf die Bewilligung und beansprucht keine Rückwirkung"
      (g.order.atTime ≤ r.order.atTime && r.order.atTime ≤ r.effectStarts),
    fact paymentChangeSource "Änderung oder Aufhebung ist im übrigen wirksam" r.lawfullyRevised]

def PaymentCase.payForDesignatedService (f : PaymentCase) : Guard := .all [
  f.grant.guard "Behördliche Bewilligung dieser Tätigkeit" [paymentSource] f.validGrant,
  .deny (f.revision.guard "Aufhebung, die den geprüften Leistungszeitpunkt erreicht" [paymentChangeSource] fun r => .all [
    f.validRevision r, .check "Änderung wirkt bereits für die bezeichnete Tätigkeit" (r.effectStarts ≤ f.serviceAt),
    match r.kind with | .withdraw => .top | .adjust _ => .bottom])]

def activityRulesWithOfficialPay (f : DutyFacts) (p : PaymentCase) : List (Branch String) :=
  let a := f.activity
  let sameService := a.situation.foundation == p.emergency.situation.foundation &&
    a.situation.asOf == p.emergency.situation.asOf && a.organ == p.emergency.organ &&
    a.member == p.member && a.task == p.service && a.taskAt == some p.serviceAt
  let guard := p.payForDesignatedService
  let evaluated := if !sameService then .unknown
    else if guard.established then .yes else if guard.established false then .no
    else if guard.premises.any (·.evidence == .disputed) then .disputed else .unknown
  activityRules { f with emergencyGrantCoversThisService := evaluated }

def paymentRules (f : PaymentCase) : List (Branch String) :=
  let subject := f.member
  let grant := f.grant.guard "Wirksame Vergütungsbewilligung" [paymentSource] f.validGrant
  let revision := f.revision.guard "Wirksame Änderung mit Wirkung für die Zukunft" [paymentChangeSource] f.validRevision
  [branch "authority-may-grant-remuneration" [paymentSource, temporaryAppointmentSource] subject
      "Die Behörde kann dem von ihr bestellten Mitglied eine angemessene Vergütung auf Kosten der Stiftung bewilligen." f.mayGrant,
   branch "official-remuneration-granted" [paymentSource] subject
      "Die Vergütung wurde für diese behördlich bestellte Person tatsächlich bewilligt." grant
      (f.grant.selected.map (·.order.atTime)),
   branch "authority-may-change-grant-prospectively" [paymentChangeSource, paymentSource] subject
      "Die Behörde kann die bezeichnete Bewilligung für die Zukunft ändern oder aufheben." grant,
   branch "prospective-remuneration-revision-issued" [paymentChangeSource] subject
      (match f.revision.selected with
       | some r => match r.kind with
         | .adjust n => s!"Die Vergütung wird ab t={r.effectStarts} auf {n} Cent geändert."
         | .withdraw => s!"Die Vergütung wird ab t={r.effectStarts} aufgehoben."
       | none => "Eine Änderung oder Aufhebung der Bewilligung ist zu prüfen.") revision
      (f.revision.selected.map (·.effectStarts)),
   branch "prospective-revision-now-in-effect" [paymentChangeSource] subject
      "Erster erfasster Zeitpunkt der wirksamen Änderung oder Aufhebung ist erreicht."
      (f.revision.guard "Im Bewertungszeitpunkt wirksame Änderung oder Aufhebung" [paymentChangeSource] fun r =>
        .all [f.validRevision r, .check "Der Beginn der Änderung liegt bis zum Bewertungszeitpunkt"
          (r.effectStarts ≤ f.emergency.situation.asOf)]),
   branch "grant-covers-designated-service" [paymentSource, paymentChangeSource] subject
      "Die bezeichnete Tätigkeit ist durch die behördliche Vergütungsbewilligung erfasst."
      f.payForDesignatedService (some f.serviceAt)]

namespace Examples

private def dated (label : String) (t : Tick) : Occurrence := ⟨label, t, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def emptyRecord : Record α := ⟨none, .yes⟩
private def verified (issue : MandateIssue) : MandateInquiry := ⟨issue, .yes, .no⟩
private def foundation : FoundationConstitutionAndCapital.Situation := ⟨"Stiftung Archiv am Hafen", 34, .yes, .permanent⟩
private def organ : String := "Vorstand"
private def authority : String := "Bezeichnete Stiftungsbehörde"
private def member : String := "Lea Sommer"
private def activity : Activity := ⟨foundation, organ, member, "Verwaltung der Baukosten", .yes, .yes, some 21⟩

private def mandateCases : List (String × String × MandateIssue) := [
  ("fd-mandate-personal", "Die Ausführung ist in diesem Zweifelsfall niemand anderem wirksam übertragen worden.", .executionNondelegable .no),
  ("fd-mandate-transfer-fault", "Die Weitergabe wurde gestattet. Bei der Übertragung ist ein eigenes Verschulden belegt.", .faultInAuthorizedTransfer .yes .yes),
  ("fd-mandate-assistant", "Die Voraussetzungen der Zurechnung des Gehilfenverschuldens sind für diese Angelegenheit geprüft.", .responsibilityForAssistant .yes .yes),
  ("fd-mandate-claim", "Eine abweichende Übertragbarkeit des Anspruchs auf Ausführung ist widerlegt.", .performanceClaimNontransferable .no),
  ("fd-mandate-instructions", "Das Organmitglied darf unter den belegten Umständen Billigung der Abweichung erwarten.", .departureFromInstruction .yes),
  ("fd-mandate-notice", "Die Abweichung ist beabsichtigt und mit dem Aufschub ist keine Gefahr verbunden.", .noticeAndWaitBeforeDeparture .yes .no),
  ("fd-mandate-updates", "Die bezeichnete Nachricht zur Ausführung des Auftrags ist erforderlich.", .necessaryUpdates .yes),
  ("fd-mandate-progress", "Die Stiftung verlangt beim Organmitglied in der konkreten Angelegenheit Auskunft zum Geschäftsstand.", .progressInformation (dated "Auskunft verlangt" 21)),
  ("fd-mandate-accounting", "Die übertragene Aufgabe ist durchgeführt worden.", .accountingAfterExecution (dated "Ausführung abgeschlossen" 24)),
  ("fd-mandate-surrender", "Die Unterlage wurde bei der Geschäftsbesorgung erlangt.", .surrender "Originalurkunde U" .obtainedFromManagement),
  ("fd-mandate-interest", "Das Organmitglied verwendet zweckgebundene Mittel für sich ab t=23.", .interestOnSelfUse .yes (dated "Eigenverwendung" 23)),
  ("fd-mandate-advance", "Das Organmitglied verlangt Vorschuss für erforderliche Aufwendungen.", .expenseAdvance .yes (dated "Vorschuss verlangt" 18)),
  ("fd-mandate-replacement", "Aus der damaligen Sicht erforderliche Aufwendungen sind für diese Aufgabe tatsächlich gemacht worden.", .expenseReplacement .yes .yes (dated "Aufwendungen" 22))]

private def duty : DutyFacts := {
  activity, charterAuthorizesRemuneration := .no, emergencyGrantCoversThisService := .no,
  charterContainsScopedLiabilityLimit := .no, changesLiabilityForFutureIntent := .no,
  handlesBusinessOfFoundation := .yes, lawsObservedForDecision := .yes, charterObservedForDecision := .yes,
  informationWasAdequate := .yes, reasonableToActInFoundationsInterest := .yes,
  leavingPrescribedCareIndependentlyEstablished := .no }

private def risk : ProtectedConduct := {
  actor := member, association := foundation.foundation, damage := "Schaden am Stiftungsaufwand",
  claimant := .association, asOf := foundation.asOf, damageEvent := dated "Schaden" 30,
  organOrSpecialRepresentative := .yes, actsWithinOrganDuties := .yes, unpaid := .no,
  annualCompensationInCents := some 330000, annualCompensationDetermined := .yes,
  causedDamage := .yes, intent := .no, grossNegligence := .no, elevatedFaultDisputed := .yes,
  liableToAnotherForThisDamage := .no }
private def liability : LiabilityFacts := ⟨activity, risk, .no, .no, .no⟩
private def external : LiabilityFacts := { liability with conduct := { risk with
  claimant := .externalParty, liableToAnotherForThisDamage := .yes } }

private def emergency : EmergencyCase := {
  situation := foundation, organ, authority, competentUnderLandLaw := .yes, bodyOfThisFoundation := .yes,
  need := ⟨⟨7, 18, .yes⟩, .yes, .yes, .yes, .yes⟩, initiation := .official .yes, measure := emptyRecord }
private def currentVacancy : EmergencyCase := { emergency with situation := { foundation with asOf := 13 } }
private def request : EmergencyRequest := ⟨dated "Beteiligtenantrag eingegangen" 9, "Gläubigerin", .yes, .yes⟩
private def order : EmergencyMeasure := ⟨dated "Notbestellung N-14" 14, foundation.foundation, organ, authority,
  .appoint member, .yes, ⟨16, 60, .yes⟩⟩
private def ordered : EmergencyCase := { emergency with measure := recorded order }
private def onRequest : EmergencyCase := { ordered with
  initiation := .interestedRequest request, situation := { foundation with asOf := 17 } }

private def payable : PaymentCase := {
  emergency := ordered, member, service := activity.task, serviceAt := 21, wealthJustifies := .yes, scopeJustifies := .yes,
  importanceJustifies := .yes, reasonableCompensation := .yes, grant := emptyRecord, revision := emptyRecord }
private def grantAt (serviceAt : Tick) : PaymentOrder := ⟨dated "Bewilligung V-14" 14, order.order.name,
  foundation.foundation, organ, authority, member, activity.task, serviceAt, 15000, .yes⟩
private def awarded : PaymentCase := { payable with grant := recorded (grantAt 21) }
private def withdrawal : PaymentRevision := ⟨dated "Aufhebungsbescheid A" 26, (grantAt 21).order.name,
  foundation.foundation, authority, member, 27, .withdraw, .yes⟩
private def futureService : PaymentCase := { awarded with serviceAt := 30, grant := recorded (grantAt 30) }

private def status (branches : List (Branch String)) (id : String) : Option Evidence :=
  (branches.find? fun b => b.id == id).map fun b =>
    if b.supported then .yes else if b.guard.established false then .no else .unknown

theorem correspondingMandateCoverage :
    mandateCases.length = 13 ∧
    mandateCases.all (fun (_, _, issue) =>
      (mandateRules activity (verified issue)).any (fun b => b.id == (issue.rule 34).1 && b.supported)) = true := by decide

theorem scopedCharterAndOpenCorrespondence :
    status (mandateRules activity (verified (.executionNondelegable .no))) "664-personal-execution" = some .yes ∧
    status (mandateRules activity ⟨.executionNondelegable .no, .yes, .yes⟩) "664-personal-execution" = some .no ∧
    status (mandateRules activity ⟨.executionNondelegable .no, .yes, .yes⟩) "charter-displaces-particular-mandate-rule" = some .yes ∧
    status (mandateRules activity ⟨.executionNondelegable .no, .unknown, .no⟩) "664-personal-execution" = some .unknown := by decide

theorem mandateTimeAndConditions :
    status (mandateRules activity (verified (.noticeAndWaitBeforeDeparture .yes .yes))) "665-notice-and-wait" = some .no ∧
    status (mandateRules activity (verified (.interestOnSelfUse .yes (dated "Verwendung" 35)))) "668-interest-from-self-use" = some .no ∧
    status (mandateRules activity (verified (.expenseAdvance .yes (dated "Vorschuss verlangt" 20)))) "669-advance-on-request" = some .yes ∧
    status (mandateRules activity (verified (.expenseReplacement .yes .no (dated "Auslage" 20)))) "670-reimburse-expenses" = some .no := by decide

theorem remunerationDefaultAndCharter :
    status (activityRules duty) "organ-service-unpaid-by-default" = some .yes ∧
    status (activityRules { duty with charterAuthorizesRemuneration := .yes }) "organ-service-unpaid-by-default" = some .no ∧
    status (activityRules { duty with charterAuthorizesRemuneration := .yes }) "charter-allows-remuneration" = some .yes ∧
    status (activityRules { duty with emergencyGrantCoversThisService := .yes }) "official-grant-displaces-unpaid-default" = some .yes ∧
    status (activityRules { duty with emergencyGrantCoversThisService := .yes }) "organ-service-unpaid-by-default" = some .no ∧
    status (activityRules { duty with
      charterContainsScopedLiabilityLimit := .yes
      changesLiabilityForFutureIntent := .yes }) "charter-cannot-waive-future-intent" = some .yes := by decide

theorem informedJudgmentUsesAllRequirements :
    status (activityRules duty) "ordinary-manager-care-required" = some .yes ∧
    status (activityRules duty) "informed-foundation-decision-is-no-breach" = some .yes ∧
    status (activityRules { duty with informationWasAdequate := .unknown }) "informed-foundation-decision-is-no-breach" = some .unknown ∧
    status (activityRules { duty with
      charterObservedForDecision := .no
      leavingPrescribedCareIndependentlyEstablished := .unknown }) "independently-established-organ-breach" = some .unknown ∧
    status (activityRules { duty with
      lawsObservedForDecision := .no
      leavingPrescribedCareIndependentlyEstablished := .yes }) "independently-established-organ-breach" = some .yes := by decide

theorem internalLiabilityAndBurdenAreDifferent :
    status (liabilityRules liability) "foundation-organ-internal-threshold" = some .yes ∧
    status (liabilityRules { liability with conduct := { risk with annualCompensationInCents := some 330001 } })
      "foundation-organ-internal-threshold" = some .no ∧
    status (liabilityRules { liability with conduct := { risk with causedDamage := .unknown } })
      "foundation-bears-burden-for-elevated-fault" = some .yes ∧
    status (liabilityRules { liability with charterExcludesInternalBurden := .yes })
      "foundation-bears-burden-for-elevated-fault" = some .no ∧
    status (liabilityRules { liability with charterExcludesInternalBurden := .yes })
      "foundation-organ-internal-threshold" = some .yes := by decide

theorem thirdPartyReleaseNeedsDistinctGrounds :
    status (liabilityRules external) "foundation-organ-release-from-third-party-debt" = some .yes ∧
    status (liabilityRules { external with conduct := { external.conduct with intent := .yes } })
      "foundation-organ-release-excluded-by-elevated-fault" = some .yes ∧
    status (liabilityRules { external with conduct := { external.conduct with liableToAnotherForThisDamage := .unknown } })
      "foundation-organ-release-from-third-party-debt" = some .unknown ∧
    status (liabilityRules { external with charterExcludesExternalRelease := .yes })
      "foundation-organ-release-from-third-party-debt" = some .no := by decide

theorem publicDutyAndActualOrderAreDifferent :
    status (emergencyRules currentVacancy) "authority-must-restore-organ-ability" = some .yes ∧
    status (emergencyRules currentVacancy) "individual-emergency-measure-in-effect" = some .no ∧
    status (emergencyRules ordered) "authority-must-restore-organ-ability" = some .no ∧
    status (emergencyRules ordered) "individual-emergency-measure-in-effect" = some .yes ∧
    status (emergencyRules { currentVacancy with need := { currentVacancy.need with urgent := .unknown } })
      "authority-must-restore-organ-ability" = some .unknown ∧
    status (emergencyRules { currentVacancy with need := { currentVacancy.need with unableBecauseOfAbsence := .no } })
      "authority-must-restore-organ-ability" = some .no := by decide

theorem emergencyInitiationAndLimitsAreScoped :
    status (emergencyRules onRequest) "qualified-interested-person-request" = some .yes ∧
    status (emergencyRules { onRequest with initiation := .interestedRequest { request with legitimateInterest := .no } })
      "individual-emergency-order-issued" = some .no ∧
    status (emergencyRules { ordered with measure := recorded { order with organ := "Anderes Organ" } })
      "individual-emergency-measure-in-effect" = some .no ∧
    status (emergencyRules { ordered with situation := { foundation with asOf := 60 } })
      "individual-emergency-measure-in-effect" = some .no ∧
    status (emergencyRules { ordered with measure := recorded { order with kind := .varySize 3 2 } })
      "individual-emergency-measure-in-effect" = some .yes ∧
    status (emergencyRules { ordered with measure := recorded { order with kind := .individualJointPowers member "Gemeinschaftsbefugnis" .yes } })
      "individual-emergency-measure-in-effect" = some .yes := by decide

theorem paymentNeedsAppointmentAndActualGrant :
    status (paymentRules payable) "authority-may-grant-remuneration" = some .yes ∧
    status (paymentRules payable) "official-remuneration-granted" = some .no ∧
    status (paymentRules awarded) "official-remuneration-granted" = some .yes ∧
    status (paymentRules { awarded with importanceJustifies := .no }) "official-remuneration-granted" = some .no ∧
    status (paymentRules { awarded with emergency := { ordered with measure := recorded { order with kind := .varySize 3 2 } } })
      "authority-may-grant-remuneration" = some .no := by decide

theorem officialGrantDisplacesDefaultOnlyForLinkedService :
    status (activityRulesWithOfficialPay duty payable) "organ-service-unpaid-by-default" = some .yes ∧
    status (activityRulesWithOfficialPay duty awarded) "official-grant-displaces-unpaid-default" = some .yes ∧
    status (activityRulesWithOfficialPay duty awarded) "organ-service-unpaid-by-default" = some .no ∧
    status (activityRulesWithOfficialPay duty { awarded with service := "Andere Dienstleistung" })
      "official-grant-displaces-unpaid-default" = some .unknown ∧
    status (activityRulesWithOfficialPay { duty with activity := { activity with taskAt := some 22 } } awarded)
      "official-grant-displaces-unpaid-default" = some .unknown := by decide

theorem revisionsOperateProspectively :
    status (paymentRules { awarded with revision := recorded withdrawal }) "prospective-remuneration-revision-issued" = some .yes ∧
    status (paymentRules { awarded with revision := recorded withdrawal }) "grant-covers-designated-service" = some .yes ∧
    status (paymentRules { futureService with revision := recorded withdrawal }) "grant-covers-designated-service" = some .no ∧
    status (paymentRules { futureService with revision := recorded { withdrawal with effectStarts := 23 } })
      "prospective-remuneration-revision-issued" = some .no ∧
    status (paymentRules { futureService with revision := recorded { withdrawal with kind := .adjust 16000 } })
      "grant-covers-designated-service" = some .yes := by decide

private def sample (id description : String) (t : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id, description, findings, some t, [], []⟩

def cases : List PackageCase :=
  mandateCases.map (fun (id, description, issue) => sample id description 34 (mandateRules activity (verified issue))) ++
  [sample "fd-mandate-charter" "Eine wirksame Satzungsregel ändert die konkret geprüfte Auftragsregel." 34
      (mandateRules activity ⟨.executionNondelegable .no, .yes, .yes⟩),
   sample "fd-mandate-fit-open" "Die rechtliche Übertragung auf das Organverhältnis ist ungeklärt." 34
      (mandateRules activity ⟨.executionNondelegable .no, .unknown, .no⟩),
   sample "fd-unpaid" "Satzungsvergütung und behördliche Bewilligung sind ausgeschlossen." 34 (activityRules duty),
   sample "fd-charter-pay" "Eine Satzungsregel lässt die konkrete Vergütung zu." 34
      (activityRules { duty with charterAuthorizesRemuneration := .yes }),
   sample "fd-cannot-waive-intent" "Die bezeichnete Satzungsregel würde die Haftung für künftigen Vorsatz erlassen." 34
      (activityRules { duty with charterContainsScopedLiabilityLimit := .yes, changesLiabilityForFutureIntent := .yes }),
   sample "fd-informed-decision" "Gesetz, Satzung, Informationsgrundlage und vernünftige Ausrichtung am Stiftungswohl sind belegt." 34
      (activityRules duty),
   sample "fd-uncertain-information" "Die Angemessenheit der Informationsgrundlage ist ungeklärt." 34
      (activityRules { duty with informationWasAdequate := .unknown }),
   sample "fd-internal-limit" "3.300 Euro rechtlich bestimmte Jahresvergütung und ein streitiger qualifizierter Verschuldensgrad." 34
      (liabilityRules liability),
   sample "fd-amount-over-limit" "Die Jahresvergütung übersteigt 3.300 Euro um einen Cent." 34
      (liabilityRules { liability with conduct := { risk with annualCompensationInCents := some 330001 } }),
   sample "fd-charter-proof" "Die Satzung schränkt gezielt die entsprechende Beweislastregel ein." 34
      (liabilityRules { liability with charterExcludesInternalBurden := .yes }),
   sample "fd-third-party-release" "Eine Ersatzverbindlichkeit gegenüber einem Dritten und das Fehlen von qualifiziertem Verschulden sind belegt." 34
      (liabilityRules external),
   sample "fd-third-party-intent" "Der Schaden im Drittverhältnis ist vorsätzlich verursacht worden." 34
      (liabilityRules { external with conduct := { external.conduct with intent := .yes } }),
   sample "fd-emergency-duty" "Mitglieder fehlen, dadurch ist das Organ im dringenden Fall handlungsunfähig. Ein Bescheid ist noch nicht ergangen." 13
      (emergencyRules currentVacancy),
   sample "fd-emergency-application" "Die Notbestellung erfolgt auf einen sachbezogenen Antrag mit berechtigtem Interesse." 17
      (emergencyRules onRequest),
   sample "fd-emergency-appointment" "Die Behörde nahm die befristete Bestellung im dokumentierten Vakanzzeitraum von Amts wegen vor." 34
      (emergencyRules ordered),
   sample "fd-emergency-size" "Die Behörde ordnet eine befristete Abweichung von der satzungsmäßigen Zahl der Mitglieder an." 34
      (emergencyRules { ordered with measure := recorded { order with kind := .varySize 3 2 } }),
   sample "fd-emergency-powers" "Das Mitglied darf die näher bezeichneten gemeinschaftlichen Befugnisse befristet einzeln wahrnehmen." 34
      (emergencyRules { ordered with measure := recorded { order with kind := .individualJointPowers member "Gemeinschaftsbefugnis" .yes } }),
   sample "fd-emergency-expired" "Der erste ausgeschlossene Zeitpunkt der Maßnahme ist erreicht." 60
      (emergencyRules { ordered with situation := { foundation with asOf := 60 } }),
   sample "fd-payment-power" "Eine Behörde könnte die Vergütung bewilligen. Der Bescheid ist nachweislich noch nicht ergangen." 34 (paymentRules payable),
   sample "fd-payment-order" "Mit der Notbestellung wird für eine spätere Tätigkeit eine angemessene Vergütung bewilligt." 34
      (paymentRules awarded),
   sample "fd-payment-displaces-default" "Für genau die mit dieser Organfunktion verbundene Tätigkeit liegt eine behördliche Bewilligung vor." 34
      (activityRulesWithOfficialPay duty awarded),
   sample "fd-payment-other-occurrence" "Die Bewilligung betrifft t=21. Bei der gleich benannten Tätigkeit zu t=22 ist die Vergütung noch zu klären." 34
      (activityRulesWithOfficialPay { duty with activity := { activity with taskAt := some 22 } } awarded),
   sample "fd-payment-revision" "Eine spätere Aufhebung lässt die Bewilligung für die bereits zuvor geleistete Arbeit bestehen." 34
      (paymentRules { awarded with revision := recorded withdrawal }),
   sample "fd-payment-withdrawal" "Der geprüfte Leistungszeitpunkt fällt erst nach Beginn der wirksamen Aufhebung." 34
      (paymentRules { futureService with revision := recorded withdrawal }),
   sample "fd-payment-retroactive" "Eine erst später erlassene Aufhebung beansprucht Wirkung vor der Entscheidung." 34
      (paymentRules { futureService with revision := recorded { withdrawal with effectStarts := 23 } })]

def package : Package := ⟨"foundation-duties-and-emergency", "Organpflichten, Haftung und Notmaßnahmen der Stiftung (§§ 84a und 84c BGB)", cases⟩

end Examples

abbrev package : Package := Examples.package

end GermanLegalLean.BGB.FoundationDutiesAndEmergency
