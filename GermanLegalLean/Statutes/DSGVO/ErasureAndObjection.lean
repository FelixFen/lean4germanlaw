import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.DSGVO.ErasureAndObjection

open BGB

abbrev erasureRightSource := "dsgvo.art17.1.immediate-erasure-right-and-duty"
abbrev groundASource := "dsgvo.art17.1.a-no-longer-necessary"
abbrev groundBSource := "dsgvo.art17.1.b-consent-withdrawn-no-other-basis"
abbrev groundCSource := "dsgvo.art17.1.c-objection-no-override-or-direct-marketing"
abbrev groundDSource := "dsgvo.art17.1.d-unlawfully-processed"
abbrev groundESource := "dsgvo.art17.1.e-legal-erasure-duty"
abbrev groundFSource := "dsgvo.art17.1.f-information-society-services"
abbrev publicMadeSource := "dsgvo.art17.2.inform-other-controllers-after-publication"
abbrev exceptionsIntroSource := "dsgvo.art17.3.exceptions-intro-paragraphs-1-and-2-do-not-apply"
abbrev exceptionASource := "dsgvo.art17.3.a-freedom-of-expression-and-information"
abbrev exceptionBSource := "dsgvo.art17.3.b-legal-duty-or-public-task"
abbrev exceptionCSource := "dsgvo.art17.3.c-public-health"
abbrev exceptionDSource := "dsgvo.art17.3.d-archiving-research-statistics"
abbrev exceptionESource := "dsgvo.art17.3.e-legal-claims-exception"
abbrev objectionSpecialSource := "dsgvo.art21.1.sentence1-objection-special-situation"
abbrev objectionContinuationSource := "dsgvo.art21.1.sentence2-no-processing-unless-override-or-legal-claims"
abbrev directMarketingObjectionSource := "dsgvo.art21.2.direct-marketing-objection-at-any-time"
abbrev directMarketingStopsSource := "dsgvo.art21.3.direct-marketing-processing-stops"
abbrev noticeSource := "dsgvo.art21.4.notice-at-first-communication"
abbrev researchObjectionSource := "dsgvo.art21.6.research-objection-unless-public-task"

/-- Eingaben zu Löschung (Art. 17) und Widerspruch (Art. 21).
Die sechs Löschgründe des Art. 17 Abs. 1 sind gesonderte Evidence-Felder
(statt einer Nat-Liste), damit jeder Buchstabe einzeln in einem Guard-Fakt
mit eigener Quelle gestützt oder widerlegt werden kann. -/
structure Facts where
  subject : String := ""
  erasureDemanded : Evidence := .yes
  noLongerNecessary : Evidence := .no
  consentWithdrawnWithoutOtherBasis : Evidence := .no
  objectionWithoutOverrideOrDirectMarketing : Evidence := .no
  unlawfullyProcessed : Evidence := .no
  legalErasureDuty : Evidence := .no
  informationSocietyCollected : Evidence := .no
  dataMadePublic : Evidence := .no
  exceptionFreedomExpression : Evidence := .no
  exceptionLegalDutyOrPublicTask : Evidence := .no
  exceptionPublicHealth : Evidence := .no
  exceptionArchivingResearch : Evidence := .no
  exceptionLegalClaims : Evidence := .no
  subjectGroundsFromSpecialSituation : Evidence := .no
  basisIsEOrF : Bool := false
  overridingCompellingGrounds : Evidence := .no
  legalClaimsPurpose : Evidence := .no
  directMarketingPurpose : Bool := false
  marketingObjection : Evidence := .no
  scientificResearchPurpose : Bool := false
  publicTaskRequired : Evidence := .no
  noticeDueAtFirstCommunication : Evidence := .no
  deriving Repr

/-- Art. 17 Abs. 1 lit. a bis f: einer der Löschgründe liegt vor. -/
def Facts.erasureGrounds (f : Facts) : Guard := .any [
  .fact "Daten für die ursprünglichen Zwecke nicht mehr notwendig (Art. 17 Abs. 1 lit. a)"
    f.noLongerNecessary [groundASource],
  .fact "Einwilligung widerrufen ohne anderweitige Rechtsgrundlage (Art. 17 Abs. 1 lit. b)"
    f.consentWithdrawnWithoutOtherBasis [groundBSource],
  .fact "Widerspruch ohne vorrangige Gründe oder gegen Direktwerbung (Art. 17 Abs. 1 lit. c)"
    f.objectionWithoutOverrideOrDirectMarketing [groundCSource],
  .fact "Daten wurden unrechtmäßig verarbeitet (Art. 17 Abs. 1 lit. d)"
    f.unlawfullyProcessed [groundDSource],
  .fact "Löschung zur Erfüllung einer rechtlichen Verpflichtung erforderlich (Art. 17 Abs. 1 lit. e)"
    f.legalErasureDuty [groundESource],
  .fact "Daten im Zusammenhang mit Diensten der Informationsgesellschaft erhoben (Art. 17 Abs. 1 lit. f)"
    f.informationSocietyCollected [groundFSource]]

/-- Art. 17 Abs. 3 lit. a bis e: Ausnahmen, soweit die Verarbeitung erforderlich ist. -/
def Facts.erasureExceptions (f : Facts) : Guard := .any [
  .fact "Verarbeitung zur Ausübung der Meinungsfreiheit erforderlich (Art. 17 Abs. 3 lit. a)"
    f.exceptionFreedomExpression [exceptionASource],
  .fact "Verarbeitung zur rechtlichen Pflicht oder öffentlichen Aufgabe erforderlich (Art. 17 Abs. 3 lit. b)"
    f.exceptionLegalDutyOrPublicTask [exceptionBSource],
  .fact "Verarbeitung aus Gründen der öffentlichen Gesundheit erforderlich (Art. 17 Abs. 3 lit. c)"
    f.exceptionPublicHealth [exceptionCSource],
  .fact "Verarbeitung für Archiv-, Forschungs- oder Statistikzwecke erforderlich (Art. 17 Abs. 3 lit. d)"
    f.exceptionArchivingResearch [exceptionDSource],
  .fact "Verarbeitung zur Geltendmachung von Rechtsansprüchen erforderlich (Art. 17 Abs. 3 lit. e)"
    f.exceptionLegalClaims [exceptionESource]]

/-- Art. 17 Abs. 1 i. V. m. Abs. 3: unverzügliche Löschung ist geschuldet. -/
def Facts.erasureDue (f : Facts) : Guard := .all [
  .fact "Recht auf unverzügliche Löschung und Pflicht des Verantwortlichen (Art. 17 Abs. 1)"
    f.erasureDemanded [erasureRightSource],
  f.erasureGrounds,
  .deny f.erasureExceptions]

/-- Art. 17 Abs. 3: eine Ausnahme greift. -/
def Facts.exceptionApplies (f : Facts) : Guard := f.erasureExceptions

/-- Art. 17 Abs. 2: bei öffentlich gemachten Daten sind andere Verantwortliche zu informieren. -/
def Facts.informOtherControllers (f : Facts) : Guard := .all [
  .fact "Der Verantwortliche hat die Daten öffentlich gemacht (Art. 17 Abs. 2)"
    f.dataMadePublic [publicMadeSource],
  f.erasureDue]

/-- Art. 21 Abs. 1: Widerspruch aus besonderer Situation gegen e/f-Verarbeitung,
es sei denn, zwingende Gründe überwiegen oder Rechtsansprüche stehen entgegen. -/
def Facts.objectionStopsProcessing (f : Facts) : Guard := .all [
  .fact "Gründe aus der besonderen Situation der betroffenen Person (Art. 21 Abs. 1 Satz 1)"
    f.subjectGroundsFromSpecialSituation [objectionSpecialSource],
  .check "Verarbeitung aufgrund von Art. 6 Abs. 1 lit. e oder f (Art. 21 Abs. 1 Satz 1)"
    f.basisIsEOrF,
  .deny (.any [
    .fact "Zwingende schutzwürdige Gründe überwiegen (Art. 21 Abs. 1 Satz 2)"
      f.overridingCompellingGrounds [objectionContinuationSource],
    .fact "Verarbeitung dient der Geltendmachung von Rechtsansprüchen (Art. 21 Abs. 1 Satz 2)"
      f.legalClaimsPurpose [objectionContinuationSource]])]

/-- Art. 21 Abs. 2 und 3: Direktwerbung ist absolut zu stoppen, ohne Überwiegens-Test. -/
def Facts.directMarketingMustStop (f : Facts) : Guard := .all [
  .check "Verarbeitung zum Zwecke der Direktwerbung (Art. 21 Abs. 2)" f.directMarketingPurpose,
  .fact "Widerspruch gegen die Direktwerbung (Art. 21 Abs. 2 und 3)"
    f.marketingObjection [directMarketingObjectionSource, directMarketingStopsSource]]

/-- Art. 21 Abs. 4: Hinweis spätestens bei der ersten Kommunikation. -/
def Facts.noticeRequired (f : Facts) : Guard := .all [
  .fact "Hinweis auf das Widerspruchsrecht bei der ersten Kommunikation (Art. 21 Abs. 4)"
    f.noticeDueAtFirstCommunication [noticeSource]]

/-- Art. 21 Abs. 6: Forschungswiderspruch, es sei denn, eine öffentliche Aufgabe ist erforderlich. -/
def Facts.researchObjectionStops (f : Facts) : Guard := .all [
  .check "Verarbeitung zu wissenschaftlichen, historischen oder statistischen Zwecken (Art. 21 Abs. 6)"
    f.scientificResearchPurpose,
  .fact "Gründe aus der besonderen Situation (Art. 21 Abs. 6)"
    f.subjectGroundsFromSpecialSituation [researchObjectionSource],
  .deny (.fact "Verarbeitung zur Erfüllung einer öffentlichen Aufgabe erforderlich (Art. 21 Abs. 6)"
    f.publicTaskRequired [researchObjectionSource])]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"art17-erasure-due",
      [erasureRightSource, groundASource, groundBSource, groundCSource, groundDSource,
       groundESource, groundFSource, exceptionASource, exceptionBSource, exceptionCSource,
       exceptionDSource, exceptionESource],
      f.subject, "Personenbezogene Daten sind unverzüglich zu löschen (Art. 17 Abs. 1)", f.erasureDue, none⟩,
   ⟨"art17-exception",
      [exceptionsIntroSource, exceptionASource, exceptionBSource, exceptionCSource,
       exceptionDSource, exceptionESource],
      f.subject, "Die Absätze 1 und 2 gelten nicht, soweit die Verarbeitung erforderlich ist (Art. 17 Abs. 3)",
      f.exceptionApplies, none⟩,
   ⟨"art17-inform-others",
      [publicMadeSource, erasureRightSource, groundASource, groundBSource, groundCSource, groundDSource,
       groundESource, groundFSource, exceptionASource, exceptionBSource, exceptionCSource,
       exceptionDSource, exceptionESource],
      f.subject, "Andere Verantwortliche sind über das Löschverlangen zu informieren (Art. 17 Abs. 2)",
      f.informOtherControllers, none⟩,
   ⟨"art21-objection-stops", [objectionSpecialSource, objectionContinuationSource],
      f.subject, "Die Verarbeitung wird nicht mehr fortgesetzt (Art. 21 Abs. 1)",
      f.objectionStopsProcessing, none⟩,
   ⟨"art21-direct-marketing-stops", [directMarketingObjectionSource, directMarketingStopsSource],
      f.subject, "Die Daten werden nicht mehr für Direktwerbung verarbeitet (Art. 21 Abs. 2 und 3)",
      f.directMarketingMustStop, none⟩,
   ⟨"art21-notice", [noticeSource],
      f.subject, "Auf das Widerspruchsrecht ist bei der ersten Kommunikation hinzuweisen (Art. 21 Abs. 4)",
      f.noticeRequired, none⟩,
   ⟨"art21-research-objection", [researchObjectionSource],
      f.subject, "Die Forschungsdaten werden auf Widerspruch nicht mehr verarbeitet (Art. 21 Abs. 6)",
      f.researchObjectionStops, none⟩]

namespace Examples

def consentWithdrawn : Facts :=
  { subject := "Widerrufene Einwilligung ohne andere Grundlage",
    consentWithdrawnWithoutOtherBasis := .yes }

def noLongerNecessaryPublic : Facts :=
  { subject := "Nicht mehr notwendige, öffentlich gemachte Daten",
    noLongerNecessary := .yes, dataMadePublic := .yes }

def unlawful : Facts :=
  { subject := "Unrechtmäßig verarbeitete Daten", unlawfullyProcessed := .yes }

def legalClaimsException : Facts :=
  { subject := "Löschverlangen bei erforderlicher Rechtsverteidigung",
    consentWithdrawnWithoutOtherBasis := .yes, exceptionLegalClaims := .yes }

def legalErasureDuty : Facts :=
  { subject := "Gesetzliche Löschpflicht", legalErasureDuty := .yes }

def objectionGround : Facts :=
  { subject := "Löschverlangen nach Widerspruch ohne vorrangige Gründe",
    objectionWithoutOverrideOrDirectMarketing := .yes }

def infoSociety : Facts :=
  { subject := "Daten aus einem Angebot der Informationsgesellschaft",
    informationSocietyCollected := .yes }

def freedomException : Facts :=
  { subject := "Löschverlangen gegen Meinungsäußerung",
    noLongerNecessary := .yes, exceptionFreedomExpression := .yes }

def legalDutyException : Facts :=
  { subject := "Löschverlangen gegen gesetzlich gebotene Verarbeitung",
    unlawfullyProcessed := .yes, exceptionLegalDutyOrPublicTask := .yes }

def healthArchivingException : Facts :=
  { subject := "Löschverlangen gegen Gesundheits- und Archivdaten",
    noLongerNecessary := .yes, exceptionPublicHealth := .yes, exceptionArchivingResearch := .yes }

def specialObjection : Facts :=
  { subject := "Widerspruch aus besonderer Situation gegen lit.-f-Verarbeitung",
    subjectGroundsFromSpecialSituation := .yes, basisIsEOrF := true }

def overriddenObjection : Facts :=
  { subject := "Widerspruch bei überwiegenden zwingenden Gründen",
    subjectGroundsFromSpecialSituation := .yes, basisIsEOrF := true,
    overridingCompellingGrounds := .yes }

def directMarketing : Facts :=
  { subject := "Widerspruch gegen Direktwerbung trotz behaupteter Interessen",
    directMarketingPurpose := true, marketingObjection := .yes, overridingCompellingGrounds := .yes }

def researchObjection : Facts :=
  { subject := "Widerspruch gegen Forschungsdaten aus besonderer Situation",
    subjectGroundsFromSpecialSituation := .yes, scientificResearchPurpose := true }

def researchPublicTaskBar : Facts :=
  { subject := "Forschungswiderspruch bei erforderlicher öffentlicher Aufgabe",
    subjectGroundsFromSpecialSituation := .yes, scientificResearchPurpose := true,
    publicTaskRequired := .yes }

def firstCommunication : Facts :=
  { subject := "Erste Kommunikation mit der betroffenen Person",
    noticeDueAtFirstCommunication := .yes }

theorem consent_withdrawn_erasure_due :
    consentWithdrawn.erasureDue.established ∧
    ({ consentWithdrawn with consentWithdrawnWithoutOtherBasis := .no } : Facts).erasureDue.established false ∧
    ({ consentWithdrawn with erasureDemanded := .no } : Facts).erasureDue.established false := by
  decide

theorem no_longer_necessary_erasure_due :
    noLongerNecessaryPublic.erasureDue.established ∧
    ({ noLongerNecessaryPublic with noLongerNecessary := .no } : Facts).erasureDue.established false := by
  decide

theorem public_made_triggers_notification_duty :
    noLongerNecessaryPublic.informOtherControllers.established ∧
    ({ noLongerNecessaryPublic with dataMadePublic := .no } : Facts).informOtherControllers.established false ∧
    ({ noLongerNecessaryPublic with noLongerNecessary := .no } : Facts).informOtherControllers.established false := by
  decide

theorem unlawful_processing_erasure_due :
    unlawful.erasureDue.established ∧
    ({ unlawful with unlawfullyProcessed := .no } : Facts).erasureDue.established false := by
  decide

theorem legal_erasure_duty_erasure_due :
    legalErasureDuty.erasureDue.established ∧
    ({ legalErasureDuty with legalErasureDuty := .no } : Facts).erasureDue.established false := by
  decide

theorem objection_ground_erasure_due :
    objectionGround.erasureDue.established ∧
    ({ objectionGround with objectionWithoutOverrideOrDirectMarketing := .no } :
      Facts).erasureDue.established false := by
  decide

theorem info_society_erasure_due :
    infoSociety.erasureDue.established ∧
    ({ infoSociety with informationSocietyCollected := .no } : Facts).erasureDue.established false := by
  decide

theorem erasure_exceptions_block_and_apply :
    consentWithdrawn.erasureDue.established ∧
    legalClaimsException.erasureDue.established false ∧
    legalClaimsException.exceptionApplies.established ∧
    freedomException.erasureDue.established false ∧
    freedomException.exceptionApplies.established ∧
    legalDutyException.erasureDue.established false ∧
    legalDutyException.exceptionApplies.established ∧
    healthArchivingException.erasureDue.established false ∧
    healthArchivingException.exceptionApplies.established ∧
    ({ legalClaimsException with exceptionLegalClaims := .no } : Facts).erasureDue.established ∧
    ({ freedomException with exceptionFreedomExpression := .no } : Facts).erasureDue.established := by
  decide

theorem special_objection_stops_unless_overridden :
    specialObjection.objectionStopsProcessing.established ∧
    overriddenObjection.objectionStopsProcessing.established false ∧
    ({ specialObjection with legalClaimsPurpose := .yes } : Facts).objectionStopsProcessing.established false ∧
    ({ specialObjection with basisIsEOrF := false } : Facts).objectionStopsProcessing.established false ∧
    ({ specialObjection with subjectGroundsFromSpecialSituation := .no } :
      Facts).objectionStopsProcessing.established false := by
  decide

theorem direct_marketing_objection_is_absolute :
    directMarketing.directMarketingMustStop.established ∧
    ({ directMarketing with marketingObjection := .no } : Facts).directMarketingMustStop.established false ∧
    ({ directMarketing with directMarketingPurpose := false } : Facts).directMarketingMustStop.established false ∧
    ({ directMarketing with overridingCompellingGrounds := .no } : Facts).directMarketingMustStop.established := by
  decide

theorem research_objection_unless_public_task :
    researchObjection.researchObjectionStops.established ∧
    researchPublicTaskBar.researchObjectionStops.established false ∧
    ({ researchObjection with scientificResearchPurpose := false } :
      Facts).researchObjectionStops.established false ∧
    ({ researchObjection with subjectGroundsFromSpecialSituation := .no } :
      Facts).researchObjectionStops.established false := by
  decide

theorem notice_required_at_first_communication :
    firstCommunication.noticeRequired.established ∧
    ({ firstCommunication with noticeDueAtFirstCommunication := .no } :
      Facts).noticeRequired.established false := by
  decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"erasure-objection-" ++ id, description, f.findings, none, [],
    ["Löschgründe, Ausnahmen, besondere Situation, Rechtsgrundlage, Direktwerbung, Forschungszweck, öffentliche Aufgabe und Hinweis sind als Evidence- oder Bool-Eingaben festgestellt; Verhältnismäßigkeit, Technologie und Kosten nach Art. 17 Abs. 2 sowie Profiling-Bezüge sind nicht modelliert."]⟩

def cases : List PackageCase := [
  demo "consent-withdrawn" "Einwilligung wird widerrufen; eine anderweitige Rechtsgrundlage fehlt." consentWithdrawn,
  demo "no-longer-necessary-public" "Daten sind für die ursprünglichen Zwecke nicht mehr notwendig und wurden öffentlich gemacht." noLongerNecessaryPublic,
  demo "unlawful-processing" "Die personenbezogenen Daten wurden unrechtmäßig verarbeitet." unlawful,
  demo "legal-claims-exception" "Löschgrund liegt vor, die Verarbeitung ist aber zur Geltendmachung von Rechtsansprüchen erforderlich." legalClaimsException,
  demo "legal-erasure-duty" "Die Löschung ist zur Erfüllung einer rechtlichen Verpflichtung erforderlich." legalErasureDuty,
  demo "objection-erasure-ground" "Widerspruch ohne vorrangige berechtigte Gründe als Grund für die Löschung." objectionGround,
  demo "info-society-services" "Daten wurden in Bezug auf angebotene Dienste der Informationsgesellschaft erhoben." infoSociety,
  demo "freedom-expression-exception" "Löschgrund liegt vor, die Verarbeitung dient aber der Meinungsfreiheit." freedomException,
  demo "legal-duty-exception" "Löschgrund liegt vor, die Verarbeitung ist aber zur öffentlichen Aufgabe erforderlich." legalDutyException,
  demo "health-archiving-exception" "Löschgrund liegt vor, Ausnahmen für öffentliche Gesundheit und Archivzwecke greifen." healthArchivingException,
  demo "special-situation-objection" "Widerspruch aus besonderer Situation gegen eine Verarbeitung nach Art. 6 Abs. 1 lit. f ohne zwingende Gegengründe." specialObjection,
  demo "special-objection-overridden" "Widerspruch aus besonderer Situation, aber zwingende schutzwürdige Gründe überwiegen." overriddenObjection,
  demo "direct-marketing-absolute" "Widerspruch gegen Direktwerbung; behauptete Interessen ändern am Stopp nichts." directMarketing,
  demo "research-objection" "Widerspruch aus besonderer Situation gegen Forschungsdaten ohne erforderliche öffentliche Aufgabe." researchObjection,
  demo "research-public-task-bar" "Forschungswiderspruch, die Verarbeitung ist zur öffentlichen Aufgabe erforderlich." researchPublicTaskBar,
  demo "first-communication-notice" "Erste Kommunikation; Hinweis auf das Widerspruchsrecht ist geschuldet." firstCommunication
]

end Examples

def package : Package := ⟨"erasure-objection", "Recht auf Löschung und Widerspruchsrecht nach Art. 17 und 21 DSGVO", Examples.cases⟩

end GermanLegalLean.DSGVO.ErasureAndObjection
