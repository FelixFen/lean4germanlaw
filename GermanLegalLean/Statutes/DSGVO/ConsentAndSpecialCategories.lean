import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.DSGVO.ConsentAndSpecialCategories

open BGB

abbrev evidencedSource := "dsgvo.art7.1.evidenced-consent"
abbrev distinguishableSource := "dsgvo.art7.2.distinguishable-request"
abbrev withdrawalRightSource := "dsgvo.art7.3.withdrawal-at-any-time"
abbrev priorProcessingSource := "dsgvo.art7.3.prior-processing-unaffected"
abbrev withdrawalEasySource := "dsgvo.art7.3.withdrawal-as-easy-as-giving"
abbrev voluntarinessSource := "dsgvo.art7.4.voluntariness-coupling"
abbrev prohibitionSource := "dsgvo.art9.1.prohibition"
abbrev explicitConsentSource := "dsgvo.art9.2.a-explicit-consent"
abbrev employmentSource := "dsgvo.art9.2.b-employment-law"
abbrev vitalInterestsSource := "dsgvo.art9.2.c-vital-interests"
abbrev nonprofitSource := "dsgvo.art9.2.d-nonprofit-bodies"
abbrev manifestlyPublicSource := "dsgvo.art9.2.e-manifestly-public"
abbrev legalClaimsSource := "dsgvo.art9.2.f-legal-claims"
abbrev substantialPublicInterestSource := "dsgvo.art9.2.g-substantial-public-interest"
abbrev healthCareSource := "dsgvo.art9.2.h-health-care"
abbrev publicHealthSource := "dsgvo.art9.2.i-public-health"
abbrev researchSource := "dsgvo.art9.2.j-archiving-research"
abbrev professionalSecrecySource := "dsgvo.art9.3.professional-secrecy"

structure ConsentFacts where
  subject : String
  verifiable : Evidence := .unknown
  distinguishableRequest : Evidence := .unknown
  withdrawalExercisable : Evidence := .unknown
  priorProcessingUnaffected : Evidence := .unknown
  withdrawalEasy : Evidence := .unknown
  contractCoupledToUnnecessaryData : Evidence := .unknown
  deriving Repr

def ConsentFacts.consentEvidenced (c : ConsentFacts) : Guard := .all [
  .fact "Nachweis der Einwilligung (Art. 7 Abs. 1)" c.verifiable [evidencedSource],
  .fact "Ersuchen in klarer Sprache und klar von anderen Sachverhalten unterscheidbar (Art. 7 Abs. 2 Satz 1)"
    c.distinguishableRequest [distinguishableSource]]

def ConsentFacts.withdrawalGuaranteed (c : ConsentFacts) : Guard := .all [
  .fact "Recht auf jederzeitigen Widerruf (Art. 7 Abs. 3 Satz 1)" c.withdrawalExercisable [withdrawalRightSource],
  .fact "Widerruf so einfach wie die Erteilung (Art. 7 Abs. 3 Satz 4)" c.withdrawalEasy [withdrawalEasySource]]

def ConsentFacts.voluntarinessAssessed (c : ConsentFacts) : Guard := .all [
  c.consentEvidenced,
  .deny (.fact "Vertragserfüllung hängt von Einwilligung zu nicht erforderlicher Verarbeitung ab (Art. 7 Abs. 4)"
    c.contractCoupledToUnnecessaryData [voluntarinessSource])]

structure ConsentTimeline where
  grantedAt : Tick := 0
  withdrawnAt : Option Tick := none
  processingAt : Tick := 0
  deriving Repr

def ConsentTimeline.processingBeforeWithdrawalUnaffected (t : ConsentTimeline) : Bool :=
  match t.withdrawnAt with
  | none => true
  | some withdrawn => t.processingAt < withdrawn

def ConsentTimeline.basisGoneAfterWithdrawal (t : ConsentTimeline) : Bool :=
  match t.withdrawnAt with
  | none => false
  | some withdrawn => withdrawn ≤ t.processingAt

structure ConsentBundle where
  facts : ConsentFacts
  timeline : ConsentTimeline
  deriving Repr

def ConsentBundle.priorProcessingGuard (b : ConsentBundle) : Guard := .all [
  .fact "Rechtmäßigkeit der bis zum Widerruf erfolgten Verarbeitung bleibt unberührt (Art. 7 Abs. 3 Satz 2)"
    b.facts.priorProcessingUnaffected [priorProcessingSource],
  .check "Verarbeitung erfolgte vor dem Widerruf oder kein Widerruf vorliegt"
    b.timeline.processingBeforeWithdrawalUnaffected]

def ConsentBundle.basisGoneGuard (b : ConsentBundle) : Guard := .all [
  .fact "Widerrufsrecht jederzeit ausübbar (Art. 7 Abs. 3 Satz 1)" b.facts.withdrawalExercisable [withdrawalRightSource],
  .check "Widerruf liegt vor oder bei der Verarbeitung"
    b.timeline.basisGoneAfterWithdrawal]

def ConsentBundle.findings (b : ConsentBundle) : List (Branch String) :=
  [⟨"dsgvo-consent-evidenced",
      [evidencedSource, distinguishableSource], b.facts.subject,
      "Die Einwilligung ist nachweisbar und das Ersuchen klar abgrenzbar", b.facts.consentEvidenced, none⟩,
   ⟨"dsgvo-consent-voluntary",
      [evidencedSource, distinguishableSource, voluntarinessSource], b.facts.subject,
      "Die Einwilligung wurde freiwillig erteilt", b.facts.voluntarinessAssessed, none⟩,
   ⟨"dsgvo-consent-withdrawal",
      [withdrawalRightSource, withdrawalEasySource], b.facts.subject,
      "Die betroffene Person kann jederzeit so einfach widerrufen wie erteilt", b.facts.withdrawalGuaranteed, none⟩,
   ⟨"dsgvo-consent-prior-processing",
      [priorProcessingSource], b.facts.subject,
      "Die Verarbeitung vor dem Widerruf bleibt rechtmäßig", b.priorProcessingGuard, none⟩,
   ⟨"dsgvo-consent-basis-gone",
      [withdrawalRightSource], b.facts.subject,
      "Nach dem Widerruf ist die Einwilligungsgrundlage für die Verarbeitung entfallen", b.basisGoneGuard, none⟩]

structure SpecialFacts where
  subject : String
  specialCategory : Evidence := .unknown
  explicitConsent : Evidence := .unknown
  consentLiftsProhibition : Evidence := .unknown
  employmentExceptions : Evidence := .unknown
  vitalInterestsIncapable : Evidence := .unknown
  nonprofitBodyGuarantees : Evidence := .unknown
  manifestlyPublic : Evidence := .unknown
  legalClaimsNecessary : Evidence := .unknown
  substantialPublicInterest : Evidence := .unknown
  healthCarePurpose : Evidence := .unknown
  publicHealthInterest : Evidence := .unknown
  archivingResearchPurposes : Evidence := .unknown
  professionalSecrecy : Evidence := .unknown
  deriving Repr

def SpecialFacts.explicitConsentException (s : SpecialFacts) : Guard := .all [
  .fact "Ausdrückliche Einwilligung für festgelegte Zwecke (Art. 9 Abs. 2 lit. a)" s.explicitConsent [explicitConsentSource],
  .fact "Das Verbot kann durch die Einwilligung aufgehoben werden (Art. 9 Abs. 2 lit. a)"
    s.consentLiftsProhibition [explicitConsentSource]]

def SpecialFacts.anyException (s : SpecialFacts) : Guard := .any [
  s.explicitConsentException,
  .fact "Arbeitsrecht, soziale Sicherheit und Sozialschutz (Art. 9 Abs. 2 lit. b)" s.employmentExceptions [employmentSource],
  .fact "Lebenswichtige Interessen bei Einwilligungsunfähigkeit (Art. 9 Abs. 2 lit. c)" s.vitalInterestsIncapable [vitalInterestsSource],
  .fact "Geeignete Garantien nicht gewinnorientierter Organisationen (Art. 9 Abs. 2 lit. d)" s.nonprofitBodyGuarantees [nonprofitSource],
  .fact "Offensichtlich öffentlich gemacht (Art. 9 Abs. 2 lit. e)" s.manifestlyPublic [manifestlyPublicSource],
  .fact "Rechtsansprüche oder gerichtliche Tätigkeit (Art. 9 Abs. 2 lit. f)" s.legalClaimsNecessary [legalClaimsSource],
  .fact "Erhebliches öffentliches Interesse (Art. 9 Abs. 2 lit. g)" s.substantialPublicInterest [substantialPublicInterestSource],
  .fact "Gesundheitsvorsorge, Arbeitsmedizin oder Behandlung (Art. 9 Abs. 2 lit. h)" s.healthCarePurpose [healthCareSource],
  .fact "Öffentliche Gesundheit (Art. 9 Abs. 2 lit. i)" s.publicHealthInterest [publicHealthSource],
  .fact "Archiv-, Forschungs- oder statistische Zwecke (Art. 9 Abs. 2 lit. j)" s.archivingResearchPurposes [researchSource]]

def SpecialFacts.specialProhibited (s : SpecialFacts) : Guard := .all [
  .fact "Besondere Kategorie personenbezogener Daten (Art. 9 Abs. 1)" s.specialCategory [prohibitionSource],
  .deny s.anyException]

def SpecialFacts.specialLawfulByHealthProfession (s : SpecialFacts) : Guard := .all [
  .fact "Gesundheitszweck nach lit. h (Art. 9 Abs. 2 lit. h)" s.healthCarePurpose [healthCareSource],
  .fact "Fachpersonal oder gleichermaßen zur Geheimhaltung verpflichtet (Art. 9 Abs. 3)"
    s.professionalSecrecy [professionalSecrecySource]]

def SpecialFacts.findings (s : SpecialFacts) : List (Branch String) :=
  [⟨"dsgvo-special-prohibited",
      [prohibitionSource, explicitConsentSource, employmentSource, vitalInterestsSource, nonprofitSource,
       manifestlyPublicSource, legalClaimsSource, substantialPublicInterestSource, healthCareSource,
       publicHealthSource, researchSource], s.subject,
      "Die Verarbeitung besonderer Kategorien ist nach Art. 9 Abs. 1 verboten", s.specialProhibited, none⟩,
   ⟨"dsgvo-special-exception",
      [explicitConsentSource, employmentSource, vitalInterestsSource, nonprofitSource,
       manifestlyPublicSource, legalClaimsSource, substantialPublicInterestSource, healthCareSource,
       publicHealthSource, researchSource], s.subject,
      "Es liegt eine Ausnahme nach Art. 9 Abs. 2 vor", s.anyException, none⟩,
   ⟨"dsgvo-special-health-profession",
      [healthCareSource, professionalSecrecySource], s.subject,
      "Die Verarbeitung ist durch Fachpersonal unter Berufsgeheimnis zulässig", s.specialLawfulByHealthProfession, none⟩]

namespace Examples

def consentOk : ConsentFacts :=
  { subject := "Anna Beispiel",
    verifiable := .yes,
    distinguishableRequest := .yes,
    withdrawalExercisable := .yes,
    priorProcessingUnaffected := .yes,
    withdrawalEasy := .yes,
    contractCoupledToUnnecessaryData := .no }

def coupledFacts : ConsentFacts := { consentOk with contractCoupledToUnnecessaryData := .yes }

def processingBeforeWithdrawal : ConsentBundle :=
  ⟨consentOk, { grantedAt := 1, withdrawnAt := some 10, processingAt := 5 }⟩

def processingAfterWithdrawal : ConsentBundle :=
  ⟨consentOk, { grantedAt := 1, withdrawnAt := some 5, processingAt := 10 }⟩

def noWithdrawalYet : ConsentBundle :=
  ⟨consentOk, { grantedAt := 1, withdrawnAt := none, processingAt := 5 }⟩

def coupledService : ConsentBundle :=
  ⟨coupledFacts, { grantedAt := 1, withdrawnAt := none, processingAt := 5 }⟩

theorem evidenced_consent_and_voluntariness :
    consentOk.consentEvidenced.established ∧
    consentOk.voluntarinessAssessed.established ∧
    consentOk.withdrawalGuaranteed.established ∧
    coupledFacts.consentEvidenced.established ∧
    coupledFacts.voluntarinessAssessed.established false ∧
    ({ consentOk with verifiable := .no } : ConsentFacts).consentEvidenced.established false ∧
    ({ consentOk with withdrawalEasy := .no } : ConsentFacts).withdrawalGuaranteed.established false := by
  decide

theorem processing_before_withdrawal_remains_lawful_basis_gone_after :
    processingBeforeWithdrawal.priorProcessingGuard.established ∧
    processingBeforeWithdrawal.basisGoneGuard.established false ∧
    processingAfterWithdrawal.basisGoneGuard.established ∧
    processingAfterWithdrawal.priorProcessingGuard.established false ∧
    noWithdrawalYet.priorProcessingGuard.established ∧
    noWithdrawalYet.basisGoneGuard.established false := by
  decide

def healthDataNoException : SpecialFacts :=
  { subject := "Anna Beispiel",
    specialCategory := .yes,
    explicitConsent := .no,
    consentLiftsProhibition := .no,
    employmentExceptions := .no,
    vitalInterestsIncapable := .no,
    nonprofitBodyGuarantees := .no,
    manifestlyPublic := .no,
    legalClaimsNecessary := .no,
    substantialPublicInterest := .no,
    healthCarePurpose := .no,
    publicHealthInterest := .no,
    archivingResearchPurposes := .no,
    professionalSecrecy := .no }

def explicitConsentData : SpecialFacts :=
  { healthDataNoException with explicitConsent := .yes, consentLiftsProhibition := .yes }

def employmentData : SpecialFacts :=
  { healthDataNoException with employmentExceptions := .yes }

def vitalInterestsData : SpecialFacts :=
  { healthDataNoException with vitalInterestsIncapable := .yes }

def healthProfessionData : SpecialFacts :=
  { healthDataNoException with healthCarePurpose := .yes, professionalSecrecy := .yes }

theorem special_category_without_exception_is_prohibited :
    healthDataNoException.specialProhibited.established ∧
    healthDataNoException.anyException.established false ∧
    ({ healthDataNoException with specialCategory := .no } : SpecialFacts).specialProhibited.established false := by
  decide

theorem explicit_consent_and_other_exceptions_lift_prohibition :
    explicitConsentData.anyException.established ∧
    explicitConsentData.specialProhibited.established false ∧
    ({ explicitConsentData with consentLiftsProhibition := .no } : SpecialFacts).specialProhibited.established ∧
    employmentData.anyException.established ∧
    vitalInterestsData.anyException.established ∧
    ({ healthDataNoException with nonprofitBodyGuarantees := .yes } : SpecialFacts).anyException.established ∧
    ({ healthDataNoException with manifestlyPublic := .yes } : SpecialFacts).anyException.established ∧
    ({ healthDataNoException with legalClaimsNecessary := .yes } : SpecialFacts).anyException.established ∧
    ({ healthDataNoException with substantialPublicInterest := .yes } : SpecialFacts).anyException.established ∧
    ({ healthDataNoException with publicHealthInterest := .yes } : SpecialFacts).anyException.established ∧
    ({ healthDataNoException with archivingResearchPurposes := .yes } : SpecialFacts).anyException.established := by
  decide

theorem health_profession_requires_professional_secrecy :
    healthProfessionData.specialLawfulByHealthProfession.established ∧
    healthProfessionData.anyException.established ∧
    healthProfessionData.specialProhibited.established false ∧
    ({ healthProfessionData with professionalSecrecy := .no } : SpecialFacts).specialLawfulByHealthProfession.established false ∧
    ({ healthProfessionData with healthCarePurpose := .no } : SpecialFacts).specialLawfulByHealthProfession.established false := by
  decide

private def demoConsent (id description : String) (b : ConsentBundle) : PackageCase :=
  ⟨"dsgvo-consent-" ++ id, description, b.findings, none, [],
    ["Nachweisbarkeit, Abgrenzbarkeit, Freiwilligkeit und Einfachheit des Widerrufs sind Evidence-Eingaben; die Zeitpunkte sind Tick-Eingaben ohne Modellierung weiterer Rechtsfolgen des Widerrufs."]⟩

private def demoSpecial (id description : String) (s : SpecialFacts) : PackageCase :=
  ⟨"dsgvo-special-" ++ id, description, s.findings, none, [],
    ["Die Voraussetzungen jeder Ausnahme des Art. 9 Abs. 2 und das Berufsgeheimnis sind Evidence-Eingaben; nationale Zusatzbedingungen und die Erforderlichkeitsprüfung der einzelnen Ausnahmen sind nicht modelliert."]⟩

def cases : List PackageCase := [
  demoConsent "evidenced" "Nachweisbare, klar abgrenzbare Einwilligung ohne Kopplung an nicht erforderliche Daten." processingBeforeWithdrawal,
  demoConsent "processing-before-withdrawal" "Verarbeitung vor dem Widerruf; die frühere Verarbeitung bleibt rechtmäßig." processingBeforeWithdrawal,
  demoConsent "withdrawal-before-processing" "Widerruf vor der Verarbeitung; die Einwilligungsgrundlage ist entfallen." processingAfterWithdrawal,
  demoConsent "coupled-unnecessary" "Vertrag hängt von Einwilligung zu nicht erforderlicher Verarbeitung ab; Freiwilligkeit ist widerlegt." coupledService,
  demoConsent "no-withdrawal-yet" "Kein Widerruf; die Verarbeitung steht noch auf der Einwilligung." noWithdrawalYet,
  demoSpecial "prohibited-no-exception" "Gesundheitsdaten ohne Ausnahme nach Art. 9 Abs. 2." healthDataNoException,
  demoSpecial "explicit-consent-a" "Ausdrückliche Einwilligung, die das Verbot aufheben kann (Art. 9 Abs. 2 lit. a)." explicitConsentData,
  demoSpecial "employment-b" "Verarbeitung aus dem Arbeitsrecht erforderlich (Art. 9 Abs. 2 lit. b)." employmentData,
  demoSpecial "vital-interests-c" "Lebenswichtige Interessen einer einwilligungsunfähigen Person (Art. 9 Abs. 2 lit. c)." vitalInterestsData,
  demoSpecial "nonprofit-d" "Mitgliederdaten einer nicht gewinnorientierten Organisation mit Garantien (Art. 9 Abs. 2 lit. d)."
    { healthDataNoException with nonprofitBodyGuarantees := .yes },
  demoSpecial "manifestly-public-e" "Die betroffene Person hat die Daten offensichtlich öffentlich gemacht (Art. 9 Abs. 2 lit. e)."
    { healthDataNoException with manifestlyPublic := .yes },
  demoSpecial "legal-claims-f" "Verarbeitung zur Verteidigung von Rechtsansprüchen (Art. 9 Abs. 2 lit. f)."
    { healthDataNoException with legalClaimsNecessary := .yes },
  demoSpecial "public-interest-g" "Erhebliches öffentliches Interesse (Art. 9 Abs. 2 lit. g)."
    { healthDataNoException with substantialPublicInterest := .yes },
  demoSpecial "health-profession-h" "Behandlung durch Fachpersonal unter Berufsgeheimnis (Art. 9 Abs. 2 lit. h, Abs. 3)." healthProfessionData,
  demoSpecial "public-health-i" "Öffentliche Gesundheit (Art. 9 Abs. 2 lit. i)."
    { healthDataNoException with publicHealthInterest := .yes },
  demoSpecial "research-j" "Wissenschaftliche Forschung (Art. 9 Abs. 2 lit. j)."
    { healthDataNoException with archivingResearchPurposes := .yes }
]

end Examples

def package : Package :=
  ⟨"consent-special-categories",
   "Bedingungen der Einwilligung (Art. 7) und Verarbeitung besonderer Kategorien personenbezogener Daten (Art. 9) DSGVO",
   Examples.cases⟩

end GermanLegalLean.DSGVO.ConsentAndSpecialCategories
