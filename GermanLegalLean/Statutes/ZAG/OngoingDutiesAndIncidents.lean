import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZAG.OngoingDutiesAndIncidents

open BGB (Branch Package PackageCase)

abbrev organisationSource := "zag.27.1.1.proper-business-organisation-required"
abbrev lossSource := "zag.28.1.1.loss-of-25-percent-of-own-funds-to-be-reported"
abbrev riskControlsSource := "zag.53.1.1.risk-mitigation-and-controls-to-be-established"
abbrev riskAssessmentSource := "zag.53.2.1.annual-risk-assessment-to-be-submitted"
abbrev seriousIncidentSource := "zag.54.1.1.serious-incident-to-be-reported-immediately"
abbrev strongAuthSource := "zag.55.1.1.strong-authentication-required-for-triggering-actions"
abbrev onlineAccessSource := "zag.55.1.1.online-access-to-payment-account"
abbrev dynamicLinkingSource := "zag.55.2.1.dynamic-linking-to-amount-and-payee"

structure Facts where
  institution : String
  properOrganisationEstablished : Evidence := .unknown
  lossPercentOfOwnFunds : Nat := 0
  lossEstablished : Evidence := .unknown
  riskControlsEstablished : Evidence := .unknown
  monthsSinceRiskAssessment : Nat := 0
  riskAssessmentSubmitted : Evidence := .unknown
  seriousIncidentOccurred : Evidence := .unknown
  strongAuthTriggerEstablished : Evidence := .unknown
  remotePaymentEstablished : Evidence := .unknown
  dynamicLinkingApplied : Evidence := .unknown
  deriving Repr

/-- Verlust in Höhe von mindestens 25 Prozent der Eigenmittel. -/
def Facts.lossReportable (f : Facts) : Bool := 25 ≤ f.lossPercentOfOwnFunds

/-- Jährliche Bewertung: höchstens zwölf Monate seit der letzten Bewertung. -/
def Facts.assessmentTimely (f : Facts) : Bool := f.monthsSinceRiskAssessment ≤ 12

def Facts.properBusinessOrganisation (f : Facts) : Guard := .all [
  .fact "Eine ordnungsgemäße Geschäftsorganisation ist festgestellt"
    f.properOrganisationEstablished [organisationSource]]

def Facts.lossReportDuty (f : Facts) : Guard := .all [
  .fact "Ein Verlust des Instituts ist festgestellt" f.lossEstablished [lossSource],
  .check "Der Verlust beträgt mindestens 25 Prozent der Eigenmittel" f.lossReportable]

def Facts.riskMitigationControls (f : Facts) : Guard := .all [
  .fact "Angemessene Risikominderungsmaßnahmen und Kontrollmechanismen sind eingerichtet, werden aufrechterhalten und angewandt"
    f.riskControlsEstablished [riskControlsSource]]

def Facts.annualRiskAssessment (f : Facts) : Guard := .all [
  .fact "Eine aktuelle und umfassende Bewertung der operationellen und sicherheitsrelevanten Risiken wurde übermittelt"
    f.riskAssessmentSubmitted [riskAssessmentSource],
  .check "Seit der letzten Bewertung sind höchstens zwölf Monate vergangen" f.assessmentTimely]

def Facts.seriousIncidentReport (f : Facts) : Guard := .all [
  .fact "Ein schwerwiegender Betriebs- oder Sicherheitsvorfall ist eingetreten"
    f.seriousIncidentOccurred [seriousIncidentSource]]

def Facts.strongAuthenticationDuty (f : Facts) : Guard := .all [
  .fact "Ein Auslösetatbestand für die starke Kundenauthentifizierung ist festgestellt"
    f.strongAuthTriggerEstablished [strongAuthSource, onlineAccessSource]]

def Facts.dynamicLinking (f : Facts) : Guard := .all [
  .fact "Es liegt ein elektronischer Fernzahlungsvorgang vor"
    f.remotePaymentEstablished [dynamicLinkingSource],
  .fact "Die Elemente verknüpfen den Zahlungsvorgang dynamisch mit einem bestimmten Betrag und einem bestimmten Zahlungsempfänger"
    f.dynamicLinkingApplied [dynamicLinkingSource]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"zag-27-proper-business-organisation", [organisationSource], f.institution,
     "Das Institut muss über eine ordnungsgemäße Geschäftsorganisation verfügen", f.properBusinessOrganisation, none⟩,
   ⟨"zag-28-loss-report", [lossSource], f.institution,
     s!"Unverzüglich anzuzeigen: Verlust von {f.lossPercentOfOwnFunds} Prozent der Eigenmittel", f.lossReportDuty, none⟩,
   ⟨"zag-53-risk-mitigation-controls", [riskControlsSource], f.institution,
     "Angemessene Risikominderungsmaßnahmen und Kontrollmechanismen sind einzurichten, aufrechtzuerhalten und anzuwenden", f.riskMitigationControls, none⟩,
   ⟨"zag-53-annual-risk-assessment", [riskAssessmentSource], f.institution,
     s!"Jährliche Bewertung der operationellen und sicherheitsrelevanten Risiken übermittelt; {f.monthsSinceRiskAssessment} Monate seit der letzten Bewertung", f.annualRiskAssessment, none⟩,
   ⟨"zag-54-serious-incident-report", [seriousIncidentSource], f.institution,
     "Die Bundesanstalt ist unverzüglich über einen schwerwiegenden Betriebs- oder Sicherheitsvorfall zu unterrichten", f.seriousIncidentReport, none⟩,
   ⟨"zag-55-strong-authentication-duty", [strongAuthSource, onlineAccessSource], f.institution,
     "Starke Kundenauthentifizierung ist zu verlangen", f.strongAuthenticationDuty, none⟩,
   ⟨"zag-55-dynamic-linking", [dynamicLinkingSource], f.institution,
     "Starke Kundenauthentifizierung mit dynamischer Verknüpfung mit einem bestimmten Betrag und einem bestimmten Zahlungsempfänger", f.dynamicLinking, none⟩]

namespace Examples

def base : Facts := ⟨"Beispiel GmbH", .unknown, 0, .unknown, .unknown, 0, .unknown, .unknown, .unknown, .unknown, .unknown⟩

theorem proper_business_organisation_if_established :
    ({ base with properOrganisationEstablished := .yes } : Facts).properBusinessOrganisation.established = true ∧
    base.properBusinessOrganisation.established = false ∧
    ({ base with properOrganisationEstablished := .no } : Facts).properBusinessOrganisation.established false = true := by
  decide

theorem loss_of_25_percent_of_own_funds_reportable :
    ({ base with lossEstablished := .yes, lossPercentOfOwnFunds := 25 } : Facts).lossReportDuty.established = true ∧
    ({ base with lossEstablished := .yes, lossPercentOfOwnFunds := 40 } : Facts).lossReportable = true ∧
    ({ base with lossEstablished := .yes, lossPercentOfOwnFunds := 24 } : Facts).lossReportDuty.established = false ∧
    ({ base with lossPercentOfOwnFunds := 24 } : Facts).lossReportable = false ∧
    ({ base with lossEstablished := .yes, lossPercentOfOwnFunds := 24 } : Facts).lossReportDuty.established false = true ∧
    ({ base with lossPercentOfOwnFunds := 25 } : Facts).lossReportDuty.established = false := by
  decide

theorem risk_mitigation_controls_if_established :
    ({ base with riskControlsEstablished := .yes } : Facts).riskMitigationControls.established = true ∧
    base.riskMitigationControls.established = false ∧
    ({ base with riskControlsEstablished := .no } : Facts).riskMitigationControls.established false = true := by
  decide

theorem annual_risk_assessment_within_twelve_months :
    ({ base with riskAssessmentSubmitted := .yes, monthsSinceRiskAssessment := 12 } : Facts).annualRiskAssessment.established = true ∧
    ({ base with monthsSinceRiskAssessment := 12 } : Facts).assessmentTimely = true ∧
    ({ base with riskAssessmentSubmitted := .yes, monthsSinceRiskAssessment := 13 } : Facts).annualRiskAssessment.established = false ∧
    ({ base with monthsSinceRiskAssessment := 13 } : Facts).assessmentTimely = false ∧
    ({ base with riskAssessmentSubmitted := .yes, monthsSinceRiskAssessment := 13 } : Facts).annualRiskAssessment.established false = true ∧
    ({ base with monthsSinceRiskAssessment := 12 } : Facts).annualRiskAssessment.established = false := by
  decide

theorem serious_incident_report_if_occurred :
    ({ base with seriousIncidentOccurred := .yes } : Facts).seriousIncidentReport.established = true ∧
    base.seriousIncidentReport.established = false ∧
    ({ base with seriousIncidentOccurred := .no } : Facts).seriousIncidentReport.established false = true := by
  decide

theorem strong_authentication_required_if_trigger_established :
    ({ base with strongAuthTriggerEstablished := .yes } : Facts).strongAuthenticationDuty.established = true ∧
    base.strongAuthenticationDuty.established = false ∧
    ({ base with strongAuthTriggerEstablished := .no } : Facts).strongAuthenticationDuty.established false = true := by
  decide

theorem dynamic_linking_for_remote_payment :
    ({ base with remotePaymentEstablished := .yes, dynamicLinkingApplied := .yes } : Facts).dynamicLinking.established = true ∧
    ({ base with remotePaymentEstablished := .yes } : Facts).dynamicLinking.established = false ∧
    ({ base with dynamicLinkingApplied := .yes } : Facts).dynamicLinking.established = false ∧
    base.dynamicLinking.established = false ∧
    ({ base with remotePaymentEstablished := .no, dynamicLinkingApplied := .yes } : Facts).dynamicLinking.established false = true := by
  decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"zag-" ++ id, description, f.findings, none, [],
    ["Die Geschäftsorganisation, die Verlusthöhe, die Risikobewertung, der Vorfall und die Authentifizierungsvorgänge sind wie beschrieben festgestellt."]⟩

def cases : List PackageCase := [
  demo "27-proper-business-organisation" "Eine ordnungsgemäße Geschäftsorganisation ist festgestellt."
    { base with properOrganisationEstablished := .yes },
  demo "27-proper-business-organisation-not-established" "Ob eine ordnungsgemäße Geschäftsorganisation besteht, ist nicht festgestellt."
    base,
  demo "28-loss-25-percent" "Ein Verlust von 25 Prozent der Eigenmittel ist festgestellt."
    { base with lossEstablished := .yes, lossPercentOfOwnFunds := 25 },
  demo "28-loss-24-percent" "Ein Verlust von 24 Prozent der Eigenmittel ist festgestellt."
    { base with lossEstablished := .yes, lossPercentOfOwnFunds := 24 },
  demo "53-risk-mitigation-controls" "Angemessene Risikominderungsmaßnahmen und Kontrollmechanismen sind eingerichtet, werden aufrechterhalten und angewandt."
    { base with riskControlsEstablished := .yes },
  demo "53-risk-mitigation-controls-not-established" "Ob Risikominderungsmaßnahmen und Kontrollmechanismen eingerichtet sind, ist nicht festgestellt."
    base,
  demo "53-annual-risk-assessment-12-months" "Die jährliche Risikobewertung ist übermittelt; zwölf Monate sind seit der letzten Bewertung vergangen."
    { base with riskAssessmentSubmitted := .yes, monthsSinceRiskAssessment := 12 },
  demo "53-annual-risk-assessment-13-months" "Die jährliche Risikobewertung ist übermittelt; dreizehn Monate sind seit der letzten Bewertung vergangen."
    { base with riskAssessmentSubmitted := .yes, monthsSinceRiskAssessment := 13 },
  demo "54-serious-incident" "Ein schwerwiegender Betriebs- oder Sicherheitsvorfall ist eingetreten."
    { base with seriousIncidentOccurred := .yes },
  demo "54-serious-incident-not-established" "Ob ein schwerwiegender Betriebs- oder Sicherheitsvorfall eingetreten ist, ist nicht festgestellt."
    base,
  demo "55-strong-authentication-required" "Ein Auslösetatbestand für die starke Kundenauthentifizierung ist festgestellt."
    { base with strongAuthTriggerEstablished := .yes },
  demo "55-strong-authentication-not-established" "Ob ein Auslösetatbestand für die starke Kundenauthentifizierung vorliegt, ist nicht festgestellt."
    base,
  demo "55-dynamic-linking-remote-payment" "Ein elektronischer Fernzahlungsvorgang liegt vor und die Elemente verknüpfen ihn dynamisch mit einem bestimmten Betrag und einem bestimmten Zahlungsempfänger."
    { base with remotePaymentEstablished := .yes, dynamicLinkingApplied := .yes },
  demo "55-dynamic-linking-not-established" "Ein elektronischer Fernzahlungsvorgang liegt vor; ob die dynamische Verknüpfung angewandt wird, ist nicht festgestellt."
    { base with remotePaymentEstablished := .yes }
]

end Examples

def package : Package := ⟨"ongoing-duties-and-incidents","Laufende Pflichten und Vorfallmeldungen nach §§ 27, 28, 53, 54, 55 ZAG",Examples.cases⟩

end GermanLegalLean.ZAG.OngoingDutiesAndIncidents
