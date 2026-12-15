import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BDSG.CreditScoringAutomated

open BGB (Branch Package PackageCase)

abbrev lenderSupervisionSource := "bdsg.30.2.1.lender-supervision-gdpr-guarantee"
abbrev consumerNoticeSource := "bdsg.30.3.2.consumer-notice-within-thirty-days"
abbrev automatedCreditSource := "bdsg.30.6.1.automated-credit-check-human-intervention"
abbrev lenderInformSource := "bdsg.30.6.3.lender-must-inform-about-rights"
abbrev insuranceGrantedSource := "bdsg.37.1.1.insurance-request-granted"
abbrev insuranceFeeRulesSource := "bdsg.37.1.1.insurance-binding-fee-rules-safeguards"
abbrev scoringScopeSource := "bdsg.37a.1.1.scoring-probability-values-scope"
abbrev scoringDataSource := "bdsg.37a.2.1.scoring-data-categories-and-minors"
abbrev scoringClaimSource := "bdsg.37a.3.1.scoring-claim-reminders-and-not-undisputed"
abbrev scoringContestSource := "bdsg.37a.5.1.scoring-contest-position-human-decision"

structure CreditScoring where
  person : String
  lenderSupervised : Evidence := .unknown
  lenderGdprGuarantee : Evidence := .unknown
  arrearsEntered : Bool := false
  daysSinceEntry : Nat := 0
  consumerInformed : Bool := false
  automatedCreditCheck : Bool := false
  explanationsGiven : Bool := false
  borrowerPositionPossible : Bool := false
  reviewProvided : Bool := false
  lenderInformedAboutRights : Bool := false
  insuranceServiceDecision : Bool := false
  requestGranted : Bool := false
  bindingFeeRulesForTreatment : Bool := false
  interventionMeasure : Bool := false
  positionMeasure : Bool := false
  contestMeasure : Bool := false
  informedAtNotification : Bool := false
  futureConductContractPurpose : Bool := false
  paymentCapacityPurpose : Bool := false
  specialCategoriesUsed : Bool := false
  ageSexNameUsed : Bool := false
  socialNetworkUsed : Bool := false
  bankFlowUsed : Bool := false
  addressUsed : Bool := false
  minor : Bool := false
  scientificallySignificant : Evidence := .unknown
  usedForOtherPurposes : Bool := false
  reminderCount : Nat := 0
  daysSinceFirstReminder : Nat := 0
  informedAboutConsideration : Bool := false
  claimDisputed : Bool := false
  contestRequested : Bool := false
  scoringPositionPresented : Bool := false
  humanDecisionProvided : Bool := false
  deriving Repr

/-- § 37a Abs. 3 Nr. 4: mindestens zweimal schriftlich gemahnt, erste Mahnung
    mindestens vier Wochen (28 Tage) zurück, zuvor über eine mögliche
    Berücksichtigung unterrichtet, Forderung nicht bestritten. -/
def scoringClaimOk (reminderCount daysSinceFirstReminder : Nat)
    (informedAboutConsideration claimDisputed : Bool) : Bool :=
  2 ≤ reminderCount && 28 ≤ daysSinceFirstReminder && informedAboutConsideration && !claimDisputed

def CreditScoring.claimOk (c : CreditScoring) : Bool :=
  scoringClaimOk c.reminderCount c.daysSinceFirstReminder c.informedAboutConsideration c.claimDisputed

/-- Keine verbotenen Datenkategorien (§ 37a Abs. 2 Nr. 1) und keine minderjährige
    Person (§ 37a Abs. 2 Nr. 2). -/
def CreditScoring.noForbiddenScoringData (c : CreditScoring) : Bool :=
  !c.specialCategoriesUsed && !c.ageSexNameUsed && !c.socialNetworkUsed &&
    !c.bankFlowUsed && !c.addressUsed && !c.minor

def CreditScoring.lenderDisclosureOk (c : CreditScoring) : Guard := .all [
  .fact "Der Darlehensgeber steht unter der Aufsicht der national jeweils finanzrechtlich zuständigen Behörde" c.lenderSupervised [lenderSupervisionSource],
  .fact "Der Darlehensgeber bietet die Gewähr dafür, dass er die Verordnung (EU) 2016/679 in vollem Umfang einhält" c.lenderGdprGuarantee [lenderSupervisionSource]]

def CreditScoring.noticeGuard (c : CreditScoring) : Guard := .all [
  .check "Rückstände bei der Darlehensrückzahlung sind in einer Datenbank eingetragen" c.arrearsEntered,
  .check "Verbraucher wurde über diese Eintragung unterrichtet" c.consumerInformed,
  .check "Verbraucher wurde innerhalb von 30 Tagen nach der Eintragung unterrichtet" (c.daysSinceEntry ≤ 30)]

def CreditScoring.automatedGuard (c : CreditScoring) : Guard := .all [
  .check "Die Kreditwürdigkeitsprüfung beinhaltet eine automatisierte Verarbeitung personenbezogener Daten" c.automatedCreditCheck,
  .check "Recht auf klare und verständliche Erläuterungen zur Kreditwürdigkeitsprüfung einschließlich Logik, Risiken, Bedeutung und Auswirkungen (Satz 2 Nr. 1)" c.explanationsGiven,
  .check "Recht auf Darlegung des eigenen Standpunkts des Darlehensnehmers (Satz 2 Nr. 2)" c.borrowerPositionPossible,
  .check "Recht auf Überprüfung der Kreditwürdigkeitsprüfung und der Entscheidung über die Darlehensgewährung durch den Darlehensgeber (Satz 2 Nr. 3)" c.reviewProvided]

def CreditScoring.lenderInformGuard (c : CreditScoring) : Guard := .all [
  .check "Die Kreditwürdigkeitsprüfung beinhaltete eine automatisierte Verarbeitung personenbezogener Daten" c.automatedCreditCheck,
  .check "Der Darlehensgeber muss den Darlehensnehmer nach Abschluss der automatisierten Verarbeitung über seine Rechte nach den Sätzen 1 und 2 unterrichten" c.lenderInformedAboutRights]

def CreditScoring.insuranceGrantedGuard (c : CreditScoring) : Guard := .all [
  .check "Die Entscheidung ergeht im Rahmen der Leistungserbringung nach einem Versicherungsvertrag" c.insuranceServiceDecision,
  .check "Dem Begehren der betroffenen Person wurde stattgegeben" c.requestGranted]

def CreditScoring.insuranceFeeRulesGuard (c : CreditScoring) : Guard := .all [
  .check "Die Entscheidung ergeht im Rahmen der Leistungserbringung nach einem Versicherungsvertrag" c.insuranceServiceDecision,
  .check "Die Entscheidung beruht auf der Anwendung verbindlicher Entgeltregelungen für Heilbehandlungen" c.bindingFeeRulesForTreatment,
  .check "Mindestmaßnahme: Erwirkung des Eingreifens einer Person seitens des Verantwortlichen" c.interventionMeasure,
  .check "Mindestmaßnahme: Darlegung des eigenen Standpunktes" c.positionMeasure,
  .check "Mindestmaßnahme: Anfechtung der Entscheidung" c.contestMeasure,
  .check "Information über diese Rechte spätestens zum Zeitpunkt der Mitteilung, aus der sich ergibt, dass dem Antrag nicht vollumfänglich stattgegeben wird" c.informedAtNotification]

def CreditScoring.scoringScopeGuard (c : CreditScoring) : Guard := .any [
  .check "Wahrscheinlichkeitswerte über ein bestimmtes zukünftiges Verhalten zum Zweck der Entscheidung über die Begründung, Durchführung oder Beendigung eines Vertragsverhältnisses" c.futureConductContractPurpose,
  .check "Wahrscheinlichkeitswerte über Zahlungsfähig- und -willigkeit durch Auskunfteien und unter Einbeziehung von Informationen über Forderungen" c.paymentCapacityPurpose]

def CreditScoring.scoringDataGuard (c : CreditScoring) : Guard := .all [
  .fact "Die genutzten personenbezogenen Daten sind unter Zugrundelegung eines wissenschaftlich anerkannten mathematisch-statistischen Verfahrens nachweisbar für die Berechnung der Wahrscheinlichkeit des bestimmten Verhaltens erheblich" c.scientificallySignificant [scoringDataSource],
  .check "Keine besonderen Kategorien personenbezogener Daten genutzt" !c.specialCategoriesUsed,
  .check "Alter, Geschlecht und Name der betroffenen Person nicht genutzt" !c.ageSexNameUsed,
  .check "Keine personenbezogenen Daten aus der Nutzung sozialer Netzwerke genutzt" !c.socialNetworkUsed,
  .check "Keine Informationen über Zahlungseingänge und -ausgänge auf und von Bankkonten genutzt" !c.bankFlowUsed,
  .check "Keine Anschriftendaten genutzt" !c.addressUsed,
  .check "Es wird keine minderjährige Person betroffen" !c.minor,
  .check "Die ermittelten Wahrscheinlichkeitswerte werden nicht für andere Zwecke verarbeitet" !c.usedForOtherPurposes]

def CreditScoring.claimGuard (c : CreditScoring) : Guard := .all [
  .check "Fall des § 37a Abs. 1 Nr. 2: Zahlungsfähig- und -willigkeit durch Auskunfteien unter Einbeziehung von Informationen über Forderungen" c.paymentCapacityPurpose,
  .check "Forderung berücksichtigungsfähig nur bei mindestens zweimaliger schriftlicher Mahnung nach Fälligkeit, erster Mahnung vor mindestens 28 Tagen, vorheriger Unterrichtung über mögliche Berücksichtigung und nicht bestrittener Forderung" (scoringClaimOk c.reminderCount c.daysSinceFirstReminder c.informedAboutConsideration c.claimDisputed)]

def CreditScoring.contestGuard (c : CreditScoring) : Guard := .all [
  .check "Die Entscheidung beruht auf Wahrscheinlichkeitswerten nach Absatz 1" (c.futureConductContractPurpose || c.paymentCapacityPurpose),
  .check "Recht auf Anfechtung der Entscheidung" c.contestRequested,
  .check "Recht auf Darlegung des eigenen Standpunkts" c.scoringPositionPresented,
  .check "Recht auf Entscheidung einer natürlichen Person" c.humanDecisionProvided]

def CreditScoring.findings (c : CreditScoring) : List (Branch String) :=
  [⟨"bdsg-scoring-30-lender-disclosure", [lenderSupervisionSource], c.person,
     "Eine Stelle darf nur Auskunftsverlangen von Darlehensgebern unter finanzrechtlicher Aufsicht mit DSGVO-Gewähr entsprechen", c.lenderDisclosureOk, none⟩,
   ⟨"bdsg-scoring-30-consumer-notice", [consumerNoticeSource], c.person,
     "Der Verbraucher ist über die Eintragung von Rückständen innerhalb von 30 Tagen nach der Eintragung zu unterrichten", c.noticeGuard, none⟩,
   ⟨"bdsg-scoring-30-automated-intervention", [automatedCreditSource], c.person,
     "Bei automatisierter Kreditwürdigkeitsprüfung: Recht auf Eingreifen einer Person einschließlich Erläuterungen, Darlegung des Standpunkts und Überprüfung", c.automatedGuard, none⟩,
   ⟨"bdsg-scoring-30-lender-inform", [lenderInformSource], c.person,
     "Der Darlehensgeber muss den Darlehensnehmer nach Abschluss der automatisierten Verarbeitung über seine Rechte nach Sätzen 1 und 2 unterrichten", c.lenderInformGuard, none⟩,
   ⟨"bdsg-scoring-37-insurance-granted", [insuranceGrantedSource], c.person,
     "Das Recht nach Art. 22 Abs. 1 DSGVO besteht bei einer Versicherungsentscheidung nicht, wenn dem Begehren stattgegeben wurde", c.insuranceGrantedGuard, none⟩,
   ⟨"bdsg-scoring-37-insurance-fee-rules", [insuranceFeeRulesSource], c.person,
     "Das Recht nach Art. 22 Abs. 1 DSGVO besteht bei verbindlichen Entgeltregelungen nicht, wenn Mindestmaßnahmen getroffen und spätestens bei der Mitteilung informiert wird", c.insuranceFeeRulesGuard, none⟩,
   ⟨"bdsg-scoring-37a-scope", [scoringScopeSource], c.person,
     "Wahrscheinlichkeitswerte über künftiges Vertragsverhalten oder über Zahlungsfähig- und -willigkeit", c.scoringScopeGuard, none⟩,
   ⟨"bdsg-scoring-37a-data", [scoringDataSource], c.person,
     "Wahrscheinlichkeitswerte nur ohne verbotene Datenkategorien, nicht für Minderjährige und nur mit nachweisbar erheblichen Daten", c.scoringDataGuard, none⟩,
   ⟨"bdsg-scoring-37a-claim", [scoringClaimSource], c.person,
     "Eine Forderung ist nur berücksichtigungsfähig bei mindestens zweimaliger Mahnung, erster Mahnung vor mindestens 28 Tagen, vorheriger Unterrichtung und fehlendem Bestreiten", c.claimGuard, none⟩,
   ⟨"bdsg-scoring-37a-contest", [scoringContestSource], c.person,
     "Recht auf Anfechtung, Darlegung des eigenen Standpunkts und Entscheidung einer natürlichen Person bei scoringbasierter Entscheidung", c.contestGuard, none⟩]

namespace Examples

def borrower : CreditScoring where
  person := "Mara Lehmann"
  lenderSupervised := .yes
  lenderGdprGuarantee := .yes
  arrearsEntered := true
  daysSinceEntry := 29
  consumerInformed := true
  automatedCreditCheck := true
  explanationsGiven := true
  borrowerPositionPossible := true
  reviewProvided := true
  lenderInformedAboutRights := true
  futureConductContractPurpose := false
  paymentCapacityPurpose := true
  scientificallySignificant := .yes
  informedAboutConsideration := true
  contestRequested := true
  scoringPositionPresented := true
  humanDecisionProvided := true
  reminderCount := 2
  daysSinceFirstReminder := 28

def insured : CreditScoring where
  person := "Jonas Keller"
  insuranceServiceDecision := true
  requestGranted := true
  bindingFeeRulesForTreatment := true
  interventionMeasure := true
  positionMeasure := true
  contestMeasure := true
  informedAtNotification := true

theorem lender_disclosure_requires_supervision_and_gdpr_guarantee :
    borrower.lenderDisclosureOk.established = true ∧
    ({ borrower with lenderSupervised := .unknown } : CreditScoring).lenderDisclosureOk.established = false ∧
    ({ borrower with lenderGdprGuarantee := .no } : CreditScoring).lenderDisclosureOk.established = false := by decide

theorem consumer_notice_within_thirty_days_boundary :
    borrower.noticeGuard.established = true ∧
    ({ borrower with daysSinceEntry := 30 } : CreditScoring).noticeGuard.established = true ∧
    ({ borrower with daysSinceEntry := 31 } : CreditScoring).noticeGuard.established = false := by decide

theorem automated_credit_intervention_and_lender_notice :
    borrower.automatedGuard.established = true ∧
    borrower.lenderInformGuard.established = true ∧
    ({ borrower with automatedCreditCheck := false } : CreditScoring).automatedGuard.established = false ∧
    ({ borrower with lenderInformedAboutRights := false } : CreditScoring).lenderInformGuard.established = false := by decide

theorem insurance_automated_decision_exceptions :
    insured.insuranceGrantedGuard.established = true ∧
    insured.insuranceFeeRulesGuard.established = true ∧
    ({ insured with requestGranted := false } : CreditScoring).insuranceGrantedGuard.established = false ∧
    ({ insured with informedAtNotification := false } : CreditScoring).insuranceFeeRulesGuard.established = false := by decide

theorem scoring_scope_and_contest_rights :
    borrower.scoringScopeGuard.established = true ∧
    borrower.contestGuard.established = true ∧
    ({ borrower with paymentCapacityPurpose := false, futureConductContractPurpose := false } : CreditScoring).scoringScopeGuard.established = false := by decide

theorem forbidden_category_blocks_scoring :
    borrower.scoringDataGuard.established = true ∧
    ({ borrower with specialCategoriesUsed := true } : CreditScoring).scoringDataGuard.established = false ∧
    ({ borrower with bankFlowUsed := true } : CreditScoring).scoringDataGuard.established = false ∧
    ({ borrower with addressUsed := true } : CreditScoring).scoringDataGuard.established = false ∧
    ({ borrower with ageSexNameUsed := true } : CreditScoring).scoringDataGuard.established = false ∧
    ({ borrower with socialNetworkUsed := true } : CreditScoring).scoringDataGuard.established = false := by decide

theorem minor_blocks_scoring :
    borrower.noForbiddenScoringData = true ∧
    ({ borrower with minor := true } : CreditScoring).noForbiddenScoringData = false ∧
    ({ borrower with minor := true } : CreditScoring).scoringDataGuard.established = false := by decide

theorem scoring_claim_two_reminders_twenty_eight_days_boundary :
    scoringClaimOk 2 28 true false = true ∧
    scoringClaimOk 1 28 true false = false ∧
    scoringClaimOk 2 27 true false = false ∧
    scoringClaimOk 2 28 true true = false ∧
    scoringClaimOk 2 28 false false = false ∧
    borrower.claimGuard.established = true ∧
    ({ borrower with reminderCount := 1 } : CreditScoring).claimGuard.established = false ∧
    ({ borrower with daysSinceFirstReminder := 27 } : CreditScoring).claimGuard.established = false ∧
    ({ borrower with claimDisputed := true } : CreditScoring).claimGuard.established = false := by decide

private def demo (id description : String) (c : CreditScoring) : PackageCase :=
  ⟨"bdsg-scoring-" ++ id, description, c.findings, none, [],
    ["Aufsicht, DSGVO-Gewähr, wissenschaftliche Erheblichkeit und die Zahlenwerte (Tage und Mahnungen) sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "30-lender-disclosure" "Darlehensgeber unter finanzrechtlicher Aufsicht und mit DSGVO-Gewähr." borrower,
  demo "30-consumer-notice-29-days" "Verbraucherin wird 29 Tage nach Eintragung über Rückstände unterrichtet." borrower,
  demo "30-consumer-notice-31-days" "Verbraucherin wird erst 31 Tage nach Eintragung unterrichtet." { borrower with daysSinceEntry := 31 },
  demo "30-automated-intervention" "Automatisierte Kreditwürdigkeitsprüfung mit Eingreifen einer Person, Erläuterungen, Standpunkt, Überprüfung und Unterrichtung über die Rechte." borrower,
  demo "37-insurance-granted" "Bei einer Versicherungsentscheidung wird dem Begehren stattgegeben." insured,
  demo "37-insurance-fee-rules" "Verbindliche Entgeltregelungen mit Mindestmaßnahmen und Information spätestens bei der Mitteilung." { insured with requestGranted := false },
  demo "37a-scoring-permissible" "Scoring ohne verbotene Datenkategorien, nicht für Minderjährige, mit erheblichen Daten; Forderung zweimal gemahnt, erste Mahnung vor 28 Tagen, nicht bestritten." borrower,
  demo "37a-scoring-forbidden-category" "Besondere Kategorien personenbezogener Daten werden für das Scoring genutzt." { borrower with specialCategoriesUsed := true },
  demo "37a-scoring-minor" "Die betroffene Person ist minderjährig." { borrower with minor := true },
  demo "37a-claim-early" "Die Forderung ist nur einmal gemahnt und die erste Mahnung liegt erst 27 Tage zurück." { borrower with reminderCount := 1, daysSinceFirstReminder := 27 }
]

end Examples

def package : Package := ⟨"credit-scoring-automated", "Verbraucherkredite, automatisierte Versicherungsentscheidungen und Scoring nach §§ 30, 37, 37a BDSG", Examples.cases⟩

end GermanLegalLean.BDSG.CreditScoringAutomated
