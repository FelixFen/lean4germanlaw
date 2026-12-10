import GermanLegalLean.Statutes.HGB.SilentPartnershipTermination
import GermanLegalLean.Statutes.HGB.SilentPartnershipCases

namespace GermanLegalLean.HGB.SilentPartnershipTermination
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)
open SilentPartnership (Participation)

def participation : Participation := SilentPartnership.Examples.participation
def notice : Notice :=
  ⟨participation,participation.partner,.occurred ⟨date("2026-06-30"),0⟩,.yes,.yes,.yes⟩
def ownerNotice : Notice := { notice with actor := participation.operation.business.operator }
def lateNotice : Notice := { notice with delivered := .occurred ⟨date("2026-07-01"),0⟩ }
def lateFiscalYearNotice : Notice := { notice with delivered := .occurred ⟨date("2026-07-02"),0⟩ }
def unrelatedPerson : Notice := { notice with actor := "Teilhaber C" }
def misdirected : Notice := { notice with deliveredToRequiredRecipient := .no }
def noDelivery : Notice := { notice with delivered := .absent }
def receivedOpen : Notice := { notice with delivered := .unknown }
def prescribedEnd : FiscalEnd := ⟨date("2026-12-31"),.yes⟩
def fiscalNotCalendar : FiscalEnd := ⟨date("2026-09-30"),.yes⟩
def wrongFiscalEnd : FiscalEnd := ⟨date("2026-12-31"),.no⟩
def bound : Moment := ⟨date("2026-12-01"),0⟩
def fixedTerm : Duration := .fixed bound
def expiredTerm : Duration := .fixed ⟨date("2026-04-04"),0⟩
def timelyNonCalendar : Notice := { notice with delivered := .occurred ⟨date("2026-03-31"),0⟩ }
def afterFiscalEnd : Participation :=
  { participation with operation := { participation.operation with atTime := ⟨date("2027-01-01"),0⟩ } }
def pastEndNotice : Notice := { notice with participation := afterFiscalEnd }

def grossBreach : ImportantGround := .culpableBreach .yes .yes
def simpleNegligence : ImportantGround := .culpableBreach .yes .no
def impossibleDuty : ImportantGround := .impossiblePerformance .yes .yes
def otherImportant : ImportantGround := .other .yes .yes
def otherImportantNotImmediate : ImportantGround := .other .yes .no
def groundsOpen : ImportantGround := .impossiblePerformance .yes .unknown
def timelyForAge : Notice := { notice with delivered := .occurred ⟨date("2026-04-15"),0⟩ }
def ageFacts : ComingOfAge :=
  ⟨.occurred ⟨date("2026-01-10"),0⟩,.occurred ⟨date("2026-02-02"),0⟩,.no,.no,.yes,some "Berlin"⟩
def earlyKnowledge : ComingOfAge :=
  { ageFacts with membershipKnownOrShouldHaveBeenKnown := .occurred ⟨date("2025-11-15"),0⟩ }
def authorisedMinor : ComingOfAge := { ageFacts with authorisedUnderBgb112ForSubject := .yes }
def personalNeeds : ComingOfAge := { ageFacts with solePurposePersonalNeeds := .yes }
def birthFactsOpen : ComingOfAge := { ageFacts with majorityReached := .unknown }
def weekendAgeNotice : Notice := { notice with delivered := .occurred ⟨date("2026-05-04"),0⟩ }
def holidays : BGB.Deadlines.Holidays :=
  [⟨date("2026-05-04"),"Berlin",.no⟩]
def improper : ImproperTiming := ⟨.yes,.yes,.no,.yes⟩
def justifiedTiming : ImproperTiming := { improper with importantReasonForTiming := .yes }
def noHarm : ImproperTiming := { improper with consequentDamage := .no }

def privateNotice : Notice := { notice with actor := "Privatgläubiger C" }
def creditor : CreditorEnforcement :=
  ⟨participation.partner,.yes,.occurred ⟨date("2025-11-10"),0⟩,.occurred ⟨date("2026-05-10"),0⟩,.yes,.yes⟩
def provisionalTitle : CreditorEnforcement := { creditor with titleMoreThanProvisionallyEnforceable := .no }
def outsideSixMonths : CreditorEnforcement :=
  { creditor with unsuccessfulMovablesEnforcement := .occurred ⟨date("2025-11-09"),0⟩ }
def merelyPersonalDebtOfOwner : CreditorEnforcement :=
  { creditor with debtor := participation.operation.business.operator }
def attachmentLater : CreditorEnforcement :=
  { creditor with effectiveAttachmentForEnforceableTitle := .occurred ⟨date("2026-07-01"),0⟩ }
def noRelevantAttachment : CreditorEnforcement := { creditor with attachmentCoversThisInterest := .no }
def enforcementOpen : CreditorEnforcement := { creditor with unsuccessfulMovablesEnforcement := .disputed }

def death : DeathReview :=
  ⟨participation,participation.partner,.occurred ⟨date("2026-07-07"),0⟩,.yes,.no⟩
def deathOfOwner : DeathReview := { death with deceased := participation.operation.business.operator }
def deathClause : DeathReview := { death with effectiveDissolutionClause := .yes }
def disputedDeathClause : DeathReview := { death with effectiveDissolutionClause := .disputed }
def noDeath : DeathReview := { death with died := .absent }
def alreadyEnded : DeathReview := { death with inForceAtDeath := .no }

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem ordinary_notice_requires_partner_indefinite_term_receipt_and_six_months :
    (notice.ordinaryTermination .indefinite prescribedEnd .yes).established ∧
    (ownerNotice.ordinaryTermination .indefinite prescribedEnd .yes).established ∧
    (lateNotice.ordinaryTermination .indefinite prescribedEnd .yes).established false ∧
    (notice.ordinaryTermination fixedTerm prescribedEnd .yes).established false ∧
    (notice.ordinaryTermination .forLife prescribedEnd .yes).established false ∧
    (notice.ordinaryTermination .indefinite wrongFiscalEnd .yes).established false ∧
    (unrelatedPerson.ordinaryTermination .indefinite prescribedEnd .yes).established false ∧
    (misdirected.ordinaryTermination .indefinite prescribedEnd .yes).established false ∧
    (noDelivery.ordinaryTermination .indefinite prescribedEnd .yes).established false ∧
    !((receivedOpen.ordinaryTermination .indefinite prescribedEnd .yes).established ||
      (receivedOpen.ordinaryTermination .indefinite prescribedEnd .yes).established false) := by decide

theorem fiscal_end_can_differ_from_calendar_and_must_elapse_for_dissolution :
    (timelyNonCalendar.ordinaryTermination .indefinite fiscalNotCalendar .yes).established ∧
    (lateFiscalYearNotice.ordinaryTermination .indefinite fiscalNotCalendar .yes).established false ∧
    (notice.ordinaryDissolution .indefinite prescribedEnd .yes).established false ∧
    (pastEndNotice.ordinaryDissolution .indefinite prescribedEnd .yes).established := by decide

theorem essential_culpable_breach_or_impossibility_allows_immediate_termination :
    (notice.immediateForImportantGround fixedTerm grossBreach).established ∧
    (notice.immediateForImportantGround .indefinite impossibleDuty).established ∧
    (notice.immediateForImportantGround .forLife otherImportant).established ∧
    (notice.immediateForImportantGround fixedTerm simpleNegligence).established false ∧
    (notice.immediateForImportantGround expiredTerm grossBreach).established false ∧
    (notice.forImportantGround fixedTerm otherImportantNotImmediate).established ∧
    (notice.immediateForImportantGround fixedTerm otherImportantNotImmediate).established false ∧
    !((notice.forImportantGround fixedTerm groundsOpen).established ||
      (notice.forImportantGround fixedTerm groundsOpen).established false) := by decide

theorem maturity_notice_uses_knowledge_window_exceptions_and_workday_rule :
    (timelyForAge.whenComingOfAge ageFacts holidays).established ∧
    (timelyForAge.whenComingOfAge authorisedMinor holidays).established false ∧
    (timelyForAge.whenComingOfAge personalNeeds holidays).established false ∧
    (timelyForAge.whenComingOfAge earlyKnowledge [⟨date("2026-04-10"),"Berlin",.no⟩]).established false ∧
    (weekendAgeNotice.whenComingOfAge ageFacts holidays).established ∧
    !((weekendAgeNotice.whenComingOfAge ageFacts).established ||
      (weekendAgeNotice.whenComingOfAge ageFacts).established false) ∧
    !((timelyForAge.whenComingOfAge birthFactsOpen).established ||
      (timelyForAge.whenComingOfAge birthFactsOpen).established false) := by decide

theorem untimely_notice_damages_and_mandatory_rights_are_separate_consequences :
    (notice.damagesForImproperTiming improper).established ∧
    (notice.damagesForImproperTiming justifiedTiming).established false ∧
    (notice.damagesForImproperTiming noHarm).established false ∧
    (notice.restrictionIneffective .importantGround .yes).established ∧
    (notice.restrictionIneffective .comingOfAge .yes).established ∧
    (notice.restrictionIneffective .ordinary .yes).established false := by decide

theorem creditor_notification_requires_recent_failed_enforcement_and_durable_attachment :
    (privateNotice.creditorTermination creditor prescribedEnd).established ∧
    (privateNotice.creditorTermination provisionalTitle prescribedEnd).established false ∧
    (privateNotice.creditorTermination outsideSixMonths prescribedEnd).established false ∧
    (privateNotice.creditorTermination merelyPersonalDebtOfOwner prescribedEnd).established false ∧
    (privateNotice.creditorTermination attachmentLater prescribedEnd).established false ∧
    (privateNotice.creditorTermination noRelevantAttachment prescribedEnd).established false ∧
    (privateNotice.creditorDissolution creditor prescribedEnd).established false ∧
    !((privateNotice.creditorTermination enforcementOpen prescribedEnd).established ||
      (privateNotice.creditorTermination enforcementOpen prescribedEnd).established false) := by decide

theorem death_of_silent_partner_alone_does_not_dissolve_existing_partnership :
    death.noDissolutionByDeath.established ∧ deathOfOwner.noDissolutionByDeath.established false ∧
    deathClause.noDissolutionByDeath.established false ∧ noDeath.noDissolutionByDeath.established false ∧
    alreadyEnded.noDissolutionByDeath.established false ∧
    !(disputedDeathClause.noDissolutionByDeath.established ||
      disputedDeathClause.noDissolutionByDeath.established false) := by decide

private def row (id details : String) (n : Notice := notice) (duration : Duration := .indefinite)
    (target : FiscalEnd := prescribedEnd) (ground : ImportantGround := .none) (m : ComingOfAge := ageFacts)
    (t : ImproperTiming := justifiedTiming) (c : CreditorEnforcement := creditor) (d : DeathReview := death)
    (restricted : RestrictedTermination := .ordinary) (defectiveClause : Evidence := .no)
    (calendar : BGB.Deadlines.Holidays := holidays) : BGB.PackageCase :=
  let check := n.participation.assessment
  ⟨"hgb-silent-partnership-termination-" ++ id,details,[
    check.finding memberSource [memberSource] "Die Kündigung eines Gesellschafters ist für die stille Gesellschaft statthaft"
      (.any [n.ordinaryTermination duration target .yes, n.forImportantGround duration ground, n.whenComingOfAge m calendar]),
    check.finding "ordinary-notice" [memberSource] "Die ordentliche Kündigung hält die gesetzlichen Voraussetzungen zum Geschäftsjahresende ein"
      (n.ordinaryTermination duration target .yes),
    check.finding "ordinary-dissolution" [memberSource] "Die stille Gesellschaft ist durch die ordentliche Kündigung zum Geschäftsjahresende aufgelöst"
      (n.ordinaryDissolution duration target .yes),
    check.finding "immediate-notice" [memberSource] "Die Kündigung ist ohne Einhaltung einer Frist aus wichtigem Grund zulässig"
      (n.immediateForImportantGround duration ground),
    check.finding "adult-notice" [memberSource] "Der volljährig gewordene Gesellschafter kann entsprechend § 132 Abs. 4 HGB kündigen"
      (n.whenComingOfAge m calendar),
    check.finding "untimely-damages" [memberSource] "Der Kündigende schuldet Ersatz des durch die Kündigung zur Unzeit entstandenen Schadens"
      (n.damagesForImproperTiming t),
    check.finding "ineffective-restriction" [memberSource] "Die gesellschaftsvertragliche Beschränkung des besonderen Kündigungsrechts ist unwirksam"
      (n.restrictionIneffective restricted defectiveClause),
    check.finding creditorSource [creditorSource] "Der Privatgläubiger des stillen Gesellschafters kann unter den gesetzlichen Voraussetzungen kündigen"
      (n.creditorTermination c target),
    check.finding "creditor-dissolution" [creditorSource] "Die stille Gesellschaft ist durch die Kündigung des Privatgläubigers zum Geschäftsjahresende aufgelöst"
      (n.creditorDissolution c target),
    d.participation.assessment.finding deathSource [deathSource] "Der Tod des stillen Gesellschafters löst die Gesellschaft nicht auf"
      d.noDissolutionByDeath],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ordinary-partner-notice" "Der stille Gesellschafter kündigt die auf unbestimmte Zeit eingegangene Gesellschaft rechtzeitig.",
  row "ordinary-owner-notice" "Die Inhaberin des Handelsgeschäfts kündigt rechtzeitig und zum Ende des Geschäftsjahres." ownerNotice,
  row "notice-too-late" "Nach dem Zugang verbleiben weniger als sechs Monate bis zum Geschäftsjahresende." lateNotice,
  row "fixed-term" "Ein Gesellschafter versucht, die befristete Gesellschaft ohne besonderen Kündigungsgrund zu kündigen." (duration := fixedTerm),
  row "for-life" "Eine auf Lebenszeit eingegangene Gesellschaft soll allein auf Grundlage der ordentlichen Regelung gekündigt werden." (duration := .forLife),
  row "wrong-recipient" "Die Erklärung geht bei einer nicht empfangsberechtigten Person ein." misdirected,
  row "no-delivery" "Die Erklärung wurde abgesandt, ist aber nicht zugegangen." noDelivery,
  row "delivery-open" "Ob die Erklärung rechtzeitig zugegangen ist, bleibt offen." receivedOpen,
  row "non-calendar-fiscal-year" "Das vereinbarte Geschäftsjahr endet am 30. September. Der Zugang erfolgte am 31. März."
    timelyNonCalendar (target := fiscalNotCalendar),
  row "wrong-year-end" "Der genannte Kalendertag ist nicht das maßgebliche Geschäftsjahresende." (target := wrongFiscalEnd),
  row "fiscal-year-elapsed" "Die wirksame Kündigung hat die stille Gesellschaft zum bereits abgelaufenen Geschäftsjahresende aufgelöst." pastEndNotice,
  row "gross-breach" "Ein anderer Gesellschafter verletzt eine wesentliche Vertragspflicht grob fahrlässig." (duration := fixedTerm) (ground := grossBreach),
  row "simple-negligence" "Eine wesentliche Pflichtverletzung beruht ausschließlich auf einfacher Fahrlässigkeit. Ein weiterer Grund fehlt."
    (duration := fixedTerm) (ground := simpleNegligence),
  row "impossible-duty" "Die Erfüllung einer wesentlichen gesellschaftsvertraglichen Pflicht des anderen Gesellschafters ist unmöglich."
    (ground := impossibleDuty),
  row "important-ground-open" "Ob die Erfüllung der wesentlichen Verpflichtung unmöglich geworden ist, steht noch nicht fest."
    (duration := fixedTerm) (ground := groundsOpen),
  row "coming-of-age" "Der volljährig gewordene Gesellschafter kündigt nach Kenntnis seiner Stellung innerhalb der Dreimonatsfrist." timelyForAge,
  row "coming-of-age-extended" "Die Frist endet rechnerisch an einem Samstag. Die Erklärung geht am folgenden maßgeblichen Werktag ein." weekendAgeNotice,
  row "minor-authorisation" "Der Gesellschafter war hinsichtlich des Gegenstands der Gesellschaft zur selbständigen Betätigung ermächtigt."
    timelyForAge (m := authorisedMinor),
  row "maturity-open" "Das Datum des Eintritts der Volljährigkeit ist nicht festgestellt." timelyForAge (duration := fixedTerm) (m := birthFactsOpen),
  row "untimely-damages" "Die wirksame Kündigung erfolgt ohne Rechtfertigung zur Unzeit und verursacht einen Schaden." (t := improper),
  row "no-untimely-damages" "Eine unzeitige Kündigung verursacht keinen Schaden." (t := noHarm),
  row "contractual-restriction" "Der Gesellschaftsvertrag schließt das Recht auf Kündigung aus wichtigem Grund aus."
    (restricted := .importantGround) (defectiveClause := .yes),
  row "qualified-creditor" "Der Privatgläubiger kündigt rechtzeitig nach der erfolglosen Vollstreckung und Pfändung auf dauerhafter Titelgrundlage." privateNotice,
  row "provisional-title" "Die Pfändung beruht auf einem nur vorläufig vollstreckbaren Titel." privateNotice (c := provisionalTitle),
  row "enforcement-too-old" "Zwischen erfolglosem Vollstreckungsversuch und maßgeblicher Pfändung liegen mehr als sechs Monate."
    privateNotice (c := outsideSixMonths),
  row "debt-of-owner" "Der Privatgläubiger ist nur Gläubiger der Geschäftsinhaberin." privateNotice (c := merelyPersonalDebtOfOwner),
  row "pending-attachment" "Die Pfändung lag bei Zugang der Kündigung noch nicht auf hinreichender Grundlage vor." privateNotice (c := attachmentLater),
  row "enforcement-disputed" "Die erfolglose Mobiliarvollstreckung ist streitig." privateNotice (c := enforcementOpen),
  row "death-of-silent-partner" "Der stille Gesellschafter verstirbt bei bestehender Gesellschaft ohne wirksame Auflösungsklausel.",
  row "death-of-business-owner" "Verstorben ist die Inhaberin des Handelsgeschäfts." (d := deathOfOwner),
  row "death-with-clause" "Eine wirksame Vertragsklausel ordnet die Auflösung für den Tod des stillen Gesellschafters an." (d := deathClause),
  row "death-clause-open" "Ob die Klausel die Auflösung für diesen Todesfall wirksam vorsieht, ist streitig." (d := disputedDeathClause)
]

end Examples

def package : BGB.Package :=
  ⟨"silent-partnership-termination","Kündigung und Tod des stillen Gesellschafters nach § 234 HGB",Examples.cases⟩

end GermanLegalLean.HGB.SilentPartnershipTermination
