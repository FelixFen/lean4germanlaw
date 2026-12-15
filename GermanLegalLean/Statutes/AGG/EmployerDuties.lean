import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.AGG.EmployerDuties

open BGB (Branch Package PackageCase)

abbrev advertisementSource := "agg.11.1.advertisement-must-not-violate-ban"
abbrev requiredSource := "agg.12.1.1.required-protection-measures"
abbrev preventionSource := "agg.12.1.2.protection-includes-prevention"
abbrev trainingSource := "agg.12.2.2.training-deemed-fulfilment"
abbrev stopSource := "agg.12.3.1.stop-employee-breach-with-suitable-measures"
abbrev thirdPartySource := "agg.12.4.1.protection-against-third-parties"
abbrev noticeSource := "agg.12.5.1.notice-of-law-and-complaint-offices"
abbrev complaintRightSource := "agg.13.1.1.right-to-complain"
abbrev complaintReviewSource := "agg.13.1.2.complaint-reviewed-result-notified"
abbrev refusalSource := "agg.14.1.stop-work-without-loss-of-pay"
abbrev damagesSource := "agg.15.1.1.employer-compensates-loss"
abbrev noDamagesSource := "agg.15.1.2.no-damages-if-not-responsible"
abbrev compensationSource := "agg.15.2.1.nonpecuniary-compensation"
abbrev capSource := "agg.15.2.2.three-months-cap"
abbrev collectiveSource := "agg.15.3.1.collective-only-intent-or-gross-negligence"
abbrev deadlineSource := "agg.15.4.1.two-months-written-deadline"
abbrev deadlineStartSource := "agg.15.4.2.deadline-starts-with-rejection-or-knowledge"
abbrev noEstablishmentSource := "agg.15.6.1.no-claim-to-establish-employment"

/-! ## § 11 Ausschreibung -/

structure AdRec where
  subject : String
  adViolatesBan : Evidence := .unknown
  deriving Repr

def AdRec.violates (a : AdRec) : Guard := .all [
  .check "Die Ausschreibung ist bezeichnet" !a.subject.isEmpty,
  .fact "Die Ausschreibung verstößt gegen § 7 Abs. 1" a.adViolatesBan [advertisementSource]]

def AdRec.findings (a : AdRec) : List (Branch String) :=
  [⟨"agg-11-advertisement", [advertisementSource], a.subject,
     "Arbeitsplatz darf nicht unter Verstoß gegen § 7 Abs. 1 ausgeschrieben werden", a.violates, none⟩]

/-! ## § 12 Maßnahmen und Pflichten des Arbeitgebers -/

structure EmployerProtection where
  employer : String
  requiredMeasuresTaken : Evidence := .unknown
  preventiveMeasures : Evidence := .unknown
  trainedStaff : Evidence := .unknown
  employeeBreach : Evidence := .unknown
  suitableMeasuresTaken : Evidence := .unknown
  thirdPartyDisadvantage : Evidence := .unknown
  protectiveMeasuresForThirdParty : Evidence := .unknown
  noticePublished : Evidence := .unknown
  deriving Repr

def EmployerProtection.requiredProtection (e : EmployerProtection) : Guard := .all [
  .check "Der Arbeitgeber ist bezeichnet" !e.employer.isEmpty,
  .fact "Der Arbeitgeber hat die erforderlichen Maßnahmen zum Schutz vor Benachteiligungen getroffen"
    e.requiredMeasuresTaken [requiredSource],
  .fact "Der Schutz umfasst auch vorbeugende Maßnahmen" e.preventiveMeasures [preventionSource]]

/-- § 12 Abs. 2 Satz 2: die Schulung gilt als Erfüllung der Pflichten nach Absatz 1.
    Satz 1 (Soll-Hinweis) wird nicht als harte Pflicht modelliert. -/
def EmployerProtection.trainingFulfilment (e : EmployerProtection) : Guard := .all [
  .check "Der Arbeitgeber ist bezeichnet" !e.employer.isEmpty,
  .fact "Der Arbeitgeber hat seine Beschäftigten in geeigneter Weise zum Zwecke der Verhinderung von Benachteiligung geschult"
    e.trainedStaff [trainingSource]]

def EmployerProtection.stopEmployeeBreach (e : EmployerProtection) : Guard := .all [
  .check "Der Arbeitgeber ist bezeichnet" !e.employer.isEmpty,
  .fact "Beschäftigte verstoßen gegen das Benachteiligungsverbot des § 7 Abs. 1" e.employeeBreach [stopSource],
  .fact "Der Arbeitgeber hat die im Einzelfall geeigneten, erforderlichen und angemessenen Maßnahmen zur Unterbindung ergriffen"
    e.suitableMeasuresTaken [stopSource]]

def EmployerProtection.thirdPartyProtection (e : EmployerProtection) : Guard := .all [
  .check "Der Arbeitgeber ist bezeichnet" !e.employer.isEmpty,
  .fact "Beschäftigte werden bei der Ausübung ihrer Tätigkeit durch Dritte nach § 7 Abs. 1 benachteiligt"
    e.thirdPartyDisadvantage [thirdPartySource],
  .fact "Der Arbeitgeber hat die im Einzelfall geeigneten, erforderlichen und angemessenen Maßnahmen zum Schutz ergriffen"
    e.protectiveMeasuresForThirdParty [thirdPartySource]]

def EmployerProtection.noticeDone (e : EmployerProtection) : Guard := .all [
  .check "Der Arbeitgeber ist bezeichnet" !e.employer.isEmpty,
  .fact "Gesetz und Informationen über die zuständigen Beschwerdestellen sind im Betrieb oder in der Dienststelle bekannt gemacht"
    e.noticePublished [noticeSource]]

def EmployerProtection.findings (e : EmployerProtection) : List (Branch String) :=
  [⟨"agg-12-1-protection", [requiredSource, preventionSource], e.employer,
      "Die erforderlichen Maßnahmen zum Schutz vor Benachteiligungen sind getroffen; der Schutz umfasst auch vorbeugende Maßnahmen",
      e.requiredProtection, none⟩,
   ⟨"agg-12-2-training", [trainingSource], e.employer,
      "Die Schulung gilt als Erfüllung der Pflichten des Arbeitgebers nach § 12 Abs. 1", e.trainingFulfilment, none⟩,
   ⟨"agg-12-3-stop-breach", [stopSource], e.employer,
      "Der Arbeitgeber ergreift die im Einzelfall geeigneten, erforderlichen und angemessenen Maßnahmen zur Unterbindung der Benachteiligung",
      e.stopEmployeeBreach, none⟩,
   ⟨"agg-12-4-third-parties", [thirdPartySource], e.employer,
      "Der Arbeitgeber ergreift die im Einzelfall geeigneten, erforderlichen und angemessenen Maßnahmen zum Schutz der Beschäftigten vor Benachteiligung durch Dritte",
      e.thirdPartyProtection, none⟩,
   ⟨"agg-12-5-notice", [noticeSource], e.employer,
      "Dieses Gesetz und die Informationen über die zuständigen Beschwerdestellen sind im Betrieb oder in der Dienststelle bekannt gemacht",
      e.noticeDone, none⟩]

/-! ## § 13 Beschwerderecht -/

structure Complaint where
  employee : String
  feelsDisadvantaged : Evidence := .unknown
  complaintReviewed : Evidence := .unknown
  resultNotified : Evidence := .unknown
  deriving Repr

def Complaint.rightToComplain (c : Complaint) : Guard := .all [
  .check "Die beschäftigte Person ist bezeichnet" !c.employee.isEmpty,
  .fact "Die Person fühlt sich wegen eines in § 1 genannten Grundes benachteiligt"
    c.feelsDisadvantaged [complaintRightSource]]

def Complaint.reviewedAndNotified (c : Complaint) : Guard := .all [
  .check "Die beschäftigte Person ist bezeichnet" !c.employee.isEmpty,
  .fact "Die Beschwerde ist geprüft" c.complaintReviewed [complaintReviewSource],
  .fact "Das Ergebnis ist der beschwerdeführenden Person mitgeteilt" c.resultNotified [complaintReviewSource]]

def Complaint.findings (c : Complaint) : List (Branch String) :=
  [⟨"agg-13-1-right-to-complain", [complaintRightSource], c.employee,
      "Die Beschäftigten haben das Recht, sich bei den zuständigen Stellen des Betriebs zu beschweren, wenn sie sich benachteiligt fühlen",
      c.rightToComplain, none⟩,
   ⟨"agg-13-1-reviewed-notified", [complaintReviewSource], c.employee,
      "Die Beschwerde ist geprüft und das Ergebnis ist der beschwerdeführenden Person mitgeteilt",
      c.reviewedAndNotified, none⟩]

/-! ## § 14 Leistungsverweigerungsrecht -/

structure Refusal where
  employee : String
  employerInactiveOrUnsuitable : Evidence := .unknown
  harassmentAtWork : Evidence := .unknown
  stopNecessaryForProtection : Evidence := .unknown
  deriving Repr

def Refusal.stopWork (r : Refusal) : Guard := .all [
  .check "Die betroffene beschäftigte Person ist bezeichnet" !r.employee.isEmpty,
  .fact "Der Arbeitgeber ergreift keine oder offensichtlich ungeeignete Maßnahmen zur Unterbindung"
    r.employerInactiveOrUnsuitable [refusalSource],
  .fact "Eine Belästigung oder sexuelle Belästigung am Arbeitsplatz liegt vor" r.harassmentAtWork [refusalSource],
  .fact "Die Einstellung der Tätigkeit ist zu ihrem Schutz erforderlich" r.stopNecessaryForProtection [refusalSource]]

def Refusal.findings (r : Refusal) : List (Branch String) :=
  [⟨"agg-14-stop-work", [refusalSource], r.employee,
      "Die betroffenen Beschäftigten sind berechtigt, ihre Tätigkeit ohne Verlust des Arbeitsentgelts einzustellen, soweit dies zu ihrem Schutz erforderlich ist",
      r.stopWork, none⟩]

/-! ## § 15 Entschädigung und Schadensersatz -/

structure Claim15 where
  claimant : String
  banViolation : Evidence := .unknown
  lossCaused : Evidence := .unknown
  employerResponsible : Evidence := .unknown
  nonPecuniaryLoss : Evidence := .unknown
  monthlySalary : Nat := 0
  compensation : Nat := 0
  wouldNotBeHiredAnyway : Evidence := .unknown
  collectiveAgreementApplies : Evidence := .unknown
  intentOrGrossNegligence : Evidence := .unknown
  monthsElapsed : Nat := 0
  written : Evidence := .unknown
  rejectionOrKnowledgeStart : Evidence := .unknown
  otherLawClaim : Evidence := .unknown
  claimToEstablishEmployment : Evidence := .unknown
  deriving Repr

def Claim15.damages (c : Claim15) : Guard := .all [
  .check "Die anspruchstellende Person ist bezeichnet" !c.claimant.isEmpty,
  .fact "Ein Verstoß gegen das Benachteiligungsverbot liegt vor" c.banViolation [damagesSource],
  .fact "Der hierdurch entstandene Schaden ist eingetreten" c.lossCaused [damagesSource],
  .fact "Der Arbeitgeber hat die Pflichtverletzung zu vertreten" c.employerResponsible [damagesSource]]

def Claim15.noDamages (c : Claim15) : Guard := .all [
  .check "Die anspruchstellende Person ist bezeichnet" !c.claimant.isEmpty,
  .fact "Ein Verstoß gegen das Benachteiligungsverbot liegt vor" c.banViolation [noDamagesSource],
  .fact "Der hierdurch entstandene Schaden ist eingetreten" c.lossCaused [noDamagesSource],
  .deny (.fact "Der Arbeitgeber hat die Pflichtverletzung zu vertreten" c.employerResponsible [noDamagesSource])]

def Claim15.nonPecuniaryCompensation (c : Claim15) : Guard := .all [
  .check "Die anspruchstellende Person ist bezeichnet" !c.claimant.isEmpty,
  .fact "Ein Verstoß gegen das Benachteiligungsverbot liegt vor" c.banViolation [compensationSource],
  .fact "Ein Schaden, der kein Vermögensschaden ist, ist eingetreten" c.nonPecuniaryLoss [compensationSource],
  .check "Die Entschädigung ist beziffert" (c.compensation > 0)]

def Claim15.capRespected (c : Claim15) : Guard := .all [
  .check "Die anspruchstellende Person ist bezeichnet" !c.claimant.isEmpty,
  .fact "Die Person wäre auch bei benachteiligungsfreier Auswahl nicht eingestellt worden"
    c.wouldNotBeHiredAnyway [capSource],
  .check "Die Entschädigung übersteigt drei Monatsgehälter nicht" (c.compensation ≤ 3 * c.monthlySalary)]

def Claim15.collectiveCompensation (c : Claim15) : Guard := .all [
  .check "Die anspruchstellende Person ist bezeichnet" !c.claimant.isEmpty,
  .fact "Kollektivrechtliche Vereinbarungen werden angewendet" c.collectiveAgreementApplies [collectiveSource],
  .fact "Der Arbeitgeber handelt vorsätzlich oder grob fahrlässig" c.intentOrGrossNegligence [collectiveSource]]

-- Die abgelaufenen Monate sind die festgestellte Eingabe ab dem Beginn nach § 15 Abs. 4 Satz 2.
def Claim15.timelyWritten (c : Claim15) : Guard := .all [
  .check "Die anspruchstellende Person ist bezeichnet" !c.claimant.isEmpty,
  .check "Die Frist von zwei Monaten ist eingehalten" (c.monthsElapsed ≤ 2),
  .fact "Der Anspruch ist schriftlich geltend gemacht" c.written [deadlineSource],
  .fact "Die Frist hat mit dem Zugang der Ablehnung oder mit der Kenntnis der Benachteiligung begonnen"
    c.rejectionOrKnowledgeStart [deadlineStartSource]]

def Claim15.noEstablishmentClaim (c : Claim15) : Guard := .all [
  .check "Die anspruchstellende Person ist bezeichnet" !c.claimant.isEmpty,
  .fact "Ein Verstoß des Arbeitgebers gegen das Benachteiligungsverbot des § 7 Abs. 1 liegt vor"
    c.banViolation [noEstablishmentSource],
  .fact "Ein Anspruch auf Begründung eines Beschäftigungsverhältnisses wird geltend gemacht"
    c.claimToEstablishEmployment [noEstablishmentSource]]

def Claim15.findings (c : Claim15) : List (Branch String) :=
  [⟨"agg-15-1-damages", [damagesSource], c.claimant,
      "Der Arbeitgeber ist verpflichtet, den durch den Verstoß entstandenen Schaden zu ersetzen", c.damages, none⟩,
   ⟨"agg-15-1-no-damages", [noDamagesSource], c.claimant,
      "Kein Schadensersatzanspruch nach § 15 Abs. 1, wenn der Arbeitgeber die Pflichtverletzung nicht zu vertreten hat",
      c.noDamages, none⟩,
   ⟨"agg-15-2-compensation", [compensationSource], c.claimant,
      "Wegen eines Schadens, der kein Vermögensschaden ist, kann eine angemessene Entschädigung in Geld verlangt werden",
      c.nonPecuniaryCompensation, none⟩,
   ⟨"agg-15-2-cap", [capSource], c.claimant,
      "Die Entschädigung darf bei einer Nichteinstellung drei Monatsgehälter nicht übersteigen",
      c.capRespected, none⟩,
   ⟨"agg-15-3-collective", [collectiveSource], c.claimant,
      "Bei Anwendung kollektivrechtlicher Vereinbarungen besteht eine Entschädigungspflicht nur bei Vorsatz oder grober Fahrlässigkeit, die hier vorliegen",
      c.collectiveCompensation, none⟩,
   ⟨"agg-15-4-deadline", [deadlineSource, deadlineStartSource], c.claimant,
      "Der Anspruch ist innerhalb von zwei Monaten schriftlich geltend gemacht", c.timelyWritten, none⟩,
   ⟨"agg-15-6-no-establishment", [noEstablishmentSource], c.claimant,
      "kein Anspruch auf Begründung des Beschäftigungsverhältnisses", c.noEstablishmentClaim, none⟩]

namespace Examples

def adViolating : AdRec := ⟨"Stellenausschreibung A", .yes⟩

theorem advertisement_must_not_violate_ban :
    adViolating.violates.established ∧
    ({ adViolating with adViolatesBan := .no } : AdRec).violates.established false := by decide

def employer : EmployerProtection := ⟨"Arbeitgeber A", .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩

theorem required_and_preventive_measures_satisfy_abs1 :
    employer.requiredProtection.established ∧
    ({ employer with preventiveMeasures := .no } : EmployerProtection).requiredProtection.established false := by decide

theorem training_is_deemed_fulfilment_of_abs1 :
    ({ employer with requiredMeasuresTaken := .unknown, preventiveMeasures := .unknown } :
      EmployerProtection).trainingFulfilment.established ∧
    ({ employer with trainedStaff := .no } : EmployerProtection).trainingFulfilment.established false := by decide

theorem employer_stops_employee_breach_with_suitable_measures :
    employer.stopEmployeeBreach.established ∧
    ({ employer with suitableMeasuresTaken := .no } : EmployerProtection).stopEmployeeBreach.established false := by decide

theorem employer_protects_against_third_parties :
    employer.thirdPartyProtection.established ∧
    ({ employer with protectiveMeasuresForThirdParty := .no } :
      EmployerProtection).thirdPartyProtection.established false := by decide

theorem notice_is_published :
    employer.noticeDone.established ∧
    ({ employer with noticePublished := .no } : EmployerProtection).noticeDone.established false := by decide

def complainant : Complaint := ⟨"Beschäftigte B", .yes, .yes, .yes⟩

theorem employee_may_complain_and_get_review_and_notice :
    complainant.rightToComplain.established ∧ complainant.reviewedAndNotified.established ∧
    ({ complainant with resultNotified := .no } : Complaint).reviewedAndNotified.established false := by decide

def refusing : Refusal := ⟨"Beschäftigte B", .yes, .yes, .yes⟩

theorem refusal_without_loss_of_pay :
    refusing.stopWork.established ∧
    ({ refusing with stopNecessaryForProtection := .no } : Refusal).stopWork.established false := by decide

def claimant : Claim15 :=
  ⟨"Bewerberin C", .yes, .yes, .yes, .yes, 1000, 2000, .yes, .yes, .yes, 1, .yes, .yes, .unknown, .yes⟩

theorem employer_compensates_loss_and_not_if_not_responsible :
    claimant.damages.established ∧
    ({ claimant with employerResponsible := .no } : Claim15).damages.established false ∧
    ({ claimant with employerResponsible := .no } : Claim15).noDamages.established := by decide

theorem nonpecuniary_compensation_and_three_months_cap :
    claimant.nonPecuniaryCompensation.established ∧ claimant.capRespected.established ∧
    ({ claimant with compensation := 4000 } : Claim15).capRespected.established false ∧
    ({ claimant with wouldNotBeHiredAnyway := .no } : Claim15).capRespected.established false := by decide

theorem collective_compensation_only_intent_or_gross_negligence :
    claimant.collectiveCompensation.established ∧
    ({ claimant with intentOrGrossNegligence := .no } : Claim15).collectiveCompensation.established false := by decide

theorem two_months_written_deadline :
    claimant.timelyWritten.established ∧
    ({ claimant with monthsElapsed := 3 } : Claim15).timelyWritten.established false ∧
    ({ claimant with written := .no } : Claim15).timelyWritten.established false := by decide

theorem no_claim_to_establish_employment :
    claimant.noEstablishmentClaim.established ∧
    ({ claimant with claimToEstablishEmployment := .no } : Claim15).noEstablishmentClaim.established false := by decide

private def employerTrained : EmployerProtection :=
  { employer with employeeBreach := .no, suitableMeasuresTaken := .no, thirdPartyDisadvantage := .no, protectiveMeasuresForThirdParty := .no }

private def employerStopBreach : EmployerProtection :=
  { employer with trainedStaff := .no, thirdPartyDisadvantage := .no, protectiveMeasuresForThirdParty := .no }

private def employerThirdParty : EmployerProtection :=
  { employer with trainedStaff := .no, employeeBreach := .no, suitableMeasuresTaken := .no }

private def demo (id description : String) (findings : List (Branch String)) (premise : String) : PackageCase :=
  ⟨"agg-employer-" ++ id, description, findings, none, [], [premise]⟩

def cases : List PackageCase := [
  demo "ad-violates" "Die Ausschreibung verstößt gegen § 7 Abs. 1."
    adViolating.findings "Der Verstoß der Ausschreibung gegen § 7 Abs. 1 ist festgestellt.",
  demo "training-fulfilment"
    "Die Beschäftigten sind zum Zwecke der Verhinderung von Benachteiligung geschult; erforderliche und vorbeugende Maßnahmen sind getroffen und die Bekanntmachung ist erfolgt."
    employerTrained.findings
    "§ 12 Abs. 2 Satz 1 ist ein Soll-Hinweis und keine harte Pflicht; die Schulung nach Satz 2 ist festgestellt.",
  demo "stop-breach"
    "Beschäftigte verstoßen gegen das Benachteiligungsverbot; der Arbeitgeber ergreift geeignete Maßnahmen zur Unterbindung."
    employerStopBreach.findings
    "Verstoß eines Beschäftigten und die geeigneten Maßnahmen zur Unterbindung sind festgestellt.",
  demo "third-party-protection"
    "Beschäftigte werden durch Dritte benachteiligt; der Arbeitgeber ergreift Schutzmaßnahmen."
    employerThirdParty.findings
    "Die Benachteiligung durch Dritte und die Schutzmaßnahmen sind festgestellt.",
  demo "complaint-notified" "Die Beschwerde ist geprüft und das Ergebnis ist mitgeteilt."
    complainant.findings "Das Benachteiligt-Fühlen, die Prüfung und die Mitteilung des Ergebnisses sind festgestellt.",
  demo "refusal-of-work"
    "Der Arbeitgeber bleibt untätig; die betroffene Person stellt ihre Tätigkeit zum eigenen Schutz ein."
    refusing.findings "Die Belästigung, das Untätigbleiben und die Erforderlichkeit der Einstellung sind festgestellt.",
  demo "damages-timely-written"
    "Der Anspruch wird innerhalb von zwei Monaten schriftlich geltend gemacht; die Entschädigung bleibt unter drei Monatsgehältern."
    claimant.findings "Die abgelaufenen Monate sind ab dem Beginn nach § 15 Abs. 4 Satz 2 gezählt und als Eingabe festgestellt.",
  demo "cap-exceeded" "Die Entschädigung von 4.000 Euro übersteigt drei Monatsgehälter von je 1.000 Euro."
    (Claim15.findings { claimant with compensation := 4000 })
    "Die Person wäre auch bei benachteiligungsfreier Auswahl nicht eingestellt worden; Monatsgehalt und Entschädigung sind festgestellt.",
  demo "late-claim" "Der Anspruch wird erst nach drei Monaten geltend gemacht."
    (Claim15.findings { claimant with monthsElapsed := 3 })
    "Die abgelaufenen Monate sind ab dem Beginn nach § 15 Abs. 4 Satz 2 gezählt und als Eingabe festgestellt.",
  demo "non-responsible" "Der Arbeitgeber hat die Pflichtverletzung nicht zu vertreten."
    (Claim15.findings { claimant with employerResponsible := .no })
    "Verstoß und Schaden sind festgestellt; das fehlende Vertretenmüssen ist festgestellt."
]

end Examples

def package : Package := ⟨"employer-duties", "Maßnahmen und Pflichten des Arbeitgebers, Beschwerderecht, Leistungsverweigerungsrecht und Entschädigung nach §§ 11–15 AGG", Examples.cases⟩

end GermanLegalLean.AGG.EmployerDuties
