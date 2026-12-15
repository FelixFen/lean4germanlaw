import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZPO.Commencement

open BGB (Branch Package PackageCase)

abbrev filingSource := "zpo.253.1.1.filing-by-service-of-complaint"
abbrev partiesCourtSource := "zpo.253.2.1.complaint-designates-parties-and-court"
abbrev subjectSource := "zpo.253.2.2.complaint-specifies-subject-grounds-and-request"
abbrev pendencySource := "zpo.261.1.1.filing-creates-pendency"
abbrev duplicateSource := "zpo.261.3.1.no-duplicate-pendency"
abbrev jurisdictionSource := "zpo.261.3.2.court-jurisdiction-unaffected-by-change"
abbrev amendmentSource := "zpo.263.1.amendment-with-consent-or-if-expedient"
abbrev noAmendmentSource := "zpo.264.2.claim-extension-is-not-amendment"
abbrev withdrawalEarlySource := "zpo.269.1.1.withdrawal-without-consent-only-before-defendant-hearing"
abbrev deemedConsentSource := "zpo.269.2.4.deemed-consent-to-withdrawal-after-two-weeks"
abbrev withdrawnSource := "zpo.269.3.1.withdrawn-case-deemed-not-pending"
abbrev immediateSource := "zpo.271.1.1.complaint-to-be-served-immediately"
abbrev lawyerInvitationSource := "zpo.271.2.1.defendant-invited-to-appoint-lawyer"
abbrev admissionPeriodSource := "zpo.274.3.1.minimum-two-weeks-before-hearing"
abbrev abroadPeriodSource := "zpo.274.3.2.one-month-if-service-abroad"
abbrev defenceNoticeSource := "zpo.276.1.1.defence-notice-within-two-weeks"

/-- Mindestabstand in Tagen zwischen Zustellung und erstem Termin:
    zwei Wochen als 14 Tage, Auslandsfall als vereinfachte 30 Tage. -/
def minimumPeriodTick (serviceAbroad : Bool) : Tick := if serviceAbroad then 30 else 14

def periodSatisfied (serviceTick targetTick : Tick) (serviceAbroad : Bool) : Bool :=
  serviceTick + minimumPeriodTick serviceAbroad ≤ targetTick

structure FilingCase where
  claimant : String
  defendant : String
  complaintServed : Evidence := .unknown
  partiesAndCourtDesignated : Evidence := .unknown
  subjectGroundRequestSpecified : Evidence := .unknown
  pendencyCreated : Evidence := .unknown
  duplicateFilingAttempted : Evidence := .unknown
  competenceBasisChanged : Evidence := .unknown
  amendmentConsentedOrExpedient : Evidence := .unknown
  claimExtendedWithoutGroundChange : Evidence := .unknown
  withdrawalDeclared : Evidence := .unknown
  defendantMainHearingBegun : Evidence := .unknown
  withdrawalTick : Tick := 0
  defendantHearingTick : Tick := 0
  withdrawalServedTick : Tick := 0
  withdrawalObjectionTick : Option Tick := none
  defendantNotifiedWithdrawalConsequence : Evidence := .unknown
  withdrawalEffected : Evidence := .unknown
  complaintServedImmediately : Evidence := .unknown
  lawyerAppointmentInvitation : Evidence := .unknown
  serviceTick : Tick := 0
  hearingTick : Tick := 0
  serviceAbroad : Bool := false
  defenceNoticeTick : Tick := 0
  defenceNoticeWritten : Evidence := .unknown
  deriving Repr

def FilingCase.objectionTimely (f : FilingCase) : Bool :=
  f.withdrawalObjectionTick.elim false (fun t => t ≤ f.withdrawalServedTick + 14)

def FilingCase.admissionPeriodOk (f : FilingCase) : Bool :=
  periodSatisfied f.serviceTick f.hearingTick f.serviceAbroad

def FilingCase.defenceNoticeOk (f : FilingCase) : Bool :=
  f.defenceNoticeTick ≤ f.serviceTick + minimumPeriodTick f.serviceAbroad

def FilingCase.filingByService (f : FilingCase) : Guard := .all [
  .check "Kläger und Beklagte sind bezeichnet" (!f.claimant.isEmpty && !f.defendant.isEmpty),
  .fact "Die Klage wird durch Zustellung eines Schriftsatzes erhoben" f.complaintServed [filingSource]]

def FilingCase.complaintDesignations (f : FilingCase) : Guard := .all [
  .fact "Die Klageschrift bezeichnet die Parteien und das Gericht" f.partiesAndCourtDesignated [partiesCourtSource],
  .fact "Die Klageschrift enthält Gegenstand, Grund und einen bestimmten Antrag" f.subjectGroundRequestSpecified [subjectSource]]

def FilingCase.pendency (f : FilingCase) : Guard := .all [
  .fact "Durch die Klageerhebung ist die Rechtshängigkeit begründet" f.pendencyCreated [pendencySource]]

def FilingCase.noDuplicate (f : FilingCase) : Guard := .all [
  .fact "Während der Rechtshängigkeit wird die Streitsache anderweitig anhängig gemacht" f.duplicateFilingAttempted [duplicateSource]]

def FilingCase.jurisdictionUnaffected (f : FilingCase) : Guard := .all [
  .fact "Die Umstände der Zuständigkeit haben sich verändert" f.competenceBasisChanged [jurisdictionSource],
  .fact "Die Rechtshängigkeit besteht fort" f.pendencyCreated [jurisdictionSource]]

def FilingCase.amendmentAllowed (f : FilingCase) : Guard := .all [
  .fact "Der Beklagte willigt ein oder das Gericht hält die Änderung für sachdienlich" f.amendmentConsentedOrExpedient [amendmentSource]]

def FilingCase.notAnAmendment (f : FilingCase) : Guard := .all [
  .fact "Der Klageantrag wird ohne Änderung des Klagegrundes in der Hauptsache erweitert oder beschränkt" f.claimExtendedWithoutGroundChange [noAmendmentSource]]

def FilingCase.withdrawalWithoutConsent (f : FilingCase) : Guard := .all [
  .fact "Die Klage wird zurückgenommen" f.withdrawalDeclared [withdrawalEarlySource],
  .deny (.fact "Die mündliche Verhandlung des Beklagten zur Hauptsache hat begonnen" f.defendantMainHearingBegun [withdrawalEarlySource]),
  .check "Die Rücknahme liegt vor dem Beginn jener Verhandlung" (f.withdrawalTick < f.defendantHearingTick)]

def FilingCase.deemedWithdrawalConsent (f : FilingCase) : Guard := .all [
  .fact "Der Beklagte ist zuvor auf die Folge des unterbliebenen Widerspruchs hingewiesen worden" f.defendantNotifiedWithdrawalConsequence [deemedConsentSource],
  .check "Kein Widerspruch innerhalb der Notfrist von zwei Wochen seit Zustellung" !f.objectionTimely]

def FilingCase.withdrawnNotPending (f : FilingCase) : Guard := .all [
  .fact "Die Klage ist wirksam zurückgenommen" f.withdrawalEffected [withdrawnSource]]

def FilingCase.immediateService (f : FilingCase) : Guard := .all [
  .fact "Die Klageschrift ist unverzüglich zugestellt" f.complaintServedImmediately [immediateSource]]

def FilingCase.lawyerInvitation (f : FilingCase) : Guard := .all [
  .fact "Der Beklagte ist mit der Zustellung aufgefordert worden, einen Rechtsanwalt zu bestellen" f.lawyerAppointmentInvitation [lawyerInvitationSource]]

def FilingCase.admissionPeriod (f : FilingCase) : Guard := .all [
  .check "Bis zum Verhandlungstermin liegt der Mindestzeitraum" f.admissionPeriodOk]

def FilingCase.admissionPeriodAbroad (f : FilingCase) : Guard := .all [
  .check "Bei Zustellung im Ausland beträgt der Mindestzeitraum einen Monat (vereinfacht 30 Tage)" (f.serviceAbroad && f.admissionPeriodOk)]

def FilingCase.defenceNotice (f : FilingCase) : Guard := .all [
  .fact "Die Verteidigungsanzeige ist schriftlich erfolgt" f.defenceNoticeWritten [defenceNoticeSource],
  .check "Die Anzeige liegt innerhalb der Notfrist" f.defenceNoticeOk]

def FilingCase.findings (f : FilingCase) : List (Branch String) := [
  ⟨"filing-by-service", [filingSource], f.claimant, "Klageerhebung durch Zustellung der Klageschrift", f.filingByService, none⟩,
  ⟨"complaint-designations", [partiesCourtSource, subjectSource], f.claimant, "Bezeichnung von Parteien, Gericht, Gegenstand, Grund und Antrag", f.complaintDesignations, none⟩,
  ⟨"pendency", [pendencySource], f.claimant, "Begründung der Rechtshängigkeit durch Klageerhebung", f.pendency, none⟩,
  ⟨"no-duplicate", [duplicateSource, pendencySource], f.claimant, "Keine anderweitige Anhängigmachung während der Rechtshängigkeit", f.noDuplicate, none⟩,
  ⟨"jurisdiction-unaffected", [jurisdictionSource, pendencySource], f.claimant, "Zuständigkeit wird durch Veränderung der Umstände nicht berührt", f.jurisdictionUnaffected, none⟩,
  ⟨"amendment-allowed", [amendmentSource], f.claimant, "Klageänderung mit Einwilligung oder als sachdienlich", f.amendmentAllowed, none⟩,
  ⟨"not-an-amendment", [noAmendmentSource], f.claimant, "Klageantragserweiterung ohne Grundänderung ist keine Klageänderung", f.notAnAmendment, none⟩,
  ⟨"withdrawal-without-consent", [withdrawalEarlySource], f.claimant, "Rücknahme ohne Einwilligung vor Beginn der Beklagtenverhandlung", f.withdrawalWithoutConsent, some f.withdrawalTick⟩,
  ⟨"deemed-withdrawal-consent", [deemedConsentSource], f.claimant, "Einwilligung gilt nach zwei Wochen ohne Widerspruch als erteilt", f.deemedWithdrawalConsent, none⟩,
  ⟨"withdrawn-not-pending", [withdrawnSource], f.claimant, "Zurückgenommene Klage gilt als nicht anhängig geworden", f.withdrawnNotPending, none⟩,
  ⟨"immediate-service", [immediateSource], f.claimant, "Unverzügliche Zustellung der Klageschrift", f.immediateService, none⟩,
  ⟨"lawyer-invitation", [lawyerInvitationSource], f.defendant, "Aufforderung zur Bestellung eines Rechtsanwalts bei Zustellung", f.lawyerInvitation, none⟩,
  ⟨"admission-period", [admissionPeriodSource], f.claimant, "Mindestens zwei Wochen Einlassungsfrist bis zum Termin", f.admissionPeriod, none⟩,
  ⟨"admission-period-abroad", [abroadPeriodSource], f.claimant, "Ein Monat Einlassungsfrist bei Auslandszustellung", f.admissionPeriodAbroad, none⟩,
  ⟨"defence-notice", [defenceNoticeSource], f.defendant, "Schriftliche Verteidigungsanzeige in der Notfrist", f.defenceNotice, none⟩]

namespace Examples

def filingCase : FilingCase := { claimant := "Anna Klägerin", defendant := "Ben Beklagter", complaintServed := .yes, partiesAndCourtDesignated := .yes, subjectGroundRequestSpecified := .yes, pendencyCreated := .yes, complaintServedImmediately := .yes, lawyerAppointmentInvitation := .yes, serviceTick := 10, hearingTick := 30, defenceNoticeTick := 20, defenceNoticeWritten := .yes }
def abroadCase : FilingCase := { filingCase with defendant := "Clara Ausland", serviceAbroad := true, hearingTick := 45, defenceNoticeTick := 35 }
def shortCase : FilingCase := { filingCase with defendant := "Dora Kurz", hearingTick := 20, defenceNoticeTick := 30 }
def amendmentCase : FilingCase := { filingCase with claimant := "Egon Änderer", duplicateFilingAttempted := .yes, competenceBasisChanged := .yes, amendmentConsentedOrExpedient := .yes, claimExtendedWithoutGroundChange := .yes }
def withdrawalCase : FilingCase := { filingCase with claimant := "Fritz Rücknehmer", withdrawalDeclared := .yes, defendantMainHearingBegun := .no, withdrawalTick := 15, defendantHearingTick := 20, withdrawalServedTick := 12, defendantNotifiedWithdrawalConsequence := .yes, withdrawalEffected := .yes }
def objectionCase : FilingCase := { withdrawalCase with defendant := "Greta Widerspruch", withdrawalObjectionTick := some 20 }

theorem filingPeriodsChecked :
    minimumPeriodTick false = 14 ∧ minimumPeriodTick true = 30 ∧
    periodSatisfied 10 24 false = true ∧ periodSatisfied 10 23 false = false ∧
    periodSatisfied 10 40 true = true ∧ filingCase.admissionPeriodOk = true ∧
    abroadCase.admissionPeriodOk = true ∧ shortCase.admissionPeriodOk = false := by
  decide

theorem filingEffectsChecked :
    filingCase.filingByService.established ∧ filingCase.complaintDesignations.established ∧
    filingCase.pendency.established ∧ filingCase.immediateService.established ∧
    filingCase.lawyerInvitation.established ∧ filingCase.defenceNotice.established ∧
    shortCase.defenceNotice.established = false := by
  decide

theorem amendmentAndWithdrawalChecked :
    amendmentCase.noDuplicate.established ∧ amendmentCase.jurisdictionUnaffected.established ∧
    amendmentCase.amendmentAllowed.established ∧ amendmentCase.notAnAmendment.established ∧
    withdrawalCase.withdrawalWithoutConsent.established ∧ withdrawalCase.deemedWithdrawalConsent.established ∧
    withdrawalCase.withdrawnNotPending.established ∧ objectionCase.deemedWithdrawalConsent.established = false := by
  decide

private def demo (id description : String) (f : FilingCase) : PackageCase :=
  ⟨"zpo-" ++ id, description, f.findings, none, [], ["Klageschrift, Zustellung und Termine sind als Prämissen festgestellt. Tick sind Tage; zwei Wochen sind 14 und ein Monat vereinfachend 30 Tage."]⟩

def cases : List PackageCase := [
  demo "filing-basic" "Klageerhebung mit allen Pflichtangaben, Rechtshängigkeit und Anzeige in der Notfrist." filingCase,
  demo "filing-abroad" "Auslandszustellung mit Monatsfristen." abroadCase,
  demo "filing-short" "Termin und Verteidigungsanzeige zu früh beziehungsweise zu spät." shortCase,
  demo "filing-amendment" "Rechtshängigkeitswirkungen und Klageänderung." amendmentCase,
  demo "filing-withdrawal" "Klagerücknahme vor Beklagtenverhandlung ohne Widerspruch in zwei Wochen." withdrawalCase,
  demo "filing-withdrawal-objection" "Fristgerechter Widerspruch gegen die Rücknahme." objectionCase
]

end Examples

def package : Package := ⟨"commencement",
  "Klageerhebung, Rechtshängigkeit und Klagerücknahme (§§ 253–276 ZPO)", Examples.cases⟩

end GermanLegalLean.ZPO.Commencement
