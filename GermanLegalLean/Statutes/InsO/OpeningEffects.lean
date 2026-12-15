import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.InsO.OpeningEffects

open BGB (Branch Package PackageCase)

abbrev administratorAppointedSource := "inso.27.1.1.administrator-appointed"
abbrev noonFallbackSource := "inso.27.3.1.noon-fallback-if-hour-missing"
abbrev claimFilingDeadlineBoundsSource := "inso.28.1.1.claim-filing-deadline-bounds"
abbrev claimsFilingInvitationSource := "inso.28.1.2.claims-filing-invitation"
abbrev notifySecurityRightsSource := "inso.28.2.1.notify-security-rights"
abbrev liabilityForCulpableOmissionSource := "inso.28.2.2.liability-for-culpable-omission"
abbrev payAdministratorNotDebtorSource := "inso.28.3.1.pay-administrator-not-debtor"
abbrev reportMeetingDeadlineSource := "inso.29.1.1.report-meeting-deadline"
abbrev examinationMeetingWindowSource := "inso.29.1.2.examination-meeting-window"
abbrev meetingsMayBeCombinedSource := "inso.29.2.1.meetings-may-be-combined"
abbrev publicNoticeOfOpeningOrderSource := "inso.30.1.1.public-notice-of-opening-order"
abbrev specialServiceSource := "inso.30.2.1.special-service"
abbrev registerTransmissionOpeningSource := "inso.31.1.1.register-transmission-opening"
abbrev registerTransmissionDismissalSource := "inso.31.1.2.register-transmission-dismissal"
abbrev landRegisterEntryOwnedLandSource := "inso.32.1.1.land-register-entry-owned-land"
abbrev landRegisterEntryRightsRiskSource := "inso.32.1.2.land-register-entry-rights-risk"
abbrev courtRequestsEntryExOfficioSource := "inso.32.2.1.court-requests-entry-ex-officio"
abbrev shipsAndAircraftRegistersSource := "inso.33.1.1.ships-and-aircraft-registers"
abbrev appealAgainstRejectionSource := "inso.34.1.1.appeal-against-rejection"
abbrev debtorAppealAgainstOpeningSource := "inso.34.2.1.debtor-appeal-against-opening"
abbrev administratorActsSurviveRevocationSource := "inso.34.3.1.administrator-acts-survive-revocation"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-- Die Stunde der Eröffnung oder, falls keine Stunde angegeben ist, die Mittagsstunde 12. -/
def openingHourOrNoon (hour : Option Nat) : Nat := hour.getD 12

/-- Sachverhalt zu den Wirkungen der Eröffnung nach §§ 27 bis 34 InsO.
    Rechtliche Statusfragen sind `Evidence`-Prämissen und werden nicht abgeleitet. -/
structure OpeningCase where
  debtor : String
  applicant : String := ""
  administratorNamed : String := ""
  openingHour : Option Nat := none
  claimFilingWeeks : Nat := 2
  claimFilingMonths : Nat := 2
  reportWeeks : Nat := 6
  reportMonths : Nat := 3
  examWeeks : Nat := 1
  examMonths : Nat := 2
  meetingsCombined : Bool := false
  opened : Evidence := .unknown
  rejected : Evidence := .unknown
  rejectionUnder26 : Evidence := .unknown
  claimFilingInvitation : Evidence := .unknown
  securityRightsNotificationInvited : Evidence := .unknown
  culpableOmission : Evidence := .unknown
  paymentInstructionToAdministrator : Evidence := .unknown
  publicNoticeOfOpeningOrder : Evidence := .unknown
  specialService : Evidence := .unknown
  debtorInRegister : Evidence := .unknown
  dismissalForInsufficientAssets : Evidence := .unknown
  dismissalDissolvesDebtor : Evidence := .unknown
  landRegisteredToDebtor : Evidence := .unknown
  rightsRegisteredForDebtor : Evidence := .unknown
  creditorDisadvantageFeared : Evidence := .unknown
  landKnownToCourt : Evidence := .unknown
  vesselOrAircraftRegistered : Evidence := .unknown
  revocationLegallyFinal : Evidence := .unknown
  administratorActMade : Evidence := .unknown
  deriving Repr

def OpeningCase.administratorAppointed (c : OpeningCase) : Guard := .all [
  fact administratorAppointedSource "Das Insolvenzverfahren ist eröffnet" c.opened,
  .check "Ein Insolvenzverwalter ist benannt" !c.administratorNamed.isEmpty]

def OpeningCase.noonFallback (c : OpeningCase) : Guard := .all [
  .check "Die Stunde der Eröffnung ist nicht angegeben" c.openingHour.isNone,
  .check "Als Zeitpunkt der Eröffnung gilt die Mittagsstunde" (openingHourOrNoon c.openingHour == 12)]

def OpeningCase.claimFilingDeadlineWithinBounds (c : OpeningCase) : Guard := .all [
  .check "Die Anmeldefrist beträgt mindestens zwei Wochen" (2 ≤ c.claimFilingWeeks),
  .check "Die Anmeldefrist beträgt höchstens drei Monate" (c.claimFilingMonths ≤ 3)]

def OpeningCase.claimsFilingInvitation (c : OpeningCase) : Guard :=
  fact claimsFilingInvitationSource
    "Die Gläubiger sind aufzufordern, ihre Forderungen unter Beachtung des § 174 beim Insolvenzverwalter anzumelden"
    c.claimFilingInvitation

def OpeningCase.notifySecurityRights (c : OpeningCase) : Guard :=
  fact notifySecurityRightsSource
    "Die Gläubiger sind aufzufordern, dem Verwalter unverzüglich mitzuteilen, welche Sicherungsrechte sie in Anspruch nehmen"
    c.securityRightsNotificationInvited

def OpeningCase.liabilityForCulpableOmission (c : OpeningCase) : Guard := .all [
  fact notifySecurityRightsSource
    "Die Gläubiger sind zur unverzüglichen Mitteilung von Sicherungsrechten aufzufordern"
    c.securityRightsNotificationInvited,
  fact liabilityForCulpableOmissionSource
    "Die Mitteilung wurde schuldhaft unterlassen oder verzögert" c.culpableOmission]

def OpeningCase.payAdministratorNotDebtor (c : OpeningCase) : Guard :=
  fact payAdministratorNotDebtorSource
    "Die Verpflichteten sind aufzufordern, nicht mehr an den Schuldner, sondern an den Verwalter zu leisten"
    c.paymentInstructionToAdministrator

def OpeningCase.reportMeetingDeadlineWithinBounds (c : OpeningCase) : Guard := .all [
  .check "Der Berichtstermin soll nicht über sechs Wochen hinaus angesetzt werden" (c.reportWeeks ≤ 6),
  .check "Der Berichtstermin darf nicht über drei Monate hinaus angesetzt werden" (c.reportMonths ≤ 3)]

def OpeningCase.examinationMeetingWindowWithinBounds (c : OpeningCase) : Guard := .all [
  .check "Der Zeitraum zwischen Ablauf der Anmeldefrist und dem Prüfungstermin soll mindestens eine Woche betragen"
    (1 ≤ c.examWeeks),
  .check "Der Zeitraum zwischen Ablauf der Anmeldefrist und dem Prüfungstermin soll höchstens zwei Monate betragen"
    (c.examMonths ≤ 2)]

def OpeningCase.meetingsMayBeCombined (c : OpeningCase) : Guard :=
  .check "Die Termine sind verbunden" c.meetingsCombined

def OpeningCase.publiclyAnnounced (c : OpeningCase) : Guard :=
  fact publicNoticeOfOpeningOrderSource
    "Die Geschäftsstelle hat den Eröffnungsbeschluss sofort öffentlich bekanntzumachen"
    c.publicNoticeOfOpeningOrder

def OpeningCase.speciallyServed (c : OpeningCase) : Guard :=
  fact specialServiceSource
    "Der Beschluss ist den Gläubigern und Schuldnern des Schuldners und dem Schuldner selbst besonders zuzustellen"
    c.specialService

def OpeningCase.registerTransmissionOpening (c : OpeningCase) : Guard := .all [
  fact registerTransmissionOpeningSource
    "Der Schuldner ist im Handels-, Genossenschafts-, Gesellschafts-, Partnerschafts- oder Vereinsregister eingetragen"
    c.debtorInRegister,
  fact registerTransmissionOpeningSource "Das Insolvenzverfahren ist eröffnet" c.opened]

def OpeningCase.registerTransmissionDismissal (c : OpeningCase) : Guard := .all [
  fact registerTransmissionDismissalSource
    "Der Schuldner ist im Handels-, Genossenschafts-, Gesellschafts-, Partnerschafts- oder Vereinsregister eingetragen"
    c.debtorInRegister,
  fact registerTransmissionDismissalSource
    "Der Eröffnungsantrag ist mangels Masse abgewiesen" c.dismissalForInsufficientAssets,
  fact registerTransmissionDismissalSource
    "Der Schuldner ist eine juristische Person oder eine rechtsfähige Personengesellschaft, die durch die Abweisung mangels Masse aufgelöst wird"
    c.dismissalDissolvesDebtor]

def OpeningCase.landRegisterEntryOwnedLand (c : OpeningCase) : Guard := .all [
  fact landRegisterEntryOwnedLandSource
    "Der Schuldner ist als Eigentümer eines Grundstücks eingetragen" c.landRegisteredToDebtor,
  fact landRegisterEntryOwnedLandSource "Das Insolvenzverfahren ist eröffnet" c.opened]

def OpeningCase.landRegisterEntryRightsRisk (c : OpeningCase) : Guard := .all [
  fact landRegisterEntryRightsRiskSource
    "Rechte sind für den Schuldner an Grundstücken oder an eingetragenen Rechten eingetragen"
    c.rightsRegisteredForDebtor,
  fact landRegisterEntryRightsRiskSource
    "Ohne die Eintragung ist eine Benachteiligung der Insolvenzgläubiger zu befürchten"
    c.creditorDisadvantageFeared,
  fact landRegisterEntryRightsRiskSource "Das Insolvenzverfahren ist eröffnet" c.opened]

def OpeningCase.courtRequestsEntryExOfficio (c : OpeningCase) : Guard := .all [
  fact courtRequestsEntryExOfficioSource
    "Solche Grundstücke oder Rechte sind dem Insolvenzgericht bekannt" c.landKnownToCourt,
  .any [
    fact landRegisterEntryOwnedLandSource
      "Der Schuldner ist als Eigentümer eines Grundstücks eingetragen" c.landRegisteredToDebtor,
    .all [
      fact landRegisterEntryRightsRiskSource
        "Rechte sind für den Schuldner an Grundstücken oder an eingetragenen Rechten eingetragen"
        c.rightsRegisteredForDebtor,
      fact landRegisterEntryRightsRiskSource
        "Ohne die Eintragung ist eine Benachteiligung der Insolvenzgläubiger zu befürchten"
        c.creditorDisadvantageFeared]]]

def OpeningCase.shipsAndAircraftRegisters (c : OpeningCase) : Guard := .all [
  fact shipsAndAircraftRegistersSource
    "Ein Schiff, ein Schiffsbauwerk oder ein Luftfahrzeug ist in eines der genannten Register eingetragen"
    c.vesselOrAircraftRegistered,
  fact shipsAndAircraftRegistersSource "Das Insolvenzverfahren ist eröffnet" c.opened]

def OpeningCase.appealAgainstRejectionApplicant (c : OpeningCase) : Guard := .all [
  .check "Ein Antragsteller ist bezeichnet" !c.applicant.isEmpty,
  fact appealAgainstRejectionSource "Die Eröffnung des Insolvenzverfahrens ist abgelehnt" c.rejected]

def OpeningCase.appealAgainstRejectionDebtorUnder26 (c : OpeningCase) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !c.debtor.isEmpty,
  fact appealAgainstRejectionSource "Die Eröffnung des Insolvenzverfahrens ist abgelehnt" c.rejected,
  fact appealAgainstRejectionSource "Die Abweisung des Antrags erfolgte nach § 26" c.rejectionUnder26]

def OpeningCase.debtorAppealAgainstOpening (c : OpeningCase) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !c.debtor.isEmpty,
  fact debtorAppealAgainstOpeningSource "Das Insolvenzverfahren ist eröffnet" c.opened]

def OpeningCase.administratorActsSurviveRevocation (c : OpeningCase) : Guard := .all [
  fact administratorActsSurviveRevocationSource
    "Eine den Eröffnungsbeschluss aufhebende Entscheidung ist rechtskräftig" c.revocationLegallyFinal,
  fact administratorActsSurviveRevocationSource
    "Die Rechtshandlung wurde vom Insolvenzverwalter oder ihm gegenüber vorgenommen" c.administratorActMade]

def OpeningCase.findings (c : OpeningCase) : List (Branch String) :=
  [⟨"inso-27-1-administrator-appointed", [administratorAppointedSource], c.debtor,
      "Das Insolvenzgericht ernennt den benannten Insolvenzverwalter", c.administratorAppointed, none⟩,
   ⟨"inso-27-3-noon-fallback", [noonFallbackSource], c.debtor,
      s!"Die Mittagsstunde ({openingHourOrNoon c.openingHour}) gilt als Zeitpunkt der Eröffnung", c.noonFallback, none⟩,
   ⟨"inso-28-1-claim-filing-deadline", [claimFilingDeadlineBoundsSource], c.debtor,
      "Die Anmeldefrist liegt innerhalb der textlichen Wochen- und Monatsgrenzen",
      c.claimFilingDeadlineWithinBounds, none⟩,
   ⟨"inso-28-1-claims-invitation", [claimsFilingInvitationSource], c.debtor,
      "Die Gläubiger sind aufzufordern, ihre Forderungen beim Insolvenzverwalter anzumelden",
      c.claimsFilingInvitation, none⟩,
   ⟨"inso-28-2-notify-security-rights", [notifySecurityRightsSource], c.debtor,
      "Die Gläubiger sind aufzufordern, Sicherungsrechte unverzüglich mitzuteilen",
      c.notifySecurityRights, none⟩,
   ⟨"inso-28-2-liability-culpable-omission",
      [notifySecurityRightsSource, liabilityForCulpableOmissionSource], c.debtor,
      "Wer die Mitteilung schuldhaft unterlässt oder verzögert, haftet für den entstandenen Schaden",
      c.liabilityForCulpableOmission, none⟩,
   ⟨"inso-28-3-pay-administrator", [payAdministratorNotDebtorSource], c.debtor,
      "Verpflichtete haben nicht an den Schuldner, sondern an den Verwalter zu leisten",
      c.payAdministratorNotDebtor, none⟩,
   ⟨"inso-29-1-report-meeting-deadline", [reportMeetingDeadlineSource], c.debtor,
      "Der Berichtstermin liegt innerhalb der Sechs-Wochen- und Drei-Monats-Grenze",
      c.reportMeetingDeadlineWithinBounds, none⟩,
   ⟨"inso-29-1-examination-meeting-window", [examinationMeetingWindowSource], c.debtor,
      "Der Zeitraum zwischen Ablauf der Anmeldefrist und dem Prüfungstermin liegt innerhalb der textlichen Grenzen",
      c.examinationMeetingWindowWithinBounds, none⟩,
   ⟨"inso-29-2-meetings-combined", [meetingsMayBeCombinedSource], c.debtor,
      "Die Termine können verbunden werden", c.meetingsMayBeCombined, none⟩,
   ⟨"inso-30-1-public-notice", [publicNoticeOfOpeningOrderSource], c.debtor,
      "Die Geschäftsstelle macht den Eröffnungsbeschluss sofort öffentlich bekannt",
      c.publiclyAnnounced, none⟩,
   ⟨"inso-30-2-special-service", [specialServiceSource], c.debtor,
      "Der Beschluss wird besonders zugestellt", c.speciallyServed, none⟩,
   ⟨"inso-31-1-register-transmission-opening", [registerTransmissionOpeningSource], c.debtor,
      "Die Geschäftsstelle übermittelt eine Ausfertigung des Eröffnungsbeschlusses an das Registergericht",
      c.registerTransmissionOpening, none⟩,
   ⟨"inso-31-2-register-transmission-dismissal", [registerTransmissionDismissalSource], c.debtor,
      "Die Geschäftsstelle übermittelt eine Ausfertigung des abweisenden Beschlusses an das Registergericht",
      c.registerTransmissionDismissal, none⟩,
   ⟨"inso-32-1-land-register-owned-land", [landRegisterEntryOwnedLandSource], c.debtor,
      "Die Eröffnung ist bei Grundstücken einzutragen, als deren Eigentümer der Schuldner eingetragen ist",
      c.landRegisterEntryOwnedLand, none⟩,
   ⟨"inso-32-1-land-register-rights-risk", [landRegisterEntryRightsRiskSource], c.debtor,
      "Die Eröffnung ist bei den eingetragenen Rechten einzutragen, wenn ohne die Eintragung eine Benachteiligung zu befürchten ist",
      c.landRegisterEntryRightsRisk, none⟩,
   ⟨"inso-32-2-court-requests-entry",
      [courtRequestsEntryExOfficioSource, landRegisterEntryOwnedLandSource,
        landRegisterEntryRightsRiskSource], c.debtor,
      "Das Insolvenzgericht ersucht das Grundbuchamt von Amts wegen um die Eintragung",
      c.courtRequestsEntryExOfficio, none⟩,
   ⟨"inso-33-ships-and-aircraft-registers", [shipsAndAircraftRegistersSource], c.debtor,
      "§ 32 gilt entsprechend für das Schiffsregister, das Schiffsbauregister und das Register für Pfandrechte an Luftfahrzeugen",
      c.shipsAndAircraftRegisters, none⟩,
   ⟨"inso-34-1-appeal-against-rejection-applicant", [appealAgainstRejectionSource], c.debtor,
      "Dem Antragsteller steht die sofortige Beschwerde zu", c.appealAgainstRejectionApplicant, none⟩,
   ⟨"inso-34-1-appeal-against-rejection-debtor-26", [appealAgainstRejectionSource], c.debtor,
      "Dem Schuldner steht die sofortige Beschwerde bei Abweisung nach § 26 zu",
      c.appealAgainstRejectionDebtorUnder26, none⟩,
   ⟨"inso-34-2-debtor-appeal-against-opening", [debtorAppealAgainstOpeningSource], c.debtor,
      "Dem Schuldner steht die sofortige Beschwerde gegen die Eröffnung zu",
      c.debtorAppealAgainstOpening, none⟩,
   ⟨"inso-34-3-administrator-acts-survive-revocation",
      [administratorActsSurviveRevocationSource], c.debtor,
      "Die Wirkungen der Rechtshandlungen des Insolvenzverwalters werden durch die Aufhebung nicht berührt",
      c.administratorActsSurviveRevocation, none⟩]

namespace Examples

def completeOpening : OpeningCase :=
  { debtor := "Anna Berger", applicant := "Anna Berger",
    administratorNamed := "Verwalterin Clara Wolf", openingHour := none,
    claimFilingWeeks := 2, claimFilingMonths := 2,
    reportWeeks := 6, reportMonths := 3, examWeeks := 1, examMonths := 2,
    meetingsCombined := true, opened := .yes,
    claimFilingInvitation := .yes, securityRightsNotificationInvited := .yes,
    culpableOmission := .yes, paymentInstructionToAdministrator := .yes,
    publicNoticeOfOpeningOrder := .yes, specialService := .yes,
    debtorInRegister := .yes,
    landRegisteredToDebtor := .yes, rightsRegisteredForDebtor := .yes,
    creditorDisadvantageFeared := .yes, landKnownToCourt := .yes,
    vesselOrAircraftRegistered := .yes }

def hourGivenOpening : OpeningCase := { completeOpening with openingHour := some 9 }

def claimDeadlineTooShort : OpeningCase := { completeOpening with claimFilingWeeks := 1 }

def claimDeadlineTooManyMonths : OpeningCase := { completeOpening with claimFilingMonths := 4 }

def reportDeadlineTooLate : OpeningCase :=
  { completeOpening with reportWeeks := 7, reportMonths := 4 }

def examWindowOutOfBounds : OpeningCase :=
  { completeOpening with examWeeks := 0, examMonths := 3 }

def meetingsNotCombined : OpeningCase := { completeOpening with meetingsCombined := false }

def dismissalCase : OpeningCase :=
  { debtor := "Gamma GmbH", applicant := "Gamma GmbH", administratorNamed := "",
    opened := .no, rejected := .yes, rejectionUnder26 := .yes,
    debtorInRegister := .yes, dismissalForInsufficientAssets := .yes,
    dismissalDissolvesDebtor := .yes }

def rejectionApplicantCase : OpeningCase :=
  { dismissalCase with rejectionUnder26 := .no }

def landUnknownCase : OpeningCase :=
  { completeOpening with landKnownToCourt := .unknown, landRegisteredToDebtor := .no, rightsRegisteredForDebtor := .unknown, creditorDisadvantageFeared := .no }

def revocationCase : OpeningCase :=
  { completeOpening with opened := .unknown, revocationLegallyFinal := .yes, administratorActMade := .yes }

def unknownCase : OpeningCase := { debtor := "Delta Schmidt" }

theorem opening_hour_fallback_is_noon :
    openingHourOrNoon none = 12 ∧ openingHourOrNoon (some 9) = 9 ∧
    completeOpening.noonFallback.established ∧
    hourGivenOpening.noonFallback.established false := by decide

theorem administrator_appointed_when_opened_and_named :
    completeOpening.administratorAppointed.established ∧
    ({ completeOpening with administratorNamed := "" } :
      OpeningCase).administratorAppointed.established false ∧
    ({ completeOpening with opened := .no } :
      OpeningCase).administratorAppointed.established false := by decide

theorem claim_filing_deadline_bounds :
    completeOpening.claimFilingDeadlineWithinBounds.established ∧
    ({ completeOpening with claimFilingWeeks := 2, claimFilingMonths := 3 } :
      OpeningCase).claimFilingDeadlineWithinBounds.established ∧
    claimDeadlineTooShort.claimFilingDeadlineWithinBounds.established false ∧
    claimDeadlineTooManyMonths.claimFilingDeadlineWithinBounds.established false := by decide

theorem claims_invitation_and_security_notification :
    completeOpening.claimsFilingInvitation.established ∧
    completeOpening.notifySecurityRights.established ∧
    completeOpening.liabilityForCulpableOmission.established ∧
    ({ completeOpening with culpableOmission := .no } :
      OpeningCase).liabilityForCulpableOmission.established false ∧
    ({ completeOpening with claimFilingInvitation := .no } :
      OpeningCase).claimsFilingInvitation.established false := by decide

theorem payment_to_administrator_not_debtor :
    completeOpening.payAdministratorNotDebtor.established ∧
    ({ completeOpening with paymentInstructionToAdministrator := .no } :
      OpeningCase).payAdministratorNotDebtor.established false := by decide

theorem report_meeting_deadline_bounds :
    completeOpening.reportMeetingDeadlineWithinBounds.established ∧
    reportDeadlineTooLate.reportMeetingDeadlineWithinBounds.established false ∧
    ({ completeOpening with reportWeeks := 7 } :
      OpeningCase).reportMeetingDeadlineWithinBounds.established false ∧
    ({ completeOpening with reportMonths := 4 } :
      OpeningCase).reportMeetingDeadlineWithinBounds.established false := by decide

theorem examination_meeting_window_bounds :
    completeOpening.examinationMeetingWindowWithinBounds.established ∧
    examWindowOutOfBounds.examinationMeetingWindowWithinBounds.established false ∧
    ({ completeOpening with examWeeks := 0 } :
      OpeningCase).examinationMeetingWindowWithinBounds.established false ∧
    ({ completeOpening with examMonths := 3 } :
      OpeningCase).examinationMeetingWindowWithinBounds.established false := by decide

theorem meetings_may_be_combined :
    completeOpening.meetingsMayBeCombined.established ∧
    meetingsNotCombined.meetingsMayBeCombined.established false := by decide

theorem public_notice_and_special_service :
    completeOpening.publiclyAnnounced.established ∧
    completeOpening.speciallyServed.established ∧
    ({ completeOpening with publicNoticeOfOpeningOrder := .no } :
      OpeningCase).publiclyAnnounced.established false ∧
    ({ completeOpening with specialService := .no } :
      OpeningCase).speciallyServed.established false := by decide

theorem register_transmission_on_opening_and_dismissal :
    completeOpening.registerTransmissionOpening.established ∧
    dismissalCase.registerTransmissionDismissal.established ∧
    dismissalCase.registerTransmissionOpening.established false ∧
    ({ dismissalCase with dismissalForInsufficientAssets := .no } :
      OpeningCase).registerTransmissionDismissal.established false := by decide

theorem land_register_entry_and_court_request :
    completeOpening.landRegisterEntryOwnedLand.established ∧
    completeOpening.landRegisterEntryRightsRisk.established ∧
    completeOpening.courtRequestsEntryExOfficio.established ∧
    landUnknownCase.courtRequestsEntryExOfficio.established = false ∧
    landUnknownCase.landRegisterEntryOwnedLand.established false := by decide

theorem ships_and_aircraft_registers_corresponding :
    completeOpening.shipsAndAircraftRegisters.established ∧
    ({ completeOpening with vesselOrAircraftRegistered := .no } :
      OpeningCase).shipsAndAircraftRegisters.established false := by decide

theorem appeal_against_rejection :
    dismissalCase.appealAgainstRejectionApplicant.established ∧
    dismissalCase.appealAgainstRejectionDebtorUnder26.established ∧
    rejectionApplicantCase.appealAgainstRejectionApplicant.established ∧
    rejectionApplicantCase.appealAgainstRejectionDebtorUnder26.established false := by decide

theorem debtor_appeal_and_administrator_acts_survive :
    completeOpening.debtorAppealAgainstOpening.established ∧
    revocationCase.administratorActsSurviveRevocation.established ∧
    ({ revocationCase with administratorActMade := .no } :
      OpeningCase).administratorActsSurviveRevocation.established false ∧
    dismissalCase.debtorAppealAgainstOpening.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"inso-" ++ id, description, findings, none, [],
    ["Die Beteiligten und Feststellungen sind synthetisch; gesetzliche Statusfragen sind als Evidence-Prämissen festgestellt und nicht aus anderen Angaben abgeleitet."]⟩

def cases : List PackageCase := [
  demo "opening-complete" "Eröffnung mit benanntem Verwalter, ohne angegebene Stunde, innerhalb der Fristen und mit festgestellten Aufforderungen, Bekanntmachungen und Eintragungen."
    completeOpening.findings,
  demo "opening-hour-given" "Eröffnung mit ausdrücklich angegebener Stunde neun."
    hourGivenOpening.findings,
  demo "claim-deadline-too-short" "Die Anmeldefrist ist auf eine Woche festgesetzt."
    claimDeadlineTooShort.findings,
  demo "claim-deadline-too-many-months" "Die Anmeldefrist ist auf einen Zeitraum von vier Monaten festgesetzt."
    claimDeadlineTooManyMonths.findings,
  demo "report-deadline-too-late" "Der Berichtstermin ist nach sieben Wochen und nach vier Monaten angesetzt."
    reportDeadlineTooLate.findings,
  demo "examination-window-out-of-bounds" "Der Zeitraum zwischen Ablauf der Anmeldefrist und dem Prüfungstermin beträgt null Wochen und drei Monate."
    examWindowOutOfBounds.findings,
  demo "meetings-not-combined" "Berichtstermin und Prüfungstermin sind nicht verbunden."
    meetingsNotCombined.findings,
  demo "dismissal-for-insufficient-assets" "Abweisung mangels Masse bei einer im Register eingetragenen juristischen Person, die durch die Abweisung aufgelöst wird; die Abweisung erfolgt nach § 26."
    dismissalCase.findings,
  demo "rejection-applicant-only" "Die Eröffnung wird abgelehnt, ohne dass die Abweisung nach § 26 erfolgt."
    rejectionApplicantCase.findings,
  demo "land-register-court-unknown" "Die dem Gericht bekannten Grundstücke oder Rechte und die Eintragungsgrundlagen für Grundstücke sind nicht festgestellt beziehungsweise verneint."
    landUnknownCase.findings,
  demo "revocation-administrator-act" "Eine vom Insolvenzverwalter vorgenommene Rechtshandlung nach rechtskräftiger Aufhebung des Eröffnungsbeschlusses."
    revocationCase.findings,
  demo "unknown-opening-order" "Ein Eröffnungsbeschluss, zu dessen gesetzlichen Statusfragen keine Feststellungen vorliegen."
    unknownCase.findings
]

end Examples

def package : Package :=
  ⟨"opening-effects", "Eröffnung, Aufforderungen, Termine, Bekanntmachung und Registerwirkungen nach §§ 27–34 InsO",
    Examples.cases⟩

end GermanLegalLean.InsO.OpeningEffects
