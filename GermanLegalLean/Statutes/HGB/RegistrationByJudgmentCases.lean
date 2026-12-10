import GermanLegalLean.Statutes.HGB.RegistrationByJudgment
import GermanLegalLean.Statutes.HGB.CommercialRegisterFilingCases

namespace GermanLegalLean.HGB.RegistrationByJudgment.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CommercialRegisterFiling.Examples.review with subject := "Handelsregister · Eintragung aufgrund Prozessentscheidung" }

def decisionDate : Moment := ⟨date("2026-03-10"),0⟩
def finalDate : Moment := ⟨date("2026-03-12"),0⟩
def filingDate : Moment := CommercialRegisterFiling.Examples.filedAt
def entryDate : Moment := ⟨date("2026-05-01"),0⟩
def reversalDate : Moment := ⟨date("2026-06-01"),0⟩
def requestDate : Moment := ⟨date("2026-06-02"),0⟩

def matter : EntryMatter :=
  ⟨review,"Entziehung der Vertretungsmacht",CommercialRegister.Examples.official.collection.keeper,
    ["A","B","C"],.yes⟩

def title : JudicialDecision := {
  id := "Mitwirkungsurteil"
  court := "Landgericht Kiel"
  docket := "11 O 1/26"
  subjectId := matter.subjectId
  against := "A"
  obtainedBy := "B"
  content := .requiresParticipation
  decided := .occurred decisionDate
  fromTrialCourt := .yes
  authenticated := .yes
  finalAt := .occurred finalDate
  enforceability := .absent
  setAsideAt := .absent
}

def filing (party : String) (atTime : Moment) : ParticipantApplication :=
  let document := CommercialRegisterFiling.Examples.standard
  ⟨party,matter.subjectId,{ document with filing := { document.filing with acted := .occurred atTime } }⟩

def application : JudgmentBasedApplication :=
  ⟨matter,title,[filing "B" filingDate, filing "C" filingDate],.yes⟩
def relationFound : JudgmentBasedApplication :=
  { application with judgment := { title with content := .determinesRegistrableRelation } }
def wrongRelation : JudgmentBasedApplication :=
  { relationFound with judgment := { relationFound.judgment with subjectId := "Neue Prokura" } }
def noTrialCourt : JudgmentBasedApplication :=
  { application with judgment := { title with fromTrialCourt := .no } }
def finalityOpen : JudgmentBasedApplication :=
  { application with judgment := { title with finalAt := .unknown } }
def merelyIssued : JudgmentBasedApplication :=
  { application with judgment := { title with finalAt := .absent } }
def costsOnly : JudgmentBasedApplication :=
  { merelyIssued with judgment := { merelyIssued.judgment with enforceability := .costsOnly } }
def securityProvided : JudgmentBasedApplication :=
  { merelyIssued with judgment := { merelyIssued.judgment with enforceability := .uponSecurity .yes (.occurred finalDate) } }
def securityMissing : JudgmentBasedApplication :=
  { securityProvided with judgment := { securityProvided.judgment with enforceability := .uponSecurity .yes .absent } }
def securityLate : JudgmentBasedApplication :=
  { securityProvided with judgment := { securityProvided.judgment with enforceability := .uponSecurity .yes (.occurred reversalDate) } }
def interim : JudgmentBasedApplication :=
  { merelyIssued with judgment := { merelyIssued.judgment with enforceability := .interim .yes .yes } }
def interimNotExecuted : JudgmentBasedApplication :=
  { interim with judgment := { interim.judgment with enforceability := .interim .yes .no } }
def onlyOneParticipant : JudgmentBasedApplication :=
  { application with matter := { matter with participants := ["A"] }, applications := [] }
def againstOutsider : JudgmentBasedApplication :=
  { application with judgment := { title with against := "D" } }
def didNotFile : JudgmentBasedApplication :=
  { application with applications := [filing "B" filingDate] }
def wrongApplication : JudgmentBasedApplication :=
  { didNotFile with applications := didNotFile.applications ++ [{ filing "C" filingDate with subjectId := "Andere Gesellschaft" }] }
def unauthenticatedApplication : JudgmentBasedApplication :=
  { didNotFile with applications := didNotFile.applications ++
      [⟨"C",matter.subjectId,CommercialRegisterFiling.Examples.ordinarySignature⟩] }
def paperApplication : JudgmentBasedApplication :=
  { didNotFile with applications := didNotFile.applications ++
      [⟨"C",matter.subjectId,CommercialRegisterFiling.Examples.writtenOnly⟩] }
def otherConditionsUnsatisfied : JudgmentBasedApplication :=
  { application with otherEntryConditionsMet := .no }

def revokedEntry : ExistingJudgmentEntry := {
  application := { application with judgment := { title with setAsideAt := .occurred reversalDate } }
  entryId := "HRA 1234 Laufnummer 3"
  recordedAt := .occurred entryDate
  doneOnBasisOfDecision := .yes
  indicatedCourt := title.court
  indicatedDocket := title.docket
  indicatedDate := some decisionDate.day
}

def correction : RevocationApplication :=
  ⟨revokedEntry,title.id,filing "B" requestDate,.yes,.yes⟩
def reversedParty : RevocationApplication :=
  { correction with filedBy := filing "A" requestDate }
def originalNoteOmitted : RevocationApplication :=
  { correction with original := { revokedEntry with indicatedCourt := "", indicatedDocket := "", indicatedDate := none } }
def originalFilingDefect : RevocationApplication :=
  { correction with original := { revokedEntry with application :=
      { revokedEntry.application with applications := [] } } }
def outsider : RevocationApplication :=
  { correction with filedBy := filing "D" requestDate }
def noPriorEntry : RevocationApplication :=
  { correction with original := { revokedEntry with recordedAt := .absent } }
def differentTitle : RevocationApplication :=
  { correction with challengedJudgmentId := "Anderes Urteil" }
def beforeReversal : RevocationApplication :=
  { correction with filedBy := filing "B" entryDate }
def unknownReversal : RevocationApplication :=
  { correction with original := { revokedEntry with application :=
      { revokedEntry.application with judgment := { title with setAsideAt := .unknown } } } }
def differentColumn : RevocationApplication := { correction with suppliesNoticeInSameColumn := .no }

def objection : ProhibitionObjection := {
  matter := { matter with registrable := .no }
  judgment := { title with id := "Unzulässigkeitsurteil", content := .prohibitsRegistration }
  objector := "B"
  referredTo := "Unzulässigkeitsurteil"
  objectionSubjectId := matter.subjectId
  addressedCourt := matter.registerCourt
  objectionReceived := .occurred filingDate
  entryPlannedAt := entryDate
  objectionStillMaintained := .yes
}
def absentObjection : ProhibitionObjection := { objection with objectionReceived := .absent }
def outsiderObjection : ProhibitionObjection := { objection with objector := "C" }
def wrongCourt : ProhibitionObjection := { objection with addressedCourt := "Anderes Registergericht" }
def wrongProhibition : ProhibitionObjection := { objection with referredTo := "Anderer Titel" }
def lateObjection : ProhibitionObjection := { objection with objectionReceived := .occurred reversalDate }
def withdrawn : ProhibitionObjection := { objection with objectionStillMaintained := .no }
def unknownObjection : ProhibitionObjection := { objection with objectionReceived := .unknown }
def undecidedTitle : ProhibitionObjection :=
  { objection with judgment := { objection.judgment with finalAt := .absent } }
def revokedProhibition : ProhibitionObjection :=
  { objection with judgment := { objection.judgment with setAsideAt := .occurred filingDate } }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem only_a_qualifying_ruling_on_the_same_matter_substitutes_for_the_missing_party :
    (application.substitutionAt entryDate).established ∧ (relationFound.substitutionAt entryDate).established ∧
    (wrongRelation.substitutionAt entryDate).established false ∧ (noTrialCourt.substitutionAt entryDate).established false ∧
    (merelyIssued.substitutionAt entryDate).established false ∧ (costsOnly.substitutionAt entryDate).established false ∧
    (securityProvided.substitutionAt entryDate).established ∧ (securityMissing.substitutionAt entryDate).established false ∧
    (securityLate.substitutionAt entryDate).established false ∧ (interim.substitutionAt entryDate).established ∧
    (interimNotExecuted.substitutionAt entryDate).established false ∧
    (onlyOneParticipant.substitutionAt entryDate).established false ∧
    (againstOutsider.substitutionAt entryDate).established false ∧
    !((finalityOpen.substitutionAt entryDate).established || (finalityOpen.substitutionAt entryDate).established false) := by decide

theorem every_remaining_party_must_file_in_the_applicable_form :
    (application.sufficesAt entryDate).established ∧ (didNotFile.sufficesAt entryDate).established false ∧
    (wrongApplication.sufficesAt entryDate).established false ∧
    (unauthenticatedApplication.sufficesAt entryDate).established false ∧
    (paperApplication.sufficesAt entryDate).established false ∧
    (otherConditionsUnsatisfied.sufficesAt entryDate).established false := by decide

theorem later_reversal_is_noted_on_request_for_the_existing_entry :
    revokedEntry.titleNoted.established ∧ correction.recordRequired.established ∧ correction.correctlyRecorded.established ∧
    originalNoteOmitted.original.titleNoted.established false ∧ originalNoteOmitted.recordRequired.established ∧
    originalFilingDefect.recordRequired.established ∧ reversedParty.recordRequired.established ∧
    outsider.recordRequired.established false ∧ noPriorEntry.recordRequired.established false ∧
    differentTitle.recordRequired.established false ∧ beforeReversal.recordRequired.established false ∧
    !(unknownReversal.recordRequired.established || unknownReversal.recordRequired.established false) ∧
    differentColumn.recordRequired.established ∧ differentColumn.correctlyRecorded.established false := by decide

theorem holder_of_the_live_prohibitory_ruling_must_object_before_entry :
    objection.barsRegistration.established ∧ absentObjection.barsRegistration.established false ∧
    outsiderObjection.barsRegistration.established false ∧ wrongCourt.barsRegistration.established false ∧
    wrongProhibition.barsRegistration.established false ∧ lateObjection.barsRegistration.established false ∧
    withdrawn.barsRegistration.established false ∧ undecidedTitle.barsRegistration.established false ∧
    revokedProhibition.barsRegistration.established false ∧
    !(unknownObjection.barsRegistration.established || unknownObjection.barsRegistration.established false) := by decide

private def row (id details : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"hgb-judgment-entry-" ++ id, details, findings, review.asOf.tick?, [], []⟩

private def outcome (source finding : String) (guard : Guard) : Branch String :=
  review.finding source [source] finding guard

private def substitution (id details : String) (a : JudgmentBasedApplication) : PackageCase :=
  row id details [outcome judgmentSource "Die Prozessentscheidung ersetzt die Mitwirkung der betroffenen Person"
    (a.substitutionAt entryDate)]

private def remaining (id details : String) (a : JudgmentBasedApplication) : PackageCase :=
  row id details [outcome remainingSource "Die Anmeldungen der übrigen Beteiligten genügen zur Eintragung"
    (a.sufficesAt entryDate)]

private def reversal (id details : String) (r : RevocationApplication) : PackageCase := row id details [
  outcome revocationSource "Die spätere Aufhebung ist auf den Antrag im Register einzutragen" r.recordRequired,
  review.finding "reversal-in-same-column" [revocationSource] "Die Aufhebung ist in der richtigen Spalte vermerkt"
    r.correctlyRecorded]

private def prohibition (id details : String) (o : ProhibitionObjection) : PackageCase :=
  row id details [outcome prohibitionSource "Die Eintragung ist aufgrund des Widerspruchs gesperrt" o.barsRegistration]

def cases : List PackageCase := [
  substitution "final-cooperation-judgment" "Ein rechtskräftiges Prozessurteil stellt die Mitwirkungspflicht fest." application,
  substitution "declared-registrable-relation" "Ein rechtskräftiges Urteil stellt das konkret einzutragende Rechtsverhältnis fest." relationFound,
  substitution "different-relation" "Die Prozessentscheidung betrifft eine andere Registerangelegenheit." wrongRelation,
  substitution "wrong-court-kind" "Die Aufgaben des Prozessgerichts sind für die Entscheidung nicht gegeben." noTrialCourt,
  substitution "unresolved-finality" "Die Rechtskraft ist offen und eine Vollstreckbarkeit fehlt." finalityOpen,
  substitution "merely-issued" "Die Entscheidung ist ergangen und weder rechtskräftig noch vollstreckbar." merelyIssued,
  substitution "costs-only" "Nur die Kostenentscheidung ist vorläufig vollstreckbar." costsOnly,
  substitution "security-provided" "Die für die Vollstreckbarkeit vorgeschriebene Sicherheit ist vor Eintragung geleistet." securityProvided,
  substitution "security-absent" "Die für die Vollstreckbarkeit vorgeschriebene Sicherheit ist nicht geleistet." securityMissing,
  substitution "security-too-late" "Die Sicherheit wird erst nach der beabsichtigten Eintragung geleistet." securityLate,
  substitution "enforceable-interim-order" "Die einschlägige einstweilige Verfügung ist vollziehbar." interim,
  substitution "unexecuted-interim-order" "Die Voraussetzungen des Vollzugs der einschlägigen einstweiligen Verfügung fehlen." interimNotExecuted,
  substitution "only-one-participant" "Die Entscheidung ergeht gegen die einzige anmeldepflichtige Person." onlyOneParticipant,
  substitution "against-outsider" "Der Titel richtet sich gegen eine am Anmeldevorgang unbeteiligte Person." againstOutsider,
  remaining "all-remaining-file" "Beide übrigen Beteiligten melden den Gegenstand elektronisch in öffentlich beglaubigter Form an." application,
  remaining "only-one-remaining-filed" "Eine der zwei übrigen anmeldepflichtigen Personen meldet gar nicht an." didNotFile,
  remaining "different-filing-subject" "Die Anmeldung eines Beteiligten betrifft eine andere Registerangelegenheit." wrongApplication,
  remaining "ordinary-signature" "Die Anmeldung hat nur eine einfache Unterschrift." unauthenticatedApplication,
  remaining "paper-only" "Die Anmeldung eines Beteiligten geht nur in Papierform ein." paperApplication,
  remaining "other-conditions-missing" "Eine gesetzliche Eintragungsvoraussetzung fehlt trotz vollständiger Anmeldungen." otherConditionsUnsatisfied,
  reversal "applicant-requests-annotation" "Ein übriger Beteiligter weist die Aufhebung nach und beantragt den Vermerk." correction,
  reversal "original-defendant-requests-annotation" "Die durch den Titel ersetzte Person beantragt den Aufhebungsvermerk." reversedParty,
  reversal "original-title-not-noted" "Der ursprüngliche Titelvermerk fehlt, die Eintragung beruhte auf dem Titel." originalNoteOmitted,
  reversal "original-filing-defective" "Trotz eines ursprünglichen Anmeldemangels erfolgte die Eintragung nachweislich aufgrund des später aufgehobenen Titels." originalFilingDefect,
  reversal "outsider-applicant" "Eine am Anmeldevorgang unbeteiligte Person beantragt den Vermerk." outsider,
  reversal "never-entered" "Eine auf dieser Entscheidung beruhende Eintragung kam nie zustande." noPriorEntry,
  reversal "another-title-reversed" "Der Aufhebungsnachweis bezeichnet einen anderen Titel." differentTitle,
  reversal "request-before-reversal" "Der Antrag geht vor der Aufhebung des Titels ein." beforeReversal,
  reversal "unknown-reversal" "Ob die ursprüngliche Entscheidung aufgehoben wurde, steht noch nicht fest." unknownReversal,
  reversal "different-column" "Die Aufhebung ist als solche vermerkt, aber in einer anderen Registerspalte." differentColumn,
  prohibition "holder-objects-in-time" "Die Person, die das wirksame Unzulässigkeitsurteil erwirkt hat, widerspricht rechtzeitig beim Registergericht." objection,
  prohibition "no-objection" "Die Person, die das Unzulässigkeitsurteil erwirkt hat, widerspricht nicht." absentObjection,
  prohibition "other-person-objects" "Eine andere Person widerspricht unter Verweis auf das Unzulässigkeitsurteil." outsiderObjection,
  prohibition "different-register-court" "Der Widerspruch erreicht nur ein anderes Registergericht." wrongCourt,
  prohibition "objection-relies-on-another-title" "Der Widerspruch bezeichnet einen anderen Titel." wrongProhibition,
  prohibition "objection-after-entry" "Der Widerspruch geht erst nach der beabsichtigten Eintragung ein." lateObjection,
  prohibition "objection-withdrawn" "Der rechtzeitig erhobene Widerspruch ist vor Eintragung zurückgenommen." withdrawn,
  prohibition "objection-unconfirmed" "Ob überhaupt ein Widerspruch einging, ist offen." unknownObjection,
  prohibition "prohibition-not-yet-enforceable" "Das Unzulässigkeitsurteil ist noch nicht rechtskräftig oder vollstreckbar." undecidedTitle,
  prohibition "prohibition-already-reversed" "Das herangezogene Unzulässigkeitsurteil ist vor der Eintragung aufgehoben worden." revokedProhibition
]

end GermanLegalLean.HGB.RegistrationByJudgment.Examples

namespace GermanLegalLean.HGB.RegistrationByJudgment

def package : BGB.Package :=
  ⟨"registration-by-judgment", "Registereintragung aufgrund gerichtlicher Entscheidung nach § 16 HGB", Examples.cases⟩

end GermanLegalLean.HGB.RegistrationByJudgment
