import GermanLegalLean.Statutes.HGB.PartnershipManagement
import GermanLegalLean.Statutes.HGB.GeneralPartnershipCases

namespace GermanLegalLean.HGB.PartnershipManagement
namespace Examples

def company := GeneralPartnership.Examples.ohg
def office : Office := ⟨"Elena Kern",.yes,.yes⟩
def colleague : Office := ⟨"Franz Linden",.yes,.yes⟩
def third : Office := ⟨"Mira Seifert",.no,.no⟩
def largerCompany : GeneralPartnership.Company :=
  { company with partners := company.partners ++ [⟨third.partner,.yes⟩] }

def byLaw : Governance := ⟨company,.statutory,[office,colleague]⟩
def byDoubt : Governance := { byLaw with arrangement := .assignedInDoubt }
def joint : Governance := ⟨largerCompany,.jointlyAssigned,[office,colleague,third]⟩
def authorityOpen : Governance := { byLaw with arrangement := .unresolved }

def ordinary : Transaction :=
  ⟨"Einkauf",office.partner,⟨date("2026-03-15"),500⟩,.yes,[],.yes,.no,[],.yes,.no⟩
def actorConsent : Consent := ⟨ordinary.id,office.partner,.occurred ⟨date("2026-03-15"),0⟩⟩
def otherConsent : Consent := { actorConsent with partner := colleague.partner }
def thirdConsent : Consent := { actorConsent with partner := third.partner }
def approved : Transaction := { ordinary with consents := [actorConsent,otherConsent] }
def extraordinary : Transaction :=
  { approved with partOfOrdinaryBusiness := .no, properlyAdoptedResolution := .yes }
def extraordinaryMissing : Transaction := { extraordinary with consents := [actorConsent] }
def extraordinaryThree : Transaction := { extraordinary with consents := [actorConsent,otherConsent,thirdConsent] }
def informalConsent : Transaction := { extraordinary with properlyAdoptedResolution := .no }
def declined : Transaction := { approved with consents := [actorConsent] }
def consentOpen : Transaction := { declined with consentHistoryComplete := .unknown }
def emergency : Transaction := { declined with delayEndangersCompanyOrProperty := .yes }
def emergencyExtraordinary : Transaction := { emergency with partOfOrdinaryBusiness := .no }
def opposing : Objection := ⟨ordinary.id,colleague.partner,.occurred ⟨date("2026-03-15"),100⟩⟩
def opposed : Transaction := { ordinary with objections := [opposing] }
def lateObjection : Transaction :=
  { ordinary with objections := [{ opposing with received := .occurred ⟨date("2026-03-15"),700⟩ }] }
def unrelatedObjection : Transaction := { ordinary with objections := [{ opposing with subjectId := "Verkauf" }] }
def nonManager : Transaction := { ordinary with actor := third.partner }
def unassignedRevoke : Governance := { byLaw with roster := [{ office with ableToGrantOrParticipate := .no },colleague] }

def courtWithdrawal : Withdrawal :=
  ⟨office.partner,[colleague.partner],.specifiedTasks ["Anlagegeschäft"],.yes,
    .occurred ⟨date("2026-04-04"),0⟩,.occurred ⟨date("2026-04-15"),0⟩,.yes,.no,.no,.yes⟩
def noCourtOrder : Withdrawal := { courtWithdrawal with effectiveOrder := .absent }
def seriousCauseOpen : Withdrawal := { courtWithdrawal with grossBreach := .unknown }
def importantOtherCause : Withdrawal :=
  { courtWithdrawal with grossBreach := .no, anotherImportantCause := .yes }
def unable : Withdrawal := { courtWithdrawal with grossBreach := .no, unableToManageProperly := .yes }
def noReason : Withdrawal := { courtWithdrawal with grossBreach := .no }
def orderTooBroad : Withdrawal := { courtWithdrawal with extent := .entirely, extentJustified := .no }
def completeWithdrawal : Withdrawal := { courtWithdrawal with extent := .entirely }
def noApplicant : Withdrawal := { courtWithdrawal with applicants := [] }

def resignation : Resignation :=
  ⟨"Kündigung A",office.partner,byLaw.companyId,.specifiedTasks ["Baustelle"],.occurred ⟨date("2026-07-14"),0⟩,
    .yes,.yes,.yes,.no,.no⟩
def illTimed : Resignation := { resignation with arrangementsPossible := .no, damageFromIllTiming := .yes }
def urgentResignation : Resignation := { illTimed with importantCauseForIllTiming := .yes }
def unjustifiedResignation : Resignation := { resignation with importantCause := .no }
def damageOpen : Resignation := { illTimed with damageFromIllTiming := .unknown }

set_option maxHeartbeats 850000

theorem default_assigns_each_actual_partner_management :
    (byLaw.statutorilyHoldsOffice office.partner).established ∧
    (byLaw.statutorilyHoldsOffice colleague.partner).established ∧
    (byLaw.statutorilyHoldsOffice third.partner).established false ∧
    (byLaw.individualOffice office.partner).established ∧
    (joint.individualOffice office.partner).established false ∧
    (byDoubt.individualInDoubt office.partner).established := by decide

theorem ordinary_and_extraordinary_business_apply_different_approvals :
    (ordinary.ordinaryAuthorized byLaw).established ∧
    (extraordinary.extraordinaryAuthorized byLaw).established ∧
    (extraordinaryMissing.extraordinaryAuthorized byLaw).established false ∧
    (informalConsent.extraordinaryAuthorized byLaw).established false ∧
    (extraordinary.extraordinaryAuthorized joint).established false ∧
    (extraordinaryThree.extraordinaryAuthorized joint).established ∧
    (emergencyExtraordinary.extraordinaryAuthorized joint).established false := by decide

theorem procuration_grant_emergency_and_revocation_are_distinct :
    (approved.mayGrantProcuration byLaw).established ∧
    (declined.mayGrantProcuration byLaw).established false ∧
    !((consentOpen.mayGrantProcuration byLaw).established || (consentOpen.mayGrantProcuration byLaw).established false) ∧
    (emergency.mayGrantProcuration byLaw).established ∧
    (declined.mayRevokeProcuration byLaw).established ∧
    (declined.mayRevokeProcuration unassignedRevoke).established false := by decide

theorem timely_objection_only_for_same_transaction_by_other_manager :
    (opposed.mustRefrainAfterObjection byLaw).established ∧
    (opposed.ordinaryAuthorized byLaw).established false ∧
    (lateObjection.mustRefrainAfterObjection byLaw).established false ∧
    (unrelatedObjection.mustRefrainAfterObjection byLaw).established false := by decide

theorem joint_office_requires_consents_or_actual_delay_risk :
    (approved.jointOfficeAllows joint).established ∧
    (declined.jointOfficeAllows joint).established false ∧
    (emergency.jointOfficeAllows joint).established ∧
    (nonManager.jointOfficeAllows joint).established false := by decide

theorem effective_withdrawal_needs_court_application_and_justified_extent :
    (courtWithdrawal.effective byLaw).established ∧
    (completeWithdrawal.effective byLaw).established ∧
    (noCourtOrder.effective byLaw).established false ∧
    (noApplicant.effective byLaw).established false ∧
    (noReason.effective byLaw).established false ∧
    (orderTooBroad.effective byLaw).established false ∧
    (importantOtherCause.effective byLaw).established ∧
    (unable.effective byLaw).established ∧ unable.statutoryCauseExample.established ∧
    importantOtherCause.statutoryCauseExample.established false := by decide

theorem justified_resignation_remains_effective_when_timing_causes_liability :
    (resignation.effectiveDespiteWaiver byLaw).established ∧ (resignation.permissibleTiming byLaw).established ∧
    (unjustifiedResignation.effective byLaw).established false ∧ (illTimed.effective byLaw).established ∧
    (illTimed.permissibleTiming byLaw).established false ∧ (illTimed.owesDamages byLaw).established ∧
    (urgentResignation.permissibleTiming byLaw).established ∧ (urgentResignation.owesDamages byLaw).established false ∧
    !((damageOpen.owesDamages byLaw).established || (damageOpen.owesDamages byLaw).established false) := by decide

private def row (id details : String) (g : Governance) (t : Transaction)
    (w : Withdrawal := courtWithdrawal) (n : Resignation := resignation) : BGB.PackageCase :=
  let check := g.company.assessment
  ⟨"hgb-partnership-management-" ++ id,details,[
    check.finding officeSource [officeSource] "Die gesetzliche Geschäftsführungsberechtigung und -pflicht trifft diesen Gesellschafter"
      (g.statutorilyHoldsOffice t.actor),
    check.finding ordinarySource [ordinarySource] "Das gewöhnliche Geschäft darf vorgenommen werden" (t.ordinaryAuthorized g),
    check.finding extraordinarySource [extraordinarySource] "Das außergewöhnliche Geschäft ist aufgrund eines Beschlusses aller Gesellschafter zulässig"
      (t.extraordinaryAuthorized g),
    check.finding grantSource [grantSource] "Die Bestellung eines Prokuristen ist im Innenverhältnis zulässig" (t.mayGrantProcuration g),
    check.finding revokeSource [revokeSource] "Dieser Gesellschafter darf die Prokura widerrufen" (t.mayRevokeProcuration g),
    check.finding individualSource [individualSource] "Der Gesellschafter ist einzelgeschäftsführungsbefugt" (g.individualOffice t.actor),
    check.finding doubtfulSource [doubtfulSource] "Die Zweifelsregel ordnet Einzelgeschäftsführung an" (g.individualInDoubt t.actor),
    check.finding objectionSource [objectionSource] "Ein wirksamer Widerspruch gebietet, das konkret bezeichnete Geschäft zu unterlassen"
      (t.mustRefrainAfterObjection g),
    check.finding jointSource [jointSource] "Die gemeinschaftliche Geschäftsführung erlaubt die konkrete Tätigkeit" (t.jointOfficeAllows g),
    check.finding withdrawalSource [withdrawalSource] "Die gerichtliche Entscheidung entzieht die bezeichnete Geschäftsführungsbefugnis"
      (w.effective g),
    check.finding examplesSource [examplesSource] "Grobe Pflichtverletzung oder Unfähigkeit bilden einen gesetzlichen Regelgrund"
      w.statutoryCauseExample,
    check.finding resignationSource [resignationSource] "Die Geschäftsführung wurde aus wichtigem Grund im bezeichneten Umfang gekündigt"
      (n.effective g),
    check.finding timingSource [timingSource] "Der Zeitpunkt der Kündigung ist zulässig" (n.permissibleTiming g),
    check.finding "effective-despite-waiver" [timingSource] "Der wichtige Grund wahrt die Kündigung trotz Verzichts"
      (n.effectiveDespiteWaiver g),
    check.finding "damages-for-untimeliness" [timingSource] "Die unzeitige Kündigung löst Ersatz des verursachten Schadens aus"
      (n.owesDamages g)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ordinary" "Die einzelgeschäftsführungsbefugte Gesellschafterin nimmt einen laufenden Einkauf vor." byLaw ordinary,
  row "doubt" "Mehrere geschäftsführungsbefugte Gesellschafter haben die Ausübungsform nicht eindeutig vereinbart." byDoubt ordinary,
  row "authority-open" "Die gesellschaftsvertragliche Geschäftsführungsregelung ist ungeklärt." authorityOpen ordinary,
  row "extraordinary" "Alle Gesellschafter beschließen wirksam das ungewöhnliche Geschäft." byLaw extraordinary,
  row "one-consent-missing" "Für das außergewöhnliche Geschäft fehlt die Zustimmung eines Gesellschafters." byLaw extraordinaryMissing,
  row "informal-consent" "Alle Gesellschafter sind einverstanden, ein wirksamer Beschluss liegt jedoch noch nicht vor." byLaw informalConsent,
  row "extraordinary-all-partners" "Auch die gesellschaftsvertraglich ausgeschlossene Mitgesellschafterin hat dem außergewöhnlichen Geschäft zugestimmt." joint extraordinaryThree,
  row "procuration-grant" "Alle geschäftsführungsbefugten Gesellschafter stimmen der Prokuraerteilung zu." byLaw approved,
  row "procuration-no-unanimity" "Die anderen Geschäftsführer haben der Prokuraerteilung nicht zugestimmt. Ein für die Erteilung Beteiligter kann die Prokura widerrufen." byLaw declined,
  row "consent-open" "Die Zustimmungsnachweise für eine vorgesehene Bestellung sind unvollständig." byLaw consentOpen,
  row "procuration-emergency" "Mit dem Aufschub der Prokuraerteilung wäre das Gesellschaftsvermögen gefährdet." byLaw emergency,
  row "not-authorized-to-revoke" "Die handelnde Person ist von der Mitwirkung an der Prokuraerteilung ausgeschlossen." unassignedRevoke ordinary,
  row "effective-objection" "Ein anderer Geschäftsführer widerspricht dem konkreten Einkauf vor seiner Vornahme." byLaw opposed,
  row "late-objection" "Der Widerspruch wird erst nach Vornahme des Geschäfts wirksam." byLaw lateObjection,
  row "unrelated-objection" "Der erhobene Widerspruch betrifft ein anderes Geschäft." byLaw unrelatedObjection,
  row "joint-managers-consent" "Sämtliche Geschäftsführungsbefugten stimmen gemeinsam zu." joint approved,
  row "joint-consent-missing" "Ein Gesamtgeschäftsführer stimmt nicht zu. Aufschub gefährdet das Vermögen nicht." joint declined,
  row "joint-emergency" "Die Handlung eines Gesamtgeschäftsführers duldet keinen Aufschub." joint emergency,
  row "nonmanager-cannot-act" "Eine ausgeschlossene Gesellschafterin versucht das gewöhnliche Geschäft vorzunehmen." joint nonManager,
  row "court-order" "Das Gericht entzieht nach Antrag und grober Pflichtverletzung einen bestimmten Geschäftsführungsbereich." byLaw ordinary,
  row "no-court-order" "Ein wichtiger Grund und der Antrag liegen vor. Eine wirksame gerichtliche Entscheidung fehlt." byLaw ordinary (w := noCourtOrder),
  row "cause-open" "Die behauptete grobe Pflichtverletzung steht noch nicht fest." byLaw ordinary (w := seriousCauseOpen),
  row "unable-to-manage" "Das Gericht stellt die Unfähigkeit zur ordnungsgemäßen Geschäftsführung fest." byLaw ordinary (w := unable),
  row "another-important-cause" "Ein sonstiger wichtiger Grund rechtfertigt den Entzug." byLaw ordinary (w := importantOtherCause),
  row "withdrawal-too-broad" "Die gerichtliche Maßnahme erfasst mehr Tätigkeiten als sachlich gerechtfertigt." byLaw ordinary (w := orderTooBroad),
  row "resignation-despite-waiver" "Die Gesellschaft kann nach einer begründeten Teilkündigung trotz früheren Verzichts anderweit vorsorgen." byLaw ordinary,
  row "resignation-without-cause" "Die Geschäftsführerin kündigt ohne wichtigen Grund." byLaw ordinary (n := unjustifiedResignation),
  row "termination-ill-timed" "Die begründete Kündigung zur Unzeit verursacht mangels Grund gerade für diesen Zeitpunkt einen Schaden." byLaw ordinary (n := illTimed),
  row "important-cause-for-timing" "Ein wichtiger Grund rechtfertigt auch den Zeitpunkt der Kündigung." byLaw ordinary (n := urgentResignation),
  row "damage-open" "Ob durch die unzeitige Kündigung ein Schaden entstanden ist, steht noch nicht fest." byLaw ordinary (n := damageOpen)
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-management","Geschäftsführungsbefugnis und ihr Ende nach § 116 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipManagement
