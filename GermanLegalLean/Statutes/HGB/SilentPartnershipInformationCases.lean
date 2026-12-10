import GermanLegalLean.Statutes.HGB.SilentPartnershipInformation

namespace GermanLegalLean.HGB.SilentPartnershipInformation
namespace Examples

def base : Relationship :=
  ⟨⟨"Stille Beteiligung am Betrieb A",⟨date("2026-04-04"),0⟩,.yes⟩,"Inhaberin A","Stiller Gesellschafter B",.yes⟩
def request : Request := ⟨base,base.silentPartner,base.businessOwner⟩
def thirdParty : Request := { request with claimant := "Darlehensgeber C" }
def wrongRespondent : Request := { request with respondent := "Mitarbeiter D" }
def disputedParticipation : Request :=
  { request with relationship := { base with entitlementFromParticipation := .disputed } }
def accounts : Accounts := ⟨.yes⟩
def differentAccounts : Accounts := ⟨.no⟩
def accountsOpen : Accounts := ⟨.unknown⟩
def ordinary : MembershipNeed := .ordinary .yes
def notNecessary : MembershipNeed := .ordinary .no
def necessityOpen : MembershipNeed := .ordinary .unknown
def mismanagement : MembershipNeed := .investigateMismanagement .yes .yes
def speculation : MembershipNeed := .investigateMismanagement .no .yes
def unrelatedInquiry : MembershipNeed := .investigateMismanagement .yes .no
def normalScheduling : Clause := ⟨.yes,.inspection,.no,.no⟩
def exclusion : Clause := ⟨.yes,.annualCopy,.yes,.no⟩
def restriction : Clause := ⟨.yes,.managementInformation,.no,.yes⟩
def disputedRestriction : Clause := ⟨.yes,.inspection,.no,.disputed⟩

set_option maxHeartbeats 600000

theorem copy_is_owed_to_entitled_silent_partner_by_business_owner :
    (request.annualCopy accounts).established ∧ (thirdParty.annualCopy accounts).established false ∧
    (wrongRespondent.annualCopy accounts).established false ∧ (request.annualCopy differentAccounts).established false ∧
    !((disputedParticipation.annualCopy accounts).established ||
      (disputedParticipation.annualCopy accounts).established false) := by decide

theorem inspection_requires_records_related_to_verifying_annual_statements :
    (request.inspectSupportingRecords accounts .yes).established ∧
    (request.inspectSupportingRecords accounts .no).established false ∧
    (request.inspectSupportingRecords differentAccounts .yes).established false ∧
    !((request.inspectSupportingRecords accounts .unknown).established ||
      (request.inspectSupportingRecords accounts .unknown).established false) := by decide

theorem necessary_membership_information_does_not_require_mismanagement :
    (request.managementInformation .yes ordinary).established ∧
    (request.managementInformation .yes mismanagement).established ∧
    (request.managementInformation .yes speculation).established false ∧
    (request.managementInformation .yes unrelatedInquiry).established false ∧
    (request.managementInformation .no ordinary).established false ∧
    !((request.managementInformation .yes necessityOpen).established ||
      (request.managementInformation .yes necessityOpen).established false) := by decide

theorem statutory_rights_cannot_be_excluded_or_restricted_impermissibly :
    (exclusion.ineffective request).established ∧ (restriction.ineffective request).established ∧
    (normalScheduling.ineffective request).established false ∧
    !((disputedRestriction.ineffective request).established ||
      (disputedRestriction.ineffective request).established false) := by decide

private def row (id details : String) (r : Request := request) (a : Accounts := accounts)
    (records : Evidence := .yes) (matter : Evidence := .yes) (need : MembershipNeed := ordinary)
    (clause : Clause := normalScheduling) : BGB.PackageCase :=
  let check := r.relationship.assessment
  ⟨"hgb-silent-partnership-information-" ++ id,details,[
    check.finding copySource [copySource] "Der stille Gesellschafter kann vom Inhaber eine Abschrift des Jahresabschlusses verlangen"
      (r.annualCopy a),
    check.finding inspectionSource [inspectionSource] "Der stille Gesellschafter darf zur Abschlussprüfung in die zugehörigen Unterlagen einsehen"
      (r.inspectSupportingRecords a records),
    check.finding informationSource [informationSource] "Der stille Gesellschafter kann die erforderliche Auskunft verlangen"
      (r.managementInformation matter need),
    check.finding mandatorySource [mandatorySource] "Die ausschließende oder gesetzeswidrig beschränkende Vertragsklausel ist unwirksam"
      (clause.ineffective r)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "copy-and-inspection" "Der stille Gesellschafter verlangt vom Geschäftsinhaber den Jahresabschluss und zugehörige Buchungsunterlagen.",
  row "third-party" "Ein Darlehensgeber ohne stille Beteiligung verlangt denselben Jahresabschluss." thirdParty,
  row "wrong-respondent" "Die Ansprüche werden gegen einen Mitarbeiter statt gegen die Inhaberin gerichtet." wrongRespondent,
  row "disputed-participation" "Ob eine stille Beteiligung mit Informationsberechtigung besteht, ist streitig." disputedParticipation,
  row "different-accounts" "Verlangt wird ein Abschluss ohne Bezug zu der Beteiligung." (a := differentAccounts),
  row "account-classification-open" "Ob die angeforderten Unterlagen ein einschlägiger Jahresabschluss sind, ist offen." (a := accountsOpen),
  row "unrelated-records" "Die zusätzlich verlangten Unterlagen gehören nicht zur Prüfung des Jahresabschlusses." (records := .no),
  row "records-open" "Der Bezug der verlangten Unterlagen zur Abschlussprüfung ist ungeklärt." (records := .unknown),
  row "ordinary-membership-information" "Die Auskunft ist für die Ausübung eines Mitgliedschaftsrechts erforderlich.",
  row "mismanagement" "Begründete Anzeichen unredlicher Geschäftsführung machen die einschlägige Auskunft erforderlich." (need := mismanagement),
  row "unsupported-speculation" "Es gibt keine Anhaltspunkte für den behaupteten Verdacht. Die Auskunft wird nur deswegen verlangt." (need := speculation),
  row "inquiry-unrelated-to-suspicion" "Die begehrte Information dient der Prüfung des begründeten Verdachts nicht." (need := unrelatedInquiry),
  row "unrelated-matter" "Die Information betrifft eine private Angelegenheit außerhalb der stillen Gesellschaft." (matter := .no),
  row "information-not-needed" "Die Auskunft ist zur Wahrnehmung von Mitgliedschaftsrechten nicht erforderlich." (need := notNecessary),
  row "necessity-open" "Ob die Information für das benannte Mitgliedschaftsrecht erforderlich ist, steht noch nicht fest." (need := necessityOpen),
  row "exclusion" "Der Gesellschaftsvertrag schließt das Recht auf Abschrift des Jahresabschlusses aus." (clause := exclusion),
  row "impermissible-limitation" "Eine Vertragsklausel beschränkt das erforderliche Auskunftsrecht entgegen dem Gesetz." (clause := restriction),
  row "limitation-disputed" "Die Parteien streiten über den beschränkenden Inhalt einer Klausel." (clause := disputedRestriction)
]

end Examples

def package : BGB.Package :=
  ⟨"silent-partnership-information","Informationsrecht des stillen Gesellschafters nach §§ 233, 166 HGB",Examples.cases⟩

end GermanLegalLean.HGB.SilentPartnershipInformation
