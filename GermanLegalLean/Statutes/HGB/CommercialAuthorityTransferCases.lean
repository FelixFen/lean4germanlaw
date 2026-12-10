import GermanLegalLean.Statutes.HGB.CommercialAuthorityTransfer
import GermanLegalLean.Statutes.HGB.CommercialAuthorityCases

namespace GermanLegalLean.HGB.CommercialAuthorityTransfer
namespace Examples

def base := CommercialAuthority.Examples.review
def noConsent : Review := ⟨base.grant,"Übertragung A",base.agent,"Franz Linden",
  ⟨date("2026-03-20"),0⟩,.occurred ⟨date("2026-03-15"),0⟩,.assignment,none⟩
def consent : Consent := ⟨base.actingFor,noConsent.transferId,base.agent,noConsent.transferee,
  .occurred ⟨date("2026-03-14"),0⟩,.yes,.yes⟩
def approved : Review := { noConsent with consent := some consent }
def laterApproval : Consent := { consent with effective := .occurred ⟨date("2026-03-17"),0⟩ }
def ratified : Review := { approved with consent := some laterApproval }
def pending : Review := { ratified with asOf := ⟨date("2026-03-16"),0⟩ }
def otherPerson : Review := { approved with transferee := "Helene Winter" }
def otherTransfer : Review := { approved with transferId := "Übertragung B" }
def wrongPrincipal : Consent := { consent with principal := "Andere Inhaberin" }
def noHolderConsent : Review := { approved with consent := some wrongPrincipal }
def disputedConsent : Review := { approved with consent := some { consent with attributableToHolder := .disputed } }
def revokedConsent : Review := { approved with consent := some { consent with remainsEffectiveForTransfer := .no } }
def notAuthorised : Review := { approved with grant := { approved.grant with inForce := .no } }
def subauthority : Review := { noConsent with transaction := .subauthority }
def newGrant : Review := { noConsent with transaction := .independentGrant }

set_option maxHeartbeats 600000

theorem transfer_requires_consent_for_that_holder_assignment_and_transferee :
    noConsent.barredForLackOfConsent.established ∧ approved.canTransfer.established ∧
    otherPerson.canTransfer.established false ∧ otherTransfer.canTransfer.established false ∧
    noHolderConsent.canTransfer.established false ∧ revokedConsent.canTransfer.established false := by decide

theorem approval_is_assessed_at_cutoff_and_does_not_replace_an_existing_authority :
    ratified.canTransfer.established ∧ pending.barredForLackOfConsent.established ∧
    notAuthorised.requiresConsent.established false ∧ notAuthorised.canTransfer.established false ∧
    !(disputedConsent.canTransfer.established || disputedConsent.canTransfer.established false) := by decide

theorem separate_grant_and_subauthority_are_outside_this_assignment_rule :
    subauthority.requiresConsent.established false ∧ newGrant.requiresConsent.established false ∧
    subauthority.barredForLackOfConsent.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment :=
    ⟨r.grant.operation.business.operator,r.asOf,r.grant.operation.pinnedVersionApplies⟩
  ⟨"hgb-commercial-authority-transfer-" ++ id,details,[
    a.finding transferSource [transferSource] "Die Übertragung der bestehenden Vollmacht bedarf der Zustimmung des Inhabers"
      r.requiresConsent,
    a.finding "holder-consent" [transferSource] "Die Zustimmung des Inhabers gilt für diese Übertragung" r.holderConsent,
    a.finding "transfer-allowed" [transferSource] "Die konkrete Handlungsvollmacht kann mit Zustimmung übertragen werden" r.canTransfer,
    a.finding "barred-without-consent" [transferSource] "Die Übertragung scheitert an der fehlenden Zustimmung"
      r.barredForLackOfConsent],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "no-consent" "Die Bevollmächtigte will ohne Zustimmung des Inhabers ihre bestehende Handlungsvollmacht übertragen." noConsent,
  row "prior-consent" "Der Inhaber willigt in die genau bezeichnete Übertragung ein." approved,
  row "later-approval" "Der Inhaber genehmigt die konkrete Übertragung nachträglich." ratified,
  row "approval-not-yet-effective" "Die nachträgliche Genehmigung liegt beim Prüfzeitpunkt noch nicht vor." pending,
  row "another-recipient" "Die Zustimmung erfasst eine andere Person als vorgesehen." otherPerson,
  row "another-transaction" "Die Erklärung des Inhabers bezieht sich auf einen anderen Übertragungsvorgang." otherTransfer,
  row "other-holder" "Ein anderer Geschäftsinhaber erklärt die Zustimmung." noHolderConsent,
  row "consent-disputed" "Die Zurechnung der Erklärung an den Inhaber ist streitig." disputedConsent,
  row "consent-revoked" "Die zunächst erteilte Einwilligung gilt für die Übertragung nicht mehr." revokedConsent,
  row "no-existing-authority" "Die ursprünglich erteilte Vollmacht ist beim Übertragungsversuch bereits erloschen." notAuthorised,
  row "subauthority" "Die Bevollmächtigte will unter Beibehaltung der eigenen Vollmacht eine Untervollmacht erteilen." subauthority,
  row "independent-grant" "Der Inhaber prüft die eigenständige Erteilung an eine weitere Person." newGrant
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-authority-transfer","Zustimmung zur Übertragung einer Handlungsvollmacht nach § 58 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAuthorityTransfer
