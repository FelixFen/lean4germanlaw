import GermanLegalLean.Statutes.HGB.ProcurationLifecycle
import GermanLegalLean.Statutes.HGB.ProcurationGrantCases

namespace GermanLegalLean.HGB.ProcurationLifecycle

namespace Examples

def owner := ProcurationGrant.Examples.owner
def active : Review :=
  ⟨ProcurationGrant.Examples.direct,"Eva Brandt",⟨date("2026-03-20"),0⟩,
    .no,.yes,none,.absent,.absent,⟨.absent,.no⟩⟩
def notice : Revocation :=
  ⟨owner,owner,.yes,.no,.yes,.addressed .representative,.occurred ⟨date("2026-03-11"),0⟩,.occurred ⟨date("2026-03-12"),0⟩⟩
def revoked : Review := { active with revocation := some notice }
def despiteContract : Review := { revoked with contractualBar := .yes }
def noRemuneration : Review := { revoked with contractualPayDue := .no }
def payOpen : Review := { revoked with contractualPayDue := .unknown }
def toThird : Review := { active with revocation := some { notice with notice := .addressed .selectedThird } }
def toStranger : Review := { active with revocation := some { notice with notice := .addressed .other } }
def publicRevocation : Review :=
  { active with revocation := some { notice with notice := .publiclyDeclared .yes } }
def incapableRevoker : Review := { active with revocation := some { notice with authorised := .no } }
def wrongProcuration : Review :=
  { active with revocation := some { notice with concernsSelectedProcuration := .no } }
def unreceived : Review := { active with revocation := some { notice with effective := .absent } }
def cutoffOpen : Review := { active with revocation := some { notice with effective := .unknown } }
def afterCutoff : Review :=
  { active with revocation := some { notice with effective := .occurred ⟨date("2026-03-23"),0⟩ } }
def beforeGrant : Review :=
  { active with revocation := some { notice with declared := .occurred ⟨date("2026-03-01"),0⟩, effective := .occurred ⟨date("2026-03-02"),0⟩ } }
def holderDied : Review := { active with originalHolderDeath := .occurred ⟨date("2026-03-10"),0⟩ }
def noticeBeforeDeath : Review :=
  { holderDied with revocation := some { notice with declared := .occurred ⟨date("2026-03-09"),0⟩ } }
def heirNotice : Revocation :=
  ⟨"Erbengemeinschaft Riedel","Erbengemeinschaft Riedel",.yes,.yes,.yes,
    .addressed .representative,.occurred ⟨date("2026-03-11"),0⟩,.occurred ⟨date("2026-03-12"),0⟩⟩
def revokedByHeir : Review := { holderDied with revocation := some heirNotice }
def outsiderAfterDeath : Review := { holderDied with revocation := some { heirNotice with lawfulSuccessor := .no } }
def procuristDied : Review := { active with procuristDeath := .occurred ⟨date("2026-03-13"),0⟩ }
def shopClosed : Review :=
  { holderDied with independentEnd := ⟨.occurred ⟨date("2026-03-15"),0⟩,.yes⟩ }
def unrelatedContractEnd : Review :=
  { active with independentEnd := ⟨.occurred ⟨date("2026-03-15"),0⟩,.no⟩ }
def otherPerson : Review := { active with procurist := "Franz Linden" }
def transfer : AssignmentAttempt := ⟨"Eva Brandt","Franz Linden",.occurred ⟨date("2026-03-14"),0⟩⟩
def noTransfer : AssignmentAttempt := { transfer with attempted := .absent }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem revocation_ignores_contractual_bar_but_requires_authority_notice_and_timing :
    despiteContract.contractCannotPreventRevocation.established ∧ despiteContract.effectivelyRevoked.established ∧
    toThird.effectivelyRevoked.established ∧ publicRevocation.effectivelyRevoked.established ∧
    toStranger.effectivelyRevoked.established false ∧ incapableRevoker.effectivelyRevoked.established false ∧
    unreceived.continues.established ∧ afterCutoff.continues.established ∧ beforeGrant.continues.established ∧
    wrongProcuration.effectivelyRevoked.established false ∧
    !(cutoffOpen.continues.established || cutoffOpen.continues.established false) := by decide

theorem revocation_leaves_an_existing_contractual_pay_claim_intact :
    despiteContract.remunerationUnaffected.established ∧ noRemuneration.effectivelyRevoked.established ∧
    noRemuneration.remunerationUnaffected.established false ∧
    !(payOpen.remunerationUnaffected.established || payOpen.remunerationUnaffected.established false) := by decide

theorem assignment_of_procuration_is_barred_without_changing_original_grant :
    (transfer.transferBarred active).established ∧ active.continues.established ∧
    (noTransfer.transferBarred active).established false ∧ (transfer.transferBarred otherPerson).established false ∧
    (transfer.transferBarred revoked).established false := by decide

theorem only_independent_cause_or_effective_revocation_ends_procuration_after_holders_death :
    holderDied.survivesHolderDeath.established ∧ holderDied.extinguished.established false ∧
    noticeBeforeDeath.effectivelyRevoked.established ∧ revokedByHeir.effectivelyRevoked.established ∧ revokedByHeir.survivesHolderDeath.established false ∧
    outsiderAfterDeath.survivesHolderDeath.established ∧ shopClosed.extinguished.established ∧
    procuristDied.extinguished.established ∧ unrelatedContractEnd.continues.established := by decide

private def row (id details : String) (r : Review) (t : AssignmentAttempt := noTransfer) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment :=
    ⟨r.grant.operation.business.operator,r.asOf,r.grant.operation.pinnedVersionApplies⟩
  ⟨"hgb-procuration-lifecycle-" ++ id,details,[
    a.finding revokeSource [revokeSource] "Die bezeichnete Prokura unterliegt dem gesetzlichen Widerrufsrecht" r.revocableByLaw,
    a.finding "effective-revocation" [revokeSource,deathSource] "Die erteilte Prokura wurde wirksam widerrufen" r.effectivelyRevoked,
    a.finding "contract-cannot-prevent-revocation" [revokeSource] "Ein vertraglicher Widerrufsausschluss hindert den Widerruf der Prokura nicht" r.contractCannotPreventRevocation,
    a.finding paySource [paySource] "Die vertraglich geschuldete Vergütung bleibt trotz Widerrufs unberührt" r.remunerationUnaffected,
    a.finding transferSource [transferSource] "Die versuchte Übertragung der Prokura auf die andere Person ist ausgeschlossen" (t.transferBarred r),
    a.finding deathSource [deathSource] "Die Prokura besteht nach dem Tod des Geschäftsinhabers fort" r.survivesHolderDeath,
    a.finding "still-in-force" [revokeSource,deathSource] "Die Prokura besteht im Prüfzeitpunkt materiell fort" r.continues,
    a.finding "extinguished" [revokeSource,deathSource] "Das materielle Erlöschen der Prokura ist belegt" r.extinguished],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "active" "Die Prokura besteht und unterliegt dem gesetzlichen Widerrufsrecht." active,
  row "revoked" "Der Inhaber widerruft mit wirksamer Erklärung an die Prokuristin." revoked,
  row "despite-contract" "Obwohl der Vertrag den Widerruf ausschließen soll, widerruft der Inhaber wirksam." despiteContract,
  row "pay-not-due" "Die Prokura wurde widerrufen. Nach dem Vertrag wird keine Vergütung geschuldet." noRemuneration,
  row "pay-open" "Ob nach dem Vertrag noch Vergütung zu zahlen ist, ist ungeklärt." payOpen,
  row "third-party-notice" "Der Widerruf wird dem einschlägigen Dritten erklärt." toThird,
  row "stranger-notice" "Die Erklärung geht nur einem unbeteiligten Dritten zu." toStranger,
  row "public-notice" "Eine öffentliche Erklärung wirkt als Widerruf der bezeichneten Prokura." publicRevocation,
  row "unauthorised" "Der Erklärende ist zur Rücknahme dieser Prokura nicht befugt." incapableRevoker,
  row "another-grant" "Der Widerruf bezeichnet eine andere Prokura." wrongProcuration,
  row "not-received" "Der angekündigte Widerruf wird nicht wirksam." unreceived,
  row "receipt-open" "Der Zugang des Widerrufs ist ungeklärt." cutoffOpen,
  row "after-cutoff" "Der Widerruf wird erst nach dem Prüfzeitpunkt wirksam." afterCutoff,
  row "before-grant" "Die als Widerruf bezeichnete Erklärung lag bereits vor der Erteilung vor." beforeGrant,
  row "attempted-assignment" "Die Prokuristin will ihre Prokura auf einen Kollegen übertragen." active transfer,
  row "assignment-after-revocation" "Die Person versucht, eine bereits widerrufene Prokura zu übertragen." revoked transfer,
  row "no-assignment" "Es wurde keine Übertragung versucht." active,
  row "wrong-assignor" "Die Prüfung betrifft eine andere Person als die ursprünglich bestellte Prokuristin." otherPerson transfer,
  row "principal-death" "Der Inhaber stirbt bei fortbestehendem Handelsgeschäft." holderDied,
  row "receipt-after-death" "Der Inhaber gibt den Widerruf vor seinem Tod ab. Erst danach geht die Erklärung zu." noticeBeforeDeath,
  row "heirs-revoke" "Die zur Rücknahme befugten Rechtsnachfolger widerrufen nach dem Tod des Inhabers." revokedByHeir,
  row "outsider-after-death" "Ein nicht in die Inhaberposition eingetretener Dritter behauptet den Widerruf." outsiderAfterDeath,
  row "procurist-death" "Die bestellte Prokuristin stirbt." procuristDied,
  row "business-ends" "Nach dem Tod des Inhabers endet der Geschäftsbetrieb aus eigenständigem Grund." shopClosed,
  row "contract-end-only" "Das Ende eines Vertrags lässt nach dem Grundverhältnis die Prokura unberührt." unrelatedContractEnd
]

end Examples

def package : BGB.Package :=
  ⟨"procuration-lifecycle","Widerruf, Vergütung, Unübertragbarkeit und Fortbestand nach § 52 HGB",Examples.cases⟩

end GermanLegalLean.HGB.ProcurationLifecycle
