import GermanLegalLean.Statutes.HGB.CommercialRetentionOwnership
import GermanLegalLean.Statutes.HGB.CommercialRetentionCases

namespace GermanLegalLean.HGB.CommercialRetentionOwnership
namespace Examples

def retained := CommercialRetention.Examples.base
def base : Review := ⟨retained,.yes,.no⟩
def knowsAtSatisfaction : Review := { base with creditorKnowsDebtorNoLongerOwnerAtSatisfaction := .yes }
def knowledgeOpen : Review := { base with creditorKnowsDebtorNoLongerOwnerAtSatisfaction := .disputed }
def noOriginalOwnership : Review := { base with debtorWasOwnerAtPossession := .no }
def originalOwnershipOpen : Review := { base with debtorWasOwnerAtPossession := .unknown }
def unusableRetention : Review := { base with retention := CommercialRetention.Examples.deposit }

def acquisition : Acquisition :=
  ⟨"Erwerber D",retained.debtor.id,retained.item,.occurred ⟨date("2026-03-19"),0⟩,.yes⟩
def acquisitionAfterLisPendens : Acquisition := { acquisition with acquired := .occurred ⟨date("2026-04-04"),0⟩ }
def priorAcquisition : Acquisition := { acquisition with acquired := .occurred ⟨date("2026-03-15"),0⟩ }
def sameTimeAcquisition : Acquisition := { acquisition with acquired := retained.possessionObtained }
def acquiredFromAnother : Acquisition := { acquisition with fromParty := "Verkäufer C" }
def differentItem : Acquisition := { acquisition with item := "Maschine 13" }
def acquisitionOpen : Acquisition := { acquisition with acquired := .unknown }
def noTitleAcquired : Acquisition := { acquisition with acquiredOwnership := .no }

def finalJudgment : Judgment :=
  ⟨"Urteil A",retained.creditor.id,retained.debtor.id,retained.claim,retained.item,
    .occurred ⟨date("2026-03-21"),0⟩,.occurred ⟨date("2026-04-01"),0⟩,.occurred ⟨date("2026-05-04"),0⟩,.yes⟩
def finalityOpen : Judgment := { finalJudgment with becameFinal := .unknown }
def notFinal : Judgment := { finalJudgment with becameFinal := .absent }
def wrongProceeding : Judgment := { finalJudgment with concernsPermissionToSatisfy := .no }
def differentDefendant : Judgment := { finalJudgment with defendant := "Anderer Beklagter" }
def otherClaim : Judgment := { finalJudgment with claim := "Anderer Anspruch" }

set_option maxHeartbeats 1300000

theorem continuing_ownership_is_deemed_only_for_satisfaction_and_absent_actual_knowledge :
    base.debtorDeemedOwnerForSatisfaction.established ∧ knowsAtSatisfaction.debtorDeemedOwnerForSatisfaction.established false ∧
    noOriginalOwnership.debtorDeemedOwnerForSatisfaction.established false ∧
    unusableRetention.debtorDeemedOwnerForSatisfaction.established false ∧
    !(knowledgeOpen.debtorDeemedOwnerForSatisfaction.established || knowledgeOpen.debtorDeemedOwnerForSatisfaction.established false) ∧
    !(originalOwnershipOpen.debtorDeemedOwnerForSatisfaction.established ||
      originalOwnershipOpen.debtorDeemedOwnerForSatisfaction.established false) := by decide

theorem judgment_extension_needs_acquisition_from_the_debtor_after_creditors_possession :
    (bindingJudgment retained acquisition finalJudgment .no).established ∧
    (bindingJudgment retained acquisitionAfterLisPendens finalJudgment .no).established ∧
    (bindingJudgment retained priorAcquisition finalJudgment .no).established false ∧
    (bindingJudgment retained sameTimeAcquisition finalJudgment .no).established false ∧
    (bindingJudgment retained acquiredFromAnother finalJudgment .no).established false ∧
    (bindingJudgment retained differentItem finalJudgment .no).established false ∧
    (bindingJudgment retained noTitleAcquired finalJudgment .no).established false ∧
    !((bindingJudgment retained acquisitionOpen finalJudgment .no).established ||
      (bindingJudgment retained acquisitionOpen finalJudgment .no).established false) := by decide

theorem final_judgment_and_knowledge_at_lis_pendens_govern_binding_effect :
    (bindingJudgment retained acquisition finalJudgment .yes).established false ∧
    (bindingJudgment retained acquisition wrongProceeding .no).established false ∧
    (bindingJudgment retained acquisition differentDefendant .no).established false ∧
    (bindingJudgment retained acquisition otherClaim .no).established false ∧
    (bindingJudgment retained acquisition notFinal .no).established false ∧
    !((bindingJudgment retained acquisition finalityOpen .no).established ||
      (bindingJudgment retained acquisition finalityOpen .no).established false) ∧
    !((bindingJudgment retained acquisition finalJudgment .unknown).established ||
      (bindingJudgment retained acquisition finalJudgment .unknown).established false) := by decide

private def row (id details : String) (r : Review) (a : Acquisition := acquisition)
    (j : Judgment := finalJudgment) (knowledgeAtLisPendens : Evidence := .no) : BGB.PackageCase :=
  let check := r.retention.receivableDeal.assessment
  ⟨"hgb-commercial-retention-ownership-" ++ id, details, [
    check.finding deemedOwnerSource [deemedOwnerSource] "Für die Befriedigung gilt der Schuldner weiterhin als Eigentümer"
      r.debtorDeemedOwnerForSatisfaction,
    check.finding bindingJudgmentSource [bindingJudgmentSource] "Der Dritte muss das rechtskräftige Urteil über die Gestattung gegen sich gelten lassen"
      (bindingJudgment r.retention a j knowledgeAtLisPendens)
    ], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "later-acquisition" "Der Schuldner war beim Besitzerwerb Eigentümer. Er überträgt das Eigentum später, ohne dass der Gläubiger davon weiß." base,
  row "ownership-was-missing" "Der Schuldner war beim Besitzerwerb des Gläubigers kein Eigentümer." noOriginalOwnership,
  row "original-ownership-open" "Das Eigentum des Schuldners beim Besitzerwerb ist ungeklärt." originalOwnershipOpen,
  row "knowledge-at-satisfaction" "Erst nach Eintritt der Rechtshängigkeit erfährt der Gläubiger vom Verlust des Schuldnereigentums." knowsAtSatisfaction,
  row "knowledge-at-satisfaction-open" "Die Kenntnis des Gläubigers vom Eigentumsverlust bei Befriedigung ist streitig." knowledgeOpen,
  row "exercise-averted" "Der Schuldner hat eine taugliche Sicherheit geleistet. Das Retentionsrecht ist nicht ausübbar." unusableRetention,
  row "acquisition-after-lis-pendens" "Der Dritte erwirbt das Eigentum nach Eintritt der Rechtshängigkeit." base acquisitionAfterLisPendens,
  row "acquisition-before-possession" "Der Dritte erwirbt das Eigentum vor Besitzerwerb des Gläubigers." base priorAcquisition,
  row "acquisition-at-possession" "Der Dritte erwirbt das Eigentum gleichzeitig mit dem Besitzerwerb des Gläubigers." base sameTimeAcquisition,
  row "purchase-from-another" "Der Dritte erwirbt das Eigentum von einer anderen Person als dem Schuldner." base acquiredFromAnother,
  row "purchase-other-asset" "Der Kauf des Dritten betrifft eine andere Sache." base differentItem,
  row "no-acquisition-of-title" "Das Geschäft des Dritten bewirkt keinen Eigentumsübergang." base noTitleAcquired,
  row "acquisition-time-open" "Der Zeitpunkt des Eigentumserwerbs durch den Dritten ist nicht festgestellt." base acquisitionOpen,
  row "knowledge-at-lis-pendens" "Bei Eintritt der Rechtshängigkeit kennt der Gläubiger den Eigentumsverlust." knowsAtSatisfaction (knowledgeAtLisPendens := .yes),
  row "knowledge-at-lis-pendens-open" "Ob der Gläubiger bei Eintritt der Rechtshängigkeit vom Verlust des Eigentums wusste, bleibt offen." base (knowledgeAtLisPendens := .unknown),
  row "judgment-not-final" "Das Urteil ist noch nicht rechtskräftig." base (j := notFinal),
  row "finality-open" "Der Eintritt der Rechtskraft ist ungeklärt." base (j := finalityOpen),
  row "different-proceeding" "Das Urteil erging in einer anderen Angelegenheit als der Gestattung der Befriedigung." base (j := wrongProceeding),
  row "different-defendant" "Das Urteil erging zwischen dem Gläubiger und einer anderen Person als dem Schuldner." base (j := differentDefendant),
  row "different-claim" "Das Urteil gestattet die Befriedigung einer anderen Forderung." base (j := otherClaim)
]

end Examples

def package : BGB.Package := ⟨"commercial-retention-ownership", "Eigentumsvermutung und Urteilswirkung nach § 372 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialRetentionOwnership
