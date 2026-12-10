import GermanLegalLean.Statutes.HGB.PartnershipResolutionDefects
import GermanLegalLean.Statutes.HGB.GeneralPartnershipCases

namespace GermanLegalLean.HGB.PartnershipResolutionDefects
namespace Examples

def company := GeneralPartnership.Examples.ohg
def resolution : Resolution := ⟨company,"Beschluss A",.occurred ⟨date("2026-03-01"),0⟩,.no⟩
def clean : Review := ⟨resolution,[],none⟩
def proceduralFault : Defect := ⟨resolution.id,.no,.yes,.yes⟩
def challengeable : Review := { clean with defects := [proceduralFault] }
def waivableContent : Defect := { proceduralFault with concernsContent := .yes, complianceNotWaivable := .no }
def contentChallengeable : Review := { clean with defects := [waivableContent] }
def mandatoryContent : Defect := { proceduralFault with concernsContent := .yes }
def void : Review := { clean with defects := [mandatoryContent] }
def disputedDefect : Defect := { mandatoryContent with complianceNotWaivable := .disputed }
def uncertainNullity : Review := { clean with defects := [disputedDefect] }
def otherResolution : Defect := { mandatoryContent with resolutionId := "Beschluss B" }
def differentResolution : Review := { clean with defects := [otherResolution] }
def finalDecision : Judgment :=
  ⟨company.business.business.id,resolution.id,.yes,.yes,.occurred ⟨date("2026-04-04"),0⟩⟩
def annulled : Review := { challengeable with judgment := some finalDecision }
def decisionNotFinal : Judgment := { finalDecision with becameFinal := .absent }
def nonfinal : Review := { challengeable with judgment := some decisionNotFinal }
def unrelatedDecision : Judgment := { finalDecision with resolutionId := "Beschluss B" }
def otherJudgment : Review := { challengeable with judgment := some unrelatedDecision }
def dismissedDecision : Judgment := { finalDecision with declaresResolutionVoid := .no }
def dismissed : Review := { challengeable with judgment := some dismissedDecision }
def noAvoidanceAction : Judgment := { finalDecision with afterAvoidanceAction := .no }
def declaratoryOnly : Review := { challengeable with judgment := some noAvoidanceAction }
def beforeAdoption : Judgment := { finalDecision with becameFinal := .occurred ⟨date("2026-02-01"),0⟩ }
def impossibleChronology : Review := { challengeable with judgment := some beforeAdoption }
def differentRegime : Resolution := { resolution with validlyAgreedDifferentDefectRegime := .yes }
def outsideStatutoryRegime : Review := { challengeable with resolution := differentRegime }
def mandatoryDespiteOtherRegime : Review := { void with resolution := differentRegime }

set_option maxHeartbeats 600000

theorem procedural_or_waivable_defect_can_support_challenge_without_nullity :
    challengeable.canBeChallenged.established ∧ contentChallengeable.canBeChallenged.established ∧
    challengeable.nullFromAdoption.established false ∧ clean.canBeChallenged.established false ∧
    outsideStatutoryRegime.canBeChallenged.established false ∧ differentResolution.canBeChallenged.established false := by decide

theorem nullity_by_content_requires_mandatory_rule_and_concrete_violation :
    void.nullByContent.established ∧ mandatoryDespiteOtherRegime.nullByContent.established ∧
    challengeable.nullByContent.established false ∧
    contentChallengeable.nullByContent.established false ∧ differentResolution.nullByContent.established false ∧
    !(uncertainNullity.nullByContent.established || uncertainNullity.nullByContent.established false) := by decide

theorem final_annulment_of_same_resolution_after_challenge_operates_retroactively :
    annulled.nullByJudgment.established ∧ annulled.nullFromAdoption.established ∧
    nonfinal.nullByJudgment.established false ∧ otherJudgment.nullByJudgment.established false ∧
    impossibleChronology.nullByJudgment.established false ∧ dismissed.nullByJudgment.established false ∧
    declaratoryOnly.nullByJudgment.established false := by decide

theorem nullity_may_be_raised_in_relevant_context_without_separate_action :
    (void.nullityCanBeRaisedOutsideDeclaratoryAction .yes).established ∧
    (annulled.nullityCanBeRaisedOutsideDeclaratoryAction .yes).established ∧
    (challengeable.nullityCanBeRaisedOutsideDeclaratoryAction .yes).established false ∧
    (void.nullityCanBeRaisedOutsideDeclaratoryAction .no).established false := by decide

private def row (id details : String) (r : Review) (relevant : Evidence := .yes) : BGB.PackageCase :=
  let check := r.resolution.company.assessment
  ⟨"hgb-partnership-resolution-defects-" ++ id,details,[
    check.finding challengeSource [challengeSource] "Der Beschluss ist wegen einer Rechtsverletzung anfechtbar"
      r.canBeChallenged,
    check.finding mandatorySource [mandatorySource] "Der Inhalt des Beschlusses verletzt unverzichtbares Recht"
      r.nullByContent,
    check.finding judgmentSource [judgmentSource] "Der Beschluss ist auf Anfechtungsklage rechtskräftig für nichtig erklärt"
      r.nullByJudgment,
    check.finding "void-from-adoption" [mandatorySource,judgmentSource] "Der Beschluss ist von Anfang an nichtig"
      r.nullFromAdoption,
    check.finding assertionSource [assertionSource] "Die Nichtigkeit kann im konkreten Zusammenhang ohne besondere Nichtigkeitsklage geltend gemacht werden"
      (r.nullityCanBeRaisedOutsideDeclaratoryAction relevant)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "defect-free" "Eine Verletzung von Rechtsvorschriften ist nicht festgestellt." clean,
  row "procedural-defect" "Eine verletzte gesetzliche Einberufungsregel betrifft das Beschlussverfahren." challengeable,
  row "waivable-content" "Eine verzichtbare Vorschrift wird durch den Beschlussinhalt verletzt." contentChallengeable,
  row "mandatory-content" "Der Inhalt des Beschlusses verletzt eine unverzichtbare gesetzliche Vorschrift." void,
  row "mandatory-character-disputed" "Ob die verletzte Inhaltsvorschrift unverzichtbar ist, bleibt streitig." uncertainNullity,
  row "another-resolution" "Die behauptete Rechtsverletzung betrifft einen anderen Beschluss." differentResolution,
  row "annulled" "Das Gericht erklärt den angefochtenen Beschluss rechtskräftig für nichtig." annulled,
  row "not-final" "Das Urteil über die Anfechtung ist noch nicht rechtskräftig." nonfinal,
  row "different-judgment" "Das Urteil betrifft einen anderen Beschluss." otherJudgment,
  row "dismissed" "Das Gericht weist die Anfechtungsklage rechtskräftig ab." dismissed,
  row "not-annulment-action" "Ein Urteil ergeht ohne Anfechtungsklage und trägt die gestaltende Rechtsfolge aus § 110 Abs. 2 Nr. 2 nicht." declaratoryOnly,
  row "earlier-judgment" "Die behauptete Entscheidung wurde schon vor dem Beschluss rechtskräftig." impossibleChronology,
  row "agreed-other-regime" "Der Gesellschaftsvertrag sieht für den konkreten Fall wirksam ein anderes Beschlussmängelregime vor." outsideStatutoryRegime,
  row "unwaivable-content-despite-contract" "Die Regelung zum Beschlussmängelverfahren lässt den Verstoß gegen unverzichtbares Recht bestehen." mandatoryDespiteOtherRegime,
  row "irrelevant-context" "Ein von Anfang an nichtiger Beschluss ist für das betrachtete Verfahren unerheblich." void .no
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-resolution-defects","Anfechtbarkeit und Nichtigkeit von Gesellschafterbeschlüssen nach § 110 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipResolutionDefects
