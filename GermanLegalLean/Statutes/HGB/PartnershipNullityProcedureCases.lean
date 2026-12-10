import GermanLegalLean.Statutes.HGB.PartnershipNullityProcedure
import GermanLegalLean.Statutes.HGB.PartnershipChallengeProcedureCases
import GermanLegalLean.Statutes.HGB.PartnershipChallengeDeadlineCases

namespace GermanLegalLean.HGB.PartnershipNullityProcedure
namespace Examples

open PartnershipChallengeProcedure (AssessmentOfValue CourtInformation CourtOversight PartnerNotice)

def proceeding := PartnershipChallengeProcedure.Examples.proceeding
def party : PartnershipChallengeStanding.Review :=
  { PartnershipChallengeStanding.Examples.current with resolution := proceeding.resolution }

def claim : Claim := ⟨proceeding,party,.yes,.no⟩
def departedClaim : Claim :=
  { claim with party := { PartnershipChallengeStanding.Examples.former with resolution := proceeding.resolution } }
def noInterest : Claim := { departedClaim with party := { departedClaim.party with legitimateInterest := .no } }
def uncertainInterest : Claim := { departedClaim with party := { departedClaim.party with legitimateInterest := .unknown } }
def noNullityRequest : Claim := { claim with seeksDeclarationOfNullity := .no }
def wrongDistrict : Claim := { claim with proceeding := PartnershipChallengeProcedure.Examples.wrongDistrict }
def wrongDefendant : Claim := { claim with proceeding := PartnershipChallengeProcedure.Examples.wrongDefendant }
def incompleteRepresentation : Claim := { claim with proceeding := PartnershipChallengeProcedure.Examples.incompleteRepresentation }
def ordinary : Claim :=
  { claim with proceeding := PartnershipChallengeProcedure.Examples.ordinaryRepresentative, ordinaryRepresentationEffective := .yes }
def ordinaryRepresentationMissing : Claim := { ordinary with ordinaryRepresentationEffective := .no }
def incompletePartnerList : Claim :=
  { ordinary with proceeding := { ordinary.proceeding with partnerListComplete := .unknown } }
def laterProceeding : PartnershipChallengeProcedure.Proceeding :=
  { proceeding with
    instituted := .occurred ⟨date("2026-09-10"),0⟩
    companyServed := .occurred ⟨date("2026-09-10"),1000⟩ }
def afterChallengeDeadline : Claim := { claim with proceeding := laterProceeding }
def contrastingChallenge : PartnershipChallengeDeadline.Review :=
  { PartnershipChallengeDeadline.Examples.review with effectiveFiling := laterProceeding.instituted }

def judgment : DeclaratoryJudgment :=
  ⟨proceeding.docket,proceeding.companyId,proceeding.resolution.id,.yes,
    .occurred ⟨date("2026-07-04"),0⟩,PartnershipChallengeProcedure.Examples.thirdPartner.id,.yes⟩
def pendingJudgment : DeclaratoryJudgment := { judgment with becameFinal := .absent }
def wrongJudgment : DeclaratoryJudgment := { judgment with resolutionId := "Beschluss B" }
def nonPartner : DeclaratoryJudgment := { judgment with subjectBelongsToPartnership := .no }
def mixedProceedings : Joinder := ⟨"12 O 65/26",.challenge,.yes,.yes,.yes⟩
def twoNullityActions : Joinder := { mixedProceedings with otherAction := .nullity }
def twoDifferentResolutions : Joinder := { mixedProceedings with sameDisputedResolution := .no }
def separateProceedings : Joinder := { mixedProceedings with jointHearingAndDecision := .no }
def unclearAction : Joinder := { mixedProceedings with otherAction := .unresolved }

set_option maxHeartbeats 850000

theorem standing_and_parties_are_applied_correspondingly :
    claim.canProceedUnderCorrespondingRules.established ∧ departedClaim.standing.established ∧
    noInterest.standing.established false ∧ wrongDistrict.venueAndDefendant.established false ∧
    wrongDefendant.venueAndDefendant.established false ∧ noNullityRequest.scope.established false ∧
    !(uncertainInterest.standing.established || uncertainInterest.standing.established false) := by decide

theorem nullity_does_not_inherit_challenge_deadline :
    afterChallengeDeadline.canProceedUnderCorrespondingRules.established ∧
    contrastingChallenge.timely.established false := by decide

theorem corresponding_representation_and_notification_have_separate_evidence :
    ordinary.representation.established ∧ ordinaryRepresentationMissing.representation.established false ∧
    incompleteRepresentation.representation.established false ∧
    (claim.notice PartnershipChallengeProcedure.Examples.notices).established ∧
    (claim.notice []).established false ∧
    (claim.report PartnershipChallengeProcedure.Examples.report PartnershipChallengeProcedure.Examples.notices).established ∧
    (claim.oversight PartnershipChallengeProcedure.Examples.oversight).established ∧
    (claim.valuation PartnershipChallengeProcedure.Examples.valuation).established := by decide

theorem final_declaration_binds_partners_for_same_resolution : (judgment.bindsPartner claim).established ∧
    (pendingJudgment.bindsPartner claim).established false ∧ (wrongJudgment.bindsPartner claim).established false ∧
    (nonPartner.bindsPartner claim).established false := by decide

theorem mixed_and_same_kind_actions_are_joined_for_same_dispute :
    (mixedProceedings.complies claim).established ∧ (twoNullityActions.complies claim).established ∧
    (twoDifferentResolutions.required claim).established false ∧ (separateProceedings.complies claim).established false ∧
    !((unclearAction.required claim).established || (unclearAction.required claim).established false) := by decide

private def row (id details : String) (c : Claim) (connection : Joinder := mixedProceedings)
    (outcome : DeclaratoryJudgment := judgment) (notices : List PartnerNotice := PartnershipChallengeProcedure.Examples.notices)
    (information : CourtInformation := PartnershipChallengeProcedure.Examples.report)
    (oversight : CourtOversight := PartnershipChallengeProcedure.Examples.oversight)
    (value : AssessmentOfValue := PartnershipChallengeProcedure.Examples.valuation) : BGB.PackageCase :=
  let check := c.proceeding.resolution.company.assessment
  ⟨"hgb-partnership-nullity-procedure-" ++ id,details,[
    check.finding analogousProcedureSource [analogousProcedureSource] "Befugnis, Zuständigkeit, richtige Beklagte und Vertretung entsprechen dem verwiesenen Verfahren"
      c.canProceedUnderCorrespondingRules,
    check.finding joinderSource [joinderSource] "Einschlägige Verfahren werden gemeinsam verhandelt und entschieden"
      (connection.complies c),
    check.finding "partner-notice" [analogousProcedureSource] "Die Gesellschaft hat die übrigen Gesellschafter rechtzeitig unterrichtet"
      (c.notice notices),
    check.finding "court-report" [analogousProcedureSource] "Die Gesellschaft hat das Gericht über die durchgeführte Unterrichtung informiert"
      (c.report information notices),
    check.finding "court-oversight" [analogousProcedureSource] "Das Gericht hat auf die rechtzeitige Unterrichtung hingewirkt"
      (c.oversight oversight),
    check.finding "dispute-value" [analogousProcedureSource] "Der Streitwert berücksichtigt die Einzelfallumstände und beide Parteien"
      (c.valuation value),
    check.finding "binding-effect" [analogousProcedureSource] "Die rechtskräftige Feststellung bindet den erfassten Gesellschafter"
      (outcome.bindsPartner c)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "regular" "Ein antragsbefugter Gesellschafter beantragt die Feststellung der Nichtigkeit gegen die wirksam vertretene Gesellschaft am zuständigen Landgericht." claim,
  row "former-partner" "Nach dem Beschluss ausgeschiedene Klägerin mit fortbestehendem berechtigtem Interesse." departedClaim,
  row "former-partner-lacks-interest" "Die ehemalige Gesellschafterin hat kein berechtigtes Interesse an der Klage." noInterest,
  row "interest-open" "Das Rechtsschutzbedürfnis der früheren Gesellschafterin steht noch nicht fest." uncertainInterest,
  row "different-litigation" "Der Antrag betrifft keine Feststellung der Nichtigkeit." noNullityRequest,
  row "wrong-district" "Die Nichtigkeitsklage ist bei einem anderen Landgericht anhängig." wrongDistrict,
  row "wrong-defendant" "Die Nichtigkeitsklage richtet sich gegen einen anderen Gesellschafter." wrongDefendant,
  row "incomplete-special-representation" "Ein notwendiger Mitvertreter der Gesellschaft fehlt." incompleteRepresentation,
  row "ordinary-representation" "Der zuständige Mitgesellschafter vertritt die Gesellschaft nach der allgemeinen Regel." ordinary,
  row "missing-ordinary-representation" "Ein generell vertretungsbefugter Mitgesellschafter vertritt die Gesellschaft im Verfahren tatsächlich nicht." ordinaryRepresentationMissing,
  row "partner-list-open" "Der zur Vertretung relevante Gesellschafterbestand steht noch nicht fest." incompletePartnerList,
  row "after-challenge-deadline" "Der Antrag auf Feststellung wird nach Ablauf der rechnerischen Anfechtungsfrist erhoben." afterChallengeDeadline,
  row "two-nullity-actions" "Zwei Nichtigkeitsprozesse betreffen denselben Beschlussstreit und werden verbunden." claim (connection := twoNullityActions),
  row "unrelated-action" "Die andere Klage betrifft einen anderen Beschlussstreit." claim (connection := twoDifferentResolutions),
  row "parallel-action-not-joined" "Eine einschlägige Anfechtungsklage wird getrennt verhandelt." claim (connection := separateProceedings),
  row "other-action-open" "Die Art des anderen Verfahrens steht noch nicht fest." claim (connection := unclearAction),
  row "missing-notice" "Die Mitgesellschafter wurden bis zum Prüfzeitpunkt nicht informiert." claim (notices := []),
  row "no-court-oversight" "Das Gericht hat bis zum Prüfzeitpunkt keine Maßnahme ergriffen." claim (oversight := PartnershipChallengeProcedure.Examples.noOversight),
  row "one-sided-valuation" "Die Streitwertfestsetzung würdigt ausschließlich die Bedeutung für eine Partei." claim (value := PartnershipChallengeProcedure.Examples.oneSidedValuation),
  row "pending-judgment" "Die Nichtigkeitsfeststellung ist noch nicht rechtskräftig." claim (outcome := pendingJudgment),
  row "wrong-judgment" "Das Feststellungsurteil betrifft einen anderen Beschluss." claim (outcome := wrongJudgment),
  row "outsider" "Die Person gehört nicht zum Gesellschafterkreis." claim (outcome := nonPartner)
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-nullity-procedure","Nichtigkeitsklage und Prozessverbindung nach § 114 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipNullityProcedure
