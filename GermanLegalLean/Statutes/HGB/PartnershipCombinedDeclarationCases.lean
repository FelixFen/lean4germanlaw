import GermanLegalLean.Statutes.HGB.PartnershipCombinedDeclaration
import GermanLegalLean.Statutes.HGB.PartnershipChallengeProcedureCases
import GermanLegalLean.Statutes.HGB.PartnershipChallengeDeadlineCases

namespace GermanLegalLean.HGB.PartnershipCombinedDeclaration
namespace Examples

def deadline := PartnershipChallengeDeadline.Examples.review
def proceeding : PartnershipChallengeProcedure.Proceeding :=
  let base := PartnershipChallengeProcedure.Examples.proceeding
  { base with
    instituted := deadline.effectiveFiling
    companyServed := .occurred ⟨date("2026-06-05"),0⟩ }
open PartnershipChallengeProcedure (AssessmentOfValue CourtInformation CourtOversight Hearing JudgmentEffect PartnerNotice)

def notice : PartnerNotice :=
  { PartnershipChallengeProcedure.Examples.notice with sent := .occurred ⟨date("2026-06-05"),2000⟩ }
def notices := [notice,{ notice with recipient := PartnershipChallengeProcedure.Examples.thirdPartner.id }]
def report : CourtInformation :=
  { PartnershipChallengeProcedure.Examples.report with reported := .occurred ⟨date("2026-06-05"),3000⟩ }
def oversight : CourtOversight :=
  { PartnershipChallengeProcedure.Examples.oversight with action := .occurred ⟨date("2026-06-04"),86399⟩ }
def sitting := PartnershipChallengeProcedure.Examples.hearing
def valuation := PartnershipChallengeProcedure.Examples.valuation
def effect := PartnershipChallengeProcedure.Examples.finalEffect

def proposal : Proposal :=
  ⟨"Vorschlag zur Erweiterung",proceeding.resolution.id,.yes,"Erweiterung in Halle C","Erweiterung in Halle C",.yes⟩
def review : Review := ⟨proceeding,deadline,proposal,.yes,.yes,.yes,.no⟩
def isolatedDeclaration : Review := { review with requestsAnnulmentOfRejection := .no }
def noDeclaration : Review := { review with requestsDeclarationTogether := .no }
def noFormalRejection : Review := { review with proposal := { proposal with formallyRejectedByResolution := .no } }
def wrongRejection : Review := { review with proposal := { proposal with rejectingResolutionId := "Beschluss B" } }
def differentOutcome : Review := { review with proposal := { proposal with requestedOutcome := "Erweiterung in Halle D" } }
def unlawfulProposal : Review := { review with proposal := { proposal with wouldLawfullyPassIfAccepted := .no } }
def openLawfulness : Review := { review with proposal := { proposal with wouldLawfullyPassIfAccepted := .unknown } }
def late : Review :=
  let delayed := PartnershipChallengeDeadline.Examples.late
  { review with
    challenge := { proceeding with instituted := delayed.effectiveFiling }
    deadline := delayed }
def staleFiling : Review := { review with deadline := PartnershipChallengeDeadline.Examples.late }
def unclearCounting : Review := { review with deadline := PartnershipChallengeDeadline.Examples.unresolved }
def wrongCourt : Review :=
  { review with challenge := { proceeding with court := PartnershipChallengeProcedure.Examples.localCourt.court } }
def wrongDefendant : Review :=
  { review with challenge := { proceeding with defendantId := PartnershipChallengeProcedure.Examples.otherPartner.id } }
def civilPrerequisiteOpen : Review := { review with coveredByGeneralRulesOfCivilProcedure := .unknown }
def formerNoInterest : Review :=
  { review with deadline := { deadline with standing := PartnershipChallengeStanding.Examples.formerNoInterest } }

set_option maxHeartbeats 850000

theorem same_rejected_proposal_and_two_requests_are_required :
    review.mayJoin.established ∧ isolatedDeclaration.mayJoin.established false ∧ noDeclaration.mayJoin.established false ∧
    noFormalRejection.mayJoin.established false ∧ wrongRejection.mayJoin.established false ∧
    differentOutcome.mayJoin.established false := by decide

theorem only_a_lawful_hypothetical_resolution_matches :
    review.mayJoin.established ∧ unlawfulProposal.mayJoin.established false ∧
    !(openLawfulness.mayJoin.established || openLawfulness.mayJoin.established false) := by decide

theorem challenge_deadline_and_procedure_carry_over :
    review.canProceedUnderCorrespondingRules.established ∧ late.canProceedUnderCorrespondingRules.established false ∧
    staleFiling.deadlineMatches.established false ∧ wrongCourt.canProceedUnderCorrespondingRules.established false ∧
    wrongDefendant.canProceedUnderCorrespondingRules.established false ∧
    formerNoInterest.canProceedUnderCorrespondingRules.established false ∧
    !(unclearCounting.canProceedUnderCorrespondingRules.established ||
      unclearCounting.canProceedUnderCorrespondingRules.established false) := by decide

theorem procedural_safeguards_apply_to_combined_proceedings :
    (review.notice notices).established ∧ (review.notice []).established false ∧
    (review.report report notices).established ∧ (review.oversight oversight).established ∧
    (review.hearing sitting).established ∧ (review.valuation valuation).established ∧
    (review.annulmentBindsPartner effect).established ∧
    (review.annulmentBindsPartner PartnershipChallengeProcedure.Examples.nonfinalEffect).established false := by decide

private def row (id details : String) (r : Review) (notices : List PartnerNotice := notices)
    (information : CourtInformation := report) (supervision : CourtOversight := oversight)
    (sitting : Hearing := sitting) (value : AssessmentOfValue := valuation) (effect : JudgmentEffect := effect) :
    BGB.PackageCase :=
  let check := r.challenge.resolution.company.assessment
  ⟨"hgb-partnership-combined-declaration-" ++ id,details,[
    check.finding joinderSource [joinderSource]
      "Die Anträge auf Nichtigerklärung und Feststellung des entsprechenden Beschlusses können verbunden werden" r.mayJoin,
    check.finding procedureSource [procedureSource]
      "Die kombinierte Klage erfüllt die aus der Anfechtung entsprechend geltenden Voraussetzungen"
      r.canProceedUnderCorrespondingRules,
    check.finding "partner-notice" [procedureSource] "Die übrigen Gesellschafter wurden rechtzeitig unterrichtet" (r.notice notices),
    check.finding "court-report" [procedureSource] "Das Gericht wurde über die erfolgte Unterrichtung informiert"
      (r.report information notices),
    check.finding "court-oversight" [procedureSource] "Das Gericht wirkt auf rechtzeitige Unterrichtung hin" (r.oversight supervision),
    check.finding "hearing" [procedureSource] "Der Verhandlungstermin wahrt die Sollvorgabe" (r.hearing sitting),
    check.finding "value" [procedureSource] "Die Streitwertfestsetzung würdigt die Belange beider Parteien" (r.valuation value),
    check.finding "annulment-effect" [procedureSource] "Die rechtskräftige Nichtigerklärung des ablehnenden Beschlusses bindet den erfassten Gesellschafter"
      (r.annulmentBindsPartner effect)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "combined-claim" "Die Gesellschafterin wendet sich gegen die festgestellte Ablehnung und beantragt die Feststellung des ursprünglich vorgeschlagenen Beschlusses." review,
  row "isolated-declaration" "Die Gesellschafterin beantragt ausschließlich die Feststellung und greift die förmliche Ablehnung nicht an." isolatedDeclaration,
  row "challenge-only" "Die Gesellschafterin beantragt nur die Nichtigerklärung." noDeclaration,
  row "no-formal-rejection" "Es gibt keine förmliche Feststellung eines ablehnenden Beschlusses." noFormalRejection,
  row "different-rejecting-resolution" "Die förmliche Ablehnung betrifft einen anderen Beschluss." wrongRejection,
  row "different-outcome" "Der Feststellungsantrag verlangt einen anderen Beschlussinhalt als der ursprüngliche Vorschlag." differentOutcome,
  row "unlawful-proposal" "Der vorgeschlagene Beschluss hätte auch bei einer Mehrheit nicht rechtmäßig gefasst werden können." unlawfulProposal,
  row "lawfulness-open" "Ob der vorgeschlagene Beschluss rechtmäßig hätte gefasst werden können, steht noch nicht fest." openLawfulness,
  row "late" "Die kombinierte Klage wurde erst am Folgetag des Fristendes wirksam erhoben." late,
  row "different-filing-date" "Die Fristprüfung nennt ein anderes Datum der Klageerhebung als das Verfahren." staleFiling,
  row "counting-open" "Die Mitrechnung des Bekanntgabetags ist offen und für die Fristwahrung entscheidend." unclearCounting,
  row "wrong-court" "Die kombinierte Klage wurde am örtlichen Amtsgericht erhoben." wrongCourt,
  row "wrong-defendant" "Die Klage richtet sich gegen einen anderen Gesellschafter." wrongDefendant,
  row "civil-prerequisite-open" "Eine sonstige Voraussetzung der kombinierten Klage ist ungeklärt." civilPrerequisiteOpen,
  row "missing-notice" "Die übrigen Gesellschafter wurden nicht unterrichtet." review (notices := []),
  row "nonfinal-annulment" "Das Urteil über die Nichtigerklärung ist noch nicht rechtskräftig." review
    (effect := PartnershipChallengeProcedure.Examples.nonfinalEffect),
  row "former-no-interest" "Die ausgeschiedene Gesellschafterin hat kein berechtigtes Interesse an der Klage." formerNoInterest
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-combined-declaration","Verbindung von Anfechtungs- und Feststellungsklage nach § 115 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipCombinedDeclaration
