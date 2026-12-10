import GermanLegalLean.Statutes.HGB.PartnershipCompetitionRemedies
import GermanLegalLean.Statutes.HGB.PartnershipCompetitionCases

namespace GermanLegalLean.HGB.PartnershipCompetitionRemedies
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def competition := PartnershipCompetition.Examples.situation
def deal := PartnershipCompetition.Examples.deals
def violator := competition.member.holder
def harmed : Review := ⟨competition,.ownAccount deal,.damages,.yes,.yes,.no,.no⟩
def undamaged : Review := { harmed with lossFromBreach := .no }
def noFault : Review := { harmed with fault := .no }
def approved : Review := { harmed with competition := PartnershipCompetition.Examples.agreedDeals }
def own : Review := { harmed with election := .substitute }
def other : Review := { own with activity := .thirdPartyAccount deal, remunerationReceived := .yes }
def otherReceivable : Review := { other with remunerationReceived := .no, remunerationOutstanding := .yes }
def participation : Review := { harmed with activity := .participation PartnershipCompetition.Examples.newParticipation }
def wrongElection : Review := { harmed with election := .unresolved }

def decision : Decision :=
  ⟨deal.id,[violator,"Franz Linden","Mira Seifert"],["Franz Linden","Mira Seifert"],.yes,.yes,
    .occurred ⟨date("2026-04-04"),0⟩,.damages⟩
def decisionByAll : Decision := { decision with eligiblePartners := violator :: decision.eligiblePartners }
def noResolution : Decision := { decision with approvedAt := .absent }
def wrongDecision : Decision := { decision with elected := .substitute }
def decisionAfterDeparture : Decision := { decision with membersAtDecision := decision.eligiblePartners }

def holidays : BGB.Deadlines.Holidays :=
  [⟨date("2026-07-06"),"Berlin",.no⟩,⟨date("2026-08-03"),"Berlin",.no⟩,⟨date("2029-06-14"),"Berlin",.no⟩,
    ⟨date("2026-07-09"),"Berlin",.no⟩,⟨date("2026-07-07"),"Berlin",.no⟩]
def limits : TimeLimits :=
  ⟨"Schadensersatz A",deal.id,.damages,.occurred ⟨date("2026-03-20"),700⟩,
    .occurred ⟨date("2026-04-04"),0⟩,.absent,holidays,"Berlin",.yes,[]⟩
def participationLimits : TimeLimits := { limits with activityId := participation.activity.id }
def withoutKnowledge : TimeLimits := { limits with relevantPartnersLearned := .absent }
def negligent : TimeLimits :=
  { withoutKnowledge with shouldHaveLearned := .occurred ⟨date("2026-05-01"),0⟩ }
def lateClaim : TimeLimits := { limits with claimArose := .occurred ⟨date("2026-09-10"),0⟩ }
def missingHistory : TimeLimits := { limits with historyComplete := .unknown }
def foreignLimits : TimeLimits := { limits with activityId := "Anderes Geschäft" }
def pauses : BGB.LimitationSuspension.Episode :=
  ⟨⟨"Verhandlungen",["hgb.118.3.1.three-month-knowledge-period"],limits.claimId,.known (date("2026-05-17")),.top,none⟩,
    ⟨.known (date("2026-05-22")),none,["hgb.118.3.1.three-month-knowledge-period"]⟩,none⟩
def paused : TimeLimits := { limits with episodes := [pauses] }

def onDay (r : Review) (time : Moment) : Review :=
  let company := r.competition.company
  { r with competition := { r.competition with company := { company with business := { company.business with atTime := time } } } }
def lastRelativeDay := onDay harmed ⟨date("2026-07-06"),86399⟩
def afterRelativeDay := onDay harmed ⟨date("2026-07-07"),0⟩
def oldTrade : PartnershipCompetition.Trade := { deal with concluded := .occurred ⟨date("2024-06-01"),0⟩ }
def historic : Review :=
  let oldCompany : GeneralPartnership.Company :=
    { competition.company with
      partnershipAgreement := .occurred ⟨date("2024-01-02"),0⟩
      commercialRegisterEntry := .occurred ⟨date("2024-02-01"),0⟩ }
  let during := { competition with company := oldCompany, member := { competition.member with joined := .occurred ⟨date("2024-01-02"),0⟩ } }
  { harmed with competition := during, activity := .ownAccount oldTrade }
def oldLimits : TimeLimits := { withoutKnowledge with claimArose := .occurred ⟨date("2024-06-14"),0⟩ }
def lastAbsoluteDay := onDay historic ⟨date("2029-06-14"),86399⟩
def afterAbsoluteDay := onDay historic ⟨date("2029-06-15"),0⟩
def further : FurtherRights := ⟨.yes,.yes⟩
def noDissolution : FurtherRights := ⟨.yes,.no⟩

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem damages_require_fault_and_loss_and_are_alternative :
    harmed.damages.established ∧ undamaged.damages.established false ∧ noFault.damages.established false ∧
    approved.damages.established false ∧ own.damages.established false ∧ harmed.entry.established false ∧
    participation.damages.established := by decide

theorem transaction_account_and_remuneration_determine_substitute_remedies :
    own.entry.established ∧ other.entry.established false ∧ other.turnOver.established ∧
    other.assign.established false ∧ otherReceivable.turnOver.established false ∧ otherReceivable.assign.established := by decide

theorem assertion_is_decided_only_by_relevant_other_partners :
    (decision.supportsAssertion harmed).established ∧ (decisionAfterDeparture.supportsAssertion harmed).established ∧
    (decisionByAll.supportsAssertion harmed).established false ∧ (noResolution.supportsAssertion harmed).established false ∧
    (wrongDecision.supportsAssertion harmed).established false := by decide

theorem knowledge_deadline_counts_calendar_months_and_updates_for_weekends :
    (limits.shortExpired harmed).established ∧ (participationLimits.shortExpired participation).established ∧
    (limits.shortExpired lastRelativeDay).established false ∧
    (limits.shortExpired afterRelativeDay).established ∧
    (withoutKnowledge.shortExpired harmed).established false ∧ (negligent.shortExpired harmed).established ∧
    (lateClaim.shortExpired harmed).established false := by decide

theorem suspension_or_incomplete_history_changes_the_end_date :
    (limits.shortExpired afterRelativeDay).established ∧ (paused.shortExpired afterRelativeDay).established false ∧
    !((missingHistory.shortExpired afterRelativeDay).established ||
      (missingHistory.shortExpired afterRelativeDay).established false) := by decide

theorem independent_long_period_runs_from_claim_arising :
    (oldLimits.longExpired lastAbsoluteDay).established false ∧
    (oldLimits.longExpired afterAbsoluteDay).established ∧ (oldLimits.shortExpired afterAbsoluteDay).established false ∧
    (foreignLimits.longExpired historic).established false := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide

theorem other_remedies_can_remain_after_limitation :
    (limits.expired harmed).established ∧ (further.expulsionUnaffected harmed).established ∧
    (further.dissolutionUnaffected harmed).established ∧ (noDissolution.dissolutionUnaffected harmed).established false := by decide

private def row (id details : String) (r : Review) (t : TimeLimits := limits)
    (d : Decision := decision) (f : FurtherRights := further) : BGB.PackageCase :=
  let check := r.competition.company.assessment
  ⟨"hgb-partnership-competition-remedies-" ++ id,details,[
    check.finding damagesSource [damagesSource] "Die Gesellschaft hat einen Schadensersatzanspruch aus diesem Verstoß" r.damages,
    check.finding entrySource [entrySource] "Die Gesellschaft kann den Eintritt in das Eigengeschäft verlangen" r.entry,
    check.finding handoverSource [handoverSource] "Die bezogene Vergütung für das Fremdgeschäft ist herauszugeben" r.turnOver,
    check.finding assignmentSource [assignmentSource] "Die ausstehende Vergütungsforderung ist abzutreten" r.assign,
    check.finding decisionSource [decisionSource] "Die anderen Gesellschafter haben die Geltendmachung wirksam beschlossen" (d.supportsAssertion r),
    check.finding relativeSource [relativeSource] "Die kenntnisabhängige Dreimonatsfrist ist verstrichen" (t.shortExpired r),
    check.finding absoluteSource [absoluteSource] "Die kenntnisunabhängige Fünfjahresfrist ist verstrichen" (t.longExpired r),
    check.finding otherRightsSource [otherRightsSource] "Neben den Ansprüchen bleiben die eigenständig erfüllten Gestaltungsrechte bestehen"
      (.any [f.expulsionUnaffected r,f.dissolutionUnaffected r]),
    check.finding "expulsion" [otherRightsSource] "Die Ausschließung bleibt bei erfüllten Voraussetzungen möglich" (f.expulsionUnaffected r),
    check.finding "dissolution" [otherRightsSource] "Die Auflösung bleibt bei erfüllten Voraussetzungen möglich" (f.dissolutionUnaffected r)],
    check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "damage-claim" "Die schuldhafte Zuwiderhandlung verursacht einen Schaden. Die Mitgesellschafter wählen Schadensersatz." harmed,
  row "no-loss" "Obwohl der Gesellschafter gegen das Wettbewerbsverbot verstoßen hat, ist kein Schaden entstanden." undamaged,
  row "no-fault" "Der Verstoß ist dem Gesellschafter nicht vorwerfbar." noFault,
  row "consented" "Alle anderen Gesellschafter hatten für dieses Geschäft eingewilligt." approved,
  row "own-account" "Die Gesellschaft wählt den Eintritt in das verbotene Eigengeschäft." own,
  row "third-party-fee-received" "Der Gesellschafter hat aus dem verbotenen Fremdgeschäft eine Vergütung bezogen." other,
  row "third-party-fee-due" "Für das verbotene Fremdgeschäft steht die Vergütungsforderung noch aus." otherReceivable,
  row "competing-participation" "Die verbotene persönlich haftende Beteiligung verursacht der Gesellschaft schuldhaft einen Schaden." participation (t := participationLimits),
  row "election-open" "Die Gesellschaft hat sich noch nicht auf eine Anspruchsart festgelegt." wrongElection,
  row "violator-in-electorate" "Der Wettbewerbsverletzer wirkt bei der Entscheidung der Mitgesellschafter mit." harmed (d := decisionByAll),
  row "no-resolution" "Die übrigen Gesellschafter haben keinen Beschluss gefasst." harmed (d := noResolution),
  row "wrong-remedy-approved" "Der Beschluss betrifft eine andere Anspruchsart." harmed (d := wrongDecision),
  row "no-knowledge" "Die Mitgesellschafter haben weder Kenntnis noch grob fahrlässige Unkenntnis." harmed (t := withoutKnowledge),
  row "grossly-negligent-lack-of-knowledge" "Drei Monate seit dem Zeitpunkt, in dem die anderen Gesellschafter hätten Kenntnis erlangen müssen, sind verstrichen." harmed (t := negligent),
  row "later-arising" "Der Anspruch entsteht erst nach der Kenntnis der anderen Gesellschafter." harmed (t := lateClaim),
  row "last-day-after-weekend" "Der rechnerische Fristablauf fällt auf einen Sonnabend. Der folgende Werktag ist noch nicht abgelaufen." lastRelativeDay,
  row "next-day" "Der nächste Werktag nach dem rechnerischen Fristende ist vollständig abgelaufen." afterRelativeDay,
  row "suspension" "Eine festgestellte Hemmung lässt die Dreimonatsfrist weiterlaufen." afterRelativeDay (t := paused),
  row "suspension-history-open" "Ob für den Anspruch Hemmungsgründe vorliegen, steht noch nicht fest." afterRelativeDay (t := missingHistory),
  row "last-absolute-day" "Der letzte Tag der Fünfjahresfrist seit Anspruchsentstehung ist noch nicht abgelaufen." lastAbsoluteDay (t := oldLimits),
  row "absolute-period-expired" "Seit Anspruchsentstehung sind fünf Jahre vollständig abgelaufen." afterAbsoluteDay (t := oldLimits),
  row "expulsion-independent" "Die Voraussetzungen einer Ausschließung sind unabhängig erfüllt, die der Auflösung fehlen." harmed (f := noDissolution)
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-competition-remedies","Ansprüche und Verjährung bei Wettbewerbsverstößen nach § 118 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipCompetitionRemedies
