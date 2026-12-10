import GermanLegalLean.Statutes.HGB.PartnershipResolutions
import GermanLegalLean.Statutes.HGB.PartnershipContractFreedomCases

namespace GermanLegalLean.HGB.PartnershipResolutions
namespace Examples

def company := GeneralPartnership.Examples.ohg
def conveningPartner : Participant := ⟨"Elena Kern",.yes,.yes,1,.yes,.yes⟩
def invitedPartner : Participant := ⟨"Franz Linden",.no,.yes,2,.yes,.yes⟩
def invitation : Invitation := ⟨invitedPartner.partnerId,.occurred ⟨date("2026-03-10"),0⟩,.yes,.yes⟩
def regular : Review :=
  ⟨company,"Beschluss A",⟨date("2026-03-18"),0⟩,.inPerson,.yes,[conveningPartner,invitedPartner],
   conveningPartner.partnerId,[invitation],none,none,0⟩
def online : Review := { regular with form := .video }
def videoUnavailable : Review := { online with discussionAccessibleToAll := .no }
def circulation : Review := { regular with form := .circulation }
def clause := PartnershipContractFreedom.Examples.majority
def authorisedCirculation : Review := { circulation with agreementPermitsCirculation := some clause }
def wrongConvener : Review := { regular with convener := invitedPartner.partnerId }
def noInvite : Review := { regular with invitations := [] }
def verbalInvite : Review := { regular with invitations := [invitation] }
def lateInvitation : Invitation := { invitation with delivered := .occurred regular.atTime, enoughTimeToPrepare := .no }
def lateMeeting : Review := { regular with invitations := [lateInvitation] }
def shortInvitation : Invitation := { invitation with enoughTimeToPrepare := .no }
def shortMeeting : Review := { regular with invitations := [shortInvitation] }
def noPurpose : Invitation := { invitation with purposeAnnounced := .no }
def missingPurpose : Review := { regular with invitations := [noPurpose] }
def noReceipt : Invitation := { invitation with delivered := .unknown }
def deliveryOpen : Review := { regular with invitations := [noReceipt] }
def dissenter : Participant := { invitedPartner with vote := .no }
def abstainer : Participant := { invitedPartner with vote := .abstention }
def nonVoting : Participant := { abstainer with votingRight := .no }
def absentPartner : Participant := { invitedPartner with presentOrProperlyRepresented := .no, vote := .noVote }
def presenceOpen : Participant := { invitedPartner with presentOrProperlyRepresented := .unknown }
def resolvedWithDissent : Review := { regular with participants := [conveningPartner,dissenter] }
def unresolvedByAbstention : Review := { regular with participants := [conveningPartner,abstainer] }
def resolvedWithoutVotingRight : Review := { regular with participants := [conveningPartner,nonVoting] }
def majority : Review := { resolvedWithoutVotingRight with majorityTerm := some clause, votesRequired := 2 }
def noQuorum : Review := { majority with participants := [conveningPartner,absentPartner] }
def uncertainQuorum : Review := { majority with participants := [conveningPartner,presenceOpen] }
def missingThreshold : Review := { majority with votesRequired := 0 }
def unenforceableClause := { clause with mandatoryLawPrecludesDeparture := .yes }
def invalidMajority : Review := { majority with majorityTerm := some unenforceableClause }

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem statutory_meeting_and_contractually_permitted_circulation_are_distinguished :
    regular.meeting.established ∧ online.meeting.established ∧ videoUnavailable.meeting.established false ∧
    circulation.permittedForm.established false ∧ authorisedCirculation.permittedForm.established := by decide

theorem convening_power_and_receipt_of_other_partners_invitations :
    regular.convenerAuthorised.established ∧ wrongConvener.convenerAuthorised.established false ∧
    verbalInvite.invitedAllOthers.established ∧ noInvite.invitedAllOthers.established false ∧
    !(deliveryOpen.invitedAllOthers.established || deliveryOpen.invitedAllOthers.established false) := by decide

theorem invitation_requires_adequate_time_and_announced_purpose :
    regular.purposeAndReasonableNotice.established ∧ lateMeeting.purposeAndReasonableNotice.established false ∧
    shortMeeting.invitedAllOthers.established ∧ shortMeeting.purposeAndReasonableNotice.established false ∧
    missingPurpose.purposeAndReasonableNotice.established false := by decide

theorem unanimity_requires_all_eligible_votes_and_excludes_abstention :
    regular.unanimousConsent.established ∧ resolvedWithoutVotingRight.unanimousConsent.established ∧
    resolvedWithDissent.unanimousConsent.established false ∧ unresolvedByAbstention.unanimousConsent.established false ∧
    majority.unanimousConsent.established false := by decide

theorem majority_quorum_counts_represented_weights_even_without_voting_right :
    majority.majorityQuorum.established ∧ noQuorum.majorityQuorum.established false ∧
    invalidMajority.majorityQuorum.established false ∧ missingThreshold.majorityQuorum.established false ∧
    !(uncertainQuorum.majorityQuorum.established || uncertainQuorum.majorityQuorum.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.company.assessment
  ⟨"hgb-partnership-resolutions-" ++ id,details,[
    check.finding assemblySource [assemblySource] "Die Beschlussfassung findet in zulässiger Form statt" r.permittedForm,
    check.finding convenerSource [convenerSource] "Die zur Geschäftsführung befugte Person kann die Versammlung einberufen"
      r.convenerAuthorised,
    check.finding invitationSource [invitationSource] "Sämtliche übrigen Gesellschafter wurden eingeladen" r.invitedAllOthers,
    check.finding purposeSource [purposeSource] "Der Zweck ist angekündigt und die Frist für die Vorbereitung ist angemessen"
      r.purposeAndReasonableNotice,
    check.finding consensusSource [consensusSource] "Die gesetzlich erforderliche Zustimmung aller Stimmberechtigten liegt vor"
      r.unanimousConsent,
    check.finding quorumSource [quorumSource] "Die Versammlung ist nach der vereinbarten Mehrheitsregel beschlussfähig"
      r.majorityQuorum],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "meeting" "Die ordnungsgemäß einberufene Präsenzversammlung stimmt einstimmig zu." regular,
  row "video-meeting" "Die Gesellschafter können in einer Videokonferenz gleichzeitig beraten." online,
  row "no-discussion" "Die Videokonferenz ermöglicht den Gesellschaftern keine gleichzeitige Beratung." videoUnavailable,
  row "unauthorised-circulation" "Eine Vertragsregelung zum geplanten Umlaufbeschluss fehlt." circulation,
  row "permitted-circulation" "Der Gesellschaftsvertrag erlaubt die Beschlussfassung im konkret gewählten Umlaufverfahren." authorisedCirculation,
  row "convener-not-managing" "Ein nicht geschäftsführungsbefugter Gesellschafter beruft die Versammlung ein." wrongConvener,
  row "missing-invitation" "Ein Gesellschafter wird überhaupt nicht eingeladen." noInvite,
  row "verbal-invitation" "Der geschäftsführungsbefugte Gesellschafter lädt mündlich ein." verbalInvite,
  row "late-invitation" "Die Einladung erreicht einen Gesellschafter erst zur Versammlung." lateMeeting,
  row "insufficient-preparation-time" "Die zuvor zugegangene Einladung lässt keine angemessene Vorbereitung zu." shortMeeting,
  row "missing-purpose" "Die Einladung kündigt den Zweck der Versammlung nicht an." missingPurpose,
  row "invitation-receipt-open" "Der Zugang der Einladung bleibt ungeklärt." deliveryOpen,
  row "dissent" "Ein stimmberechtigter Gesellschafter stimmt gegen den Beschluss." resolvedWithDissent,
  row "abstention" "Ein stimmberechtigter Gesellschafter enthält sich der Stimme." unresolvedByAbstention,
  row "nonvoting-partner" "Der einzige für diesen Gegenstand stimmberechtigte Gesellschafter stimmt zu." resolvedWithoutVotingRight,
  row "quorum-includes-nonvoting" "Bei vereinbarter Mehrheit zählt für die Beschlussfähigkeit das Gewicht des anwesenden Stimmverbotenen mit." majority,
  row "insufficient-quorum" "Die vertretenen Stimmen erreichen die vertragliche Schwelle nicht." noQuorum,
  row "attendance-open" "Die Teilnahme des entscheidenden Gesellschafters ist ungeklärt." uncertainQuorum,
  row "threshold-missing" "Die für die Mehrheitsentscheidung erforderliche Stimmenzahl ist nicht festgestellt." missingThreshold,
  row "invalid-majority-term" "Die vorgesehene Abweichung ist gesetzlich unzulässig." invalidMajority
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-resolutions","Versammlung, Einberufung, Abstimmung und Beschlussfähigkeit nach § 109 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipResolutions
