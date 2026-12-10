import GermanLegalLean.Statutes.HGB.PartnershipContractFreedom

namespace GermanLegalLean.HGB.PartnershipResolutions

open BGB.AvoidanceGrounds (Moment Observation)

abbrev assemblySource := "hgb.109.1.1.resolutions-in-partners-meetings"
abbrev convenerSource := "hgb.109.2.1.managing-partner-can-convene"
abbrev invitationSource := "hgb.109.2.2.informal-invitation-of-other-partners"
abbrev purposeSource := "hgb.109.2.2.purpose-and-reasonable-notice"
abbrev consensusSource := "hgb.109.3.1.consent-of-all-voting-partners"
abbrev quorumSource := "hgb.109.4.1.quorum-for-contractual-majority-rule"

inductive MeetingForm where
  | inPerson | telephone | video | hybrid | circulation | other | unresolved
  deriving Repr

structure Invitation where
  recipient : String
  delivered : Observation
  purposeAnnounced : Evidence
  enoughTimeToPrepare : Evidence
  deriving Repr

inductive Vote where
  | yes | no | abstention | noVote | unresolved
  deriving Repr

structure Participant where
  partnerId : String
  managesBusiness : Evidence
  votingRight : Evidence
  votingWeight : Nat
  presentOrProperlyRepresented : Evidence
  vote : Vote
  deriving Repr

structure Review where
  company : GeneralPartnership.Company
  resolutionId : String
  atTime : Moment
  form : MeetingForm
  discussionAccessibleToAll : Evidence
  participants : List Participant
  convener : String
  invitations : List Invitation
  agreementPermitsCirculation : Option PartnershipContractFreedom.Clause
  majorityTerm : Option PartnershipContractFreedom.Clause
  votesRequired : Nat
  deriving Repr

def Review.companyAtMeeting (r : Review) : GeneralPartnership.Company :=
  { r.company with business := { r.company.business with atTime := r.atTime } }

def Review.scope (r : Review) : Guard := .all [
  r.companyAtMeeting.isGeneralPartnership,
  .check "Beschluss und Zeitpunkt sind im Prüfzeitraum bestimmt"
    (!r.resolutionId.isEmpty && r.atTime.noLaterThan r.company.business.atTime),
  let actual := r.company.partners.map GeneralPartnership.Partner.id
  let listed := r.participants.map Participant.partnerId
  .check "Alle Gesellschafter sind als mögliche Teilnehmer genau einmal erfasst"
    (listed.length == actual.length && listed.eraseDups.length == listed.length && actual.all listed.contains)]

def Review.meeting (r : Review) : Guard := .all [
  r.scope,
  match r.form with
  | .inPerson | .telephone | .video | .hybrid =>
    .fact "Die Versammlung ermöglicht den Gesellschaftern die gleichzeitige Beratung"
      r.discussionAccessibleToAll [assemblySource]
  | .circulation | .other => .bottom
  | .unresolved => .fact "Die Form der Beschlussfassung ist ungeklärt" .unknown [assemblySource]]

def Review.matchingAgreement (r : Review) (clause : Option PartnershipContractFreedom.Clause) (source : String) : Guard :=
  match clause with
  | some term => .all [
    .check "Die verwendete Abweichung betrifft die Beschlussfassung nach § 109 HGB" (term.provision == 109),
    term.appliesUnder108 r.companyAtMeeting]
  | none => .fact "Eine wirksame abweichende Vertragsregel ist vereinbart" .no [source]

def Review.permittedForm (r : Review) : Guard :=
  match r.form with
  | .circulation => .all [r.scope, r.matchingAgreement r.agreementPermitsCirculation assemblySource]
  | _ => r.meeting

def Review.convenerAuthorised (r : Review) : Guard := .all [
  r.meeting,
  match r.participants.find? (·.partnerId == r.convener) with
  | some partner => .fact "Der einberufende Gesellschafter ist geschäftsführungsbefugt"
    partner.managesBusiness [convenerSource]
  | none => .bottom]

def Review.receipt (r : Review) (i : Invitation) : Guard :=
  .all [
    i.delivered.seen r.atTime "Die Einladung ist dem Gesellschafter bis zur Versammlung zugegangen" [invitationSource],
    match i.delivered.when? with
    | some received => .check "Der Zugang liegt vor der Versammlung"
      (received.noLaterThan r.atTime && !r.atTime.noLaterThan received)
    | none => .fact "Zeitpunkt des Zugangs der Einladung" .unknown [invitationSource]]

def Review.invitedAllOthers (r : Review) : Guard := .all [
  r.convenerAuthorised,
  .all ((r.participants.filter (·.partnerId != r.convener)).map fun partner =>
    .any ((r.invitations.filter (·.recipient == partner.partnerId)).map r.receipt))]

def Review.purposeAndReasonableNotice (r : Review) : Guard := .all [
  r.invitedAllOthers,
  .all ((r.participants.filter (·.partnerId != r.convener)).map fun partner =>
    .any ((r.invitations.filter (·.recipient == partner.partnerId)).map fun invite =>
      .all [
        r.receipt invite,
        .fact "Der Zweck dieser Versammlung war mit der Einladung angekündigt" invite.purposeAnnounced [purposeSource],
        .fact "Die Einladung ließ angemessene Zeit zur Vorbereitung" invite.enoughTimeToPrepare [purposeSource]]))]

def Review.usesMajority (r : Review) : Guard :=
  r.matchingAgreement r.majorityTerm quorumSource

def Participant.consentsIfEligible (p : Participant) (inMeeting : Bool) : Guard := .any [
  .deny (.fact "Der Gesellschafter ist für diesen Beschluss stimmberechtigt" p.votingRight [consensusSource]),
  .all [
    if inMeeting then
      .fact "Der Gesellschafter nahm teil oder war ordnungsgemäß vertreten" p.presentOrProperlyRepresented [consensusSource]
    else .top,
    match p.vote with
    | .yes => .top
    | .no | .abstention | .noVote => .bottom
    | .unresolved => .fact "Zustimmung des Gesellschafters zu diesem Beschluss ist ungeklärt" .unknown [consensusSource]]]

def Review.unanimousConsent (r : Review) : Guard := .all [
  r.permittedForm,
  .deny r.usesMajority,
  .any (r.participants.map fun p => .fact "Mindestens ein Gesellschafter hat ein Stimmrecht" p.votingRight [consensusSource]),
  .all (r.participants.map (·.consentsIfEligible (match r.form with | .circulation => false | _ => true)))]

def Review.majorityQuorum (r : Review) : Guard :=
  let minimum := r.participants.foldl (fun total p =>
      total + if p.presentOrProperlyRepresented == .yes then p.votingWeight else 0) 0
  let maximum := r.participants.foldl (fun total p =>
      total + if p.presentOrProperlyRepresented != .no then p.votingWeight else 0) 0
  .all [
    r.meeting, r.usesMajority,
    .check "Die nach Vertrag erforderliche Stimmenzahl ist angegeben" (r.votesRequired > 0),
    if r.votesRequired ≤ minimum then .top
    else if maximum < r.votesRequired then .bottom
    else .fact "Ob genügend Stimmen durch Anwesende und Vertreter vertreten waren, ist ungeklärt" .unknown [quorumSource]]

end GermanLegalLean.HGB.PartnershipResolutions
