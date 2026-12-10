import GermanLegalLean.Statutes.BGB.PartnershipMembershipTermination

namespace GermanLegalLean.BGB.PartnershipMemberExit

open PartnershipMembershipTermination
open PartnershipPartnerLiability (Matter MemberAt)
open PartnershipFormationAndSeat (Members distinctPeople)
open PartnershipChangesAndAssets (TerminalDeparture)
open PaidBusinessManagement (fact gap ordered chronology)
open PerformanceBreach (Occurrence)

abbrev deathSource := "bgb.723.1.1.death-triggers-withdrawal"
abbrev noticeSource := "bgb.723.1.1.member-notice-triggers-withdrawal"
abbrev insolvencySource := "bgb.723.1.1.opening-partners-insolvency-triggers-withdrawal"
abbrev privateCreditorSource := "bgb.723.1.1.private-creditor-notice-triggers-withdrawal"
abbrev expulsionSource := "bgb.723.1.1.expulsion-on-important-ground-triggers-withdrawal"
abbrev dissolutionSource := "bgb.723.1.1.contractual-dissolution-exception"
abbrev extraSource := "bgb.723.2.1.partners-may-agree-additional-grounds"
abbrev timingSource := "bgb.723.3.1.departure-at-the-ground-unless-notice-period-or-notification"
abbrev approvalSource := "bgb.727.0.1.exclusion-by-resolution-of-other-partners"
abbrev misconductSource := "bgb.727.0.2.essential-duty-breach-or-impossibility"
abbrev lastMemberSource := "bgb.727.0.3.single-remaining-partner-does-not-preclude-exclusion"

structure ExpulsionKey where
  membership : MemberKey
  resolution : String
  deriving BEq, Repr

inductive VotingBasis where
  | defaultUnanimity (noApplicableContraryAgreement : Evidence)
  | agreedThreshold (clause : String) (validAndAppliedToThisVote : Evidence)
  | unknown | disputed
  deriving Repr

structure ExpulsionResolution where
  key : ExpulsionKey
  vote : Occurrence
  roster : Members
  votedInFavour : List String
  votesCompletelyRecorded : Evidence := .unknown
  basis : VotingBasis
  cause : ImportantGround
  allRelevantOtherRequirementsOfThisVote : Evidence := .unknown
  deriving Repr

def ExpulsionResolution.electorate (r : ExpulsionResolution) : List String :=
  r.roster.people.filter (· != r.key.membership.member)

def ExpulsionResolution.validOtherVote (r : ExpulsionResolution) (m : Matter) : Guard := .all [
  r.key.membership.inSociety m,
  m.company.canHoldRightsAndDebts r.vote.atTime,
  r.roster.matches m.company.formation r.vote.atTime approvalSource,
  .check "Der Ausschließungsbeschluss und der von ihm betroffene Gesellschafter sind eindeutig bestimmt"
    (!r.key.resolution.isEmpty && !r.vote.name.isEmpty && r.roster.people.contains r.key.membership.member),
  r.vote.observed m.asOf "Die konkret bezeichnete Abstimmung der anderen Gesellschafter hat stattgefunden" [approvalSource],
  fact approvalSource "Die tatsächlich abgegebenen Stimmen der Abstimmung und ihr rechtlicher Status sind vollständig erfasst"
    r.votesCompletelyRecorded,
  .check "Mindestens eine Stimme liegt vor und alle ausgewerteten Stimmen stammen eindeutig von anderen Gesellschaftern"
    (!r.votedInFavour.isEmpty && distinctPeople r.votedInFavour &&
      r.votedInFavour.all r.electorate.contains),
  match r.basis with
  | .defaultUnanimity e => .all [
    fact approvalSource "Der für diesen Ausschluss geltende Einstimmigkeitsgrundsatz ist durch keine wirksame Klausel abbedungen" e,
    .check "Alle anderen Gesellschafter stimmten dem konkreten Ausschluss zu"
      (r.electorate.all r.votedInFavour.contains)]
  | .agreedThreshold clause e => .all [
    .check "Die für diesen Ausschluss beurteilte Stimmrechtsklausel ist konkret bezeichnet" !clause.isEmpty,
    fact approvalSource "Gerade diese Stimmen der anderen Berechtigten erreichen die wirksam vereinbarte Mehrheit" e]
  | .unknown => gap approvalSource "Gesetzliche Einstimmigkeit oder konkret beurteilte wirksame Mehrheitsregel"
  | .disputed => fact approvalSource "Für diesen Ausschluss maßgebliche Mehrheitsregel ist streitig" .disputed,
  fact approvalSource "Sonstige rechtliche Anforderungen dieser bezeichneten Beschlussfassung sind geprüft"
    r.allRelevantOtherRequirementsOfThisVote]

def ExpulsionResolution.importantGround (r : ExpulsionResolution) (m : Matter) : Guard := .all [
  r.key.membership.inSociety m,
  chronology approvalSource (r.vote :: r.cause.events),
  r.cause.established r.key.membership m r.vote.atTime true approvalSource]

def ExpulsionResolution.qualified (r : ExpulsionResolution) (m : Matter) : Guard :=
  .all [r.validOtherVote m,r.importantGround m]

def ExpulsionResolution.singleOtherNoBarrier (r : ExpulsionResolution) (m : Matter) : Guard := .all [
  r.qualified m,
  .check "Von den bei dieser Abstimmung festgestellten Beteiligten wäre mit der ausgewerteten Ausschließung genau eine Person übrig"
    (r.electorate.length == 1)]

structure ExpulsionNotification where
  key : ExpulsionKey
  notified : String
  notifiedAt : Occurrence
  companyCommunicatedThisVeryResolution : Evidence := .unknown
  afterVoteAtSharedMark : Evidence := .unknown
  deriving Repr

def ExpulsionNotification.communicates (a : ExpulsionNotification) (r : ExpulsionResolution) (m : Matter) : Guard :=
  .all [
    .check "Diese Mitteilung betrifft genau den geprüften Beschluss und gerade den daraus betroffenen Gesellschafter"
      (a.key == r.key && a.notified == r.key.membership.member && !a.notifiedAt.name.isEmpty),
    a.notifiedAt.observed m.asOf "Mitteilung des Ausschließungsbeschlusses an den ausgeschlossenen Gesellschafter ist eingetreten"
      [timingSource],
    chronology timingSource (r.vote :: a.notifiedAt :: r.cause.events),
    ordered timingSource "Die Mitteilung folgte der auf sie bezogenen Beschlussfassung" r.vote a.notifiedAt a.afterVoteAtSharedMark,
    fact timingSource "Die Gesellschaft hat genau den bezeichneten Ausschließungsbeschluss dieser Person rechtlich mitgeteilt"
      a.companyCommunicatedThisVeryResolution]

structure PartnerDeath where
  membership : MemberKey
  deadPerson : String
  death : Occurrence
  deriving Repr

def PartnerDeath.confirmed (a : PartnerDeath) (m : Matter) : Guard := .all [
  a.membership.inSociety m,
  .check "Todesereignis betrifft genau den Gesellschafter in der bezeichneten Mitgliedschaft"
    (a.deadPerson == a.membership.member && !a.death.name.isEmpty),
  a.death.observed m.asOf "Tatsächlicher Tod des bezeichneten Gesellschafters" [deathSource]]

inductive InsolvencySubject where
  | personalAssets (person : String)
  | partnershipAssets (company : PartnershipFormationAndSeat.Ref)
  | unresolved
  deriving Repr

structure PersonalInsolvency where
  membership : MemberKey
  proceeding : String
  party : InsolvencySubject
  opening : Occurrence
  legallyOperativeOpeningDecision : Evidence := .unknown
  deriving Repr

def PersonalInsolvency.confirmed (a : PersonalInsolvency) (m : Matter) : Guard := .all [
  a.membership.inSociety m,
  .check "Insolvenzverfahren und seine Eröffnung sind eindeutig bezeichnet"
    (!a.proceeding.isEmpty && !a.opening.name.isEmpty),
  a.opening.observed m.asOf "Der konkrete gerichtliche Eröffnungsakt ist tatsächlich eingetreten" [insolvencySource],
  (match a.party with
   | .personalAssets person => .check "Das eröffnete Verfahren erfasst das Vermögen des konkret betroffenen Gesellschafters"
       (person == a.membership.member)
   | .partnershipAssets _ => fact insolvencySource "Das Verfahren wurde über das Vermögen des Gesellschafters eröffnet" .no
   | .unresolved => gap insolvencySource "Identität und Vermögen des Insolvenzschuldners stehen fest"),
  fact insolvencySource "Die wirksame Eröffnung des konkret bezeichneten Insolvenzverfahrens ist rechtlich festgestellt"
    a.legallyOperativeOpeningDecision]

structure ContractualCause where
  membership : MemberKey
  clause : String
  trigger : Occurrence
  applicableAgreementOfAdditionalGround : Evidence := .unknown
  thisEventFulfilsAgreedGround : Evidence := .unknown
  deriving Repr

def ContractualCause.confirmed (a : ContractualCause) (m : Matter) : Guard := .all [
  a.membership.inSociety m,
  .check "Vertragliche Klausel und individuell auslösendes Ereignis sind eindeutig bezeichnet"
    (!a.clause.isEmpty && !a.trigger.name.isEmpty),
  a.trigger.observed m.asOf "Bezeichnetes auslösendes Ereignis ist tatsächlich eingetreten" [extraSource],
  fact extraSource "Die konkrete Klausel regelt wirksam einen eigenen zusätzlichen Grund für das Ausscheiden dieser Mitgliedschaft"
    a.applicableAgreementOfAdditionalGround,
  fact extraSource "Der festgestellte Vorgang erfüllt genau den rechtlich beurteilten zusätzlichen Ausscheidensgrund"
    a.thisEventFulfilsAgreedGround]

structure ReviewedSpecialNotice where
  notice : Notice
  membership : MemberAt
  enactment : String
  effect : Occurrence
  legallyAuthorizedForThisNoticeAtAccess : Evidence := .unknown
  effectiveEndPreciselyEstablished : Evidence := .unknown
  deriving Repr

def ReviewedSpecialNotice.authorized (r : ReviewedSpecialNotice) (m : Matter) : Guard := .all [
  r.notice.byMember r.membership m noticeSource,
  .check "Die zusätzliche Kündigungsgrundlage und der rechtlich festgestellte Wirkungszeitpunkt sind genau bezeichnet"
    (!r.enactment.isEmpty && !r.effect.name.isEmpty && r.notice.received.atTime ≤ r.effect.atTime),
  chronology noticeSource [r.notice.issued,r.notice.received,r.effect],
  fact noticeSource "Die gesondert ausgewiesene Kündigungsgrundlage gilt rechtlich für diese Person und Erklärung"
    r.legallyAuthorizedForThisNoticeAtAccess,
  fact noticeSource "Der konkret zugeordnete Endzeitpunkt dieser Kündigungsgrundlage ist rechtlich festgestellt"
    r.effectiveEndPreciselyEstablished]

inductive MemberTermination where
  | regular (review : OrdinaryNotice)
  | important (review : FixedNotice)
  | newAdult (review : AgeNotice)
  | special (review : ReviewedSpecialNotice)
  deriving Repr

def MemberTermination.notice : MemberTermination → Notice
  | .regular n => n.notice
  | .important n => n.notice
  | .newAdult n => n.notice
  | .special n => n.notice

def MemberTermination.entitled (n : MemberTermination) (m : Matter) : Guard :=
  match n with
  | .regular n => .any [n.statutoryRoute m,n.modifiedRoute m]
  | .important n => .any [n.immediate m,n.canTerminateEarly m]
  | .newAdult n => n.allowed m
  | .special n => n.authorized m

def MemberTermination.ending (n : MemberTermination) (m : Matter) : Option Occurrence :=
  match n with
  | .regular n => n.effectiveEnd m
  | .important n => n.earlierEnd m
  | .newAdult n => n.ending m
  | .special n => if (n.authorized m).established then some n.effect else none

inductive ExitKind where
  | death | memberTermination | insolvency | privateCreditorTermination | expulsion | contractual
  deriving BEq, Repr

def ExitKind.source : ExitKind → String
  | .death => deathSource
  | .memberTermination => noticeSource
  | .insolvency => insolvencySource
  | .privateCreditorTermination => privateCreditorSource
  | .expulsion => expulsionSource
  | .contractual => extraSource

def ExitKind.description : ExitKind → String
  | .death => "Tod dieses Gesellschafters"
  | .memberTermination => "Kündigung durch den Gesellschafter"
  | .insolvency => "wirksame Eröffnung der persönlichen Insolvenz"
  | .privateCreditorTermination => "Kündigung durch einen legitimierten Privatgläubiger"
  | .expulsion => "Ausschließung aus wichtigem Grund"
  | .contractual => "vertraglich vereinbarter zusätzlicher Ausscheidensgrund"

inductive ExitCause where
  | death (proof : PartnerDeath)
  | byMember (review : MemberTermination)
  | insolvency (proof : PersonalInsolvency)
  | byPrivateCreditor (review : CreditorNotice)
  | expulsion (resolution : ExpulsionResolution) (notice : Option ExpulsionNotification)
  | contractual (review : ContractualCause)
  deriving Repr

def ExitCause.kind : ExitCause → ExitKind
  | .death _ => .death
  | .byMember _ => .memberTermination
  | .insolvency _ => .insolvency
  | .byPrivateCreditor _ => .privateCreditorTermination
  | .expulsion .. => .expulsion
  | .contractual _ => .contractual

def ExitCause.membership : ExitCause → MemberKey
  | .death a => a.membership
  | .byMember a => a.notice.key.member
  | .insolvency a => a.membership
  | .byPrivateCreditor a => a.notice.key.member
  | .expulsion r _ => r.key.membership
  | .contractual a => a.membership

def ExitCause.trigger : ExitCause → Occurrence
  | .death a => a.death
  | .byMember a => a.notice.received
  | .insolvency a => a.opening
  | .byPrivateCreditor a => a.notice.received
  | .expulsion r _ => r.vote
  | .contractual a => a.trigger

def ExitCause.basis (a : ExitCause) (m : Matter) : Guard :=
  match a with
  | .death p => p.confirmed m
  | .byMember n => n.entitled m
  | .insolvency p => p.confirmed m
  | .byPrivateCreditor n => n.canGiveNotice m
  | .expulsion r _ => r.qualified m
  | .contractual p => p.confirmed m

def ExitCause.endpoint (a : ExitCause) (m : Matter) (check : Occurrence → Guard) : Guard :=
  match a with
  | .byMember n => n.ending m |>.elim
      (gap timingSource "Der rechtlich festgestellte Endzeitpunkt dieser Kündigung ist noch nicht belegt") check
  | .byPrivateCreditor n => n.ending m |>.elim
      (gap timingSource "Rechtlich einschlägiger Ablauf der Kündigungsfrist des Privatgläubigers fehlt") check
  | .expulsion r p =>
    p.elim (gap timingSource "Zugangszeitpunkt des konkreten Beschlusses bei der betroffenen Person")
      fun notification => .all [notification.communicates r m,check notification.notifiedAt]
  | _ => check a.trigger

structure DissolutionTerms where
  membership : MemberKey
  ground : ExitKind
  triggerId : String
  triggerAt : Tick
  contractProvisionOrReviewedInstrument : String
  providesForDissolutionInThisCase : Evidence := .unknown
  deriving Repr

def DissolutionTerms.applies (t : DissolutionTerms) (a : ExitCause) : Guard :=
  if t.membership != a.membership || t.ground != a.kind ||
      t.triggerId != a.trigger.name || t.triggerAt != a.trigger.atTime ||
      t.contractProvisionOrReviewedInstrument.isEmpty then
    gap dissolutionSource "Auflösungsprüfung muss das konkrete Ereignis, die Mitgliedschaft und die geprüfte Vertragsfassung bezeichnen"
  else fact dissolutionSource "Der Gesellschaftsvertrag sieht für diesen konkreten Grund die Auflösung der Gesellschaft vor"
    t.providesForDissolutionInThisCase

structure Review where
  cause : ExitCause
  dissolution : Option DissolutionTerms := none
  wasMemberImmediatelyBeforeEndpoint : MemberAt
  episodeImmediatelyBeforeEndpoint : Evidence := .unknown
  deriving Repr

def Review.departs (r : Review) (m : Matter) : Guard :=
  let a := r.cause
  let k := a.membership
  .all [
    a.basis m,
    if a.kind == .contractual then .top
    else .deny (r.dissolution.elim (gap dissolutionSource "Vertrag ist auf eine Auflösungsfolge für genau diesen Grund geprüft")
      (·.applies a)),
    a.endpoint m fun atTime => .all [
      k.inSociety m,
      atTime.observed m.asOf "Maßgeblicher Wirkungspunkt ist zum Bewertungszeitpunkt eingetreten" [timingSource],
      chronology timingSource [m.company.formation.founded,a.trigger,atTime],
      r.wasMemberImmediatelyBeforeEndpoint.encompasses m k.member atTime.atTime timingSource,
      fact timingSource "Unmittelbar vor Wirkung bestand gerade die konkret bezeichnete Mitgliedschaft"
        r.episodeImmediatelyBeforeEndpoint]]

def Review.contractDissolutionDisplaces (r : Review) (m : Matter) : Guard :=
  if r.cause.kind == .contractual then .bottom
  else .all [r.cause.basis m,
    r.dissolution.elim (gap dissolutionSource "Vertragliche Auflösungsklausel für den bezeichneten Grund ist geprüft")
      (·.applies r.cause)]

def Review.candidateEnd (r : Review) (m : Matter) : Option Occurrence :=
  match r.cause with
  | .byMember n => n.ending m
  | .byPrivateCreditor n => n.ending m
  | .expulsion _ n => n.map (·.notifiedAt)
  | _ => some r.cause.trigger

def Review.endedAt (r : Review) (m : Matter) : Option Occurrence :=
  if (r.departs m).established then r.candidateEnd m else none

def Review.verifiedAt (r : Review) (m : Matter) (target : MemberKey) (t : Occurrence) : Guard := .all [
  r.departs m,
  .check "Abgeleitetes Ausscheiden betrifft genau die bezeichnete Mitgliedschaft und den konkreten Ereigniszeitpunkt"
    (r.cause.membership == target &&
      ((r.candidateEnd m).map (fun e => (e.name,e.atTime)) == some (t.name,t.atTime)))]

def Review.terminalHandoff (r : Review) (m : Matter) (t : TerminalDeparture) (remaining : String) : Guard :=
  .all [
    r.departs m,
    t.endsWithoutLiquidation m.company remaining,
    .check "Der Ausscheidensnachweis wird genau für dieselbe Person und denselben Beendigungsvorgang verwendet"
      (t.departures.any fun person => person.member == r.cause.membership.member &&
        ((r.endedAt m).map (fun ending => (ending.name,ending.atTime)) ==
          some (person.departed.name,person.departed.atTime)))]

private def emit (id : String) (sources : List String) (k : MemberKey) (description : String)
    (g : Guard) (effect : Option Tick) : Branch String :=
  ⟨id,sources,k.subject,description,g,if g.established then effect else none⟩

def ExpulsionResolution.findings (r : ExpulsionResolution) (m : Matter) : List (Branch String) := [
  emit "727-sufficient-resolution-by-other-members" [approvalSource] r.key.membership
    "Die anderen Gesellschafter haben die Ausschließung wegen des konkret belegten wichtigen Grundes beschlossen."
    (r.qualified m) (some r.vote.atTime),
  emit "727-specific-important-ground" [misconductSource] r.key.membership
    "Die eigene vorsätzliche oder grob fahrlässige Verletzung der wesentlichen Vertragspflicht oder ihre Unmöglichkeit trägt den gesetzlichen Beispielgrund."
    (.all [chronology misconductSource (r.vote :: r.cause.events),
      r.cause.statutoryExample r.key.membership m r.vote.atTime true misconductSource]) (some r.vote.atTime),
  emit "727-one-other-partner-is-not-an-obstacle" [lastMemberSource] r.key.membership
    "Dass nach der konkret beschlossenen Ausschließung aus dem festgestellten Mitgliederkreis allein eine andere Person verbleibt, hindert den Beschluss nicht."
    (r.singleOtherNoBarrier m) (some r.vote.atTime)]

def Review.findings (r : Review) (m : Matter) : List (Branch String) :=
  let k := r.cause.membership
  let kind := r.cause.kind
  let ending := (r.candidateEnd m).map (·.atTime)
  let basisLine := emit ("723-basis-" ++ kind.source) [kind.source] k
    ("Konkret bestätigter Ausscheidensgrund: " ++ kind.description ++ ".")
    (r.cause.basis m) (some r.cause.trigger.atTime)
  let outcome := emit "723-actual-departure-at-its-operative-time" [kind.source,timingSource] k
    "Das bezeichnete Mitglied ist nach Eintritt des konkret zeitlich beurteilten Ausscheidensgrundes ausgeschieden."
    (r.departs m) ending
  if kind == .contractual then [basisLine,outcome]
  else [basisLine,emit "723-contractual-dissolution-displaces-individual-departure" [dissolutionSource] k
    "Die für diesen Grund beurteilte Vertragsklausel verdrängt die gesetzliche Folge des einzelnen Ausscheidens."
    (r.contractDissolutionDisplaces m) (some r.cause.trigger.atTime),outcome]

end GermanLegalLean.BGB.PartnershipMemberExit
