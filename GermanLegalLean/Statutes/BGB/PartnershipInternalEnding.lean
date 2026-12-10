import GermanLegalLean.Statutes.BGB.PartnershipInternalScope
import GermanLegalLean.Statutes.BGB.PartnershipMembershipTermination
import GermanLegalLean.Statutes.BGB.PartnershipQualifiedResolutions

namespace GermanLegalLean.BGB.PartnershipInternalEnding

open PartnershipFormationAndSeat (Company Ref followsOrSameEvent)
open PartnershipLiquidationBasis (MemberAt)
open PartnershipInternalScope (InternalContext)
open PartnershipMembershipTermination (Notice NoticeKey AccessEvidence EndWindow CreditorsTitle AttemptedLevy PrivateClaimKey SixMonthWindow)
open PartnershipQualifiedResolutions (Motion Regime)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev termSource := "bgb.740a.1.1.1.internal-partnership-ends-by-expiration"
abbrev voteSource := "bgb.740a.1.1.2.internal-partnership-ends-by-dissolution-resolution"
abbrev deathSource := "bgb.740a.1.1.3.internal-partnership-ends-on-a-members-death"
abbrev memberNoticeSource := "bgb.740a.1.1.4.internal-partnership-ends-on-members-termination-of-partnership"
abbrev memberInsolvencySource := "bgb.740a.1.1.5.internal-partnership-ends-on-members-insolvency"
abbrev creditorNoticeSource := "bgb.740a.1.1.6.internal-partnership-ends-on-private-creditors-termination"
abbrev achievedSource := "bgb.740a.2.1.internal-partnership-ends-on-achieving-its-purpose"
abbrev impossibleSource := "bgb.740a.2.1.internal-partnership-ends-on-impossibility-of-its-purpose"
abbrev analogous725Source := "bgb.740a.3.1.section-725-applies-to-internal-partnership-ending"
abbrev analogous726Source := "bgb.740a.3.1.section-726-applies-to-internal-partnership-ending"
abbrev analogous730Source := "bgb.740a.3.1.section-730-applies-to-internal-partnership-ending"
abbrev analogous732Source := "bgb.740a.3.1.section-732-applies-to-internal-partnership-ending"
abbrev analogous734Source := "bgb.740a.3.1.section-734-paragraphs-1-and-2-apply-to-internal-partnership-ending"
abbrev continuanceClauseSource := "bgb.740c.1.1.agreed-continuance-replaces-ending-with-members-exit"

inductive EndingReason where | term | resolution | death | memberNotice | memberInsolvency | creditorNotice | achieved | impossible
  deriving BEq, Repr

def EndingReason.source : EndingReason → String
  | .term => termSource | .resolution => voteSource | .death => deathSource | .memberNotice => memberNoticeSource
  | .memberInsolvency => memberInsolvencySource | .creditorNotice => creditorNoticeSource
  | .achieved => achievedSource | .impossible => impossibleSource

def EndingReason.memberRelated : EndingReason → Bool
  | .death | .memberNotice | .memberInsolvency | .creditorNotice => true
  | _ => false

structure EndingKey where
  company : Ref
  event : String
  atTime : Tick
  reason : EndingReason
  deriving BEq, Repr

def adoptedWithinInterior (m : Motion) (c : Company) (i : InternalContext) (q : PartnershipQualifiedResolutions.Subject) (r : Regime) : Guard :=
  let s := if q == .dissolution then analogous732Source else analogous734Source
  .all [i.applies c m.vote.adopted.atTime s,m.vote.bound c s,
    .check "Beschluss ist rechtlich gerade auf die beurteilte Beendigung oder Fortsetzung des Innenverhältnisses gerichtet" (m.subject == q),
    fact s "Auslegung dieses konkret gefassten Beschlusses ergibt den abgegrenzten innergesellschaftlichen Gegenstand" m.actuallyConcernsThisSpecificLegalResult,
    match r with
    | .statutory review => m.vote.unanimouslyAdopted c review
    | .majority review =>
      let votes := review.count m c q
      let factual := Guard.all [review.clause.applies m c q,
        fact s "Vollständige rechtliche Einordnung aller betroffenen Stimmen und ihrer normierten Gewichte"
          review.legallyCompleteClassificationOfAllVotesForThisMotion,
        .all ((review.decisions m c q).map (·.proof))]
      if !factual.established then factual
      else .all [factual,.check s!"Drei Viertel der tatsächlich gültig abgegebenen gewichteten Stimmen sind erreicht ({votes.yes} von {votes.total})" votes.minimum,
        fact s "Die konkret weitergehenden vertraglichen Anforderungen an diese Abstimmung sind erfüllt"
          review.meetsAnyFurtherContractualVotingRequirements]
    | .unresolved => gap s "Vertragliche Stimmregel für diesen konkreten Beschluss ist ungeklärt"
    | .disputed => fact s "Rechtlich maßgebliche Zählweise für den konkreten Beschluss ist streitig" .disputed]

structure InternalNotice where
  context : InternalContext
  affectedMember : MemberAt
  notice : Notice
  result : Occurrence
  correctInternalAddresseesReceivedNotice : Evidence := .unknown
  declaresEndingOfThisPartnership : Evidence := .unknown
  effectAfterAccessAtSharedMarker : Evidence := .unknown
  deriving Repr

def InternalNotice.receipt (n : InternalNotice) (c : Company) (source : String) : Guard := .all [
  n.context.applies c n.result.atTime source,
  n.affectedMember.atMarker c n.notice.received.atTime source,
  .check "Kündigung betrifft genau das konkrete Mitglied und die konkret bezeichnete Innengesellschaft"
    (n.notice.key.member.society == c.formation.ref && n.notice.key.member.member == n.affectedMember.person &&
      !n.notice.key.member.episode.isEmpty && !n.notice.key.declaration.isEmpty && !n.notice.key.author.isEmpty &&
      !n.notice.key.recipient.isEmpty && !n.notice.issued.name.isEmpty && !n.notice.received.name.isEmpty && !n.result.name.isEmpty),
  n.notice.issued.observed c.formation.asOf "Die Kündigung der konkret bezeichneten Innengesellschaft ist tatsächlich abgegeben" [source],
  n.notice.received.observed n.result.atTime "Die konkrete Kündigung wurde tatsächlich empfangen" [source],
  chronology source [c.formation.founded,n.notice.issued,n.notice.received,n.result],
  ordered source "Die konkret erklärte Kündigung wurde vor ihrem rechtlichen Zugang abgegeben"
    n.notice.issued n.notice.received n.notice.receiptAfterIssueAtSharedMark,
  followsOrSameEvent source "Der beurteilte Wirkungseintritt folgt dem rechtlich festgestellten Zugang" n.notice.received n.result n.effectAfterAccessAtSharedMarker,
  fact source "Die rechtlich zuständigen innergesellschaftlichen Erklärungsempfänger haben diese Kündigung erhalten" n.correctInternalAddresseesReceivedNotice,
  fact source "Die genau identifizierte Erklärung kündigt die gesamte innere Gesellschaft und rechtlich bezweckt sie die hier geprüfte Beendigung"
    n.declaresEndingOfThisPartnership,
  match n.notice.access with
  | .bySection130 r =>
    if r.declaration != n.notice.key.declaration || r.addressee != n.notice.key.recipient || r.madeAt != n.notice.issued.atTime ||
        r.asOf > c.formation.asOf then
      gap source "Zugangsakte betrifft eine andere rechtliche Kündigungserklärung"
    else r.firstAccessGuard n.notice.received.atTime
  | .separatelyEstablished declaration receiver atTime ok =>
    if declaration != n.notice.key.declaration || receiver != n.notice.key.recipient || atTime != n.notice.received.atTime then
      gap source "Der gesonderte Zugangsbeleg ist der konkreten Erklärung, dem Empfänger und dem Zeitpunkt zuzuordnen"
    else fact source "Der rechtlich wirksame Zugang dieser Kündigung zur konkreten Innenbeziehung ist belegt" ok
  | .unknown => gap source "Wirksamer Zugang der konkreten Kündigung zu den rechtlich zuständigen Personen"
  | .disputed => fact source "Der wirksame Zugang der konkreten Kündigung ist streitig" .disputed]

private def matchesLegalEnd (window : EndWindow) (n : InternalNotice) (source : String) : Guard := .all [
  .check "Kündigungsfrist und tatsächlicher Wirkungszeitpunkt beziehen sich auf denselben eindeutig datierten Vorgang"
    (window.statutoryEnd.name == n.result.name && window.statutoryEnd.atTime == n.result.atTime),
  (if window.statutoryEnd.established == .no && n.result.established == .yes then
    fact source "Der für diese Kündigung maßgebliche Wirkungseintritt ist zugleich festgestellt und ausdrücklich verneint" .disputed
  else .top),window.confirms n.notice source]

inductive MemberTerminationRules where
  | defaultOrdinary (durationIndefinite : Evidence) (noDifferentAgreedOrPurposeBasedTiming : Evidence) (window : EndWindow)
  | distinctTerms (contractOrPurpose : String) (effectiveForExactDeclarationAndTime : Evidence)
  | importantReason (identifiedReason : String) (qualifyingUnderSection725 : Evidence) (requiredTimingForThisReasonSatisfied : Evidence)
  | majorityAge (qualifiedAgeAndKnowledgeWindow : Evidence) (noEnterpriseOrPersonalNeedsException : Evidence)
  | unknown | disputed
  deriving Repr

def InternalNotice.memberMayEnd (n : InternalNotice) (c : Company) (r : MemberTerminationRules) : Guard :=
  .all [n.receipt c analogous725Source,
    .check "Die tatsächlich kündigende Person ist gerade der konkret betroffene Gesellschafter"
      (n.notice.key.author == n.affectedMember.person),
    match r with
    | .defaultOrdinary indefinite noAlternative window => .all [
      fact analogous725Source "Die rechtlich geprüfte innere Gesellschaft war auf unbestimmte Zeit eingegangen" indefinite,
      fact analogous725Source "Vertrag und Zweck ergeben für die konkret geprüfte ordentliche Kündigung keine abweichende Regel" noAlternative,
      matchesLegalEnd window n analogous725Source]
    | .distinctTerms clause effect => .all [.check "Abweichender Vertrag oder Gesellschaftszweck ist konkret bezeichnet" !clause.isEmpty,
      fact analogous725Source "Der bezeichnete Zugang und genau dieser Wirkungszeitpunkt genügen der wirksamen abweichenden Kündigungsabrede oder dem Gesellschaftszweck" effect]
    | .importantReason reason substantive timing => .all [
      .check "Der für die konkrete Kündigung tragende wichtige Grund ist bestimmt" !reason.isEmpty,
      fact analogous725Source "Wichtiger Grund ist für diese konkrete gegebenenfalls zeitlich befristete Gesellschaft rechtlich zugeordnet" substantive,
      fact analogous725Source "Für den konkret geregelten wichtigen Grund geltende besondere Anforderungen an Wirkungszeit und Kündigungsfrist sind erfüllt" timing]
    | .majorityAge timing exceptions => .all [
      fact analogous725Source "Volljährigkeit und das rechtlich maßgebliche Dreimonatsfenster der bezeichneten Person sind festgestellt" timing,
      fact analogous725Source "Die Ausnahme betreffend § 112 BGB oder alleinige persönliche Bedürfnisse greift für diese Gesellschaft nicht" exceptions]
    | .unknown => gap analogous725Source "Rechtlich einschlägiger Kündigungsweg und Wirkung für diese Innenbeziehung"
    | .disputed => fact analogous725Source "Die Einordnung der konkret erklärten Innenkündigung ist streitig" .disputed]

structure InternalAttachment where
  company : Ref
  claim : PrivateClaimKey
  membershipEpisode : String
  attachedInternalSettlementClaim : String
  actuallyEffective : Occurrence
  validAttachmentForThisSettlementClaim : Evidence := .unknown
  distributableRightsInThisInternalSettlement : Evidence := .unknown
  deriving Repr

structure InternalCreditorNotice where
  notice : InternalNotice
  privateClaim : PrivateClaimKey
  title : CreditorsTitle
  attempted : AttemptedLevy
  attachment : InternalAttachment
  retrospective : SixMonthWindow
  window : EndWindow
  genuinelyPrivateDebtOfAffectedPartner : Evidence := .unknown
  trialBeforeAttachmentAtSharedMarker : Evidence := .unknown
  titleBeforeAttachmentAtSharedMarker : Evidence := .unknown
  attachmentBeforeReceiptAtSharedMarker : Evidence := .unknown
  deriving Repr

def InternalCreditorNotice.canGiveNotice (r : InternalCreditorNotice) (c : Company) : Guard :=
  let s := analogous726Source
  let n := r.notice
  let a := r.attachment
  .all [n.receipt c s,
    .check "Privatforderung, tatsächlich bezeichnetes Mitglied, Titel, Vollstreckungsakte und Pfändungsobjekt betreffen genau denselben Innenfall"
      (r.privateClaim.creditor == n.notice.key.author && r.privateClaim.debtor == n.affectedMember.person &&
        r.privateClaim.creditor != r.privateClaim.debtor && !r.privateClaim.obligation.isEmpty && a.company == c.formation.ref &&
        r.title.claim == r.privateClaim && r.attempted.claim == r.privateClaim && a.claim == r.privateClaim &&
        a.membershipEpisode == n.notice.key.member.episode && !a.attachedInternalSettlementClaim.isEmpty &&
        !r.title.courtInstrument.isEmpty && !r.title.obtained.name.isEmpty && !r.attempted.act.name.isEmpty && !a.actuallyEffective.name.isEmpty),
    r.title.obtained.observed c.formation.asOf "Rechtlich vollstreckbarer Titel über genau diese Privatforderung ist tatsächlich erlangt" [s],
    r.attempted.act.observed c.formation.asOf "Vollstreckungsversuch gegen das bewegliche Vermögen dieses Schuldners ist tatsächlich erfolgt" [s],
    a.actuallyEffective.observed c.formation.asOf "Pfändung gerade des privaten Auseinandersetzungsanspruchs ist tatsächlich wirksam" [s],
    chronology s [c.formation.founded,r.title.obtained,r.attempted.act,a.actuallyEffective,n.notice.issued,n.notice.received,n.result],
    ordered s "Vollstreckbarer Titel bestand vor genau dieser Pfändung" r.title.obtained a.actuallyEffective r.titleBeforeAttachmentAtSharedMarker,
    ordered s "Erfolgloser Vollstreckungsversuch liegt vor der Pfändung" r.attempted.act a.actuallyEffective r.trialBeforeAttachmentAtSharedMarker,
    ordered s "Wirksame Pfändung liegt vor dem rechtswirksamen Zugang der Kündigung" a.actuallyEffective n.notice.received r.attachmentBeforeReceiptAtSharedMarker,
    fact s "Die konkret geltend gemachte Privatforderung ist eine eigene Schuld des Mitglieds" r.genuinelyPrivateDebtOfAffectedPartner,
    fact s "Der konkret bezeichnete Titel ist über eine bloß vorläufige Vollstreckbarkeit hinaus vollstreckbar" r.title.enforceableInMoreThanAProvisionalCapacity,
    fact s "Versuch betraf bewegliches Vermögen des rechtlich gleichen Schuldners" r.attempted.targetedMovablesOfThisDebtor,
    fact s "Gerade dieser Versuch blieb erfolglos" r.attempted.attemptFailed,
    fact s "Die gesetzlich entsprechende Pfändung betrifft gerade den privaten Auseinandersetzungsanspruch und keinen Vermögensanteil der nicht rechtsfähigen Gesellschaft"
      a.validAttachmentForThisSettlementClaim,
    fact s "Gutachten oder Fallbeleg stellen verteilungsfähige Rechte gerade in dieser Innenauseinandersetzung fest"
      a.distributableRightsInThisInternalSettlement,
    .check "Sechsmonatige Vorfrist betrifft genau den erfolglosen Versuch und diesen Gegenstand der Pfändung"
      (r.retrospective.claim == r.privateClaim && r.retrospective.enforcementAttemptId == r.attempted.act.name &&
        r.retrospective.shareLevyId == a.actuallyEffective.name && r.retrospective.firstIncluded ≤ r.attempted.act.atTime),
    fact s "Beginn der einschlägigen sechs Monate vor der wirksamen Pfändung ist rechtlich für diese Sachlage bestimmt"
      r.retrospective.legallyDeterminedSixMonthsBeforeShareLevy,
    matchesLegalEnd r.window n s]

structure PurposeChange where
  company : Ref
  formerPurpose : String
  updatedPurpose : String
  adopted : Occurrence
  amendmentLegallyAppliesToThisPurpose : Evidence := .unknown
  activeAtCauseAtSharedMarker : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  deriving Repr

def PurposeChange.applies (r : PurposeChange) (c : Company) (goal : String) (event : Occurrence) (source : String) : Guard :=
  if r.company != c.formation.ref || r.updatedPurpose != goal then gap source "Änderung ist nicht dem konkret geltend gemachten Zweck dieser Innengesellschaft zuzuordnen"
  else .all [
    .check "Wirksam geänderter Zweck ist dem ursprünglichen Gesellschaftszweck und dem konkreten Änderungsakt zugeordnet"
      (r.formerPurpose == c.formation.purpose && !r.updatedPurpose.isEmpty && !r.adopted.name.isEmpty),
    r.adopted.observed event.atTime "Die konkret bezeichnete Änderung des Zwecks ist im Zeitpunkt des Beendigungsgrundes tatsächlich getroffen" [source],
    chronology source [c.formation.founded,r.adopted,event],
    followsOrSameEvent source "Zweckänderung ist dem geltenden wirksam gegründeten Gesellschaftsverhältnis zugeordnet"
      c.formation.founded r.adopted r.afterFormationAtSharedMarker,
    followsOrSameEvent source "Der neue Zweck gilt vor oder bei der konkret festgestellten Erreichung oder Unmöglichkeit"
      r.adopted event r.activeAtCauseAtSharedMarker,
    fact source "Die konkret bestätigte Zweckänderung war für genau diese Gesellschaft und dieses Ereignis rechtlich wirksam und maßgeblich"
      r.amendmentLegallyAppliesToThisPurpose]

inductive TerminationGround where
  | expiry (event : Occurrence) (durationIdentifiedAndEnded : Evidence)
  | resolution (motion : Motion) (regime : Regime)
  | death (deadMember : MemberAt) (event : Occurrence)
  | byMember (notice : InternalNotice) (terms : MemberTerminationRules)
  | memberInsolvency (affected : MemberAt) (event : Occurrence) (court caseId : String) (actuallyOpenedOverThisMembersAssets : Evidence)
  | byCreditor (notice : InternalCreditorNotice)
  | purpose (event : Occurrence) (purpose : String) (achieved impossible : Evidence) (queriesAchievement : Bool)
      (actualGoverningPurposeConfirmed : Evidence) (change : Datum (Option PurposeChange) := .unknown)
  deriving Repr

def TerminationGround.reason : TerminationGround → EndingReason
  | .expiry .. => .term | .resolution .. => .resolution | .death .. => .death | .byMember .. => .memberNotice
  | .memberInsolvency .. => .memberInsolvency | .byCreditor .. => .creditorNotice
  | .purpose _ _ _ _ achievement _ _ => if achievement then .achieved else .impossible

def TerminationGround.event : TerminationGround → Occurrence
  | .expiry e _ | .death _ e | .memberInsolvency _ e _ _ _ | .purpose e _ _ _ _ _ _ => e
  | .resolution m _ => m.vote.adopted
  | .byMember n _ => n.result
  | .byCreditor n => n.notice.result

def TerminationGround.affected : TerminationGround → Option String
  | .death m _ | .memberInsolvency m _ _ _ _ => some m.person
  | .byMember n _ => some n.affectedMember.person
  | .byCreditor n => some n.notice.affectedMember.person
  | _ => none

def TerminationGround.checks (g : TerminationGround) (c : Company) (i : InternalContext) (atTime : Tick) : Guard :=
  let s := g.reason.source
  .all [i.applies c g.event.atTime s,
    .check "Das konkret im Innenverhältnis wirkende Beendigungsereignis ist individuell bezeichnet" (!g.event.name.isEmpty && atTime ≤ c.formation.asOf),
    g.event.observed atTime "Rechtlich maßgebliches Beendigungsereignis ist tatsächlich eingetreten" [s],
    chronology s [c.formation.founded,g.event],
    match g with
    | .expiry _ confirmed => fact s "Genau die geltende Dauer, für die die Gesellschaft eingegangen wurde, ist tatsächlich abgelaufen" confirmed
    | .resolution motion regime => adoptedWithinInterior motion c i .dissolution regime
    | .death member when => member.atMarker c when.atTime s
    | .byMember n rules => n.memberMayEnd c rules
    | .memberInsolvency member e court caseId opened => .all [member.atMarker c e.atTime s,
      .check "Gericht und Verfahren über konkret zugeordnetes Mitgliedsvermögen sind eindeutig bestimmt" (!court.isEmpty && !caseId.isEmpty),
      fact s "In genau diesem Verfahren wurde das Insolvenzverfahren über das Vermögen des Mitglieds wirksam eröffnet" opened]
    | .byCreditor n => n.canGiveNotice c
    | .purpose actual goal reached impossible claimsReached currentlyGoverning change => .all [
      .check "Der tatsächlich vereinbarte und rechtlich noch geltende Zweck ist individuell bestimmt" !goal.isEmpty,
      fact s "Der konkret beurteilte Zweck ist der rechtlich für diese Gesellschaft gegenwärtig maßgebliche gemeinsame Zweck" currentlyGoverning,
      (if goal == c.formation.purpose then
         match change with
         | .found (some revised) => revised.applies c goal actual s
         | .disputed => fact s "Rechtliche Fortgeltung des ursprünglichen Gesellschaftszwecks ist streitig" .disputed
         | _ => .top
       else change.checked "Konkrete rechtlich wirksame Änderung des gegenüber der Gründungsvereinbarung abweichenden Zwecks" [s] fun
         | none => .check "Der gegenüber der Gründungsvereinbarung andere Zweck ist nicht rechtlich übernommen worden" false
         | some revised => revised.applies c goal actual s),
      if reached == .yes && impossible == .yes then fact s "Erreichung und Unmöglichkeit desselben Zwecks sind im selben Wirkungszeitpunkt gleichzeitig behauptet" .disputed
      else if claimsReached then fact s "Der vereinbarte Zweck dieser Innengesellschaft wurde tatsächlich erreicht" reached
      else fact s "Erreichung dieses vereinbarten Zwecks ist tatsächlich unmöglich geworden" impossible]]

structure ContinuanceClause where
  appliesTo : EndingKey
  id : String
  agreed : Occurrence
  actuallyContinuesOnThisGround : Evidence := .unknown
  adoptedEarlierTerms : Evidence := .unknown
  inForceAtTriggerSharedMarker : Evidence := .unknown
  noDistinctReplacementForMembersExit : Evidence := .unknown
  deriving Repr

structure EndingCase where
  context : InternalContext
  ground : TerminationGround
  clause : Datum (Option ContinuanceClause)
  noOtherApplicableContinuanceTerms : Evidence := .unknown
  deriving Repr

def EndingCase.key (e : EndingCase) : EndingKey := ⟨e.context.ref,e.ground.event.name,e.ground.event.atTime,e.ground.reason⟩

def ContinuanceClause.applies (r : ContinuanceClause) (e : EndingCase) (c : Company) : Guard :=
  if r.appliesTo != e.key then gap continuanceClauseSource "Fortsetzungsklausel betrifft nicht diese konkrete Gesellschaft und dieses Beendigungsereignis"
  else .all [
    .check "Tatsächliche Fortsetzungsklausel und gesetzlich erfasste Art des Anlasses sind bezeichnet"
      (!r.id.isEmpty && !r.agreed.name.isEmpty && e.ground.reason.memberRelated),
    r.agreed.observed e.key.atTime "Die für diesen Anlass geltende Fortsetzungsklausel war bereits vereinbart" [continuanceClauseSource],
    chronology continuanceClauseSource [c.formation.founded,e.ground.event,r.agreed],
    (if r.agreed.atTime < c.formation.founded.atTime then fact continuanceClauseSource "Vorab getroffene Klausel wurde in den konkret geltenden Gesellschaftsvertrag aufgenommen"
      r.adoptedEarlierTerms else .top),
    (if r.agreed.atTime == e.key.atTime then fact continuanceClauseSource "Die konkret einschlägige Fortsetzungsklausel war bei gemeinsamer Zeitmarke im Moment des Anlasses schon wirksam"
      r.inForceAtTriggerSharedMarker else .top),
    fact continuanceClauseSource "Die wirksame Klausel ordnet gerade für diesen in der Person des Gesellschafters eingetretenen Anlass die Fortsetzung an"
      r.actuallyContinuesOnThisGround]

def EndingCase.endedOnThisGround (e : EndingCase) (c : Company) (atTime : Tick) : Guard := .all [
  e.ground.checks c e.context atTime,
  if !e.ground.reason.memberRelated then .top
  else e.clause.checked "Auf Fortsetzung bei genau diesem Anlass geprüfter Gesellschaftsvertrag" [continuanceClauseSource] fun
    | none => if e.noOtherApplicableContinuanceTerms == .no then gap continuanceClauseSource "Rechtlich einschlägige Fortsetzungsklauseln sind noch nicht vollständig bestimmt"
      else fact continuanceClauseSource "Der Gesellschaftsvertrag ordnet für genau diesen Anlass keine erfasste Fortsetzung an" e.noOtherApplicableContinuanceTerms
    | some r =>
      let eligible := r.applies e c
      if eligible.established then .deny eligible
      else if eligible.established false && e.noOtherApplicableContinuanceTerms == .yes then .deny eligible
      else if eligible.established false then gap continuanceClauseSource "Andere wirksame Klauseln bleiben trotz des nicht wirksamen Einzelbelegs offen"
      else eligible]

def EndingCase.memberLeavesInstead (e : EndingCase) (c : Company) (atTime : Tick) (person : String) : Guard := .all [
  e.ground.checks c e.context atTime,
  .check "Ausscheidender ist genau der Gesellschafter, in dessen Person der betreffende Grund eingetreten ist"
    (e.ground.affected == some person && !person.isEmpty && e.ground.reason.memberRelated),
  e.clause.checked "Wirksame passende Klausel zur Fortsetzung statt Beendigung der Gesellschaft" [continuanceClauseSource] fun
    | none => if e.noOtherApplicableContinuanceTerms == .no then gap continuanceClauseSource "Andere einschlägige Fortsetzungsklauseln sind noch aufzuklären"
      else .deny (fact continuanceClauseSource "Es steht fest, dass der Gesellschaftsvertrag für diesen Anlass keine Fortsetzung bestimmt" e.noOtherApplicableContinuanceTerms)
    | some r => .all [r.applies e c,
      fact continuanceClauseSource "Eine andere konkrete Regel zur Wirkung dieser Fortsetzung als das Ausscheiden des betroffenen Gesellschafters ist ausgeschlossen"
        r.noDistinctReplacementForMembersExit]]

end GermanLegalLean.BGB.PartnershipInternalEnding
