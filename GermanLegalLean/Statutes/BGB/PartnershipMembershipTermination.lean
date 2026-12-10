import GermanLegalLean.Statutes.BGB.PartnershipPartnerLiability
import GermanLegalLean.Statutes.BGB.Receipt

namespace GermanLegalLean.BGB.PartnershipMembershipTermination

open PartnershipPartnerLiability (Matter MemberAt ClaimKey)
open PartnershipFormationAndSeat (Ref)
open PaidBusinessManagement (fact gap ordered chronology)
open PerformanceBreach (Occurrence)
open MortgageEstablishmentAndScope (Money)

abbrev ordinarySource := "bgb.725.1.1.ordinary-notice-by-member-of-open-ended-partnership"
abbrev differentOrdinarySource := "bgb.725.1.1.agreement-or-purpose-may-change-ordinary-notice"
abbrev fixedSource := "bgb.725.2.1.important-ground-allows-notice-in-fixed-period"
abbrev examplesSource := "bgb.725.2.2.essential-obligation-breach-or-impossibility"
abbrev immediateSource := "bgb.725.3.1.specified-important-ground-allows-immediate-notice"
abbrev ageSource := "bgb.725.4.1.full-age-provides-separate-termination-route"
abbrev enterpriseSource := "bgb.725.4.2.section-112-business-authorization-excludes-age-route"
abbrev needsSource := "bgb.725.4.2.exclusively-personal-needs-exclude-age-route"
abbrev knowledgeSource := "bgb.725.4.3.three-month-age-route-from-knowledge-or-required-knowledge"
abbrev improperSource := "bgb.725.5.1.notice-at-inopportune-time-requires-important-ground"
abbrev damagesSource := "bgb.725.5.2.compensation-for-causal-harm-from-improperly-timed-notice"
abbrev protectionSource := "bgb.725.6.1.anti-waiver-for-important-ground-and-full-age"
abbrev creditorSource := "bgb.726.0.1.private-creditor-with-title-levy-and-unsuccessful-enforcement-can-give-notice"

private def receiptSource := "bgb.130.1.1.absence-and-receipt"
private def enterpriseReference := "bgb.112.1.1.enterprise-authority"

structure MemberKey where
  society : Ref
  member : String
  episode : String
  deriving BEq, Repr

def MemberKey.subject (k : MemberKey) : String := k.society.company ++ " · " ++ k.member ++ " · " ++ k.episode

def MemberKey.inSociety (k : MemberKey) (m : Matter) : Guard :=
  .check "Gesellschaft, Person und konkretes Mitgliedschaftsverhältnis sind eindeutig bezeichnet"
    (k.society == m.ref && !k.member.isEmpty && !k.episode.isEmpty)

structure NoticeKey where
  member : MemberKey
  author : String
  recipient : String
  declaration : String
  deriving BEq, Repr

inductive AccessEvidence where
  | bySection130 (case : Receipt.Case)
  | separatelyEstablished (declaration : String) (addressee : String) (receivedAt : Tick)
      (legalAccessOfThisNotice : Evidence)
  | unknown | disputed
  deriving Repr

structure Notice where
  key : NoticeKey
  issued : Occurrence
  received : Occurrence
  access : AccessEvidence
  actuallyDeclaredThisMembershipEnds : Evidence := .unknown
  receiptAfterIssueAtSharedMark : Evidence := .unknown
  deriving Repr

def Notice.receiptProved (n : Notice) (m : Matter) (s : String) : Guard := .all [
  n.key.member.inSociety m,
  .check "Bezeichnung, Absender, Empfänger und getrennte Vorgänge der Erklärung und ihres Zugangs sind erfasst"
    (!n.key.declaration.isEmpty && !n.key.author.isEmpty && !n.key.recipient.isEmpty &&
      !n.issued.name.isEmpty && !n.received.name.isEmpty),
  n.issued.observed m.asOf "Konkret persönlich zugeordnete Erklärung ist abgegeben" [s],
  n.received.observed m.asOf "Zugang gerade der bezeichneten Erklärung ist tatsächlich beobachtet" [s,receiptSource],
  ordered s "Die Erklärung wurde vor ihrem rechtlichen Zugang abgegeben" n.issued n.received n.receiptAfterIssueAtSharedMark,
  fact s "Der genaue Inhalt der Erklärung kündigt die bezeichnete Mitgliedschaft" n.actuallyDeclaredThisMembershipEnds,
  match n.access with
  | .bySection130 evidence =>
    if evidence.declaration != n.key.declaration || evidence.addressee != n.key.recipient ||
        evidence.madeAt != n.issued.atTime || evidence.asOf != m.asOf then
      gap s "Ausgewertete Zugangsakte betrifft genau diese Erklärung, den bezeichneten Adressaten und die maßgeblichen Ereigniszeiten"
    else evidence.firstAccessGuard n.received.atTime
  | .separatelyEstablished given who when status =>
    if given != n.key.declaration || who != n.key.recipient || when != n.received.atTime then
      gap s "Gesonderter Zugangsbeleg ist der Erklärung, dem Adressaten und dem tatsächlichen Zugang zugeordnet"
    else fact s "Rechtlich wirksamer Zugang gerade dieser Erklärung ist für den beurteilten Zeitpunkt und Empfänger festgestellt" status
  | .unknown => gap s "Der rechtlich wirksame Zugang ist für diese Erklärung zu klären"
  | .disputed => fact s "Der rechtlich wirksame Zugang dieser Erklärung ist streitig" .disputed]

def Notice.byMember (n : Notice) (position : MemberAt) (m : Matter) (s : String) : Guard := .all [
  n.receiptProved m s,
  .check "Bezeichnete Erklärung stammt vom kündigenden Gesellschafter und richtet sich an die Gesellschaft"
    (n.key.author == n.key.member.member && n.key.recipient == m.ref.company),
  position.encompasses m n.key.author n.received.atTime s]

structure EndWindow where
  notice : NoticeKey
  deadlineForReceipt : Tick
  statutoryEnd : Occurrence
  legallyDeterminedThreeMonthsToYearEnd : Evidence := .unknown
  deriving Repr

def EndWindow.confirms (q : EndWindow) (n : Notice) (s : String) : Guard := .all [
  .check "Bindung der Kündigungsfrist und des Kalenderjahresendes an die bezeichnete Erklärung"
    (q.notice == n.key && !q.statutoryEnd.name.isEmpty && q.deadlineForReceipt < q.statutoryEnd.atTime),
  fact s "Das rechtlich bestimmte Ende des Kalenderjahres und der späteste Zugang unter Wahrung der drei Monate sind festgestellt"
    q.legallyDeterminedThreeMonthsToYearEnd,
  .check "Konkreter wirksamer Zugang liegt innerhalb des rechtlich geprüften Kündigungsfensters"
    (n.received.atTime ≤ q.deadlineForReceipt),
  chronology s [n.received,q.statutoryEnd]]

inductive OrdinaryTerms where
  | statutoryAfterReview (noDifferentContractOrPurpose : Evidence)
  | distinctContract (notice : NoticeKey) (clause : String) (endAt : Occurrence)
      (lawfulAppliesAndReceivedWithCorrectNotice : Evidence)
  | distinctPurpose (notice : NoticeKey) (purpose : String) (endAt : Occurrence)
      (lawfulAppliesAndReceivedWithCorrectNotice : Evidence)
  | unknown | disputed
  deriving Repr

structure OrdinaryNotice where
  notice : Notice
  member : MemberAt
  indefiniteDuration : Evidence := .unknown
  terms : OrdinaryTerms
  statutoryWindow : Option EndWindow := none
  deriving Repr

def OrdinaryNotice.statutoryRoute (r : OrdinaryNotice) (m : Matter) : Guard := .all [
  r.notice.byMember r.member m ordinarySource,
  fact ordinarySource "Die Gesellschaft ist auf unbestimmte Zeit eingegangen" r.indefiniteDuration,
  (match r.terms with
   | .statutoryAfterReview absent =>
     fact differentOrdinarySource "Eine abweichende Regel aus Gesellschaftsvertrag oder Gesellschaftszweck ist für diese Kündigung ausgeschlossen"
       absent
   | .distinctContract .. | .distinctPurpose .. => .bottom
   | .unknown => gap differentOrdinarySource "Vertrag und Gesellschaftszweck sind auf eine abweichende Kündigungsregel geprüft"
   | .disputed => fact differentOrdinarySource "Maßgebliche Kündigungsregel aus Vertrag oder Zweck ist streitig" .disputed),
  r.statutoryWindow.elim (gap ordinarySource "Dreimonatsfrist und Ende des konkret maßgeblichen Kalenderjahres sind rechtlich bestimmt")
    (·.confirms r.notice ordinarySource)]

private def modifiedOrdinaryEnd (q : Notice) (key : NoticeKey) (basis : String) (exitAt : Occurrence)
    (e : Evidence) : Guard :=
  let s := differentOrdinarySource
  .all [.check "Abweichende Kündigungsvorgabe und ihr zeitlicher Geltungsumfang gehören genau zu dieser Erklärung"
      (key == q.key && !basis.isEmpty && !exitAt.name.isEmpty && q.received.atTime ≤ exitAt.atTime),
    chronology s [q.received,exitAt],
    fact s "Die konkrete abweichende Regel gilt rechtlich, und die Erklärung erfüllt die für diesen Fall wirksamen Kündigungsvoraussetzungen" e]

def OrdinaryNotice.modifiedRoute (r : OrdinaryNotice) (m : Matter) : Guard := .all [
  r.notice.byMember r.member m differentOrdinarySource,
  fact differentOrdinarySource "Die GbR ist im beurteilten Ausschnitt auf unbestimmte Zeit eingegangen" r.indefiniteDuration,
  match r.terms with
  | .distinctContract key basis atTime known | .distinctPurpose key basis atTime known =>
    modifiedOrdinaryEnd r.notice key basis atTime known
  | .statutoryAfterReview absent =>
    if absent == .no then
      gap differentOrdinarySource "Eine Abweichung ist im Grundsatz festgestellt. Ihr genauer Inhalt, ihre Reichweite und der für diese Kündigung maßgebliche Endpunkt sind zu bestimmen"
    else .deny (fact differentOrdinarySource "Abweichende Regel wurde im konkreten Fall ausgeschlossen" absent)
  | .unknown => gap differentOrdinarySource "Eine abweichende konkrete Regel für diese Kündigung ist geprüft"
  | .disputed => fact differentOrdinarySource "Die abweichende rechtliche Regel für genau diese Kündigung ist streitig" .disputed]

def OrdinaryNotice.effectiveEnd (r : OrdinaryNotice) (m : Matter) : Option Occurrence :=
  if (r.statutoryRoute m).established then r.statutoryWindow.map (·.statutoryEnd)
  else if (r.modifiedRoute m).established then match r.terms with
    | .distinctContract _ _ finish _ | .distinctPurpose _ _ finish _ => some finish
    | _ => none
  else none

structure MaterialDutyCase where
  membership : MemberKey
  obliged : String
  duty : String
  breachOrImpossibility : Occurrence
  scopeOfMaterialContractDuty : Evidence := .unknown
  actuallyWhichPersonAndDutyWereAffected : Evidence := .unknown
  obligedMember : MemberAt
  deriving Repr

def MaterialDutyCase.bound (q : MaterialDutyCase) (k : MemberKey) (who : String) (m : Matter)
    (interestAt : Tick) (s : String) : Guard := .all [
  k.inSociety m,
  .check "Bezeichneter Pflichtvorgang betrifft diese Mitgliedschaft, den bestimmten Pflichtigen und die konkrete Pflicht"
    (q.membership == k && q.obliged == who && !q.duty.isEmpty && !q.breachOrImpossibility.name.isEmpty),
  q.breachOrImpossibility.observed interestAt "Konkrete Verletzung oder Unmöglichkeit der bezeichneten Verpflichtung" [s],
  q.obligedMember.encompasses m who q.breachOrImpossibility.atTime s,
  fact s "Der betroffenen Person obliegt die konkrete wesentliche Verpflichtung nach diesem Gesellschaftsvertrag" q.scopeOfMaterialContractDuty,
  fact s "Der bezeichnete Vorgang betrifft tatsächlich diese Person und genau diese Verpflichtung" q.actuallyWhichPersonAndDutyWereAffected]

inductive ImportantGround where
  | intentionalBreach (case : MaterialDutyCase) (attributedIntent : Evidence)
  | grosslyNegligentBreach (case : MaterialDutyCase) (attributedGrossNegligence : Evidence)
  | impossiblePerformance (case : MaterialDutyCase) (legallyEstablishedImpossibility : Evidence)
  | other (member : MemberKey) (addressedPerson : String) (description : String) (happened : Occurrence)
      (importantForPreciselyThisReason : Evidence)
  | unknown | disputed
  deriving Repr

def ImportantGround.events : ImportantGround → List Occurrence
  | .intentionalBreach q _ | .grosslyNegligentBreach q _ | .impossiblePerformance q _ => [q.breachOrImpossibility]
  | .other _ _ _ event _ => [event]
  | .unknown | .disputed => []

private def relevantActor (k : MemberKey) (who : String) (againstMember : Bool) : Bool :=
  if againstMember then who == k.member else who != k.member

def ImportantGround.statutoryExample (reason : ImportantGround) (k : MemberKey) (m : Matter)
    (when : Tick) (againstMember : Bool) (s : String) : Guard :=
  match reason with
  | .intentionalBreach c intentional => .all [
    .check "Die wesentliche Vertragspflicht trifft gerade den für diesen gesetzlichen Tatbestand maßgeblichen Gesellschafter"
      (relevantActor k c.obliged againstMember),
    c.bound k c.obliged m when s,
    fact s "Dieser konkrete Pflichtverstoß ist dem bezeichneten Pflichtigen als vorsätzlich zuzurechnen" intentional]
  | .grosslyNegligentBreach c gross => .all [
    .check "Die wesentliche Vertragspflicht trifft gerade den für diesen gesetzlichen Tatbestand maßgeblichen Gesellschafter"
      (relevantActor k c.obliged againstMember),
    c.bound k c.obliged m when s,
    fact s "Dieser konkrete Pflichtverstoß ist dem bezeichneten Pflichtigen als grob fahrlässig zuzurechnen" gross]
  | .impossiblePerformance c impossible => .all [
    .check "Die bedingt maßgebliche wesentliche Vertragspflicht trifft den konkret bezeichneten Gesellschafter"
      (relevantActor k c.obliged againstMember),
    c.bound k c.obliged m when s,
    fact s "Die Erfüllung gerade dieser wesentlichen Verpflichtung ist rechtlich unmöglich" impossible]
  | .other .. => .bottom
  | .unknown => gap s "Der konkrete Kündigungs- oder Ausschließungsgrund ist festgestellt"
  | .disputed => fact s "Der konkrete Kündigungs- oder Ausschließungsgrund ist streitig" .disputed

def ImportantGround.otherGround (reason : ImportantGround) (k : MemberKey) (m : Matter)
    (when : Tick) (againstMember : Bool) (s : String) : Guard :=
  match reason with
  | .other affected person described event e =>
    .all [k.inSociety m,
      .check "Bezeichneter anderer Grund ist für exakt dieses Mitgliedschaftsverhältnis und die relevante Person beurteilt"
        (affected == k && !described.isEmpty && !event.name.isEmpty &&
          (if againstMember then person == k.member else !person.isEmpty)),
      event.observed when "Der konkret beurteilte andere wichtige Grund ist eingetreten" [s],
      fact s "Die Umstände bilden für genau diese Kündigung oder Ausschließung einen wichtigen Grund" e]
  | .unknown => gap s "Ein sonstiger wichtiger Grund ist konkret beurteilt"
  | .disputed => fact s "Ein sonstiger wichtiger Grund ist rechtlich streitig" .disputed
  | _ => .bottom

def ImportantGround.established (reason : ImportantGround) (k : MemberKey) (m : Matter)
    (when : Tick) (againstMember : Bool) (s : String) : Guard :=
  .any [reason.statutoryExample k m when againstMember s,reason.otherGround k m when againstMember s]

structure FixedNotice where
  notice : Notice
  member : MemberAt
  fixedUntil : Tick
  effectiveFixedDuration : Evidence := .unknown
  reason : ImportantGround
  legallyDeterminedEndForOtherGround : Option Occurrence := none
  legallyDeterminedEffectOfOtherGround : Evidence := .unknown
  deriving Repr

def FixedNotice.canTerminateEarly (q : FixedNotice) (m : Matter) : Guard := .all [
  q.notice.byMember q.member m fixedSource,
  chronology fixedSource (q.notice.issued :: q.notice.received :: q.reason.events),
  fact fixedSource "Für die Gesellschaft ist die maßgebliche feste Dauer wirksam vereinbart" q.effectiveFixedDuration,
  .check "Der Zugang der Kündigung liegt vor Ende der festen Vertragszeit" (q.notice.received.atTime < q.fixedUntil),
  q.reason.established q.notice.key.member m q.notice.received.atTime false fixedSource]

def FixedNotice.immediate (q : FixedNotice) (m : Matter) : Guard := .all [
  q.notice.byMember q.member m immediateSource,
  chronology immediateSource (q.notice.issued :: q.notice.received :: q.reason.events),
  q.reason.statutoryExample q.notice.key.member m q.notice.received.atTime false examplesSource]

def FixedNotice.earlierEnd (q : FixedNotice) (m : Matter) : Option Occurrence :=
  if (q.immediate m).established then some q.notice.received
  else if (q.canTerminateEarly m).established && q.legallyDeterminedEffectOfOtherGround == .yes then
    q.legallyDeterminedEndForOtherGround.filter fun boundary =>
      !boundary.name.isEmpty && q.notice.received.atTime ≤ boundary.atTime && boundary.atTime < q.fixedUntil
  else none

structure EnterpriseAuthorization where
  membership : MemberKey
  person : String
  enterprise : String
  effectiveDuringMinority : Evidence := .unknown
  includesExactObjectOfSociety : Evidence := .unknown
  deriving Repr

def EnterpriseAuthorization.covers (e : EnterpriseAuthorization) (k : MemberKey) : Guard :=
  if e.membership != k || e.person != k.member || e.enterprise.isEmpty then
    gap enterpriseSource "Ermächtigung betrifft den Gesellschafter und den Gegenstand dieses Gesellschaftserwerbsgeschäfts"
  else .all [
    fact enterpriseReference "Die rechtlich wirksame familiengerichtlich genehmigte Ermächtigung nach § 112 während der Minderjährigkeit ist festgestellt"
      e.effectiveDuringMinority,
    fact enterpriseSource "Die konkrete § 112-Ermächtigung betrifft den Gegenstand dieser Gesellschaft"
      e.includesExactObjectOfSociety]

inductive AgeKnowledge where
  | actual (event : Occurrence) (verifiedMembershipKnowledge : Evidence)
  | constructivelyAttributed (event : Occurrence) (legallyShouldHaveKnownMembership : Evidence)
  | unknown | disputed
  deriving Repr

structure AgeWindow where
  member : MemberKey
  knowledgeEvent : String
  knowledgeAt : Tick
  firstExcluded : Tick
  legallyCalculatedThreeMonths : Evidence := .unknown
  deriving Repr

structure AgeNotice where
  notice : Notice
  member : MemberAt
  attainedMajority : Occurrence
  attainedMajorityOfLegalAge : Evidence := .unknown
  enterprise : Option EnterpriseAuthorization := none
  noApplicableAuthorizationAfterReview : Evidence := .unknown
  purposeOnlyPersonalNeeds : Evidence := .unknown
  knowledge : AgeKnowledge
  window : Option AgeWindow := none
  ownEffect : Option Occurrence := none
  effectiveEndLegallyDetermined : Evidence := .unknown
  alreadyOfAgeAtIssuanceAtSharedMarker : Evidence := .unknown
  deriving Repr

def AgeNotice.authorizationBarrier (q : AgeNotice) : Guard :=
  let s := enterpriseSource
  let absence := fact s "Einschlägige § 112-Ermächtigung ist nach vollständiger Prüfung ausgeschlossen"
    (if q.noApplicableAuthorizationAfterReview == .no then .unknown else q.noApplicableAuthorizationAfterReview)
  match q.enterprise with
  | some proof =>
    let coverage := proof.covers q.notice.key.member
    if (coverage.established && absence.established) || q.noApplicableAuthorizationAfterReview == .disputed && coverage.established then
      fact s "Für dieselbe Geschäftstätigkeit widersprechen sich der konkret positive Nachweis und der Befund über fehlende Ermächtigung" .disputed
    else if coverage.established || coverage.gaps.any (·.evidence == .disputed) then coverage
    else .deny absence
  | none => .deny absence

def AgeNotice.withKnowledge (q : AgeNotice) (m : Matter) (thenCheck : Occurrence → Guard) : Guard :=
  let checked (event : Occurrence) (settled : Evidence) := .all [
    .check "Kenntnis oder rechtlich maßgebliches Kennenmüssen ist für die eigene Mitgliedschaft identifiziert" !event.name.isEmpty,
    event.observed m.asOf "Maßgeblicher Zeitpunkt für die Kenntnis der konkreten eigenen Mitgliedschaft" [knowledgeSource],
    fact knowledgeSource "Kenntnis oder der rechtliche Vorwurf des Kennenmüssens betrifft genau diese konkrete Gesellschafterstellung" settled,
    thenCheck event]
  match q.knowledge with
  | .actual event check | .constructivelyAttributed event check => checked event check
  | .unknown => gap knowledgeSource "Kenntnis oder rechtlich beurteiltes Kennenmüssen der Mitgliedschaft und sein Zeitpunkt sind geprüft"
  | .disputed => fact knowledgeSource "Maßgebliche Kenntnis oder Kennenmüssen der Mitgliedschaft ist streitig" .disputed

def AgeNotice.timely (q : AgeNotice) (m : Matter) : Guard :=
  q.withKnowledge m fun mark =>
    q.window.elim (gap knowledgeSource "Der beim bestätigten Kenntnisereignis maßgebliche rechtliche Dreimonatszeitraum ist bestimmt") fun w =>
      .all [
        .check "Dreimonatsfrist bezieht sich genau auf die Mitgliedschaft und das rechtlich bestimmte Kenntnisereignis"
          (w.member == q.notice.key.member && w.knowledgeEvent == mark.name && w.knowledgeAt == mark.atTime &&
            w.knowledgeAt < w.firstExcluded),
        fact knowledgeSource "Der in diesem Fall für § 725 Abs. 4 rechtlich geltende Fristablauf ist bestimmt" w.legallyCalculatedThreeMonths,
        .check "Die konkrete Kündigung wurde noch innerhalb der Dreimonatsfrist erklärt"
          (mark.atTime ≤ q.notice.received.atTime && q.notice.received.atTime < w.firstExcluded),
        chronology knowledgeSource [mark,q.notice.received,q.attainedMajority]]

def AgeNotice.allowed (q : AgeNotice) (m : Matter) : Guard := .all [
  q.notice.byMember q.member m ageSource,
  q.attainedMajority.observed q.notice.issued.atTime "Volljährigkeit der konkret kündigenden Person war bei Abgabe der Kündigung eingetreten"
    [ageSource],
  fact ageSource "Der konkret zugeordnete Zeitpunkt ist rechtlich der Eintritt der Volljährigkeit" q.attainedMajorityOfLegalAge,
  ordered ageSource "Der konkret geprüfte Kündigungsakt wurde nach Eintritt der Volljährigkeit abgegeben"
    q.attainedMajority q.notice.issued q.alreadyOfAgeAtIssuanceAtSharedMarker,
  .deny q.authorizationBarrier,
  .deny (fact needsSource "Der Gesellschaftszweck dient ausschließlich den persönlichen Bedürfnissen dieser Person" q.purposeOnlyPersonalNeeds),
  q.timely m]

def AgeNotice.ending (q : AgeNotice) (m : Matter) : Option Occurrence :=
  if (q.allowed m).established && q.effectiveEndLegallyDetermined == .yes then
    q.ownEffect.filter fun e => !e.name.isEmpty && q.notice.received.atTime ≤ e.atTime
  else none

structure InopportuneNotice where
  notice : Notice
  member : MemberAt
  wasInopportuneInThisContext : Evidence := .unknown
  importantGroundForThisSpecificMoment : Evidence := .unknown
  deriving Repr

def InopportuneNotice.improper (x : InopportuneNotice) (m : Matter) : Guard := .all [
  x.notice.byMember x.member m improperSource,
  fact improperSource "Der konkret geprüfte Kündigungszeitpunkt ist als Unzeit eingeordnet"
    x.wasInopportuneInThisContext,
  .deny (fact improperSource "Ein wichtiger Grund für die Kündigung gerade zu diesem Zeitpunkt liegt vor"
    x.importantGroundForThisSpecificMoment)]

structure NoticeDamage where
  notice : NoticeKey
  injuredSociety : Ref
  damage : Occurrence
  assessedAmount : Option Money := none
  actuallyCausedByThisImproperTiming : Evidence := .unknown
  amountLegallyDetermined : Evidence := .unknown
  deriving Repr

def NoticeDamage.recoverable (d : NoticeDamage) (x : InopportuneNotice) (m : Matter) : Guard := .all [
  x.improper m,
  .check "Schaden ist der konkret geprüften Kündigung und genau dieser Gesellschaft zugeordnet"
    (d.notice == x.notice.key && d.injuredSociety == m.ref && !d.damage.name.isEmpty),
  d.damage.observed m.asOf "Der der Gesellschaft entstandene Schaden ist tatsächlich belegt" [damagesSource],
  ordered damagesSource "Der konkret verursachte Schaden liegt nach dem maßgeblichen Kündigungszugang"
    x.notice.received d.damage .unknown,
  fact damagesSource "Der konkret ausgewertete Schaden ist gerade durch den rechtlich als unzeitig beurteilten Vorgang entstanden"
    d.actuallyCausedByThisImproperTiming]

def NoticeDamage.amount (d : NoticeDamage) (x : InopportuneNotice) (m : Matter) : Option Money :=
  if (d.recoverable x m).established && d.amountLegallyDetermined == .yes then
    d.assessedAmount.filter Money.positive else none

inductive ProtectedTermination where | importantGround | afterAdulthood
  deriving BEq, Repr

structure ExcludingClause where
  membership : MemberKey
  contractTerm : String
  path : ProtectedTermination
  excludesOrImproperlyRestrictsThisRight : Evidence := .unknown
  deriving Repr

def ExcludingClause.ineffective (x : ExcludingClause) (k : MemberKey) (m : Matter) : Guard := .all [
  k.inSociety m,
  .check "Konkrete vertragliche Ausschluss- oder Beschränkungsregel ist mit dieser Mitgliedschaft verknüpft"
    (x.membership == k && !x.contractTerm.isEmpty),
  fact protectionSource "Nach der bestimmten Vertragseinordnung schließt die Regel das konkrete Recht aus oder beschränkt es gesetzeswidrig"
    x.excludesOrImproperlyRestrictsThisRight]

structure PrivateClaimKey where
  debtor : String
  creditor : String
  obligation : String
  deriving BEq, Repr

structure CreditorsTitle where
  claim : PrivateClaimKey
  courtInstrument : String
  obtained : Occurrence
  enforceableInMoreThanAProvisionalCapacity : Evidence := .unknown
  deriving Repr

structure AttemptedLevy where
  claim : PrivateClaimKey
  act : Occurrence
  targetedMovablesOfThisDebtor : Evidence := .unknown
  attemptFailed : Evidence := .unknown
  deriving Repr

structure ShareLevy where
  membership : MemberKey
  claim : PrivateClaimKey
  actuallyEffective : Occurrence
  legallyPledgedThisSpecificPartnershipShare : Evidence := .unknown
  deriving Repr

structure SixMonthWindow where
  claim : PrivateClaimKey
  enforcementAttemptId : String
  shareLevyId : String
  firstIncluded : Tick
  legallyDeterminedSixMonthsBeforeShareLevy : Evidence := .unknown
  deriving Repr

structure CreditorNotice where
  notice : Notice
  privateClaim : PrivateClaimKey
  debtorWasMember : MemberAt
  title : CreditorsTitle
  tried : AttemptedLevy
  attachment : ShareLevy
  retrospective : SixMonthWindow
  window : EndWindow
  independentPersonalDebtOfPartner : Evidence := .unknown
  deriving Repr

def CreditorNotice.canGiveNotice (q : CreditorNotice) (m : Matter) : Guard :=
  let s := creditorSource
  let debtor := q.privateClaim.debtor
  let creditor := q.privateClaim.creditor
  .all [q.notice.receiptProved m s,
    .check "Privatforderung, Schuldner und Gesellschaftsanteil sind genau diesem Kündigungsfall zugeordnet"
      (q.notice.key.author == creditor && !creditor.isEmpty && !q.privateClaim.obligation.isEmpty &&
        q.notice.key.member.member == debtor && debtor != m.ref.company && debtor != creditor &&
        q.notice.key.recipient == m.ref.company),
    q.debtorWasMember.encompasses m debtor q.notice.received.atTime s,
    fact s "Die Forderung beruht auf einer eigenen Rechtsbeziehung zum Gesellschafter und ist keine Haftung für eine Gesellschaftsschuld"
      q.independentPersonalDebtOfPartner,
    .check "Titel, Vollstreckungsversuch und Anteilspfändung betreffen dieselbe Privatforderung"
      (q.title.claim == q.privateClaim && q.tried.claim == q.privateClaim &&
        q.attachment.claim == q.privateClaim && q.attachment.membership == q.notice.key.member &&
        !q.title.courtInstrument.isEmpty && !q.title.obtained.name.isEmpty &&
        !q.tried.act.name.isEmpty && !q.attachment.actuallyEffective.name.isEmpty),
    q.title.obtained.observed m.asOf "Schuldtitel für die konkrete Privatforderung tatsächlich erlangt" [s],
    fact s "Genau dieser Titel ist rechtlich über eine bloße vorläufige Vollstreckbarkeit hinaus vollstreckbar"
      q.title.enforceableInMoreThanAProvisionalCapacity,
    q.tried.act.observed m.asOf "Ein Vollstreckungsversuch wegen der konkreten Forderung ist nachgewiesen" [s],
    fact s "Versuch betraf bewegliches Vermögen des konkret bezeichneten Privatschuldners" q.tried.targetedMovablesOfThisDebtor,
    fact s "Der konkrete Vollstreckungsversuch blieb ohne Erfolg" q.tried.attemptFailed,
    q.attachment.actuallyEffective.observed m.asOf "Pfändung des betroffenen Gesellschaftsanteils ist tatsächlich wirksam" [s],
    fact s "Der Gläubiger hat gerade diesen Anteil dieses Gesellschafters für diese Schuld wirksam gepfändet"
      q.attachment.legallyPledgedThisSpecificPartnershipShare,
    chronology s [q.title.obtained,q.tried.act,q.attachment.actuallyEffective,q.notice.issued,q.notice.received],
    ordered s "Der erfolglose Versuch liegt vor der Anteilspfändung" q.tried.act q.attachment.actuallyEffective .unknown,
    ordered s "Der vollstreckbare Titel bestand vor der auf ihn gestützten Anteilspfändung"
      q.title.obtained q.attachment.actuallyEffective .unknown,
    ordered s "Wirksame Anteilspfändung liegt vor dem Zugang der Kündigung" q.attachment.actuallyEffective q.notice.received .unknown,
    .check "Sechsmonatsprüfung erfasst genau denselben Vollstreckungsversuch und dieselbe Anteilspfändung"
      (q.retrospective.claim == q.privateClaim && q.retrospective.enforcementAttemptId == q.tried.act.name &&
        q.retrospective.shareLevyId == q.attachment.actuallyEffective.name &&
        q.retrospective.firstIncluded ≤ q.tried.act.atTime),
    fact s "Beginn des einschlägigen Sechsmonatszeitraums vor der tatsächlich wirksamen Anteilspfändung ist rechtlich bestimmt"
      q.retrospective.legallyDeterminedSixMonthsBeforeShareLevy,
    q.window.confirms q.notice s]

def CreditorNotice.ending (q : CreditorNotice) (m : Matter) : Option Occurrence :=
  if (q.canGiveNotice m).established then some q.window.statutoryEnd else none

private def makeFinding (id : String) (k : MemberKey) (source description : String) (g : Guard) (when : Tick) :
    Branch String :=
  ⟨id,[source],k.subject,description,g,if g.established then some when else none⟩

def OrdinaryNotice.findings (q : OrdinaryNotice) (m : Matter) : List (Branch String) :=
  [makeFinding "725-ordinary-notice-to-legal-year-end" q.notice.key.member ordinarySource
    "Die konkret bezeichnete ordentliche Kündigung wahrt die Drei-Monats-Frist zum beurteilten Kalenderjahresablauf."
    (q.statutoryRoute m) q.notice.received.atTime,
   makeFinding "725-different-applicable-notice-rule" q.notice.key.member differentOrdinarySource
    "Aus dem konkret geprüften Gesellschaftsvertrag oder Zweck folgt für diese Erklärung eine wirksam abweichende Kündigungsregel."
    (q.modifiedRoute m) q.notice.received.atTime]

def FixedNotice.findings (q : FixedNotice) (m : Matter) : List (Branch String) :=
  [makeFinding "725-early-notice-for-fixed-term-with-important-ground" q.notice.key.member fixedSource
    "Die Kündigung vor Ablauf der bestimmten Gesellschaftsdauer ist wegen des konkret bestätigten wichtigen Grundes zulässig."
    (q.canTerminateEarly m) q.notice.received.atTime,
   makeFinding "725-important-ground-statutory-example" q.notice.key.member examplesSource
    "Die bestätigte wesentliche Vertragspflichtverletzung oder Unmöglichkeit erfüllt den gesetzlichen wichtigen Grund."
    (.all [q.notice.byMember q.member m examplesSource,
      chronology examplesSource (q.notice.issued :: q.notice.received :: q.reason.events),
      q.reason.statutoryExample q.notice.key.member m q.notice.received.atTime false examplesSource])
    q.notice.received.atTime,
   makeFinding "725-specific-important-ground-allows-immediate-notice" q.notice.key.member immediateSource
    "Die konkret zugeordnete Kündigung aus dem besonderen wichtigen Grund ist ohne Einhaltung einer Kündigungsfrist zulässig."
    (q.immediate m) q.notice.received.atTime]

def AgeNotice.findings (q : AgeNotice) (m : Matter) : List (Branch String) :=
  [makeFinding "725-termination-right-after-legal-majority" q.notice.key.member ageSource
    "Der konkret bezeichnete Gesellschafter kann die Mitgliedschaft im geprüften Ausschnitt nach Erreichen der Volljährigkeit kündigen."
    (q.allowed m) q.notice.received.atTime,
   makeFinding "725-specified-enterprise-authority-excludes-age-route" q.notice.key.member enterpriseSource
    "Die konkret zugeordnete Ermächtigung über den Gegenstand der Gesellschaft schließt hier den besonderen Kündigungsweg aus."
    (.all [q.notice.byMember q.member m enterpriseSource,q.authorizationBarrier]) q.notice.received.atTime,
   makeFinding "725-personal-needs-only-exclude-age-route" q.notice.key.member needsSource
    "Der allein zur Befriedigung persönlicher Bedürfnisse bestätigte Gesellschaftszweck schließt hier den besonderen Kündigungsweg aus."
    (.all [q.notice.byMember q.member m needsSource,
      fact needsSource "Der Gesellschaftszweck dient allein den persönlichen Bedürfnissen dieser Person" q.purposeOnlyPersonalNeeds])
    q.notice.received.atTime,
   makeFinding "725-three-month-window-from-member-knowledge" q.notice.key.member knowledgeSource
    "Der konkret geprüfte Zugang wahrt die am Kenntniszeitpunkt ausgerichtete Dreimonatsfrist."
    (.all [q.notice.byMember q.member m knowledgeSource,q.timely m]) q.notice.received.atTime]

def InopportuneNotice.finding (x : InopportuneNotice) (m : Matter) : Branch String :=
  makeFinding "725-notice-improperly-given-at-an-inopportune-time" x.notice.key.member improperSource
    "Die Kündigung wurde im konkret festgestellten Umfang ohne wichtigen Grund zur Unzeit erklärt."
    (x.improper m) x.notice.received.atTime

def NoticeDamage.finding (d : NoticeDamage) (x : InopportuneNotice) (m : Matter) : Branch String :=
  let text := match d.amount x m with
    | some value => s!"Der kündigende Gesellschafter hat den konkret verursachten Schaden in Höhe von {value.units} {value.currencyUnit} zu ersetzen."
    | none => "Eine Ersatzpflicht betrifft den konkret verursachten Schaden der Gesellschaft im geprüften Umfang."
  makeFinding "725-causal-damage-from-improper-notice" x.notice.key.member damagesSource text
    (d.recoverable x m) d.damage.atTime

def ExcludingClause.finding (x : ExcludingClause) (k : MemberKey) (m : Matter) : Branch String :=
  let affected := match x.path with
    | .importantGround => "das Kündigungsrecht aus wichtigem Grund"
    | .afterAdulthood => "das Kündigungsrecht nach Eintritt der Volljährigkeit"
  makeFinding "725-contrary-contract-term-is-ineffective-in-this-scope" k protectionSource
    ("Die Klausel „" ++ x.contractTerm ++ "“ ist hinsichtlich ihrer Auswirkung auf " ++ affected ++ " unwirksam.")
    (x.ineffective k m) m.asOf

def CreditorNotice.finding (q : CreditorNotice) (m : Matter) : Branch String :=
  makeFinding "726-private-creditor-can-terminate-with-the-identified-levy-and-notice-period"
    q.notice.key.member creditorSource
    "Der Privatgläubiger kann aufgrund des konkret bestätigten Titels und der wirksamen Anteilspfändung mit der geprüften Frist zum Kalenderjahresablauf kündigen."
    (q.canGiveNotice m) q.notice.received.atTime

end GermanLegalLean.BGB.PartnershipMembershipTermination
