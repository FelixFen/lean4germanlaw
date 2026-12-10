import GermanLegalLean.Statutes.BGB.EnrichmentClaims
import GermanLegalLean.Statutes.BGB.LimitationEffects

namespace GermanLegalLean.BGB.EnrichmentDefences

open EnrichmentClaims
open SuretyAgreement (PrincipalKey fact gap followedBy)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev permanentSource := "bgb.813.1.1.recovery-for-performance-despite-a-permanent-defence"
abbrev timeBarSource := "bgb.813.1.2.section-214-2-retains-its-distinct-recovery-bar"
abbrev earlySource := "bgb.813.2.1.no-recovery-of-early-performance-of-an-existing-due-later-debt"
abbrev interimInterestSource := "bgb.813.2.2.no-recovery-of-interim-interest"
abbrev knowledgeSource := "bgb.814.1.positive-knowledge-of-non-obligation-bars-recovery"
abbrev moralSource := "bgb.814.1.performance-of-a-moral-duty-bars-recovery"
abbrev decencySource := "bgb.814.1.performance-out-of-a-consideration-of-decency-bars-recovery"
abbrev impossibleSource := "bgb.815.1.initial-impossibility-and-the-performers-knowledge-bar-purpose-recovery"
abbrev interferenceSource := "bgb.815.1.performer-caused-failure-in-bad-faith-bars-purpose-recovery"

structure DebtRelation where
  benefit : BenefitKey
  debt : PrincipalKey
  act : Occurrence
  relatesToThisSpecificDebt : Evidence := .unknown
  deriving Repr

def DebtRelation.scope (link : DebtRelation) (r : Review) (asOf : Tick) (source : String) : Guard :=
  if link.benefit != r.benefit.key || !link.debt.identified then
    gap source "Leistung oder Sicherung muss mit genau dieser Verbindlichkeit und diesem erlangten Vorteil verbunden sein"
  else .all [link.act.observed asOf "Belegter und auf diese Schuld bezogener Vorgang" [source],
    r.attribution.performance r.benefit asOf source,
    match r.attribution.performanceEvent with
    | none => gap source "Festgestellte Leistungsakte für die bezeichnete Verbindlichkeit"
    | some performance =>
      if performance.name != link.act.name then gap source "Die Befriedigung muss genau dem konkret erfassten Leistungsvorgang entsprechen"
      else if performance.atTime != link.act.atTime then
        fact source "Für dieselbe auf die Verbindlichkeit bezogene Leistung sind zwei Zeitpunkte belegt" .disputed
      else .top,
    fact source "Der konkrete Vorgang ist der bezeichneten Verbindlichkeit nach seinem rechtlichen Leistungs- oder Sicherungsbezug zugeordnet"
      link.relatesToThisSpecificDebt]

structure Fulfillment where
  link : DebtRelation
  madeToFulfilThisObligation : Evidence := .unknown
  deriving Repr

def Fulfillment.established (f : Fulfillment) (r : Review) (asOf : Tick) (source : String) : Guard :=
  .all [f.link.scope r asOf source,
    fact source "Der konkrete Vorgang wurde zum Zweck der Erfüllung gerade dieser Verbindlichkeit bewirkt"
      f.madeToFulfilThisObligation]

inductive DefenceKind where
  | permanent (legallyPrecludesEnforcementIndefinitely : Evidence)
  | temporary (knownNotToBePermanent : Evidence)
  | limitation
  | unknown | disputed
  deriving Repr

structure ClaimDefence where
  debt : PrincipalKey
  examinedAt : Tick
  effectiveAgainstThisCreditorForTheRelevantPortion : Evidence := .unknown
  kind : DefenceKind
  deriving Repr

structure ExpiryAtAct where
  debt : PrincipalKey
  actName : String
  assessedAt : Tick
  expired : Evidence := .unknown
  deriving Repr

def ExpiryAtAct.matches (expiry : ExpiryAtAct) (link : DebtRelation) : Bool :=
  expiry.debt == link.debt && expiry.actName == link.act.name && expiry.assessedAt == link.act.atTime

def ExpiryAtAct.applies (expiry : ExpiryAtAct) (link : DebtRelation) (source : String) : Guard :=
  if !expiry.matches link then
    gap source "Verjährung des konkret zugeordneten Anspruchs zum Zeitpunkt der erfassten Leistung oder Sicherung"
  else fact source "Verjährung des konkreten Anspruchs war zu diesem Zeitpunkt bereits eingetreten" expiry.expired

def ClaimDefence.permanentAtFulfillment (d : ClaimDefence) (f : Fulfillment) (expiry : ExpiryAtAct) : Guard :=
  if d.debt != f.link.debt || d.examinedAt != f.link.act.atTime then
    gap permanentSource "Einrede gegen den konkreten Anspruch und Umfang zum Zeitpunkt seiner Erfüllung"
  else .all [
    fact permanentSource "Die Einrede stand dem konkreten Gläubiger für den maßgeblichen Anspruchsumfang gegenüber"
      d.effectiveAgainstThisCreditorForTheRelevantPortion,
    match d.kind with
    | .permanent proved => fact permanentSource "Die Einrede schließt die Geltendmachung des Anspruchs dauerhaft aus" proved
    | .limitation => expiry.applies f.link permanentSource
    | .temporary confirmed =>
      fact permanentSource "Der Einwand schließt die Geltendmachung des Anspruchs dauerhaft aus" (absentEvidence confirmed)
    | .unknown => gap permanentSource "Zeitlicher Ausschluss der Geltendmachung des maßgeblichen Anspruchs"
    | .disputed => fact permanentSource "Einordnung der Einrede als dauerhaft oder nur vorübergehend ist streitig" .disputed]

def Fulfillment.permanentDefenceRecovery (f : Fulfillment) (r : Review) (d : ClaimDefence)
    (expiry : ExpiryAtAct) (asOf : Tick) : Guard :=
  .all [f.established r asOf permanentSource,d.permanentAtFulfillment f expiry]

structure LimitationSatisfaction where
  link : DebtRelation
  form : LimitationEffects.Satisfaction
  expiry : ExpiryAtAct
  thisFormOfSatisfactionActuallyOccurred : Evidence := .unknown
  deriving Repr

def LimitationSatisfaction.barsRecovery (entry : LimitationSatisfaction) (r : Review) (asOf : Tick) : Guard :=
  if !entry.expiry.matches entry.link then
    gap timeBarSource "Maßgeblicher Verjährungsbefund für genau den abgewickelten Anspruch im Zeitpunkt der Leistung"
  else
   let (ref,qualifies) := match entry.form with
    | .performance => (LimitationEffects.satisfactionSource,Guard.top)
    | .contractualAcknowledgement =>
      (LimitationEffects.securityRecoverySource,match r.attribution with
        | .contractualAcknowledgment recognition =>
          if recognition.acknowledgedDebt != entry.link.debt then
            gap timeBarSource "Vertragliches Anerkenntnis gerade des verjährten Schuldverhältnisses"
          else .all [
            .check "Das Anerkenntnis betrifft eine Schuld des Leistenden" (entry.link.debt.debtor == r.benefit.key.claimant),
            .check "Der Schuldner hat das Bestehen der konkreten Verbindlichkeit anerkannt"
              (match recognition.statement with | .existingRelationship => true | .noExistingRelationship => false)]
        | .unknown | .disputed => gap timeBarSource "Vertragliches Anerkenntnis des Schuldners für diesen Vorgang"
        | _ => .bottom)
    | .securityByDebtor =>
      (LimitationEffects.securityRecoverySource,
        .check "Die konkrete Sicherheit wurde vom Schuldner des bezeichneten Anspruchs geleistet"
          (entry.link.debt.debtor == r.benefit.key.claimant))
   let retained := LimitationEffects.recoveryRule
     ⟨entry.link.debt.obligation,entry.expiry.expired⟩ entry.form entry.thisFormOfSatisfactionActuallyOccurred
   .all [entry.link.scope r asOf ref,qualifies,retained.guard]

structure EarlyPerformance where
  debt : PrincipalKey
  owedAlreadyWhenPerformed : Evidence := .unknown
  dueAt : Datum Tick := .unknown
  performedBeforeDueIfAtSameTime : Evidence := .unknown
  deriving Repr

def EarlyPerformance.beforeDue (early : EarlyPerformance) (f : Fulfillment) (r : Review)
    (asOf : Tick) (source : String) : Guard :=
  if early.debt != f.link.debt then gap source "Vorzeitige Erfüllung gerade der konkret zugeordneten betagten Verbindlichkeit"
  else .all [f.established r asOf source,
    fact source "Die betagte Verbindlichkeit bestand bereits bei der festgestellten Erfüllung"
      early.owedAlreadyWhenPerformed,
    early.dueAt.checked "Rechtlich maßgeblicher Eintritt der Fälligkeit" [source] (fun due =>
      if due == f.link.act.atTime then
        fact source "Die Erfüllung liegt bei gleicher Zeitmarke nachweislich vor Fälligkeit" early.performedBeforeDueIfAtSameTime
      else .check "Die tatsächliche Erfüllung erfolgte vor der Fälligkeit der bereits bestehenden Schuld" (f.link.act.atTime < due))]

def EarlyPerformance.recoveryBar (early : EarlyPerformance) (f : Fulfillment) (r : Review) (asOf : Tick) : Guard :=
  early.beforeDue f r asOf earlySource

def EarlyPerformance.interestBar (early : EarlyPerformance) (f : Fulfillment) (r : Review) (asOf : Tick) : Guard :=
  early.beforeDue f r asOf interimInterestSource

structure KnowledgeAtPerformance where
  benefit : BenefitKey
  debt : PrincipalKey
  person : String
  examinedAt : Tick
  actuallyKnewThereWasNoDuty : Evidence := .unknown
  knowledgeOfThisPersonIsLegallyRelevant : Evidence := .unknown
  deriving Repr

def KnowledgeAtPerformance.established (k : KnowledgeAtPerformance) (f : Fulfillment)
    (r : Review) (asOf : Tick) : Guard :=
  if k.benefit != r.benefit.key || k.debt != f.link.debt || k.examinedAt != f.link.act.atTime then
    gap knowledgeSource "Positive Kenntnis gerade der fehlenden Verpflichtung zur konkreten Leistung in ihrem Zeitpunkt"
  else .all [f.established r asOf knowledgeSource,
    .check "Die persönlich wissende Person ist bezeichnet" !k.person.isEmpty,
    fact knowledgeSource "Das Wissen dieser Person ist für die Leistung des Anspruchstellers rechtlich maßgeblich"
      k.knowledgeOfThisPersonIsLegallyRelevant,
    fact knowledgeSource "Die rechtlich maßgebliche Person wusste positiv, dass keine Pflicht zu genau dieser Leistung bestand"
      k.actuallyKnewThereWasNoDuty]

structure EthicalReview where
  benefit : BenefitKey
  debt : PrincipalKey
  examinedAt : Tick
  performanceMetSpecificMoralDuty : Evidence := .unknown
  performanceMetSpecificDecencyConsideration : Evidence := .unknown
  deriving Repr

def EthicalReview.applied (m : EthicalReview) (f : Fulfillment) (r : Review) (asOf : Tick)
    (source : String) (reason : String) (qualification : Evidence) : Guard :=
  if m.benefit != r.benefit.key || m.debt != f.link.debt || m.examinedAt != f.link.act.atTime then
    gap source "Rechtliche Beurteilung des genauen Leistungsakts zum Leistungszeitpunkt"
  else .all [f.established r asOf source,fact source reason qualification]

def EthicalReview.moralBar (m : EthicalReview) (f : Fulfillment) (r : Review) (asOf : Tick) : Guard :=
  m.applied f r asOf moralSource "Die konkret erbrachte Leistung entsprach einer sittlichen Pflicht"
    m.performanceMetSpecificMoralDuty

def EthicalReview.decencyBar (m : EthicalReview) (f : Fulfillment) (r : Review) (asOf : Tick) : Guard :=
  m.applied f r asOf decencySource "Die konkret erbrachte Leistung entsprach einer auf den Anstand zu nehmenden Rücksicht"
    m.performanceMetSpecificDecencyConsideration

structure InitialImpossibility where
  benefit : BenefitKey
  purpose : String
  actuallyImpossibleAtStart : Evidence := .unknown
  resolvedPerformanceAt : Tick
  performerKnewTheImpossibilityAtThatTime : Evidence := .unknown
  deriving Repr

def InitialImpossibility.bars (obstacle : InitialImpossibility) (r : Review) (asOf : Tick) : Guard :=
  match r.agreedPurpose,r.attribution.performanceEvent with
  | some (aim,_),some performance =>
    if obstacle.benefit != r.benefit.key || obstacle.purpose != aim.specificPurpose ||
      obstacle.resolvedPerformanceAt != performance.atTime then
      gap impossibleSource "Unmöglichkeit und damaliges Wissen müssen genau den bezweckten Erfolg dieser Leistung betreffen"
    else .all [r.failedPurpose asOf,
      fact impossibleSource "Der konkret vereinbarte Erfolg konnte nach rechtlicher Beurteilung von Anfang an nicht eintreten"
        obstacle.actuallyImpossibleAtStart,
      fact impossibleSource "Bei der Leistung war dem Leistenden genau diese Unmöglichkeit bekannt"
        obstacle.performerKnewTheImpossibilityAtThatTime]
  | _,_ => gap impossibleSource "Festgestellte Leistung mit vereinbartem Erfolg"

structure Interference where
  benefit : BenefitKey
  purpose : String
  act : Occurrence
  assignedActor : String
  actuallyPreventsTheSpecificLegalPurpose : Evidence := .unknown
  violatesGoodFaithInThisRelation : Evidence := .unknown
  afterPurposeAgreementIfAtSameTime : Evidence := .unknown
  beforeDocumentedFailureIfAtSameTime : Evidence := .unknown
  deriving Repr

def Interference.bars (interference : Interference) (r : Review) (asOf : Tick) : Guard :=
  match r.agreedPurpose with
  | some (aim,result) =>
    if interference.benefit != r.benefit.key || interference.purpose != aim.specificPurpose ||
      interference.assignedActor != r.benefit.key.claimant then
      gap interferenceSource "Vereitelung dieses Erfolgs muss der leistenden Person im konkreten Fall zugeordnet sein"
    else .all [r.failedPurpose asOf,
      interference.act.observed asOf "Tatsächliches der leistenden Person zugeordnetes Vereitelungsereignis" [interferenceSource],
      followedBy aim.agreement interference.act interference.afterPurposeAgreementIfAtSameTime interferenceSource,
      followedBy interference.act result.determined interference.beforeDocumentedFailureIfAtSameTime interferenceSource,
      fact interferenceSource "Der konkrete Vorgang hat den beiderseits festgelegten Erfolg verhindert"
        interference.actuallyPreventsTheSpecificLegalPurpose,
      fact interferenceSource "Dieses Vereiteln verletzt nach rechtlicher Beurteilung Treu und Glauben"
        interference.violatesGoodFaithInThisRelation]
  | none => gap interferenceSource "Tatsächlich vereinbarter und danach vereitelter konkreter Erfolg"

inductive RecoveryBasis where
  | initialPerformance | initialNonPerformance | subsequentLoss | failedPurpose | permanentDefence
  deriving BEq, Repr

structure RecoveryReview where
  enrichment : Review
  fulfillment : Fulfillment
  defence : ClaimDefence
  limitation : LimitationSatisfaction
  early : EarlyPerformance
  knowledge : KnowledgeAtPerformance
  ethical : EthicalReview
  obstacle : InitialImpossibility
  interference : Interference
  deriving Repr

def RecoveryReview.candidate (review : RecoveryReview) (basis : RecoveryBasis) (asOf : Tick) : Guard :=
  match basis with
  | .initialPerformance => review.enrichment.initialPerformance asOf
  | .initialNonPerformance => review.enrichment.initialNonPerformance asOf
  | .subsequentLoss => review.enrichment.subsequentLoss asOf
  | .failedPurpose => review.enrichment.failedPurpose asOf
  | .permanentDefence =>
    review.fulfillment.permanentDefenceRecovery review.enrichment review.defence review.limitation.expiry asOf

def RecoveryReview.recovery (review : RecoveryReview) (basis : RecoveryBasis) (asOf : Tick) : Guard :=
  let r := review.enrichment
  let f := review.fulfillment
  let performanceBars := [
    if review.limitation.link.debt == f.link.debt then review.limitation.barsRecovery r asOf
    else gap timeBarSource "Zuordnung des verjährten Anspruchs zum selben abgewickelten Schuldumfang",
    review.early.recoveryBar f r asOf,review.knowledge.established f r asOf,
    review.ethical.moralBar f r asOf,review.ethical.decencyBar f r asOf]
  let specificBars := if basis == .failedPurpose then
    [review.obstacle.bars r asOf,review.interference.bars r asOf] else []
  let applicable := match basis with
    | .initialNonPerformance => []
    | .subsequentLoss =>
      if (r.attribution.nonPerformance r.benefit asOf basisLostSource).established then []
      else performanceBars
    | _ => performanceBars
  .all [review.candidate basis asOf,.deny (.any (applicable ++ specificBars))]

end GermanLegalLean.BGB.EnrichmentDefences
