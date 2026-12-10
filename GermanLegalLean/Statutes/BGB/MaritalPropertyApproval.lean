import GermanLegalLean.Statutes.BGB.MaritalPropertyAdministration

namespace GermanLegalLean.BGB.MaritalPropertyApproval

open FamilySupport MaritalPropertyAdministration
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev approvalSource := "bgb.1366.1.1.spouses-ratification-validates-contract"
abbrev withdrawalSource := "bgb.1366.2.1.third-party-may-withdraw-until-ratification"
abbrev knownMarriageSource := "bgb.1366.2.2.false-assertion-of-consent-despite-known-marriage"
abbrev knownAbsenceSource := "bgb.1366.2.2.known-absence-of-consent-bars-withdrawal"
abbrev changedAddresseeSource := "bgb.1366.3.1.address-ratification-to-third-party-after-request"
abbrev earlierDecisionSource := "bgb.1366.3.1.earlier-decision-addressed-to-spouse-invalidated"
abbrev twoWeeksSource := "bgb.1366.3.2.ratification-within-two-weeks-of-receipt"
abbrev silenceSource := "bgb.1366.3.2.silence-after-deadline-deemed-refusal"
abbrev courtNoticeSource := "bgb.1366.3.3.announce-substitute-court-order-to-third-party-in-time"
abbrev noCourtNoticeSource := "bgb.1366.3.3.absence-of-timely-court-notice-deemed-refusal"
abbrev refusalSource := "bgb.1366.4.1.refusal-leaves-the-contract-ineffective"

private def consentRecipients := "bgb.182.1.1.consent-recipients"
private def retroactiveApproval := "bgb.184.1.1.later-approval-and-retroactivity"

structure Notice where
  contract : String
  id : String
  sender : String
  recipient : String
  stamp : Stamp
  legallyBecomesEffectiveUponThisReceipt : Evidence := .unknown
  deriving Repr

def Notice.binding (n : Notice) (f : ProtectedTransaction) (source : String) (cutoff : Tick) : Guard := .all [
  .check "Bezeichnete Erklärung betrifft genau diesen Vertrag und einen bestimmten Absender und Empfänger"
    (n.contract == f.id && !n.id.isEmpty && !n.sender.isEmpty && !n.recipient.isEmpty),
  n.stamp.guard "Zugang dieser Erklärung" cutoff,
  fact source "Die Erklärung ist rechtlich dem konkreten Erklärenden und dem bezeichneten Zugang zugeordnet"
    n.legallyBecomesEffectiveUponThisReceipt]

structure Demand where
  notice : Notice
  seeksProcurementOfThisRequiredApproval : Evidence := .unknown
  firstMomentAfterTwoWeeks : Option Tick := none
  deadlineEstablishedForThisReceipt : Evidence := .unknown
  deriving Repr

def Demand.effective (d : Demand) (f : ProtectedTransaction) (cutoff : Tick) : Guard := .all [
  d.notice.binding f changedAddresseeSource cutoff,
  .check "Der Dritte fordert den vertragsschließenden Ehegatten nach dem Vertragsschluss zur Beschaffung der Genehmigung auf"
    (d.notice.sender == f.otherParty && d.notice.recipient == f.actor && f.atTime < d.notice.stamp.time),
  fact changedAddresseeSource "Die Aufforderung betrifft die erforderliche Genehmigung für den konkreten Vertrag"
    d.seeksProcurementOfThisRequiredApproval]

def Demand.elapsed (d : Demand) (f : ProtectedTransaction) (atTime : Tick) : Guard :=
  let relevant := d.effective f atTime
  if relevant.established false then relevant else
    match d.firstMomentAfterTwoWeeks with
    | some first =>
      if d.deadlineEstablishedForThisReceipt == .yes && d.notice.stamp.time < first then
        .all [relevant,
          fact twoWeeksSource "Die zwei Wochen wurden für den Empfang genau dieser Aufforderung rechtlich bestimmt" .yes,
          .check "Die zuerst nach dem gesetzlichen Fristende liegende Zeitmarke ist erreicht" (first ≤ atTime)]
      else if d.deadlineEstablishedForThisReceipt == .disputed then fact twoWeeksSource "Fristbefund ist streitig" .disputed
      else gap twoWeeksSource "Die rechtliche Zweiwochenfrist ist vom konkreten Zugang aus bestimmt"
    | none => gap twoWeeksSource "Der Eintritt des ersten Zeitpunkts nach der Zweiwochenfrist ist bestimmt"

inductive DemandHistory where
  | noneTraced (complete : Evidence)
  | recorded (demand : Demand)
  | unknown | disputed
  deriving Repr

def DemandHistory.applicable (h : DemandHistory) (f : ProtectedTransaction) (time : Tick) : Guard :=
  match h with
  | .noneTraced .yes => fact changedAddresseeSource "Eine für diesen Vertrag wirksame Aufforderung liegt zu diesem Zeitpunkt vor" .no
  | .noneTraced .disputed | .disputed => fact changedAddresseeSource "Aufforderung ist streitig" .disputed
  | .noneTraced _ | .unknown => gap changedAddresseeSource "Die Historie der Aufforderung ist für den geprüften Vertrag geklärt"
  | .recorded d => d.effective f time

def DemandHistory.expired (h : DemandHistory) (f : ProtectedTransaction) (time : Tick) : Guard :=
  match h with
  | .recorded d => d.elapsed f time
  | _ => h.applicable f time

structure WithdrawalKnowledge where
  marriage : Key
  contract : String
  thirdParty : String
  contractAt : Tick
  knewMarriageAtConclusion : Evidence := .unknown
  spouseFalselyAssertedTheRequiredConsent : Evidence := .unknown
  knewRequiredConsentWasAbsentAtConclusion : Evidence := .unknown
  deriving Repr

def WithdrawalKnowledge.scope (k : WithdrawalKnowledge) (f : ProtectedTransaction) (source : String) : Guard :=
  .check s!"Kenntnisbefund zu {source} betrifft diesen Vertrag, den Dritten und den Zeitpunkt des Abschlusses"
    (k.marriage == f.marriage && k.contract == f.id && k.thirdParty == f.otherParty && k.contractAt == f.atTime)

def WithdrawalKnowledge.knowsMarriage (k : WithdrawalKnowledge) : Guard :=
  fact knownMarriageSource "Der Dritte wusste beim Vertragsschluss, dass sein Vertragspartner verheiratet ist"
    k.knewMarriageAtConclusion

def WithdrawalKnowledge.falseAssertion (k : WithdrawalKnowledge) : Guard :=
  fact knownMarriageSource "Der Ehegatte hat wahrheitswidrig die Einwilligung seines Ehepartners behauptet"
    k.spouseFalselyAssertedTheRequiredConsent

def WithdrawalKnowledge.knowsMissing (k : WithdrawalKnowledge) : Guard :=
  fact knownAbsenceSource "Der Dritte wusste beim Vertragsschluss, dass die erforderliche Einwilligung fehlte"
    k.knewRequiredConsentWasAbsentAtConclusion

def WithdrawalKnowledge.permits (k : WithdrawalKnowledge) (f : ProtectedTransaction) : Guard := .all [
  k.scope f withdrawalSource,
  (if k.knewMarriageAtConclusion == .no && k.knewRequiredConsentWasAbsentAtConclusion == .yes then
    fact knownAbsenceSource "Kenntnis von der ausgebliebenen Einwilligung des Ehegatten widerspricht der behaupteten Unkenntnis der Ehe" .disputed
  else .top),
  .any [.deny k.knowsMarriage,.all [k.knowsMarriage,k.falseAssertion,.deny k.knowsMissing]]]

structure CourtOrder where
  application : CourtApplication
  order : String
  readyUnderOrdinaryProceduralLaw : Event
  actuallyReplacesPermissionForThisContract : Evidence := .unknown
  deriving Repr

def CourtOrder.binds (a : CourtOrder) (f : ProtectedTransaction) (r : Regime) (t : Tick) : Guard := .all [
  a.application.replacementAvailable f r,
  .check "Familiengerichtliche Entscheidung ist dem Ersetzungsantrag und diesem Vertrag eindeutig zugeordnet" !a.order.isEmpty,
  a.readyUnderOrdinaryProceduralLaw.byCutoff courtNoticeSource "Der Ersetzungsbeschluss liegt nach den allgemeinen Verfahrensregeln vor" t,
  fact courtNoticeSource "Die gerichtliche Entscheidung ersetzt die konkret erforderliche Zustimmung zu diesem Vertrag"
    a.actuallyReplacesPermissionForThisContract,
  match a.application.received.time,a.readyUnderOrdinaryProceduralLaw.time with
  | some requestAt,some orderAt => .check "Antrag liegt bei oder vor der zeitlich zugeordneten gerichtlichen Entscheidung" (requestAt ≤ orderAt)
  | _,_ => gap courtNoticeSource "Gerichtlicher Antrag und Ersetzungsbeschluss sind in ihrer zeitlichen Reihenfolge geprüft"]

inductive ConsentGround where
  | commitment | householdDisposition | fulfillWithoutEarlierConsent (earlier : LinkedCommitment)
  deriving Repr

def ConsentGround.requires (g : ConsentGround) (f : ProtectedTransaction) (r : Regime) : Guard :=
  match g with
  | .commitment => f.commitmentRequirement r
  | .householdDisposition => f.householdDispositionRequirement r
  | .fulfillWithoutEarlierConsent earlier => earlier.requiresPermissionToFulfill f r

inductive Decision where
  | approval | refusal
  deriving BEq, Repr

structure CourtAnnouncement where
  order : CourtOrder
  notice : Notice
  orderNamedInNotice : String
  informsThirdPartyOfExactOrder : Evidence := .unknown
  deriving Repr

def CourtAnnouncement.bound (a : CourtAnnouncement) (f : ProtectedTransaction) (r : Regime) (t : Tick) : Guard := .all [
  a.order.binds f r t,a.notice.binding f courtNoticeSource t,
  .check "Der vertragsschließende Ehegatte hat dem Dritten den konkret bezeichneten Ersetzungsbeschluss mitgeteilt"
    (a.notice.sender == f.actor && a.notice.recipient == f.otherParty && a.orderNamedInNotice == a.order.order),
  fact courtNoticeSource "Der Inhalt der Mitteilung gibt gerade den auf diese Zustimmung bezogenen Ersetzungsbeschluss bekannt"
    a.informsThirdPartyOfExactOrder]

inductive ChangeKind where
  | spouseDecision (result : Decision) (notice : Notice)
  | withdrawal (notice : Notice)
  | courtOrder (order : CourtOrder)
  | announcedCourtOrder (announcement : CourtAnnouncement)
  deriving Repr

def ChangeKind.time : ChangeKind → Option Tick
  | .spouseDecision _ n | .withdrawal n => some n.stamp.time
  | .announcedCourtOrder a => some a.notice.stamp.time
  | .courtOrder a => a.readyUnderOrdinaryProceduralLaw.time

def ChangeKind.id : ChangeKind → String
  | .spouseDecision _ n | .withdrawal n => n.id
  | .announcedCourtOrder a => a.notice.id
  | .courtOrder a => a.order

def ChangeKind.notice : ChangeKind → Option Notice
  | .spouseDecision _ n | .withdrawal n => some n
  | .announcedCourtOrder a => some a.notice
  | .courtOrder _ => none

def ChangeKind.concerns (e : ChangeKind) (f : ProtectedTransaction) : Bool :=
  match e with
  | .courtOrder a => a.application.transaction == f.id && a.application.marriage == f.marriage
  | .announcedCourtOrder a => a.notice.contract == f.id
  | .spouseDecision _ n | .withdrawal n => n.contract == f.id

def ChangeKind.revocableByProcurement (e : ChangeKind) (f : ProtectedTransaction) : Bool :=
  match e with
  | .spouseDecision _ n => n.recipient == f.actor
  | _ => false

private def orderedEvents : List ChangeKind → Bool
  | [] => true
  | [only] => only.time.isSome
  | a :: b :: tail =>
    (match a.time,b.time with
    | some earlier,some later => earlier < later
    | _,_ => false) && orderedEvents (b :: tail)

structure ContractReview where
  act : ProtectedTransaction
  regime : Regime
  consentGround : ConsentGround
  legallyConcludedContract : Evidence := .unknown
  prior : PriorPermission
  demand : DemandHistory
  withdrawalReview : Option WithdrawalKnowledge := none
  events : List ChangeKind := []
  relevantHistoryComplete : Evidence := .unknown
  approvalHasDifferentEffectUnderOtherRule : Evidence := .unknown
  deriving Repr

def ContractReview.scopedEvents (g : ContractReview) : List ChangeKind :=
  g.events.filter (·.concerns g.act)

def ContractReview.chronologicallyOrdered (g : ContractReview) : Bool :=
  let assessed := g.regime.marriage.asOf
  let visible := g.scopedEvents.filter
    (fun event => (event.time.map (fun eventAt => decide (eventAt ≤ assessed))).getD true)
  orderedEvents visible && match g.demand with
  | .recorded d => d.notice.contract != g.act.id ||
    assessed < d.notice.stamp.time || visible.all (fun event => event.time != some d.notice.stamp.time)
  | _ => true

/-- A communication identifier denotes one receipt record within a contract.
    A judicial order has a separate identifier and can be named by a notice. -/
def ContractReview.noticeIdentity (g : ContractReview) (n : Notice) (t : Tick) : Guard :=
  let demandNotice := match g.demand with
    | .recorded d => [d.notice]
    | _ => []
  let records := (g.scopedEvents.filterMap ChangeKind.notice ++ demandNotice).filter
    (fun candidate => candidate.contract == g.act.id && candidate.id == n.id && candidate.stamp.time ≤ t)
  if records.length ≤ 1 then .top
  else fact changedAddresseeSource s!"Der Erklärungs- und Zugangsbeleg {n.id} hat für diesen Vertrag widersprüchliche Zuordnungen" .disputed

private def ContractReview.eventIdentity (g : ContractReview) (e : ChangeKind) (t : Tick) : Guard :=
  match e.notice with
  | some n => g.noticeIdentity n t
  | none => .top

private def ContractReview.demandIdentity (g : ContractReview) (t : Tick) : Guard :=
  match g.demand with
  | .recorded d => g.noticeIdentity d.notice t
  | _ => .top

def ContractReview.demandApplicable (g : ContractReview) (necessaryAtReceipt : Guard) (t : Tick) : Guard :=
  .all [g.demand.applicable g.act t,g.demandIdentity t,necessaryAtReceipt]

def ContractReview.demandExpired (g : ContractReview) (necessaryAtReceipt : Guard) (t : Tick) : Guard :=
  .all [g.demand.expired g.act t,g.demandIdentity t,necessaryAtReceipt]

def ContractReview.initial (g : ContractReview) : Guard := .all [
  g.consentGround.requires g.act g.regime,
  fact approvalSource "Genau dieser dem Schutzbereich unterfallende Vertrag wurde geschlossen" g.legallyConcludedContract,
  .deny (g.prior.covers g.act approvalSource),
  (if g.chronologicallyOrdered then .top
    else gap approvalSource "Erklärungen, Widerrufe und Gerichtsereignisse sind zeitlich eindeutig geordnet")]

def ContractReview.untilApprovalWithdrawalAllowed (g : ContractReview) (n : Notice) (t : Tick) : Guard := .all [
  n.binding g.act withdrawalSource t,
  .check "Der Dritte erklärt den Widerruf gegenüber einem der gesetzlich beteiligten Ehegatten"
    (n.sender == g.act.otherParty && (n.recipient == g.act.actor || n.recipient == g.act.protectedSpouse)),
  match g.withdrawalReview with
  | some k => k.permits g.act
  | none => gap withdrawalSource "Kenntnis des Dritten beim Abschließen des Vertrags und die behauptete Einwilligung sind überprüft"]

def ContractReview.decisionFile (g : ContractReview) (necessaryAtReceipt : Guard) (n : Notice) (t : Tick) : Guard := .all [
  n.binding g.act consentRecipients t,
  .check "Erklärung stammt vom konkret zustimmungsberechtigten anderen Ehegatten" (n.sender == g.act.protectedSpouse),
  .any [
    .check "Erklärung ist dem anderen Vertragsteil zugegangen" (n.recipient == g.act.otherParty),
    .all [.check "Vor der Aufforderung erklärt der andere Ehegatte gegenüber seinem Vertragspartner in der Ehe" (n.recipient == g.act.actor),
      .deny (g.demandApplicable necessaryAtReceipt t)]]]

def ContractReview.announceCourt (g : ContractReview) (necessaryAtReceipt : Guard)
    (a : CourtAnnouncement) (t : Tick) : Guard := .all [
  a.bound g.act g.regime t,
  (match a.order.readyUnderOrdinaryProceduralLaw.time with
    | some orderAt => .check "Der mitgeteilte Ersetzungsbeschluss lag beim Zugang bereits vor" (orderAt ≤ t)
    | none => gap courtNoticeSource "Beschluss und Eingang seiner Mitteilung sind zeitlich verbunden"),
  g.demandApplicable necessaryAtReceipt t,.deny (g.demandExpired necessaryAtReceipt t)]

def ContractReview.eventGuard (g : ContractReview) (necessaryAtReceipt : Guard) (e : ChangeKind) (t : Tick) : Guard :=
  match e with
  | .spouseDecision _ n => g.decisionFile necessaryAtReceipt n t
  | .withdrawal n => g.untilApprovalWithdrawalAllowed n t
  | .courtOrder order => .all [order.binds g.act g.regime t,.deny (g.demandApplicable necessaryAtReceipt t)]
  | .announcedCourtOrder announcement => g.announceCourt necessaryAtReceipt announcement t

structure Resolution where
  event : ChangeKind
  enabled : Guard

def ContractReview.invalidatedByRequest (g : ContractReview) (necessaryAtReceipt : Guard)
    (e : ChangeKind) (t : Tick) : Guard :=
  match g.demand,e with
  | .recorded d,.spouseDecision _ n => .all [
    .check "Vorherige Erklärung erfolgte gegenüber dem vertragsschließenden Ehegatten und vor Empfang der Aufforderung"
      (n.recipient == g.act.actor && n.stamp.time < d.notice.stamp.time),
    g.demandApplicable necessaryAtReceipt t]
  | _,_ => .bottom

def ContractReview.live (g : ContractReview) (necessaryAtReceipt : Guard) (r : Resolution) (t : Tick) : Guard :=
  match r.event.time with
  | some stamp => .all [.check "Entscheidung war bis zum Prüfzeitpunkt erfolgt" (stamp ≤ t),
    g.eventIdentity r.event t,r.enabled,.deny (g.invalidatedByRequest necessaryAtReceipt r.event t)]
  | none => gap approvalSource "Wirksamkeitszeitpunkt des Vertragsereignisses ist bekannt"

def ContractReview.noResolutionThrough (g : ContractReview) (necessaryAtReceipt : Guard)
    (history : List Resolution) (t : Tick) : Guard :=
  let label := "Der Aktenstand umfasst die rechtlich relevanten Erklärungen und gerichtlichen Entscheidungen bis zu diesem Zeitpunkt"
  .all [
    (match g.relevantHistoryComplete with
    | .yes => fact approvalSource label .yes
    | .disputed => fact approvalSource label .disputed
    | _ => gap approvalSource label),
    .deny (.any (history.map fun r => g.live necessaryAtReceipt r t))]

/-- The fold advances once per supplied event. The recorded legal effect may
    cease at the procurement demand; the earlier event itself remains in the file. -/
private def ContractReview.replayUnder (g : ContractReview) (necessaryAtReceipt : Guard) : List Resolution :=
  g.scopedEvents.foldl (fun previous e =>
    let support := match e.time with
    | none => gap approvalSource "Der Zeitpunkt des maßgeblichen Ereignisses ist bekannt"
    | some t => .all [g.initial,
      (if t != g.act.atTime then .check "Das Ereignis erfolgte nach Abschluss des Vertrags" (g.act.atTime < t)
        else gap approvalSource "Zeitliche Reihenfolge von Vertragsschluss und späterer Erklärung ist bekannt"),
      .check "Die Erklärung erfolgte bis zum letzten betrachteten Zeitpunkt" (t ≤ g.regime.marriage.asOf),
      g.eventIdentity e t,g.eventGuard necessaryAtReceipt e t,
      .deny (g.demandExpired necessaryAtReceipt t),g.noResolutionThrough necessaryAtReceipt previous t]
    previous ++ [⟨e,support⟩]) []

/-- Before receiving a request, the court and the parties act under the
    ordinary consent procedure. Only decisions addressed to the acting spouse
    can lose their effect in response to a later procurement request. -/
def ContractReview.necessaryAtReceipt (g : ContractReview) : Guard :=
  match g.demand with
  | .recorded d =>
    let receipt := d.notice.stamp.time
    if g.regime.marriage.asOf < receipt then .top else
      let prior := { g with
        demand := .noneTraced .yes
        events := g.scopedEvents.filter
          (fun event => (event.time.map (fun eventAt => decide (eventAt < receipt))).getD true)
        regime.marriage.asOf := receipt }
      let definitive := (prior.replayUnder .top).filterMap (fun resolution =>
        if resolution.event.revocableByProcurement g.act then none
        else some {resolution with enabled := .all [resolution.enabled,g.eventIdentity resolution.event receipt]})
      .all [
        .assumed "Bei Zugang der Aufforderung nach Absatz 3 sind unmittelbar gegenüber dem Dritten erklärte Entscheidungen und ein wirksamer Widerruf weiterhin maßgeblich."
          true [changedAddresseeSource,consentRecipients,approvalSource,refusalSource,withdrawalSource],
        prior.noResolutionThrough .top definitive receipt]
  | _ => .top

def ContractReview.replay (g : ContractReview) : List Resolution :=
  g.replayUnder g.necessaryAtReceipt

private def ContractReview.deemedRefusedUnder (g : ContractReview) (necessaryAtReceipt : Guard)
    (resolutions : List Resolution) : Guard :=
  let time := g.regime.marriage.asOf
  .all [g.initial,g.demandExpired necessaryAtReceipt time,g.noResolutionThrough necessaryAtReceipt resolutions time]

def ContractReview.deemedRefused (g : ContractReview) (resolutions : List Resolution) : Guard :=
  g.deemedRefusedUnder g.necessaryAtReceipt resolutions

def ContractReview.ordinarySources (g : ContractReview) (head : String) : List String :=
  match g.act.subject with
  | .ownHouseholdGoods .. => [head,householdContractReferenceSource]
  | _ => [head]

def ContractReview.approvalRules (g : ContractReview) (necessaryAtReceipt : Guard) (r : Resolution) : List (Branch String) :=
  let live := g.live necessaryAtReceipt r g.regime.marriage.asOf
  let src := g.ordinarySources approvalSource
  let result := fun key label refs guard time => emit (key ++ "-" ++ r.event.id) g.act.id label refs guard time
  let retro := .all [live,.deny (fact retroactiveApproval "Eine andere Wirkung der Genehmigung ist rechtlich bestimmt"
    g.approvalHasDifferentEffectUnderOtherRule)]
  match r.event with
  | .spouseDecision .refusal n => [result "spouse-refusal-makes-contract-ineffective"
      "Der Vertrag ist wegen der wirksamen Verweigerung dieser erforderlichen Genehmigung unwirksam."
      (g.ordinarySources refusalSource) live (some n.stamp.time)]
  | .withdrawal n => [result "third-party-withdrawal-before-approval"
      "Der Dritte hat den Vertrag vor der Genehmigung unter den gesetzlichen Voraussetzungen widerrufen."
      (g.ordinarySources withdrawalSource) live (some n.stamp.time)]
  | .spouseDecision .approval _ | .courtOrder _ | .announcedCourtOrder .. =>
    [result "contract-effective-on-approval"
      "Die nachträgliche erforderliche Zustimmung trägt die Wirksamkeit des Vertrags im geprüften Zustimmungsumfang."
      src live r.event.time,
     result "approval-ordinarily-retroacts-to-conclusion"
      "Die nachträgliche Genehmigung wirkt unter der geprüften allgemeinen Rückwirkungsregel auf den Vertragsabschluss zurück."
      (retroactiveApproval :: src) retro (some g.act.atTime)]

def ContractReview.procedureRules (g : ContractReview) (necessaryAtReceipt : Guard)
    (resolutions : List Resolution) : List (Branch String) :=
  let asOf := g.regime.marriage.asOf
  let active := g.demandApplicable necessaryAtReceipt asOf
  let demandAt := match g.demand with | .recorded d => some d.notice.stamp.time | _ => none
  let expiredTime := match g.demand with | .recorded d => d.firstMomentAfterTwoWeeks | _ => none
  let mustAddressThird := emit "request-changes-addressee-of-approval" g.act.id
    "Nach dieser Aufforderung ist die Erklärung über die Genehmigung dem Dritten gegenüber abzugeben."
    (g.ordinarySources changedAddresseeSource) (.all [g.initial,active]) demandAt
  let period := emit "approval-after-request-subject-to-two-week-limit" g.act.id
    "Seit Empfang der wirksamen Aufforderung läuft die gesetzliche Zweiwochenfrist zur Genehmigung."
    (g.ordinarySources twoWeeksSource) (.all [g.initial,active]) demandAt
  let deemed := g.deemedRefusedUnder necessaryAtReceipt resolutions
  let expired := emit "unanswered-request-deemed-refused" g.act.id
    "Mangels fristgerechter Genehmigung gilt diese als verweigert."
    [silenceSource,refusalSource] deemed expiredTime
  let invalidated := resolutions.filterMap fun r =>
    match r.event with
    | .spouseDecision _ n =>
      some (emit ("earlier-spouse-decision-invalidated-" ++ n.id) g.act.id
        "Die wirksame Aufforderung lässt die zuvor dem Ehegatten gegenüber abgegebene Erklärung unwirksam werden."
        [earlierDecisionSource] (.all [r.enabled,g.invalidatedByRequest necessaryAtReceipt r.event asOf]) demandAt)
    | _ => none
  let court := resolutions.filterMap fun r =>
    match r.event with
    | .announcedCourtOrder a =>
      some (emit ("court-order-timely-announced-" ++ a.notice.id) g.act.id
        "Der Ersetzungsbeschluss wurde dem Dritten innerhalb der Zweiwochenfrist mitgeteilt."
        [courtNoticeSource] (g.live necessaryAtReceipt r asOf) (some a.notice.stamp.time))
    | _ => none
  let courtLate := g.scopedEvents.filterMap fun e =>
    match e with
    | .announcedCourtOrder a =>
      some (emit ("court-order-not-announced-in-time-" ++ a.order.order) g.act.id
        "Der erforderliche Ersetzungsbeschluss wurde dem Dritten nicht fristgerecht mitgeteilt. Die Genehmigung gilt als verweigert."
        [noCourtNoticeSource,refusalSource]
        (.all [deemed,a.bound g.act g.regime asOf,g.eventIdentity e asOf,
          g.demandExpired necessaryAtReceipt a.notice.stamp.time]) expiredTime)
    | .courtOrder a =>
      some (emit ("court-order-not-announced-" ++ a.order) g.act.id
        "Ein zugeordneter Ersetzungsbeschluss liegt vor. Mangels fristgerechter Mitteilung gilt die Genehmigung als verweigert."
        [noCourtNoticeSource,refusalSource] (.all [deemed,a.binds g.act g.regime asOf]) expiredTime)
    | _ => none
  let ineffective := emit "contract-ineffective-after-deemed-refusal" g.act.id
    "Der Vertrag ist nach dem Eintritt der gesetzlichen Verweigerungsfiktion unwirksam."
    [refusalSource,silenceSource] deemed expiredTime
  [mustAddressThird,period,expired,ineffective] ++ invalidated ++ court ++ courtLate

def ContractReview.withdrawalFacts (g : ContractReview) (necessaryAtReceipt : Guard)
    (resolutions : List Resolution) : List (Branch String) :=
  let time := g.regime.marriage.asOf
  let beforeDecision := [g.initial,.deny (g.demandExpired necessaryAtReceipt time),
    g.noResolutionThrough necessaryAtReceipt resolutions time]
  match g.withdrawalReview with
  | none => [emit "future-withdrawal-with-knowledge-open" g.act.id
    "Die Befugnis zum Widerruf bis zur Genehmigung hängt von der noch offenen Kenntnisprüfung ab."
    [withdrawalSource] (.all (beforeDecision ++ [gap withdrawalSource "Kenntnis und Erklärungsinhalt beim Vertragsschluss sind geklärt"]))
    (some time)]
  | some k =>
    [emit "third-party-may-withdraw-before-approval" g.act.id
      "Vor einer wirksamen Genehmigung oder einem sonstigen Endereignis des Vertrags kann der Dritte den Vertrag widerrufen."
      (g.ordinarySources withdrawalSource) (.all (beforeDecision ++ [k.permits g.act])) (some time),
     emit "known-marriage-with-false-consent-assertion-leaves-withdrawal-possible" g.act.id
      "Trotz Kenntnis der Ehe lässt die wahrheitswidrige Einwilligungsbehauptung den Widerruf zu, wenn der Dritte das Fehlen der Einwilligung nicht kannte."
      [knownMarriageSource] (.all (beforeDecision ++
        [k.scope g.act knownMarriageSource,k.knowsMarriage,k.falseAssertion,.deny k.knowsMissing])) (some time),
     emit "known-missing-spousal-consent-bars-counterparty-withdrawal" g.act.id
      "Bei Kenntnis der Ehe und der fehlenden Einwilligung scheidet der gesetzliche Widerruf dieses Dritten aus."
      [knownAbsenceSource] (.all (beforeDecision ++
        [k.scope g.act knownAbsenceSource,k.knowsMarriage,k.knowsMissing])) (some time)]

def ContractReview.rules (g : ContractReview) : List (Branch String) :=
  let necessary := g.necessaryAtReceipt
  let results := g.replayUnder necessary
  let atTime := g.regime.marriage.asOf
  let waiting := emit "contract-awaits-effective-approval" g.act.id
    "Für die Zustimmungsvoraussetzung dieses Vertrags steht eine wirksame Genehmigung noch aus."
    (g.ordinarySources approvalSource) (.all [g.initial,
      g.noResolutionThrough necessary results atTime,.deny (g.demandExpired necessary atTime)]) (some atTime)
  waiting :: (g.withdrawalFacts necessary results ++ g.procedureRules necessary results ++ results.flatMap (g.approvalRules necessary))

end GermanLegalLean.BGB.MaritalPropertyApproval
