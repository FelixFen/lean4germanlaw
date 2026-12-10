import GermanLegalLean.Statutes.BGB.PartnershipLiquidatorAuthority

namespace GermanLegalLean.BGB.PartnershipLiquidationOperations

open PartnershipFormationAndSeat (Company Ref RegisterReview distinctPeople followsOrSameEvent)
open PartnershipDissolutionGrounds (GroundKey)
open PartnershipLiquidationBasis (WindingUp ChapterReview EstateAuthority)
open PartnershipLiquidatorsCourt (Participant)
open PartnershipLiquidatorAuthority (ActingRoster)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev instructionSource := "bgb.736d.1.1.liquidators-follow-lawful-instructions-of-involved-parties"
abbrev majorityInstructionSource := "bgb.736d.1.2.majority-instructions-also-require-consent-of-protected-participants"
abbrev finishTransactionsSource := "bgb.736d.2.1.wind-up-ongoing-business"
abbrev collectClaimsSource := "bgb.736d.2.1.collect-the-companys-claims"
abbrev realizeOtherAssetsSource := "bgb.736d.2.1.convert-remaining-assets-into-money"
abbrev newBusinessSource := "bgb.736d.2.2.new-transactions-allowed-to-wind-up-existing-business"
abbrev signatureSource := "bgb.736d.3.1.registered-partnerships-liquidators-use-a-liquidation-suffix"

structure SettlementStage where
  company : Ref
  trigger : Occurrence
  evaluated : Tick
  deriving Repr

def SettlementStage.ofLiquidation (w : WindingUp) (c : Company) : SettlementStage :=
  ⟨c.formation.ref,w.phase.trigger c,w.phase.asOf⟩

def SettlementStage.matches (s : SettlementStage) (c : Company) (event : Occurrence) (time : Tick) : Bool :=
  s.company == c.formation.ref && s.trigger.name == event.name && s.trigger.atTime == event.atTime && s.evaluated == time

structure ApprovalPosition where
  company : Ref
  dissolution : GroundKey
  resolution : String
  participant : Participant
  person : String
  assent : Datum (Option Occurrence)
  requiredFromThisPartyForThisDecision : Evidence := .unknown
  legallyEffectiveConsentForThisResolution : Evidence := .unknown
  validAtSharedMarker : Evidence := .unknown
  representationEffectiveAtSharedMarker : Evidence := .unknown
  authorityAtConsent : Datum EstateAuthority := .unknown
  deriving Repr

def ApprovalPosition.isProtectedRole (a : ApprovalPosition) : Guard :=
  match a.participant with
  | .administrator _ _ | .terminatingCreditor _ => .top
  | .unknown => gap majorityInstructionSource "Es ist zu klären, ob ein konkret geschützter Insolvenzverwalter oder Privatgläubiger beteiligt ist"
  | .disputed => fact majorityInstructionSource "Ein nach § 736a Abs. 2 Nr. 2 oder Nr. 4 gesondert zustimmungsberechtigter Beteiligter ist streitig" .disputed
  | _ => .check "Gesonderte Zustimmung im Mehrheitsweg erfasst die gesetzlich genannten besonderen Beteiligten" false

def ApprovalPosition.mayConsentWhenActing (a : ApprovalPosition) (c : Company) (consent : Occurrence) : Guard :=
  match a.participant with
  | .administrator _ atResolution =>
    a.authorityAtConsent.checked "Verwalterbefugnis genau bei der tatsächlich rechtlich wirksamen Zustimmung" [majorityInstructionSource] fun authority =>
      if authority.member != atResolution.member || authority.proceeding != atResolution.proceeding ||
          authority.authorityHolder != a.person || authority.company != c.formation.ref || authority.control != .administrator then
        gap majorityInstructionSource "Die Befugnis zur Zustimmung muss demselben Verwalter und demselben Mitgliedsinsolvenzverfahren zugeordnet sein"
      else .all [authority.operatesAt c consent majorityInstructionSource,
        chronology majorityInstructionSource [atResolution.opened,atResolution.empowered,authority.opened,authority.empowered,consent]]
  | _ => .top

def ApprovalPosition.approves (a : ApprovalPosition) (c : Company) (w : WindingUp) (id : String) (decision : Occurrence) : Guard :=
  if a.company != c.formation.ref || a.resolution != id || a.dissolution != w.phase.key then
    gap majorityInstructionSource "Der gesonderte Beteiligtenbefund muss genau zur Liquidation und Mehrheitsweisung gehören"
  else .all [
    a.isProtectedRole,
    a.participant.qualified c w a.person decision a.representationEffectiveAtSharedMarker,
    fact majorityInstructionSource "Die konkret zugeordnete Person ist bei dieser Weisungsentscheidung gesondert zustimmungsberechtigt"
      a.requiredFromThisPartyForThisDecision,
    a.assent.checked "Wirksame Zustimmung genau dieses zustimmungsberechtigten Beteiligten zu dieser Weisung" [majorityInstructionSource] fun
      | none => .deny (fact majorityInstructionSource "Die eindeutig zugeordnete vollständige Akte schließt diese Zustimmung aus" .yes)
      | some consent => .all [
        .check "Zustimmung und beteiligte Person sind konkret bestimmt" (!consent.name.isEmpty && !a.person.isEmpty),
        consent.observed w.phase.asOf "Rechtlich maßgebliche Zustimmung liegt im geprüften Zeitpunkt vor" [majorityInstructionSource],
        a.mayConsentWhenActing c consent,
        chronology majorityInstructionSource [w.phase.trigger c,decision,consent],
        (if consent.atTime == w.phase.asOf then fact majorityInstructionSource
          "Zustimmung war bei gleicher Zeitmarke bereits für die geprüfte Weisung wirksam" a.validAtSharedMarker else .top),
        fact majorityInstructionSource "Die nachgewiesene Zustimmung deckt genau diese Weisung und Entscheidung" a.legallyEffectiveConsentForThisResolution]]

inductive InstructionVote where
  | unanimous (bindingUnanimousDecision : Evidence)
  | majority (specialMajorityProvidedByTheAgreements : Evidence) (requiredMajorityAchieved : Evidence)
      (additional : List ApprovalPosition) (protectedParticipantFileComplete : Evidence)
  | unknown | disputed
  deriving Repr

structure Instruction where
  dissolution : GroundKey
  id : String
  subject : String
  decided : Occurrence
  addressedLiquidator : String
  reached : Occurrence
  adoption : InstructionVote
  concernsManagementOfThisLiquidation : Evidence := .unknown
  decisionBeforeDeliveryAtSharedMarker : Evidence := .unknown
  decisionAfterDissolutionAtSharedMarker : Evidence := .unknown
  legallyBindingOnThisLiquidatorAtEvaluation : Evidence := .unknown
  deriving Repr

def Instruction.consensus (a : Instruction) (c : Company) (w : WindingUp) : Guard :=
  match a.adoption with
  | .unanimous ok => fact instructionSource "Die tatsächlich zuständigen Beteiligten haben diese Liquidationsweisung gemeinsam wirksam beschlossen" ok
  | .majority terms reached extras complete =>
    let observed := extras.filterMap fun e =>
      if e.company == c.formation.ref && e.dissolution == w.phase.key && e.resolution == a.id then
        match e.assent with | .found (some x) => some x | _ => none
      else none
    let dates := chronology majorityInstructionSource (w.phase.trigger c :: a.decided :: observed)
    if !dates.established then dates
    else .all [
      fact majorityInstructionSource "Der Gesellschaftsvertrag lässt für genau diese Weisung die maßgebliche Mehrheitsentscheidung zu" terms,
      fact majorityInstructionSource "Die konkret erforderliche Mehrheit hat dieser Weisung zugestimmt" reached,
      (if complete == .no then gap majorityInstructionSource "Die Liste gesondert zustimmungsberechtigter Beteiligter ist unvollständig"
        else fact majorityInstructionSource "Alle gesondert zustimmungsberechtigten Personen sind für diese Entscheidung konkret berücksichtigt" complete),
      .all (extras.map (fun e => e.approves c w a.id a.decided))]
  | .unknown => gap instructionSource "Ein wirksamer Weisungsbeschluss mit Zustimmung des jeweils erforderlichen Kreises ist nicht festgestellt"
  | .disputed => fact instructionSource "Die erforderliche Beschlussfassung ist streitig" .disputed

def Instruction.mustFollow (a : Instruction) (c : Company) (w : WindingUp) (roster : ActingRoster) (rules : ChapterReview) : Guard := .all [
  rules.statutoryFor c w .instructions,roster.covered c w.phase w.phase.asOf instructionSource,
  .check "Der Liquidator, die Weisung und der konkret betroffene Gegenstand sind eindeutig zugeordnet"
    (a.dissolution == w.phase.key && !a.id.isEmpty && !a.subject.isEmpty && !a.decided.name.isEmpty &&
      roster.actors.contains a.addressedLiquidator),
  a.decided.observed w.phase.asOf "Der bezeichnete Weisungsbeschluss wurde tatsächlich gefasst" [instructionSource],
  chronology instructionSource [c.formation.founded,w.phase.trigger c,a.decided],
  followsOrSameEvent instructionSource "Beschluss ist in der rechtlich maßgeblichen Liquidationsphase gefasst"
    (w.phase.trigger c) a.decided a.decisionAfterDissolutionAtSharedMarker,
  fact instructionSource "Die konkret angeordnete Maßnahme betrifft die Geschäftsführung dieser Liquidation"
    a.concernsManagementOfThisLiquidation,
  fact instructionSource "Die konkret beschlossene Weisung bindet diesen Liquidator im beurteilten Zeitpunkt rechtlich"
    a.legallyBindingOnThisLiquidatorAtEvaluation,
  a.consensus c w]

def Instruction.wasCommunicated (a : Instruction) (c : Company) (w : WindingUp) (roster : ActingRoster) (rules : ChapterReview) : Guard := .all [
  a.mustFollow c w roster rules,
  .check "Die Mitteilung der bezeichneten Weisung ist einzeln identifiziert" !a.reached.name.isEmpty,
  a.reached.observed w.phase.asOf "Die konkrete Weisung ist dem bezeichneten Liquidator zugegangen" [instructionSource],
  chronology instructionSource [c.formation.founded,w.phase.trigger c,a.decided,a.reached],
  ordered instructionSource "Zugang dieser Weisung folgt ihrem wirksamen Beschluss" a.decided a.reached a.decisionBeforeDeliveryAtSharedMarker]

inductive TaskKind where | endPendingBusiness | collectReceivable | sellRemainingAsset
  deriving BEq, Repr

def TaskKind.source : TaskKind → String
  | .endPendingBusiness => finishTransactionsSource
  | .collectReceivable => collectClaimsSource
  | .sellRemainingAsset => realizeOtherAssetsSource

structure PendingTask where
  stage : SettlementStage
  id : String
  matter : String
  kind : TaskKind
  triggered : Occurrence
  actualPredicatesOfTask : Evidence := .unknown
  thisPositionHasLegallyAssignedSettlementRole : Evidence := .unknown
  deriving Repr

def PendingTask.recognizedAt (a : PendingTask) (c : Company) (start : Occurrence) (atTime : Tick) : Guard :=
  let s := a.kind.source
  .all [
    .check "Aufgabe, Abwicklungsphase und konkreter Gegenstand sind genau bezeichnet"
      (a.stage.matches c start atTime && !a.id.isEmpty && !a.matter.isEmpty && !a.triggered.name.isEmpty && atTime ≤ c.formation.asOf),
    a.triggered.observed atTime "Individuell abgegrenzter Sachverhalt für die Abwicklungsaufgabe ist tatsächlich belegt" [s],
    chronology s [c.formation.founded,start,a.triggered],
    fact s (match a.kind with
      | .endPendingBusiness => "Die abzuwickelnde konkrete Geschäftstätigkeit läuft noch"
      | .collectReceivable => "Die genau bezeichnete Forderung ist rechtlich beitreibbar und besteht noch"
      | .sellRemainingAsset => "Die konkret bezeichnete andere Vermögensposition steht noch zur Geldverwertung an")
        a.actualPredicatesOfTask,
    fact s "Die konkrete Aufgabe gehört genau zu der rechtlich abgegrenzten Abwicklung" a.thisPositionHasLegallyAssignedSettlementRole]

def PendingTask.owed (a : PendingTask) (c : Company) (w : WindingUp) (office : ActingRoster) (r : ChapterReview) : Guard := .all [
  r.statutoryFor c w .operationalDuties,office.covered c w.phase w.phase.asOf a.kind.source,a.recognizedAt c (w.phase.trigger c) w.phase.asOf]

structure LinkedNewBusiness where
  stage : SettlementStage
  linkedTask : String
  newBusiness : String
  actualProposedAction : Occurrence
  preciselyServesEndingThisBusiness : Evidence := .unknown
  actionAfterStartAtSharedMarker : Evidence := .unknown
  deriving Repr

def LinkedNewBusiness.qualifies (a : LinkedNewBusiness) (task : PendingTask) (c : Company) (start : Occurrence) (atTime : Tick) : Guard := .all [
  task.recognizedAt c start atTime,
  .check "Das neue Geschäft ist gerade dem bezeichneten laufenden Altgeschäft zur Abwicklung zugeordnet"
    (a.stage.matches c start atTime && a.linkedTask == task.id && task.kind == .endPendingBusiness && !a.newBusiness.isEmpty &&
      a.newBusiness != task.matter && !a.actualProposedAction.name.isEmpty),
  a.actualProposedAction.observed atTime "Der konkrete neue Geschäftsvorgang ist tatsächlich zur Abwicklung vorgesehen oder vorgenommen" [newBusinessSource],
  chronology newBusinessSource [c.formation.founded,start,task.triggered,a.actualProposedAction],
  followsOrSameEvent newBusinessSource "Das als Abwicklungshilfe qualifizierte Geschäft gehört zeitlich zu dieser Abwicklung"
    start a.actualProposedAction a.actionAfterStartAtSharedMarker,
  fact newBusinessSource "Das konkrete neue Geschäft dient gerade der Beendigung dieses bestehenden laufenden Geschäfts"
    a.preciselyServesEndingThisBusiness]

def LinkedNewBusiness.allowed (a : LinkedNewBusiness) (task : PendingTask) (c : Company) (w : WindingUp)
    (office : ActingRoster) (r : ChapterReview) : Guard := .all [r.statutoryFor c w .operationalDuties,
  office.covered c w.phase w.phase.asOf newBusinessSource,a.qualifies task c (w.phase.trigger c) w.phase.asOf]

structure Signature where
  dissolution : GroundKey
  person : String
  signed : Occurrence
  registration : RegisterReview
  actuallySignedInCompanyName : Evidence := .unknown
  actualSuffix : Datum (Option String)
  suffixLegallyIndicatesLiquidation : Evidence := .unknown
  deriving Repr

def Signature.mustMark (r : Signature) (c : Company) (w : WindingUp) (office : ActingRoster) : Guard := .all [
  w.ordinaryLiquidation c,office.covered c w.phase w.phase.asOf signatureSource,
  r.registration.activeAt c.formation .society r.signed.atTime signatureSource,
  .check "Konkrete Zeichnung fällt in die zugeordnete Liquidatorenstellung bei der registrierten Gesellschaft"
    (r.dissolution == w.phase.key && r.signed.atTime == w.phase.asOf && !r.signed.name.isEmpty && office.actors.contains r.person),
  r.signed.observed w.phase.asOf "Der konkret erfasste Liquidator hat tatsächlich für diese Gesellschaft gezeichnet" [signatureSource],
  chronology signatureSource ([w.phase.trigger c,r.signed] ++
    (match r.registration with | .entered e => if e.ref == c.formation.ref && e.register == .society then [e.entered] else [] | _ => [])),
  fact signatureSource "Die tatsächlich geleistete Unterschrift ist für diese Gesellschaft unter ihrem Namen abgegeben"
    r.actuallySignedInCompanyName]

def Signature.marksLiquidation (r : Signature) (c : Company) (w : WindingUp) (office : ActingRoster) : Guard := .all [
  r.mustMark c w office,
  r.actualSuffix.checked "Tatsächlich beigefügter Unterzeichnungszusatz zum Namen der Gesellschaft" [signatureSource] fun
    | none => .bottom
    | some text => .all [.check "Beigefügter Zusatz ist tatsächlich bestimmt" !text.isEmpty,
      fact signatureSource "Gerade der beigefügte Zusatz weist rechtlich auf die Liquidation hin" r.suffixLegallyIndicatesLiquidation]]

end GermanLegalLean.BGB.PartnershipLiquidationOperations
