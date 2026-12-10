import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.PerformanceStandards
import GermanLegalLean.Statutes.BGB.AdditionalFormation

namespace GermanLegalLean.BGB.MandatePerformance

open PerformanceBreach (Occurrence Record)

abbrev acceptanceSource := "bgb.662.1.accepted-gratuitous-mandate-binds-agent"
abbrev publicRejectionSource := "bgb.663.1.prompt-rejection-after-public-appointment-or-offer"
abbrev privateRejectionSource := "bgb.663.2.prompt-rejection-after-personal-offer"
abbrev delegationSource := "bgb.664.1.1.residual-doubt-bars-delegating-performance"
abbrev choiceFaultSource := "bgb.664.1.2.authorized-delegation-limits-responsibility-to-transfer-fault"
abbrev assistantSource := "bgb.664.1.3.assistant-fault-under-section-278"
abbrev assignmentSource := "bgb.664.2.1.residual-doubt-bars-transfer-of-performance-claim"
abbrev deviationSource := "bgb.665.1.deviation-when-informed-approval-may-be-expected"
abbrev noticeSource := "bgb.665.2.notify-before-deviation-and-await-decision-unless-delay-dangerous"
abbrev updateSource := "bgb.666.1.required-notifications"
abbrev statusSource := "bgb.666.1.information-about-progress-on-request"
abbrev accountSource := "bgb.666.1.accounting-after-execution"
abbrev entrustedSource := "bgb.667.1.surrender-what-was-received-for-execution"
abbrev acquiredSource := "bgb.667.1.surrender-what-was-obtained-from-management"

def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]

def gap (source label : String) : Guard := fact source label .unknown

structure Ref where
  id : String
  principal : String
  agent : String
  business : String
  deriving BEq, Repr

def Ref.identified (ref : Ref) : Guard :=
  .check "Auftrag, Geschäft und unterschiedliche Beteiligte sind bezeichnet"
    (!ref.id.isEmpty && !ref.principal.isEmpty && !ref.agent.isEmpty && !ref.business.isEmpty &&
      ref.principal != ref.agent)

structure Point where
  ref : Ref
  event : Occurrence
  deriving Repr

def Point.bound (p : Point) (ref : Ref) (asOf : Tick) (source label : String) : Guard := .all [
  .check "Der belegte Vorgang gehört genau zu diesem Auftrag" (p.ref == ref && !p.event.name.isEmpty),
  p.event.observed asOf label [source]]

def distinctEvents (left right : Occurrence) (source : String) : Guard :=
  if left.name != right.name then .top
  else fact source s!"Dieselbe Ereigniskennung {left.name} bezeichnet zwei getrennt zu belegende Vorgänge"
    .disputed

structure Message where
  point : Point
  sender : String
  recipient : String
  relatesTo : String
  contentEstablished : Evidence := .unknown
  deriving Repr

def Message.bound (m : Message) (ref : Ref) (asOf : Tick) (sender recipient topic source label : String) :
    Guard := .all [
  m.point.bound ref asOf source label,
  .check "Absender, Empfänger und Vorgangsbezug stimmen überein"
    (!topic.isEmpty && m.sender == sender && m.recipient == recipient && m.relatesTo == topic),
  fact source label m.contentEstablished]

structure Offer where
  ref : Ref
  asOf : Tick
  request : Message
  requestIsBindingOffer : Evidence := .unknown
  forPrincipal : Evidence := .unknown
  gratuitous : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def Offer.scope (o : Offer) (source : String) : Guard := .all [
  o.ref.identified,
  o.request.bound o.ref o.asOf o.ref.principal o.ref.agent o.ref.business source
    "Bezeichnetes Auftragsangebot ist dem Beauftragten zugegangen",
  fact source "Die bezeichnete Erklärung ist als wirksames Auftragsangebot beurteilt" o.requestIsBindingOffer,
  fact source "Das übertragene Geschäft soll für diesen Auftraggeber besorgt werden" o.forPrincipal,
  fact source "Die Geschäftsbesorgung soll unentgeltlich erfolgen" o.gratuitous,
  fact source "Die gepinnte Normfassung gilt für den Vorgang" o.pinnedLawApplies]

inductive AcceptanceRoute where
  | declarationToPrincipal
  | withoutDeclaration (notExpectedByUsage waivedByOfferor : Evidence) (expiry : AdditionalFormation.Offer.Expiry)
  deriving Repr

structure Mandate where
  offer : Offer
  acceptance : Message
  effectiveAcceptanceOfThisOffer : Evidence := .unknown
  route : AcceptanceRoute := .declarationToPrincipal
  deriving Repr

def Mandate.ref (m : Mandate) : Ref := m.offer.ref

def Mandate.asOf (m : Mandate) : Tick := m.offer.asOf

def Mandate.acceptancePath (m : Mandate) (source : String) : Guard :=
  let application := m.offer.request.point.event
  let response := m.acceptance.point.event
  match m.route with
  | .declarationToPrincipal =>
    m.acceptance.bound m.ref m.asOf m.ref.agent m.ref.principal application.name source
      "Die Annahmeerklärung für genau dieses Angebot ist dem Auftraggeber zugegangen"
  | .withoutDeclaration usage waiver expiry =>
    let facts : AdditionalFormation.Offer.Facts := {
      context := ⟨m.ref.id,"Annahme ohne Erklärung gegenüber dem Auftraggeber",m.ref.business,m.asOf,m.offer.pinnedLawApplies⟩,
      mode := .withoutNotice,offerId := application.name,offerMadeAt := application.atTime,
      operativeOfferAt := application.atTime,operativeOffer := m.offer.requestIsBindingOffer,
      acceptanceNoticeWaived := waiver,acceptanceNoticeNotExpected := usage,offerExpiry := expiry }
    let matchesOffer := m.acceptance.sender == m.ref.agent && m.acceptance.relatesTo == application.name
    .all [m.acceptance.point.bound m.ref m.asOf source "Annahmehandlung des Beauftragten ist belegt",
      .check "Person und konkretes Angebot entsprechen der Annahmehandlung" matchesOffer,
      fact source "Die tatsächliche Handlung bringt die Annahme dieses Auftrags zum Ausdruck" m.acceptance.contentEstablished,
      facts.expiryTest "Annahmehandlung liegt vor Erlöschen des konkreten Angebots" (response.atTime < ·)]

def Mandate.formed (m : Mandate) (source : String := acceptanceSource) : Guard := .all [
  m.offer.scope source,
  m.acceptancePath source,
  distinctEvents m.offer.request.point.event m.acceptance.point.event source,
  .check "Annahme liegt nicht vor dem Angebot"
    (m.offer.request.point.event.atTime ≤ m.acceptance.point.event.atTime),
  fact source "Die sonstigen Voraussetzungen der Annahme gerade dieses Angebots sind geklärt" m.effectiveAcceptanceOfThisOffer]

def Mandate.dutyArises (m : Mandate) : Guard := m.formed

/-- A subsequent duty may survive termination; its continuation must be checked for that question. -/
def Mandate.scopedAt (m : Mandate) (atTime : Tick) (source : String) : Guard := .all [
  m.formed source,
  .check "Der Prüfzeitpunkt liegt seit der wirksamen Annahme und bis zum Bezugspunkt"
    (m.acceptance.point.event.atTime ≤ atTime && atTime ≤ m.asOf)]

structure CoveredService where
  id : String
  ref : Ref
  offeredServiceCoversBusiness : Evidence := .unknown
  publicAppointment : Evidence := .unknown
  publicOffer : Evidence := .unknown
  personallyOfferedToPrincipal : Evidence := .unknown
  deriving Repr

structure NonAcceptance where
  offer : Offer
  coverage : CoveredService
  settledAt : Occurrence
  definitiveNonAcceptance : Evidence := .unknown
  indication : Record Message := {}
  immediateWithoutCulpableDelay : Evidence := .unknown
  deriving Repr

def NonAcceptance.scope (n : NonAcceptance) (source : String) : Guard := .all [
  n.offer.scope source,
  .check "Bestellung oder Erbieten betrifft dieselbe Person und das bezeichnete Geschäft"
    (n.coverage.ref == n.offer.ref && !n.coverage.id.isEmpty && !n.settledAt.name.isEmpty),
  fact source "Bestellung oder Erbieten umfasst dieses Geschäft" n.coverage.offeredServiceCoversBusiness,
  n.settledAt.observed n.offer.asOf "Rechtlich beurteilte Nichtannahme" [source],
  .check "Die Nichtannahme folgt auf das konkrete Angebot"
    (n.offer.request.point.event.atTime ≤ n.settledAt.atTime),
  fact source "Die Nichtannahme ist festgestellt" n.definitiveNonAcceptance]

def NonAcceptance.publicDuty (n : NonAcceptance) : Guard := .all [
  n.scope publicRejectionSource,
  .any [fact publicRejectionSource "Für solche Geschäfte öffentlich bestellt" n.coverage.publicAppointment,
    fact publicRejectionSource "Zur Besorgung solcher Geschäfte öffentlich erboten" n.coverage.publicOffer]]

def NonAcceptance.privateDuty (n : NonAcceptance) : Guard := .all [
  n.scope privateRejectionSource,
  fact privateRejectionSource "Der Anbietende hat sich gerade gegenüber diesem Auftraggeber erboten"
    n.coverage.personallyOfferedToPrincipal]

def NonAcceptance.indicatedPromptly (n : NonAcceptance) : Guard :=
  let ref := n.offer.ref
  .all [.any [n.publicDuty,n.privateDuty],
    n.indication.guard "Unverzügliche Anzeige dieser Ablehnung" [publicRejectionSource,privateRejectionSource] fun i =>
      .all [i.bound ref n.offer.asOf ref.agent ref.principal n.settledAt.name publicRejectionSource
          "Die Ablehnung ist dem Auftraggeber für genau diesen Vorgang angezeigt",
        .check "Anzeige liegt nicht vor der Nichtannahme" (n.settledAt.atTime ≤ i.point.event.atTime),
        fact publicRejectionSource "Anzeige geschah ohne schuldhaftes Zögern"
          n.immediateWithoutCulpableDelay]]

inductive TransferFinding where
  | permissionEstablished | barEstablished | doubtAfterInterpretation | unknown | disputed
  deriving Repr

def TransferFinding.allows (finding : TransferFinding) (source : String) : Guard :=
  match finding with
  | .permissionEstablished => fact source "Übertragung ist rechtlich gestattet" .yes
  | .barEstablished | .doubtAfterInterpretation => fact source "Übertragung ist rechtlich gestattet" .no
  | .unknown => gap source "Ob Übertragung gestattet ist, bleibt zu prüfen"
  | .disputed => fact source "Gestattung der Übertragung ist streitig" .disputed

def TransferFinding.residualDoubt (finding : TransferFinding) (source : String) : Guard :=
  match finding with
  | .doubtAfterInterpretation => fact source "Nach aktenbezogener Auslegung verbleibt der gesetzliche Zweifelsfall" .yes
  | .permissionEstablished | .barEstablished => fact source "Nach aktenbezogener Auslegung verbleibt der gesetzliche Zweifelsfall" .no
  | .unknown => gap source "Auslegung der Abrede über Übertragbarkeit steht aus"
  | .disputed => fact source "Auslegungsbefund zur Übertragbarkeit ist streitig" .disputed

inductive Role where
  | takesOverExecution | assistsAgent | unknown | disputed
  deriving Repr

structure ThirdPerson where
  ref : Ref
  person : String
  act : String
  reviewedAt : Tick
  role : Role
  transferFinding : TransferFinding := .unknown
  dutyRelevantAtReview : Evidence := .unknown
  transferOccurred : Evidence := .unknown
  ownFaultInThisTransfer : Evidence := .unknown
  assistanceActuallyUsed : Evidence := .unknown
  actualFaultAttributableAsOwnUnder278 : Evidence := .unknown
  deriving Repr

def ThirdPerson.scope (a : ThirdPerson) (m : Mandate) (source : String) : Guard := .all [
  m.scopedAt a.reviewedAt source,
  .check "Die bezeichnete dritte Person und ihre Tätigkeit sind diesem Auftrag zugeordnet"
    (a.ref == m.ref && !a.person.isEmpty && !a.act.isEmpty &&
      a.person != m.ref.agent && a.person != m.ref.principal),
  fact source "Die Ausführungspflicht ist für diese Tätigkeit im Prüfzeitpunkt maßgeblich"
    a.dutyRelevantAtReview]

def ThirdPerson.asRole (a : ThirdPerson) (assistance : Bool) (source : String) : Guard :=
  fact source (if assistance then "Person wirkt bei der Ausführung als Gehilfe mit"
    else "Person übernimmt die Ausführung anstelle des Beauftragten") (match a.role with
    | .takesOverExecution => if assistance then .no else .yes
    | .assistsAgent => if assistance then .yes else .no
    | .unknown => .unknown
    | .disputed => .disputed)

def ThirdPerson.personalByDefault (a : ThirdPerson) (m : Mandate) : Guard := .all [
  a.scope m delegationSource,a.asRole false delegationSource,a.transferFinding.residualDoubt delegationSource]

def ThirdPerson.authorizedTransfer (a : ThirdPerson) (m : Mandate) : Guard := .all [
  a.scope m choiceFaultSource,a.asRole false choiceFaultSource,a.transferFinding.allows choiceFaultSource,
  fact choiceFaultSource "Die bezeichnete gestattete Übertragung ist tatsächlich erfolgt" a.transferOccurred]

def ThirdPerson.answersForTransferFault (a : ThirdPerson) (m : Mandate) : Guard := .all [
  a.authorizedTransfer m,
  fact choiceFaultSource "Dem Beauftragten fällt gerade bei dieser Übertragung eigenes Verschulden zur Last"
    a.ownFaultInThisTransfer]

def ThirdPerson.answersForAssistant (a : ThirdPerson) (m : Mandate) : Guard :=
  let responsibility : PerformanceStandards.ResponsibilityFacts := {
    debtor := m.ref.agent, obligationEstablished := .yes,
    otherConduct := some ⟨a.person,.usedForPerformance,.yes,a.actualFaultAttributableAsOwnUnder278⟩ }
  let attribution := (PerformanceStandards.responsibilityRules responsibility).find?
    (fun b => b.id == "attribution-of-fault-of-others")
  .all [a.scope m assistantSource,a.asRole true assistantSource,
    fact assistantSource "Der Gehilfe wurde für genau diese Verbindlichkeit eingesetzt" a.assistanceActuallyUsed,
    attribution.map (·.guard) |>.getD (.fact "Zurechnungsprüfung nach § 278" .unknown [assistantSource])]

structure PerformanceClaim where
  ref : Ref
  claimId : String
  reviewedAt : Tick
  claimOfThisPrincipalForExecutionExists : Evidence := .unknown
  transferFinding : TransferFinding := .unknown
  deriving Repr

def PerformanceClaim.personalByDefault (p : PerformanceClaim) (m : Mandate) : Guard := .all [
  m.scopedAt p.reviewedAt assignmentSource,
  .check "Der bezeichnete Anspruch betrifft denselben Auftrag" (p.ref == m.ref && !p.claimId.isEmpty),
  fact assignmentSource "Ein Anspruch auf Ausführung dieses Auftrags steht dem Auftraggeber zu"
    p.claimOfThisPrincipalForExecutionExists,
  p.transferFinding.residualDoubt assignmentSource]

inductive DecisionContent where
  | approves | refuses | other | unknown | disputed
  deriving Repr

structure DirectionDecision where
  notification : Message
  content : DecisionContent := .unknown
  deriving Repr

def DirectionDecision.establishesDecision (a : DirectionDecision) (refusal : Bool) (source : String) : Guard :=
  fact source (if refusal then "Der Auftraggeber lehnt genau diese Abweichung ab"
    else "Die Antwort enthält eine Entscheidung für oder gegen genau diese Abweichung") (match a.content with
    | .approves => if refusal then .no else .yes
    | .refuses => .yes
    | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed)

structure DirectionReview where
  ref : Ref
  instruction : Message
  deviationId : String
  deviationAt : Tick
  expectsApprovalOfInformedPrincipal : Evidence := .unknown
  governingInstructionAtTime : Evidence := .unknown
  hazardIfDelayed : Evidence := .unknown
  notice : Record Message := {}
  decision : Record DirectionDecision := {}
  deriving Repr

def DirectionReview.scope (d : DirectionReview) (m : Mandate) (source : String) : Guard := .all [
  m.scopedAt d.deviationAt source,
  .check "Weisung und geprüfte Abweichung sind beim selben Auftrag bezeichnet"
    (d.ref == m.ref && !d.deviationId.isEmpty),
  d.instruction.bound m.ref d.deviationAt m.ref.principal m.ref.agent m.ref.business source
    "Diese Weisung des Auftraggebers gilt für das bezeichnete Geschäft",
  fact source "Die Weisung ist zur Zeit der konkreten Abweichung rechtlich maßgeblich"
    d.governingInstructionAtTime]

private def knownPrecedence (first second : Tick) (source label : String) : Guard :=
  if first == second then gap source (label ++ ". Die Reihenfolge bei gleicher Zeitmarke bleibt offen")
  else .check label (first < second)

def DirectionReview.knownRefusal (d : DirectionReview) (m : Mandate) : Guard :=
  d.decision.guard "Vor der Abweichung einschlägig bekannt gewordene Ablehnung" [deviationSource] fun a =>
    let answer := a.notification
    let direct := answer.bound m.ref m.asOf m.ref.principal m.ref.agent d.deviationId deviationSource
      "Die Entscheidung ging zu und bezieht sich unmittelbar auf diese Abweichung"
    let toNotice := d.notice.guard "Die Antwort ist einer einschlägigen Voranzeige zugeordnet" [deviationSource] fun n => .all [
      n.bound m.ref m.asOf m.ref.agent m.ref.principal d.deviationId deviationSource
        "Der Auftraggeber erhielt die Anzeige dieser Abweichung",
      answer.bound m.ref m.asOf m.ref.principal m.ref.agent n.point.event.name deviationSource
        "Die Entscheidung des Auftraggebers ging zur einschlägigen Voranzeige zu",
      distinctEvents n.point.event answer.point.event deviationSource,
      knownPrecedence n.point.event.atTime answer.point.event.atTime deviationSource
        "Die Antwort folgt der Voranzeige"]
    .all [.any [direct,toNotice],
      distinctEvents d.instruction.point.event answer.point.event deviationSource,
      knownPrecedence answer.point.event.atTime d.deviationAt deviationSource
        "Die Ablehnung wird dem Beauftragten vor der Abweichung bekannt",
      a.establishesDecision true deviationSource]

def DirectionReview.inferredApproval (d : DirectionReview) (m : Mandate) : Guard := .all [
  d.scope m deviationSource,
  fact deviationSource "Nach den konkreten Umständen durfte die Billigung des informierten Auftraggebers erwartet werden"
    d.expectsApprovalOfInformedPrincipal,
  .deny (d.knownRefusal m)]

def DirectionReview.noticeAndWaitingOwed (d : DirectionReview) (m : Mandate) : Guard := .all [
  d.scope m noticeSource,.deny (fact noticeSource "Mit dem Aufschub ist Gefahr verbunden" d.hazardIfDelayed)]

def DirectionReview.noticeAndWaitingSatisfied (d : DirectionReview) (m : Mandate) : Guard := .all [
  d.noticeAndWaitingOwed m,
  d.notice.guard "Vorausgegangene Anzeige" [noticeSource] fun n => .all [
    n.bound m.ref d.deviationAt m.ref.agent m.ref.principal d.deviationId noticeSource
      "Die bezeichnete Abweichung wurde dem Auftraggeber angezeigt",
      distinctEvents d.instruction.point.event n.point.event noticeSource,
      .check "Die Anzeige erfolgte nach oder bei der maßgeblichen Weisung"
        (d.instruction.point.event.atTime ≤ n.point.event.atTime),
      knownPrecedence n.point.event.atTime d.deviationAt noticeSource
        "Die Anzeige erfolgte vor der Abweichung",
    d.decision.guard "Abgewartete Entscheidung" [noticeSource] fun answer => .all [
        answer.notification.bound m.ref m.asOf m.ref.principal m.ref.agent n.point.event.name noticeSource
          "Die Entscheidung des Auftraggebers ist zur konkreten Anzeige zugegangen",
        distinctEvents n.point.event answer.notification.point.event noticeSource,
        distinctEvents d.instruction.point.event answer.notification.point.event noticeSource,
        knownPrecedence n.point.event.atTime answer.notification.point.event.atTime noticeSource
          "Die Entscheidung folgt der Anzeige",
        knownPrecedence answer.notification.point.event.atTime d.deviationAt noticeSource
          "Die Entscheidung wurde vor der Abweichung abgewartet",
        answer.establishesDecision false noticeSource]]]

inductive InformationGround where
  | necessaryUpdate (needed : Evidence)
  | progressRequest (received : Message)
  | executionCompleted (completion : Point)
  deriving Repr

def InformationGround.source : InformationGround → String
  | .necessaryUpdate _ => updateSource
  | .progressRequest _ => statusSource
  | .executionCompleted _ => accountSource

structure InformationReview where
  ref : Ref
  report : String
  ground : InformationGround
  dutyApplicableToQuestion : Evidence := .unknown
  supplied : Record Message := {}
  fulfilledContent : Evidence := .unknown
  deriving Repr

def InformationReview.owed (i : InformationReview) (m : Mandate) : Guard :=
  let source := i.ground.source
  .all [m.formed source,
    .check "Konkrete Nachricht, Auskunft oder Rechenschaft wird für denselben Auftrag geprüft"
      (i.ref == m.ref && !i.report.isEmpty),
    fact source "Die Informationspflicht ist in diesem Prüfzeitraum für diesen Vorgang einschlägig"
      i.dutyApplicableToQuestion,
    match i.ground with
    | .necessaryUpdate needed => fact source "Die bezeichnete Nachricht ist für dieses Geschäft erforderlich" needed
    | .progressRequest request => .all [
      request.bound m.ref m.asOf m.ref.principal m.ref.agent i.report source
        "Dieser Auftraggeber hat Auskunft über den Stand des Geschäfts verlangt",
      m.scopedAt request.point.event.atTime source]
    | .executionCompleted done => .all [
      done.bound m.ref m.asOf source "Das bezeichnete Geschäft wurde tatsächlich ausgeführt",
      m.scopedAt done.event.atTime source]]

def InformationReview.suppliedInFull (i : InformationReview) (m : Mandate) : Guard :=
  let source := i.ground.source
  .all [i.owed m,i.supplied.guard "Erfüllung der bezeichneten Informationspflicht" [source] fun delivered =>
    let trigger := match i.ground with
      | .necessaryUpdate _ => m.acceptance.point.event.atTime
      | .progressRequest request => request.point.event.atTime
      | .executionCompleted done => done.event.atTime
    .all [delivered.bound m.ref m.asOf m.ref.agent m.ref.principal i.report source
      "Mitteilung an den bezeichneten Auftraggeber ist belegt",
      match i.ground with
      | .necessaryUpdate _ => .top
      | .progressRequest request => distinctEvents request.point.event delivered.point.event source
      | .executionCompleted done => distinctEvents done.event delivered.point.event source,
      .check "Die Mitteilung gehört zur Zeit nach dem konkreten Auslöser" (trigger ≤ delivered.point.event.atTime),
      fact source "Die nachgewiesene Mitteilung erfüllt diese konkrete Pflicht inhaltlich vollständig" i.fulfilledContent]]

inductive ReceiptOrigin where
  | forExecution | fromManagement | unrelated | unknown | disputed
  deriving Repr

structure AssetReceipt where
  point : Point
  asset : String
  obtainedBy : String
  origin : ReceiptOrigin
  entrustedToMandateAfterEarlierReceipt : Evidence := .unknown
  deriving Repr

def AssetReceipt.obtained (a : AssetReceipt) (m : Mandate) (source : String) : Guard := .all [
  a.point.bound m.ref m.asOf source "Tatsächlicher Empfang oder Erwerb des Gegenstands ist belegt",
  m.formed source,
  .check "Genau der bezeichnete Gegenstand wurde von diesem Beauftragten erlangt"
    (!a.asset.isEmpty && a.obtainedBy == m.ref.agent),
  if a.point.event.atTime < m.acceptance.point.event.atTime then
    fact source "Der früher empfangene Gegenstand wurde dem nachfolgenden Auftrag tatsächlich und rechtlich zugeordnet"
      a.entrustedToMandateAfterEarlierReceipt
  else .top]

def AssetReceipt.surrenderFrom (a : AssetReceipt) (m : Mandate) (entrusted : Bool) : Guard :=
  let source := if entrusted then entrustedSource else acquiredSource
  .all [a.obtained m source,
    fact source (if entrusted then "Der konkrete Gegenstand wurde gerade zur Auftragsausführung empfangen"
      else "Der konkrete Gegenstand wurde gerade aus der Geschäftsbesorgung erlangt") (match a.origin with
      | .forExecution => if entrusted then .yes else .no
      | .fromManagement => if entrusted then .no else .yes
      | .unrelated => .no
      | .unknown => .unknown
      | .disputed => .disputed)]

def AssetReceipt.surrender (a : AssetReceipt) (m : Mandate) : Guard :=
  .any [a.surrenderFrom m true,a.surrenderFrom m false]

structure AssetReturn where
  delivered : Message
  asset : String
  effectsReturnOfThisAsset : Evidence := .unknown
  deriving Repr

def AssetReturn.fulfilled (r : AssetReturn) (a : AssetReceipt) (m : Mandate) : Guard := .all [
  a.surrender m,
  .check "Die Herausgabe betrifft genau den erlangten Gegenstand" (r.asset == a.asset),
  r.delivered.bound m.ref m.asOf m.ref.agent m.ref.principal a.point.event.name entrustedSource
    "Tatsächliche Herausgabe an den Auftraggeber ist belegt",
  m.scopedAt r.delivered.point.event.atTime entrustedSource,
  distinctEvents a.point.event r.delivered.point.event entrustedSource,
  .check "Die Herausgabe liegt nach dem bezeichneten Empfang oder Erwerb"
    (a.point.event.atTime ≤ r.delivered.point.event.atTime),
  fact entrustedSource "Die Übergabe erfüllt die konkrete Herausgabepflicht" r.effectsReturnOfThisAsset]

end GermanLegalLean.BGB.MandatePerformance
