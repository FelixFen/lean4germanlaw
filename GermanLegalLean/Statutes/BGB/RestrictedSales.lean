import GermanLegalLean.Statutes.BGB.RepresentationWithoutAuthority
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.RestrictedSales

abbrev enforcementSource := "bgb.450.1.1.restricted-buyer-in-enforcement-sale"
abbrev authorizedSaleSource := "bgb.450.2.1.statutory-sale-for-anothers-account"
abbrev pledgeSaleSource := "bgb.450.2.1.pledge-sale-illustration"
abbrev depositedSaleSource := "bgb.450.2.1.sales-permitted-by-383-and-385"
abbrev insolvencySaleSource := "bgb.450.2.1.sale-from-insolvency-estate"
abbrev consentSource := "bgb.451.1.1.affected-parties-consent-to-sale-and-transfer"
abbrev requestSource := "bgb.451.1.2.corresponding-approval-request"
abbrev repeatCostSource := "bgb.451.2.1.repeated-sale-costs"
abbrev shortfallSource := "bgb.451.2.1.repeated-sale-shortfall"

open PerformanceBreach (Occurrence)
abbrev PriorDeal := RepresentationWithoutAuthority.Deal.Facts

inductive StatutorySale where
  | pledge | auctionUnder383 | freeSaleUnder385 | other (source : String)
  deriving Repr

def StatutorySale.provision : StatutorySale → String
  | .pledge => "Bezeichneter gesetzlich zugelassener Pfandverkauf"
  | .auctionUnder383 => "§ 383 BGB"
  | .freeSaleUnder385 => "§ 385 BGB"
  | .other source => source

inductive Procedure where
  | enforcement | statutoryOrder (authorization : StatutorySale) (legallyMaySellForAnother : Evidence)
  | insolvencyEstate | other | unknown | disputed
  deriving Repr

inductive BuyingRole where
  | personally | throughAnother (agent : String) | representingAnother (principal : String)
  | other | unknown | disputed
  deriving Repr

inductive SellerRole where
  | commissionedToConductOrLead | assistantByCommissionedPerson | minutesClerkByCommissionedPerson
  | unrelated | unknown | disputed
  deriving Repr

structure SaleCase where
  id : String
  object : String
  actingBuyer : String
  appointedActor : String
  event : Occurrence
  asOf : Tick
  procedure : Procedure
  affectsThisProcedure : Evidence := .unknown
  roleInSale : SellerRole
  buyingRole : BuyingRole
  otherwiseFormed : Evidence := .unknown
  deriving Repr

def SaleCase.subject (f : SaleCase) : String := s!"Verkauf {f.id} über {f.object}, handelnde Person {f.actingBuyer}"

def SaleCase.scope (f : SaleCase) : Guard := .all [
  .check "Verkauf, veräußerter Gegenstand und handelnder Käufer bestimmt"
    (!f.id.isEmpty && !f.object.isEmpty && !f.actingBuyer.isEmpty),
  f.event.observed f.asOf "Kaufhandlung im bezeichneten Verkauf" [enforcementSource],
  .fact "Kaufhandlung betrifft genau diesen Verkauf und diesen Gegenstand" f.affectsThisProcedure [enforcementSource]]

def SaleCase.route (f : SaleCase) : Guard := match f.procedure with
  | .enforcement => .fact "Verkauf in der Zwangsvollstreckung" .yes [enforcementSource]
  | .statutoryOrder authorization power => .all [
      .check "Konkrete gesetzliche Ermächtigungsgrundlage des Verkaufsauftrags bezeichnet"
        (!authorization.provision.isEmpty),
      .fact s!"Gesetz ermöglichte gerade diesen Verkaufsauftrag für Rechnung des anderen ({authorization.provision})"
        power (authorizedSaleSource :: match authorization with
          | .pledge => [pledgeSaleSource]
          | .auctionUnder383 | .freeSaleUnder385 => [depositedSaleSource]
          | .other _ => [])]
  | .insolvencyEstate => .fact "Gegenstand wird aus der konkret bezeichneten Insolvenzmasse verkauft" .yes [insolvencySaleSource]
  | .other => .bottom
  | .unknown => .fact "Rechtlich einschlägiger Weg des Verkaufs" .unknown [enforcementSource, authorizedSaleSource]
  | .disputed => .fact "Rechtlich einschlägiger Weg des Verkaufs" .disputed [enforcementSource, authorizedSaleSource]

def SaleCase.participated (f : SaleCase) : Guard := .all [
  .check "Mit der Vornahme oder Leitung des Verkaufs beauftragte Person bezeichnet" (!f.appointedActor.isEmpty),
  match f.roleInSale with
  | .commissionedToConductOrLead => .check "Kaufender ist genau die mit dem Verkauf beauftragte Person"
      (f.actingBuyer == f.appointedActor)
  | .assistantByCommissionedPerson | .minutesClerkByCommissionedPerson =>
      .fact "Kaufender wurde von genau dieser beauftragten Person als Gehilfe oder Protokollführer hinzugezogen"
        .yes [enforcementSource]
  | .unrelated => .bottom
  | .unknown => .fact "Rolle der kaufenden Person bei der Vornahme des Verkaufs" .unknown [enforcementSource]
  | .disputed => .fact "Rolle der kaufenden Person bei der Vornahme des Verkaufs" .disputed [enforcementSource]]

def SaleCase.buysInCoveredRole (f : SaleCase) : Guard := match f.buyingRole with
  | .personally => .fact "Person kauft für sich selbst" .yes [enforcementSource]
  | .throughAnother other => .check "Bezeichneter anderer kauft für diese Person"
      (!other.isEmpty && other != f.actingBuyer)
  | .representingAnother principal => .check "Person kauft als Vertreter eines bezeichneten anderen"
      (!principal.isEmpty && principal != f.actingBuyer)
  | .other => .bottom
  | .unknown => .fact "Person kauft in einer gesetzlich erfassten Stellung" .unknown [enforcementSource]
  | .disputed => .fact "Stellung der Person beim Kauf" .disputed [enforcementSource]

def SaleCase.restriction (f : SaleCase) : Guard := .all [f.scope, f.route, f.participated, f.buysInCoveredRole]

inductive BodyRole where
  | debtor | owner | creditor
  deriving Repr, BEq

inductive ConsentScope where
  | purchase | transfer | both
  deriving Repr, BEq

def ConsentScope.covers (basis ask : ConsentScope) : Bool := basis == .both || basis == ask

structure ApprovalCall where
  sale : String
  object : String
  buyer : String
  addressedParticipant : String
  request : ApprovalRequest
  deriving Repr

inductive ApprovalPosition where
  | approves | refuses
  deriving Repr, BEq

structure Reply where
  sale : String
  object : String
  participant : String
  recipient : String
  position : ApprovalPosition
  scope : ConsentScope
  stamp : Stamp
  previouslyPermittedRecipientCorrespondingToAgent : Evidence := .unknown
  legallyAppliesToThisConsent : Evidence := .unknown
  deriving Repr

structure Participant where
  person : String
  roles : List BodyRole
  statutorilyInvolved : Evidence := .unknown
  call : Option ApprovalCall := none
  callsChecked : Evidence := .unknown
  replies : List Reply := []
  repliesChecked : Evidence := .unknown
  deriving Repr

def reviewGap (e : Evidence) (source label : String) : Guard :=
  .fact label (match e with | .yes => .no | .disputed => .disputed | .no | .unknown => .unknown) [source]

def Participant.scope (p : Participant) : Guard := .all [
  .check "Als Schuldner, Eigentümer oder Gläubiger bezeichnete Person" (!p.person.isEmpty && !p.roles.isEmpty),
  .fact "Person ist in der angegebenen Rolle an genau diesem Verkauf beteiligt"
    p.statutorilyInvolved [consentSource]]

/-- Nur die Empfangs- und Fristenregeln des vorhandenen §-177-Modells werden verwendet.
    Käufer und Beteiligter werden für die entsprechende Anwendung ausdrücklich zugeordnet. -/
def Participant.bridgedCall (p : Participant) (f : SaleCase) : PriorDeal :=
  let context : RepresentationWithoutAuthority.Context := ⟨f.id, f.subject, f.object, f.asOf, .yes⟩
  let request : Option RepresentationWithoutAuthority.Deal.Request := p.call.map fun a =>
    ⟨a.object, { a.request with applicable :=
      if a.sale == f.id && a.buyer == f.actingBuyer && a.addressedParticipant == p.person then a.request.applicable else .no }⟩
  { context, actAt := f.event.atTime, kind := .contract, request, requestClosed := p.callsChecked }

def Participant.callReceived (p : Participant) (f : SaleCase) (cutoff : Tick) : Guard :=
  (p.bridgedCall f).requested cutoff

def Participant.beforeBoundary (p : Participant) (f : SaleCase) (t : Tick) : Guard :=
  .deny ((p.bridgedCall f).deadlinePassed t)

def Reply.identified (r : Reply) (p : Participant) (f : SaleCase) (scope : ConsentScope) : Guard := .all [
  .check "Zustimmung betrifft denselben Beteiligten, Gegenstand und Verkauf sowie den geprüften Wirkungsumfang"
    (r.participant == p.person && r.sale == f.id && r.object == f.object && r.scope.covers scope && !r.recipient.isEmpty),
  r.stamp.guard "Zugang der Zustimmung oder Verweigerung" f.asOf,
  .fact "Diese Erklärung erfasst rechtlich den genau bezeichneten Zustimmungstatbestand"
    r.legallyAppliesToThisConsent [consentSource]]

def Reply.replacedByCall (r : Reply) (p : Participant) (f : SaleCase) (scope : ConsentScope) : Guard := .all [
  r.identified p f scope,
  .check "Frühere Erklärung war an eine andere Person als den Käufer gerichtet" (r.recipient != f.actingBuyer),
  .fact "Für die Analogie einschlägiger früherer Empfänger in der Rolle des Vertreters"
    r.previouslyPermittedRecipientCorrespondingToAgent [requestSource],
  p.callReceived f f.asOf,
  match p.call with
  | some a => .check "Frühere Erklärung ist zeitlich vor der Aufforderung zugegangen"
      (r.stamp.time < a.request.message.stamp.time)
  | none => .fact "Vergleichbare frühere Erklärung und Aufforderung" .unknown [requestSource]]

def Reply.effective (r : Reply) (p : Participant) (f : SaleCase) (scope : ConsentScope) : Guard := .all [
  r.identified p f scope, p.beforeBoundary f r.stamp.time, .deny (r.replacedByCall p f scope),
  .any [.check "Erklärung ist gegenüber dem Käufer abgegeben" (r.recipient == f.actingBuyer),
    .all [.deny (p.callReceived f r.stamp.time),
      .fact "Vor der Aufforderung zulässiger anderer Empfänger" r.previouslyPermittedRecipientCorrespondingToAgent
        [requestSource]]]]

def Participant.anyReply (p : Participant) (f : SaleCase) (scope : ConsentScope) (kind : ApprovalPosition) : Guard := .any
  (((p.replies.filter (·.position == kind)).map (fun r => r.effective p f scope)) ++
    [reviewGap p.repliesChecked consentSource "Weitere wirksame Erklärungen des Beteiligten für diesen Wirkungsumfang geprüft"])

def Participant.noReplyByDeadline (p : Participant) (f : SaleCase) (scope : ConsentScope) : Guard := .all [
  (p.bridgedCall f).deadlinePassed f.asOf, .deny (p.anyReply f scope .approves), .deny (p.anyReply f scope .refuses)]

def Participant.consistent (p : Participant) (f : SaleCase) (scope : ConsentScope) : Guard :=
  if (p.anyReply f scope .approves).established && (p.anyReply f scope .refuses).established then
    .fact "Wirksame Zustimmung und Verweigerung derselben Person widersprechen einander im selben Umfang"
      .disputed [consentSource]
  else .top

def Participant.approves (p : Participant) (f : SaleCase) (scope : ConsentScope) : Guard := .all [
  p.scope, p.consistent f scope, p.anyReply f scope .approves]

def earlierThan (atTime later : Tick) (label source : String) : Guard :=
  .fact label (if atTime < later then .yes else if atTime == later then .unknown else .no) [source]

def Participant.refusedBefore (p : Participant) (f : SaleCase) (scope : ConsentScope) (resaleAt : Tick) : Guard :=
  let earlier := { f with asOf := resaleAt }
  .all [p.scope, p.consistent earlier scope, .any [
    .any ((p.replies.filter (·.position == .refuses)).map fun r => .all [
      r.effective p earlier scope,
      earlierThan r.stamp.time resaleAt "Wirksame Verweigerung liegt vor dem erneuten Verkauf" repeatCostSource]),
    .all [p.noReplyByDeadline earlier scope,
      match (p.bridgedCall earlier).firstAfterDeadline with
      | some boundary => earlierThan boundary resaleAt
        "Die Verweigerungsfiktion ist vor dem erneuten Verkauf eingetreten" repeatCostSource
      | none => .fact "Zeitpunkt der Verweigerungsfiktion" .unknown [requestSource]],
    reviewGap p.repliesChecked consentSource "Weitere, vor dem erneuten Verkauf wirksame Verweigerung geprüft"]]

structure TitleTransfer where
  sale : String
  object : String
  event : Occurrence
  otherRequirements : Evidence := .unknown
  deriving Repr

structure Proceedings where
  sale : SaleCase
  parties : List Participant := []
  partiesComplete : Evidence := .unknown
  titleTransfer : Option TitleTransfer := none
  deriving Repr

def Proceedings.allApprove (f : Proceedings) (scope : ConsentScope) : Guard :=
  let identities := f.parties.map (·.person)
  if identities.length != identities.eraseDups.length then
    .fact "Derselbe Beteiligte ist mehrfach mit eigenständiger Akte erfasst" .disputed [consentSource]
  else .all [.fact "Kreis der gesetzlich beteiligten Schuldner, Eigentümer und Gläubiger wurde vollständig ermittelt"
      (if f.partiesComplete == .no then .unknown else f.partiesComplete) [consentSource],
    .any (f.parties.map (·.scope)),
    .all (f.parties.map (fun p => .any [.deny p.scope, p.approves f.sale scope]))]

def Proceedings.transferBasis (f : Proceedings) : Guard :=
  match f.titleTransfer with
  | some disposition => .all [
      .check "Übertragung betrifft denselben bezeichneten Verkauf und denselben Kaufgegenstand"
        (disposition.sale == f.sale.id && disposition.object == f.sale.object),
      disposition.event.observed f.sale.asOf "Getrennte Übertragung dieses Kaufgegenstands" [consentSource],
      .fact "Andere Voraussetzungen der genau bezeichneten Übertragung sind erfüllt"
        disposition.otherRequirements [consentSource]]
  | none => .fact "Tatsächliche, vom Kauf getrennte Übertragung ist festgestellt" .unknown [consentSource]

structure Resale where
  proceedings : Proceedings
  event : Occurrence
  sameObjectResold : Evidence := .unknown
  occurredBecauseApprovalDenied : Evidence := .unknown
  formerProceeds : Option Nat := none
  newProceeds : Option Nat := none
  commonUnit : String := "EUR-Cent"
  qualifiedProceeds : Evidence := .unknown
  deriving Repr

def Resale.scope (f : Resale) : Guard := .all [f.proceedings.sale.restriction,
  f.event.observed f.proceedings.sale.asOf "Neuer Verkauf" [repeatCostSource],
  .check "Neuer Verkauf liegt nach dem ursprünglichen Verkauf"
    (f.proceedings.sale.event.atTime < f.event.atTime),
  .fact "Erneuter Verkauf betrifft dieselbe Sache" f.sameObjectResold [repeatCostSource],
  .fact "Erneuter Verkauf erfolgt gerade infolge der versagten Genehmigung"
    f.occurredBecauseApprovalDenied [repeatCostSource],
  .any (f.proceedings.parties.flatMap (fun p => [p.refusedBefore f.proceedings.sale .purchase f.event.atTime,
    p.refusedBefore f.proceedings.sale .transfer f.event.atTime]) ++
    [reviewGap f.proceedings.partiesComplete repeatCostSource "Verweigerung eines weiteren Beteiligten ermittelt"])]

def Resale.shortfall (f : Resale) : Option Nat := do
  let old ← f.formerProceeds
  let new ← f.newProceeds
  pure (old - new)

def prohibitionRules (f : SaleCase) : List (Branch String) :=
  [⟨"purchase-by-involved-seller-prohibited",
    [enforcementSource, authorizedSaleSource, pledgeSaleSource, depositedSaleSource, insolvencySaleSource], f.subject,
    "Für die ausgewiesene Person gilt das Verbot in ihrer konkreten Rolle beim bezeichneten Verkauf.",
    f.restriction, some f.event.atTime⟩]

def approvalRules (f : Proceedings) : List (Branch String) :=
  let subject := f.sale.subject
  let gate := f.sale.restriction
  let sale := Guard.fact "Der bezeichnete Kauf ist im Übrigen zustande gekommen"
    f.sale.otherwiseFormed [consentSource]
  [⟨"restricted-sale-needs-approval", [consentSource], subject,
    "Kauf und Übertragung hängen im gesetzlich bezeichneten Umfang von der Zustimmung der Beteiligten ab.", gate, none⟩,
   ⟨"all-parties-approved-purchase", [consentSource], subject, "Die erforderlichen Zustimmungen zum konkreten Kauf liegen vor.",
      .all [gate, sale, f.allApprove .purchase], none⟩,
   ⟨"all-parties-approved-transfer", [consentSource], subject,
      "Die erforderlichen Zustimmungen zur eigenständigen Übertragung liegen vor und die übrigen Übertragungsvoraussetzungen sind belegt.",
      .all [gate, f.transferBasis, f.allApprove .transfer], f.titleTransfer.map (·.event.atTime)⟩] ++
  f.parties.flatMap fun p =>
    let subject' := s!"{subject}, Beteiligter {p.person}"
    [⟨"buyer-called-for-approval", [requestSource], subject', "Der Käufer hat diesen Beteiligten wirksam zur Genehmigung aufgefordert.",
      .all [gate, p.scope, p.callReceived f.sale f.sale.asOf], p.call.map (·.request.message.stamp.time)⟩,
     ⟨"previous-approval-or-refusal-lost-effect", [requestSource], subject',
      "Die frühere an den entsprechend zugeordneten Empfänger abgegebene Erklärung ist durch diese Aufforderung unwirksam.",
      .all [gate, p.scope, .any (p.replies.map (fun r => r.replacedByCall p f.sale r.scope))],
      p.call.map (·.request.message.stamp.time)⟩,
     ⟨"purchase-approval-deemed-refused", [requestSource], subject',
      "Mangels wirksamer Antwort nach Ablauf der bestimmten Frist gilt die Genehmigung des Kaufs als verweigert.",
      .all [gate, p.scope, p.noReplyByDeadline f.sale .purchase], p.call.bind (·.request.firstAfterDeadline)⟩,
     ⟨"transfer-approval-deemed-refused", [requestSource], subject',
      "Mangels wirksamer Antwort nach Ablauf der bestimmten Frist gilt die Genehmigung der Übertragung als verweigert.",
      .all [gate, p.scope, p.noReplyByDeadline f.sale .transfer], p.call.bind (·.request.firstAfterDeadline)⟩]

def resaleRules (f : Resale) : List (Branch String) :=
  let subject := f.proceedings.sale.subject
  let amount := (f.shortfall.map (fun n => s!"{n} {f.commonUnit}")).getD "offen"
  [⟨"former-buyer-pays-repeated-sale-costs", [repeatCostSource], subject,
      "Der frühere Käufer trägt die erstattungsfähigen Kosten des aufgrund der verweigerten Genehmigung notwendigen neuen Verkaufs.",
      f.scope, some f.event.atTime⟩,
   ⟨"former-buyer-pays-proceeds-shortfall", [shortfallSource], subject,
      s!"Der frühere Käufer hat den festgestellten Mindererlös auszugleichen. Betrag {amount}.",
      .all [f.scope, .fact "Die beiden Erlöse sind in vergleichbarer Einheit und rechtlich einschlägigem Umfang bestimmt"
        f.qualifiedProceeds [shortfallSource],
        match f.shortfall with
        | some n => .check "Der neue Erlös liegt unter dem früheren Erlös" (n > 0 && !f.commonUnit.isEmpty)
        | none => .fact "Vergleich der konkret erzielten Erlöse" .unknown [shortfallSource]], some f.event.atTime⟩]

def exampleSale : SaleCase := {
  id := "Versteigerung V", object := "Sache M", actingBuyer := "K", appointedActor := "Vollstreckungsorgan V",
  event := ⟨"Kaufhandlung", 10, .yes⟩, asOf := 50, procedure := .enforcement, affectsThisProcedure := .yes,
  roleInSale := .minutesClerkByCommissionedPerson, buyingRole := .representingAnother "P", otherwiseFormed := .yes }

def exampleOwner : Participant := {
  person := "E", roles := [.owner, .debtor], statutorilyInvolved := .yes, callsChecked := .yes, repliesChecked := .yes }

def exampleCreditor : Participant := {
  person := "G", roles := [.creditor], statutorilyInvolved := .yes, callsChecked := .yes, repliesChecked := .yes }

def exampleCall (target : Participant) : ApprovalCall :=
  ⟨exampleSale.id, exampleSale.object, exampleSale.actingBuyer, target.person,
   ⟨⟨"Aufforderung an " ++ target.person, Stamp.known 20, .counterparty, .actor, .yes⟩, .yes, some 35, .yes⟩⟩

def exampleReply (p : Participant) (recipient : String) (position : ApprovalPosition) (scope : ConsentScope)
    (time : Tick) (previous : Evidence := .no) : Reply :=
  ⟨exampleSale.id, exampleSale.object, p.person, recipient, position, scope, Stamp.known time, previous, .yes⟩

def approvedBy (p : Participant) (scope : ConsentScope) : Participant :=
  { p with replies := [exampleReply p exampleSale.actingBuyer .approves scope 25] }

def exampleProceedings : Proceedings := {
  sale := exampleSale, parties := [approvedBy exampleOwner .both, approvedBy exampleCreditor .purchase],
  partiesComplete := .yes, titleTransfer := some ⟨exampleSale.id, exampleSale.object,
    ⟨"Gesonderte Übertragung der Sache M", 18, .yes⟩, .yes⟩ }

def unansweredCall : Proceedings := { exampleProceedings with parties := [
  { exampleOwner with call := some (exampleCall exampleOwner), replies := [
    exampleReply exampleOwner "Früher zulässiger Empfänger" .approves .both 15 .yes] },
  approvedBy exampleCreditor .both] }

def exampleResale : Resale := {
  proceedings := { exampleProceedings with parties := [{ exampleOwner with replies := [
    exampleReply exampleOwner exampleSale.actingBuyer .refuses .purchase 30] }, approvedBy exampleCreditor .both] },
  event := ⟨"Erneuter Verkauf der Sache M", 40, .yes⟩, sameObjectResold := .yes,
  occurredBecauseApprovalDenied := .yes, formerProceeds := some 8000, newProceeds := some 5400, qualifiedProceeds := .yes }

def supported (branches : List (Branch String)) (id : String) : Bool :=
  branches.any fun b => b.id == id && b.supported

def openFinding (branches : List (Branch String)) (id : String) : Bool :=
  branches.any fun b => b.id == id && !b.supported && !b.guard.established false

theorem prohibitedBuyersAreRestrictedToTheStatutoryProceduresAndRoles :
    (exampleSale.restriction.established) ∧
    (SaleCase.restriction { exampleSale with
      procedure := .statutoryOrder .auctionUnder383 .yes, buyingRole := .throughAnother "M" }).established ∧
    (SaleCase.restriction { exampleSale with procedure := .statutoryOrder .freeSaleUnder385 .yes }).established ∧
    (SaleCase.restriction { exampleSale with procedure := .statutoryOrder .pledge .yes }).established ∧
    (SaleCase.restriction { exampleSale with procedure := .insolvencyEstate }).established ∧
    (SaleCase.restriction { exampleSale with procedure := .other }).established false ∧
    (SaleCase.restriction { exampleSale with roleInSale := .unrelated }).established false ∧
    (SaleCase.restriction { exampleSale with procedure := .statutoryOrder (.other "Ermächtigung X") .no }).established false := by decide

theorem purchaseAndConveyanceHaveSeparateApprovalsAndObjects :
    supported (approvalRules exampleProceedings) "all-parties-approved-purchase" ∧
    !(supported (approvalRules exampleProceedings) "all-parties-approved-transfer") ∧
    supported (approvalRules { exampleProceedings with
      parties := [approvedBy exampleOwner .both, approvedBy exampleCreditor .both] }) "all-parties-approved-transfer" ∧
    !(supported (approvalRules { exampleProceedings with
      parties := [approvedBy exampleOwner .both, approvedBy exampleCreditor .both],
      titleTransfer := exampleProceedings.titleTransfer.map (fun d => { d with object := "Andere Sache" }) })
      "all-parties-approved-transfer") ∧
    openFinding (approvalRules { exampleProceedings with partiesComplete := .unknown }) "all-parties-approved-purchase" := by decide

theorem appropriateCallIndividuallyChangesRecipientsAndTriggersDeadline :
    supported (approvalRules unansweredCall) "buyer-called-for-approval" ∧
    supported (approvalRules unansweredCall) "previous-approval-or-refusal-lost-effect" ∧
    supported (approvalRules unansweredCall) "purchase-approval-deemed-refused" ∧
    !(supported (approvalRules { unansweredCall with sale := { exampleSale with asOf := 34 } })
      "purchase-approval-deemed-refused") ∧
    !(supported (approvalRules { unansweredCall with parties := [{ exampleOwner with
      call := some { exampleCall exampleOwner with addressedParticipant := exampleCreditor.person } }] })
      "buyer-called-for-approval") ∧
    supported (approvalRules { unansweredCall with parties := [{ (approvedBy exampleOwner .both) with
      call := some (exampleCall exampleOwner) }, approvedBy exampleCreditor .both] }) "all-parties-approved-purchase" ∧
    !(supported (approvalRules { unansweredCall with parties := [{ exampleOwner with
      call := some (exampleCall exampleOwner), replies := [exampleReply exampleOwner "Verkäufer V" .approves .both 27 .yes] },
      approvedBy exampleCreditor .both] }) "all-parties-approved-purchase") := by decide

theorem costsAndShortfallNeedResaleAfterEffectiveRefusal :
    supported (resaleRules exampleResale) "former-buyer-pays-repeated-sale-costs" ∧
    supported (resaleRules exampleResale) "former-buyer-pays-proceeds-shortfall" ∧
    exampleResale.shortfall = some 2600 ∧
    !(supported (resaleRules { exampleResale with event := ⟨"Zu früher neuer Verkauf", 29, .yes⟩ })
      "former-buyer-pays-repeated-sale-costs") ∧
    openFinding (resaleRules { exampleResale with event := ⟨"Neuer Verkauf auf derselben Zeitmarke", 30, .yes⟩ })
      "former-buyer-pays-repeated-sale-costs" ∧
    !(supported (resaleRules { exampleResale with occurredBecauseApprovalDenied := .no })
      "former-buyer-pays-repeated-sale-costs") ∧
    supported (resaleRules { exampleResale with newProceeds := some 8100 }) "former-buyer-pays-repeated-sale-costs" ∧
    !(supported (resaleRules { exampleResale with newProceeds := some 8100 }) "former-buyer-pays-proceeds-shortfall") ∧
    supported (resaleRules { exampleResale with proceedings := unansweredCall }) "former-buyer-pays-repeated-sale-costs" := by decide

private def saleCase (id description : String) (p : Proceedings) : PackageCase :=
  ⟨"restricted-sale-" ++ id, description, prohibitionRules p.sale ++ approvalRules p, some p.sale.asOf, [], []⟩

private def resaleCase (id description : String) (f : Resale) : PackageCase :=
  ⟨"restricted-sale-" ++ id, description, resaleRules f, some f.proceedings.sale.asOf, [], []⟩

def cases : List PackageCase := [
  saleCase "auction" "Protokollführer kauft als Vertreter. Beide Beteiligten stimmen dem Kauf zu. Eine Zustimmung zur Übertragung fehlt."
    exampleProceedings,
  saleCase "assisting" "Beim gesetzlichen Pfandverkauf kauft ein herangezogener Gehilfe durch einen anderen."
    { exampleProceedings with sale := { exampleSale with
      procedure := .statutoryOrder .pledge .yes,
      roleInSale := .assistantByCommissionedPerson, buyingRole := .throughAnother "M" } },
  saleCase "deposited383" "Gesetzlicher Verkauf nach § 383 mit belegter Ermächtigung. Der beauftragte Leiter kauft für sich selbst."
    { exampleProceedings with sale := { exampleSale with
      procedure := .statutoryOrder .auctionUnder383 .yes,
      actingBuyer := exampleSale.appointedActor, roleInSale := .commissionedToConductOrLead, buyingRole := .personally } },
  saleCase "deposited385" "Zugelassener freihändiger Verkauf nach § 385. Die übrigen Rollen entsprechen dem Ausgangsfall."
    { exampleProceedings with sale := { exampleSale with procedure := .statutoryOrder .freeSaleUnder385 .yes } },
  saleCase "no-authority" "Beim behaupteten freihändigen Verkauf ist die notwendige gesetzliche Grundlage ausdrücklich verneint."
    { exampleProceedings with sale := { exampleSale with procedure := .statutoryOrder .freeSaleUnder385 .no } },
  saleCase "insolvency" "Gegenstand wird aus der Insolvenzmasse verkauft. Die konkrete Beteiligung und der Kauf als Vertreter sind belegt."
    { exampleProceedings with sale := { exampleSale with procedure := .insolvencyEstate } },
  saleCase "unrelated" "Die handelnde Person ist an der Vornahme des Verkaufs unbeteiligt."
    { exampleProceedings with sale := { exampleSale with roleInSale := .unrelated } },
  saleCase "both" "Rechtlich erforderliche Zustimmungen zu Kauf und gesonderter Übertragung der konkreten Sache liegen vor."
    { exampleProceedings with parties := [approvedBy exampleOwner .both, approvedBy exampleCreditor .both] },
  saleCase "foreign-transfer" "Die Zustimmungen betreffen die richtige Sache. Der vorgelegte Übertragungsbeleg betrifft einen anderen Gegenstand."
    { exampleProceedings with
      parties := [approvedBy exampleOwner .both, approvedBy exampleCreditor .both],
      titleTransfer := exampleProceedings.titleTransfer.map (fun d => { d with object := "Andere Sache" }) },
  saleCase "parties-open" "Die beiden benannten Beteiligten haben zugestimmt. Weitere Beteiligte sind noch ungeklärt."
    { exampleProceedings with partiesComplete := .unknown },
  saleCase "before-call" "Die Genehmigung gegenüber dem früher zulässigen Empfänger liegt vor der späteren Aufforderung."
    { unansweredCall with sale := { exampleSale with asOf := 19 } },
  saleCase "deadline-last" "Frühere Genehmigung an den entsprechend zugeordneten Empfänger entfällt. Der letzte Fristtag läuft."
    { unansweredCall with sale := { exampleSale with asOf := 34 } },
  saleCase "deadline-passed" "Zugeordnete Aufforderung und Unwirksamkeit der früheren Erklärung. Die Frist ist abgelaufen."
    unansweredCall,
  saleCase "wrong-recipient" "Nach wirksamer Aufforderung geht eine neue Antwort nur beim Verkäufer ein."
    { unansweredCall with parties := [{ exampleOwner with
      call := some (exampleCall exampleOwner), replies :=
      [exampleReply exampleOwner "Verkäufer V" .approves .both 27 .yes] }, approvedBy exampleCreditor .both] },
  saleCase "right-recipient" "Nach Aufforderung genehmigt der Eigentümer gegenüber dem ausgeschlossenen Käufer fristgerecht."
    { unansweredCall with parties := [{ (approvedBy exampleOwner .both) with call := some (exampleCall exampleOwner) },
      approvedBy exampleCreditor .both] },
  resaleCase "resale" "Nach wirksamer Verweigerung neue Versteigerung derselben Sache. Die vergleichbaren Erlöse betragen 8000 und 5400 Cent."
    exampleResale,
  resaleCase "earlier-resale" "Neuer Verkauf t=29 vor dem Zugang der verweigernden Erklärung t=30."
    { exampleResale with event := ⟨"Zu früher neuer Verkauf", 29, .yes⟩ },
  resaleCase "same-tick" "Zugang und neuer Verkauf haben dieselbe Marke. Die Reihenfolge ist offen."
    { exampleResale with event := ⟨"Neuer Verkauf auf derselben Zeitmarke", 30, .yes⟩ },
  resaleCase "higher-price" "Neuer Verkauf nach Verweigerung. Der neue Erlös übersteigt den Ausgangserlös."
    { exampleResale with newProceeds := some 8100 },
  resaleCase "deemed-refusal" "Neuer Verkauf infolge der vorher eingetretenen Verweigerungsfiktion."
    { exampleResale with proceedings := unansweredCall }]

def package : Package := ⟨"restricted-sales", "Ausgeschlossene Käufer, Zustimmung und erneuter Verkauf (§§ 450–451 BGB)", cases⟩

end GermanLegalLean.BGB.RestrictedSales
