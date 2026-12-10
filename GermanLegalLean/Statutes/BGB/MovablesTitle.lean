import GermanLegalLean.Statutes.BGB.Possession

namespace GermanLegalLean.BGB.MovablesTitle

open AvoidanceGrounds (Moment Observation)

def deliverySource := "bgb.929.1.agreement-and-delivery"
def priorPossessionSource := "bgb.929.2.agreement-with-prior-possession"
def shipSource := "bgb.929a.1.1.unregistered-ship-or-share"
def shipDeedSource := "bgb.929a.2.1.certified-document"
def constitutumSource := "bgb.930.1.constitutum"
def assignmentSource := "bgb.931.1.assignment"
def faith929Source := "bgb.932.1.1.good-faith-929"
def faithPriorSource := "bgb.932.1.2.prior-possession-from-transferor"
def knowledgeSource := "bgb.932.2.1.knowledge-and-gross-negligence"
def shipDeliverySource := "bgb.932a.1.title-at-delivery-of-unregistered-ship"
def shipShareSource := "bgb.932a.1.co-possession-for-share-in-unregistered-ship"
def faithConstitutumSource := "bgb.933.1.good-faith-at-later-delivery"
def faithAssignmentIndirectSource := "bgb.934.1.assignment-with-indirect-possession"
def faithAssignmentThirdSource := "bgb.934.1.possession-from-third-party"
def lossOwnerSource := "bgb.935.1.1.loss-from-owner"
def lossPossessorSource := "bgb.935.1.2.loss-from-possessor"
def cashSource := "bgb.935.2.1.money-or-bearer-paper"
def auctionSource := "bgb.935.2.1.public-or-statutory-auction"
def extinctSource := "bgb.936.1.1.extinction-on-acquisition"
def extinctPriorSource := "bgb.936.1.2.prior-possession-origin"
def extinctPossessionSource := "bgb.936.1.3.possession-required"
def extinctFaithSource := "bgb.936.2.1.good-faith-as-to-right"
def thirdHolderSource := "bgb.936.3.1.protection-of-third-possessor"

structure ObjectKey where
  thing : String
  share : Option String := none
  deriving BEq, DecidableEq, Repr

structure Object where
  thing : Possession.Thing
  share : Option String := none
  deriving Repr

def Object.key (object : Object) : ObjectKey := ⟨object.thing.id, object.share⟩

def Object.label (object : Object) : String :=
  object.share.elim object.thing.id (fun share => s!"{object.thing.id} (Anteil {share})")

inductive Position where
  | before | atTime
  deriving BEq, DecidableEq, Repr

inductive Question where
  | ownership (person : String)
  | directPossession (person : String)
  | indirectPossession (person : String)
  | possessionFrom (receiver giver : String)
  | titleDefectKnown (buyer seller : String)
  | titleDefectGrossNegligence (buyer seller : String)
  | lossFromOwner
  | ownerWasOnlyIndirectPossessor
  | lossFromImmediatePossessor
  | rightBurden (id holder : String)
  | rightKnown (buyer id : String)
  | rightGrossNegligence (buyer id : String)
  deriving BEq, DecidableEq, Repr

structure Fact where
  object : ObjectKey
  time : Moment
  position : Position
  question : Question
  value : Evidence
  deriving Repr

private def merge : Evidence → Evidence → Evidence
  | .unknown, value | value, .unknown => value
  | .yes, .yes => .yes
  | .no, .no => .no
  | _, _ => .disputed

private def sameMoment (left right : Moment) : Bool :=
  left.noLaterThan right && right.noLaterThan left

structure Context where
  id : String
  object : Object
  seller : String
  buyer : String
  asOf : Moment
  applicability : Evidence := .unknown
  facts : List Fact := []
  deriving Repr

def Context.guard (context : Context) : Guard := .all [context.object.thing.identified,
  .check "Etwaiger Anteil ist konkret bezeichnet" (context.object.share.all (!·.isEmpty)),
  .check "Veräußerer und Erwerber sind bezeichnet und verschieden"
    (!context.seller.isEmpty && !context.buyer.isEmpty && context.seller != context.buyer),
  .fact "Zeitliche und sachliche Anwendbarkeit der Vorschriften" context.applicability]

def factAt (context : Context) (event : Observation) (position : Position) (question : Question) : Evidence :=
  match event with
  | .occurred time => context.facts.foldl (fun acc fact =>
    if fact.object == context.object.key && fact.position == position && fact.question == question &&
        sameMoment fact.time time then merge acc fact.value else acc) .unknown
  | .absent | .unknown => .unknown
  | .disputed => .disputed

private def inquiry (context : Context) (event : Observation) (position : Position) (question : Question)
    (label : String) (sources : List String) : Guard :=
  let dated := event.when?.elim label fun time => s!"{label}, Bezug {time.display}"
  .fact dated (factAt context event position question) sources

structure Act where
  object : ObjectKey
  first : String
  second : String
  event : Observation := .unknown
  legallyQualifies : Evidence := .unknown
  deriving Repr

def Act.guard (action : Act) (context : Context) (first second label : String)
    (sources : List String) : Guard := .all [
  .check "Vorgang und Erwerbsfrage betreffen dieselbe Sache oder denselben Anteil"
    (action.object == context.object.key),
  .check "Der Vorgang betrifft die bezeichneten Beteiligten" (action.first == first && action.second == second),
  action.event.seen context.asOf label sources,
  .fact s!"{label} erfüllt die ausdrücklich vorausgesetzte rechtliche Qualifikation"
    action.legallyQualifies sources]

private def ordered (earlier later : Observation) (sources : List String) : Guard :=
  match earlier, later with
  | .occurred first, .occurred second => .check "Reihenfolge der bezeichneten Vorgänge" (first.noLaterThan second)
  | .disputed, _ | _, .disputed => .fact "Zeitliche Reihenfolge" .disputed sources
  | _, _ => .fact "Zeitliche Reihenfolge" .unknown sources

inductive Instrument where
  | ordinary | money | bearerPaper | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive Auction where
  | none | public | statutory979 | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure Exceptions935 where
  instrument : Instrument := .unknown
  auction : Auction := .unknown
  deriving Repr

def Exceptions935.guard (input : Exceptions935) : Guard := .any [
  .fact "Geld oder Inhaberpapier" (match input.instrument with
    | .money | .bearerPaper => .yes | .ordinary => .no | .unknown => .unknown | .disputed => .disputed) [cashSource],
  .fact "Öffentliche Versteigerung oder Versteigerung nach § 979 Abs. 1a" (match input.auction with
    | .public | .statutory979 => .yes | .none => .no | .unknown => .unknown | .disputed => .disputed) [auctionSource]]

private def ownerLoss935 (context : Context) (event : Observation) : Guard :=
  inquiry context event .before .lossFromOwner "Sache dem Eigentümer gestohlen, verloren oder sonst abhanden gekommen"
    [lossOwnerSource]

private def possessorLoss935 (context : Context) (event : Observation) : Guard :=
  .all [inquiry context event .before .ownerWasOnlyIndirectPossessor
      "Eigentümer war bei der bezeichneten Besitzlage nur mittelbarer Besitzer" [lossPossessorSource],
    inquiry context event .before .lossFromImmediatePossessor
      "Sache dem betreffenden Besitzer abhanden gekommen" [lossPossessorSource]]

def loss935 (context : Context) (event : Observation) : Guard :=
  .any [ownerLoss935 context event, possessorLoss935 context event]

def clear935 (context : Context) (event : Observation) (exceptions : Exceptions935) : Guard :=
  .any [.deny (loss935 context event), exceptions.guard]

def titleBadFaith (context : Context) (event : Observation) : Guard := .any [
  inquiry context event .atTime (.titleDefectKnown context.buyer context.seller)
    "Erwerber wusste vom fehlenden Eigentum des Veräußerers" [knowledgeSource],
  inquiry context event .atTime (.titleDefectGrossNegligence context.buyer context.seller)
    "Fehlendes Eigentum des Veräußerers blieb infolge grober Fahrlässigkeit unbekannt" [knowledgeSource]]

inductive Route where
  | delivery | existingPossession | ship | constitutum | assignment
  deriving BEq, DecidableEq, Repr

inductive Mode where
  | byOwner | goodFaith
  deriving BEq, DecidableEq, Repr

structure Acquisition where
  route : Route
  mode : Mode
  event : Observation
  object : ObjectKey
  seller : String
  buyer : String
  fromPossession : Option Act := none
  thirdPossessor : Option String := none
  indirectAtAssignment : Evidence := .unknown
  goodFaithPrerequisites : Option Guard := none
  deriving Repr

private def acquisitionFor (context : Context) (route : Route) (mode : Mode) (event : Observation)
    (possession : Option Act := none) (third : Option String := none) (indirect : Evidence := .unknown) :
    Acquisition := ⟨route, mode, event, context.object.key, context.seller, context.buyer,
      possession, third, indirect, none⟩

structure Basic where
  context : Context
  agreement : Act
  /-- Fortbestand bei einem nach der Einigung eintretenden maßgeblichen Vorgang. -/
  agreementContinues : Evidence := .unknown
  exceptions935 : Exceptions935 := {}
  deriving Repr

private def Basic.shipLossExceptions (basic : Basic) : Exceptions935 :=
  {basic.exceptions935 with instrument := .ordinary}

private def branch {α : Type} (context : Context) (id : String) (sources : List String)
    (outcome : α) (guard : Guard) (event : Observation := .unknown) : Branch α :=
  ⟨id, sources, context.object.label, outcome, guard, event.when?.bind Moment.tick?⟩

def Basic.agreed (basic : Basic) (source : String) : Guard := .all [basic.context.guard,
  basic.agreement.guard basic.context basic.context.seller basic.context.buyer "Dingliche Einigung" [source]]

private def Basic.movable (basic : Basic) (source : String) : Guard := .all [
  basic.context.object.thing.isKind .movable source,
  .check "Erworben wird die bezeichnete Sache" basic.context.object.share.isNone]

private def Basic.aliveAt (basic : Basic) (event : Observation) (sources : List String) : Guard :=
  match basic.agreement.event, event with
  | .occurred first, .occurred second =>
    if sameMoment first second then .top else
      .fact "Dingliche Einigung trägt die Verfügung beim späteren Ereignis" basic.agreementContinues sources
  | _, _ => .fact "Dingliche Einigung besteht beim maßgeblichen Ereignis" .unknown sources

private def transferOwner (context : Context) (event : Observation) (sources : List String) : Guard :=
  inquiry context event .before (.ownership context.seller) "Veräußerer war Eigentümer des Erwerbsgegenstands" sources

private def transferPossession (context : Context) (event : Observation) (person : String)
    (sources : List String) : Guard := .any [
  inquiry context event .before (.directPossession person) s!"{person} war unmittelbarer Besitzer" sources,
  inquiry context event .before (.indirectPossession person) s!"{person} war mittelbarer Besitzer" sources]

private def priorOrigin (context : Context) (event : Observation) (sources : List String) : Guard :=
  inquiry context event .before (.possessionFrom context.buyer context.seller)
    "Der schon bestehende Besitz stammt aus dem Erwerb vom Veräußerer" sources

private def faithRefs := [knowledgeSource, lossOwnerSource, lossPossessorSource, cashSource, auctionSource]

private def goodFaithBranch (basic : Basic) (id : String) (sources : List String) (acquisition : Acquisition)
    (routeRequirements owner : Guard) : Branch Acquisition :=
  let prerequisite := .all [routeRequirements, .deny owner]
  let event := acquisition.event
  branch basic.context id (sources ++ faithRefs) { acquisition with goodFaithPrerequisites := some prerequisite }
    (.all [prerequisite, .deny (titleBadFaith basic.context event), clear935 basic.context event basic.exceptions935]) event

def goodFaithBarriers (basic : Basic) (candidate : Branch Acquisition) : List (Branch String) :=
  match candidate.outcome.goodFaithPrerequisites with
  | none => []
  | some prerequisites =>
    let c := basic.context
    let event := candidate.outcome.event
    let exceptions := if candidate.outcome.route == .ship then basic.shipLossExceptions else basic.exceptions935
    let standard := .deny exceptions.guard
    [branch c (candidate.id ++ "-bad-faith") [knowledgeSource]
      "Der geprüfte gutgläubige Erwerbsweg scheitert an Kenntnis oder grober Fahrlässigkeit."
      (.all [prerequisites, titleBadFaith c event]) event,
     branch c (candidate.id ++ "-owner-loss") [lossOwnerSource, cashSource, auctionSource]
      "Abhandenkommen beim Eigentümer sperrt den geprüften gutgläubigen Erwerbsweg."
      (.all [prerequisites, ownerLoss935 c event, standard]) event,
     branch c (candidate.id ++ "-possessor-loss") [lossPossessorSource, cashSource, auctionSource]
      "Abhandenkommen beim Besitzer des nur mittelbar besitzenden Eigentümers sperrt den geprüften Erwerbsweg."
      (.all [prerequisites, possessorLoss935 c event, standard]) event]

def byDelivery (basic : Basic) (delivery : Act) : List (Branch Acquisition) :=
  let c := basic.context
  let sources := [deliverySource]
  let event := delivery.event
  let owner := transferOwner c event sources
  let base := .all [basic.movable deliverySource, basic.agreed deliverySource,
    delivery.guard c c.seller c.buyer "Übergabe für diese Übereignung" sources,
    ordered basic.agreement.event event sources, basic.aliveAt event sources]
  [branch c "929-delivery-owner" sources (acquisitionFor c .delivery .byOwner event (some delivery))
    (.all [base, owner]) event,
   goodFaithBranch basic "932-delivery-good-faith" (sources ++ [faith929Source])
    (acquisitionFor c .delivery .goodFaith event (some delivery))
    base owner]

def byExistingPossession (basic : Basic) : List (Branch Acquisition) :=
  let c := basic.context
  let event := basic.agreement.event
  let sources := [priorPossessionSource]
  let owner := transferOwner c event sources
  let base := .all [basic.movable priorPossessionSource, basic.agreed priorPossessionSource,
    transferPossession c event c.buyer sources]
  [branch c "929-existing-owner" sources (acquisitionFor c .existingPossession .byOwner event)
    (.all [base, owner]) event,
   goodFaithBranch basic "932-existing-good-faith" (sources ++ [faith929Source, faithPriorSource])
    (acquisitionFor c .existingPossession .goodFaith event)
    (.all [base, priorOrigin c event [faithPriorSource]]) owner]

structure ShipFacts where
  seagoing : Evidence := .unknown
  notRegistered : Evidence := .unknown
  immediateTransferAgreed : Evidence := .unknown
  deriving Repr

def ShipFacts.agreement (ship : ShipFacts) (basic : Basic) : Guard :=
  .all [basic.agreed shipSource,basic.context.object.thing.isKind .movable shipSource,
    .fact "Seeschiff oder Anteil an einem Seeschiff" ship.seagoing [shipSource],
    .fact "Seeschiff ist nicht im Schiffsregister eingetragen" ship.notRegistered [shipSource],
    .fact "Sofortiger Eigentumsübergang vereinbart" ship.immediateTransferAgreed [shipSource]]

def byShip (basic : Basic) (ship : ShipFacts) : Branch Acquisition :=
  let context := basic.context
  let event := basic.agreement.event
  branch context "929a-ship-owner" [shipSource] (acquisitionFor context .ship .byOwner event)
    (.all [ship.agreement basic,transferOwner context event [shipSource]]) event

inductive ShipDeliveryKind where
  | wholeShip | coPossessionForShare
  deriving BEq, Repr

structure ShipDelivery where
  act : Act
  kind : ShipDeliveryKind
  fulfillsIdentifiedDisposition : Evidence := .unknown
  deriving Repr

def ShipDelivery.qualifies (delivery : ShipDelivery) (basic : Basic) : Guard :=
  let c := basic.context
  let (kind,source,label) :=
    if c.object.share.isNone then
      (ShipDeliveryKind.wholeShip,shipDeliverySource,"Der Veräußerer übergibt das konkret bezeichnete Schiff an den Erwerber")
    else
      (ShipDeliveryKind.coPossessionForShare,shipShareSource,"Der Veräußerer räumt für den bezeichneten Anteil Mitbesitz am Schiff ein")
  .all [.check "Besitzverschaffung entspricht dem Erwerbsgegenstand" (delivery.kind == kind),
    delivery.act.guard c c.seller c.buyer label [source],
    .fact "Die Besitzverschaffung gehört zur bezeichneten dinglichen Einigung"
      delivery.fulfillsIdentifiedDisposition [source],
    ordered basic.agreement.event delivery.act.event [source],
    basic.aliveAt delivery.act.event [source]]

def byShipGoodFaith (basic : Basic) (ship : ShipFacts) (delivery : ShipDelivery) : Branch Acquisition :=
  let c := basic.context
  let event := delivery.act.event
  let source := if c.object.share.isNone then shipDeliverySource else shipShareSource
  let id := if c.object.share.isNone then "932a-delivered-ship" else "932a-share-with-co-possession"
  let instrument : Guard := match basic.exceptions935.instrument with
    | .money | .bearerPaper | .disputed =>
      .fact "Die Einordnung als Seeschiff ist mit dem Instrumentbefund unvereinbar oder streitig" .disputed [source,cashSource]
    | _ => .top
  let requirements := .all [ship.agreement basic,delivery.qualifies basic,
    .deny (transferOwner c basic.agreement.event [source]),instrument]
  goodFaithBranch {basic with exceptions935 := basic.shipLossExceptions} id [shipSource,source]
    (acquisitionFor c .ship .goodFaith event (some delivery.act))
    requirements (transferOwner c event [source])

private def shipDeedClaims (basic : Basic) (acquisition : Branch Acquisition) (id : String) :
    List (Branch String) :=
  [basic.context.seller, basic.context.buyer].map fun party =>
    branch basic.context s!"{id}-{party}" (acquisition.sources ++ [shipDeedSource])
      s!"{party} kann die Erteilung einer öffentlich beglaubigten Urkunde über die Veräußerung auf eigene Kosten verlangen."
      acquisition.guard acquisition.outcome.event

def shipDocumentClaims (basic : Basic) (ship : ShipFacts) : List (Branch String) :=
  shipDeedClaims basic (byShip basic ship) "929a-document"

structure Constitutum where
  arrangement : Act
  indirectPossessionObtained : Evidence := .unknown
  laterDelivery : Option Act := none
  deriving Repr

private def missingAct (context : Context) (first second : String) : Act := ⟨context.object.key, first, second, .unknown, .unknown⟩

def byConstitutum (basic : Basic) (facts : Constitutum) : List (Branch Acquisition) :=
  let c := basic.context
  let event := facts.arrangement.event
  let sources := [constitutumSource, deliverySource]
  let owner := transferOwner c event sources
  let laterAct := facts.laterDelivery.getD (missingAct c c.seller c.buyer)
  let handover := laterAct.event
  let base := .all [basic.movable constitutumSource, basic.agreed constitutumSource,
    transferPossession c event c.seller sources,
    facts.arrangement.guard c c.seller c.buyer "Vereinbartes Besitzmittlungsverhältnis" sources,
    .fact "Aufgrund dieses Rechtsverhältnisses erlangt der Erwerber mittelbaren Besitz"
      facts.indirectPossessionObtained sources,
    ordered basic.agreement.event event sources, basic.aliveAt event sources]
  [branch c "930-constitutum-owner" sources
    (acquisitionFor c .constitutum .byOwner event facts.laterDelivery) (.all [base, owner]) event,
   goodFaithBranch basic "933-constitutum-good-faith" (sources ++ [faithConstitutumSource])
    (acquisitionFor c .constitutum .goodFaith handover facts.laterDelivery)
    (.all [base, laterAct.guard c c.seller c.buyer "Spätere Übergabe aufgrund der bezeichneten Veräußerung"
        [faithConstitutumSource], ordered event handover [faithConstitutumSource]]) owner]

structure Assignment where
  assigned : Act
  third : String
  possFromThird : Option Act := none
  deriving Repr

def byAssignment (basic : Basic) (facts : Assignment) : List (Branch Acquisition) :=
  let c := basic.context
  let event := facts.assigned.event
  let sources := [assignmentSource, deliverySource]
  let owner := transferOwner c event sources
  let indirect := factAt c event .before (.indirectPossession c.seller)
  let indirectGuard := .fact "Veräußerer war bei der Abtretung mittelbarer Besitzer" indirect
    [faithAssignmentIndirectSource, faithAssignmentThirdSource]
  let laterAct := facts.possFromThird.getD (missingAct c facts.third c.buyer)
  let receipt := laterAct.event
  let base := .all [basic.movable assignmentSource, basic.agreed assignmentSource,
    .check "Besitzer ist ein von den beiden Beteiligten verschiedener Dritter"
      (!facts.third.isEmpty && facts.third != c.seller && facts.third != c.buyer),
    transferPossession c event facts.third sources,
    facts.assigned.guard c c.seller c.buyer "Abtretung des einschlägigen Herausgabeanspruchs" sources,
    ordered basic.agreement.event event sources, basic.aliveAt event sources]
  [branch c "931-assignment-owner" sources
    (acquisitionFor c .assignment .byOwner event facts.possFromThird (some facts.third) indirect)
    (.all [base, owner]) event,
   goodFaithBranch basic "934-assignment-indirect-good-faith" (sources ++ [faithAssignmentIndirectSource])
    (acquisitionFor c .assignment .goodFaith event facts.possFromThird (some facts.third) indirect)
    (.all [base, indirectGuard]) owner,
   goodFaithBranch basic "934-assignment-third-good-faith" (sources ++ [faithAssignmentThirdSource])
    (acquisitionFor c .assignment .goodFaith receipt facts.possFromThird (some facts.third) indirect)
    (.all [base, .deny indirectGuard, laterAct.guard c facts.third c.buyer
        "Besitz der Sache vom konkret bezeichneten Dritten erlangt" [faithAssignmentThirdSource],
      ordered event receipt [faithAssignmentThirdSource]]) owner]

inductive Path where
  | delivery (delivery : Act)
  | existingPossession
  | ship (ship : ShipFacts)
  | shipWithPossession (ship : ShipFacts) (delivery : ShipDelivery)
  | constitutum (facts : Constitutum)
  | assignment (facts : Assignment)
  deriving Repr

def acquisitions (basic : Basic) : Path → List (Branch Acquisition)
  | .delivery delivery => byDelivery basic delivery
  | .existingPossession => byExistingPossession basic
  | .ship ship => [byShip basic ship]
  | .shipWithPossession ship delivery => [byShip basic ship,byShipGoodFaith basic ship delivery]
  | .constitutum facts => byConstitutum basic facts
  | .assignment facts => byAssignment basic facts

/-- A referring provision can prescribe a particular time for testing good faith while
the underlying route keeps its agreement, possession and loss requirements. -/
def withGoodFaithAt (basic : Basic) (candidate : Branch Acquisition)
    (faithAt : Observation) : Branch Acquisition :=
  match candidate.outcome.goodFaithPrerequisites with
  | none => candidate
  | some requirements =>
    let lossExceptions := if candidate.outcome.route == .ship then basic.shipLossExceptions else basic.exceptions935
    {candidate with guard := .all [requirements, .deny (titleBadFaith basic.context faithAt),
      clear935 basic.context candidate.outcome.event lossExceptions]}

structure ThirdPartyRight where
  id : String
  holder : String
  object : ObjectKey
  covered : Evidence := .unknown
  ownershipFollowingPossession : Option Act := none
  deriving Repr

inductive RightStatus where
  | extinct | protectedByThirdPossession | protectedByKnowledge | protectedByPriorPossessionOrigin | stillRequiresPossession
  deriving BEq, DecidableEq, Repr

structure RightEffect where
  right : String
  status : RightStatus
  event : Observation
  deriving Repr

private def rightBadFaith (c : Context) (right : ThirdPartyRight) (time : Observation) : Guard := .any [
  inquiry c time .atTime (.rightKnown c.buyer right.id) "Erwerber kannte das bezeichnete Recht" [extinctFaithSource],
  inquiry c time .atTime (.rightGrossNegligence c.buyer right.id)
    "Recht blieb dem Erwerber in diesem Zeitpunkt infolge grober Fahrlässigkeit unbekannt" [extinctFaithSource]]

private def rightPresent (c : Context) (right : ThirdPartyRight) (event : Observation) : Guard :=
  inquiry c event .before (.rightBurden right.id right.holder) "Die Sache ist mit diesem Recht dieses Dritten belastet"
    [extinctSource]

private def rightBase (c : Context) (right : ThirdPartyRight) (title : Branch Acquisition) : Guard := .all [
  title.guard,
  .check "Eigentumserwerb betrifft denselben Gegenstand und dieselben Beteiligten"
    (title.outcome.object == c.object.key && title.outcome.seller == c.seller && title.outcome.buyer == c.buyer),
  title.outcome.event.seen c.asOf "Eigentumserwerbsereignis" [extinctSource],
  .check "Das bezeichnete Recht betrifft denselben Erwerbsgegenstand" (right.object == c.object.key),
  .check "Recht und dritter Rechtsinhaber sind bezeichnet"
    (!right.id.isEmpty && !right.holder.isEmpty && right.holder != c.buyer && right.holder != c.seller),
  .fact "Das Recht fällt in die Wirkungsfrage nach § 936" right.covered [extinctSource],
  rightPresent c right title.outcome.event]

private def thirdHolder (right : ThirdPartyRight) (acquisition : Acquisition) : Guard :=
  .check "Im Fall der Abtretung steht das Recht dem bezeichneten dritten Besitzer zu"
    (acquisition.route == .assignment && acquisition.thirdPossessor == some right.holder)

structure RightTrigger where
  id : String
  time : Observation
  guard : Guard
  sources : List String
  deriving Repr

private def possessionFor936 (c : Context) (right : ThirdPartyRight) (title : Acquisition) : Act :=
  let deliveryCompletesTitle := title.mode == .goodFaith &&
    (title.route == .ship || title.route == .constitutum ||
      (title.route == .assignment && title.indirectAtAssignment == .no))
  let recorded := if deliveryCompletesTitle then title.fromPossession
    else right.ownershipFollowingPossession.or title.fromPossession
  recorded.getD (missingAct c c.seller c.buyer)

private def relevantPossession936 (c : Context) (title : Acquisition) (action : Act) : Guard :=
  .all [.check "Besitzverschaffende Person im Vorgang bezeichnet" !action.first.isEmpty,
    action.guard c action.first c.buyer "Für § 936 ausreichender Besitzerwerb aufgrund der Veräußerung"
      [extinctPossessionSource],
    ordered title.event action.event [extinctPossessionSource]]

private def laterRightTrigger (c : Context) (right : ThirdPartyRight) (title : Acquisition)
    (guard : Guard) : RightTrigger :=
  let action := possessionFor936 c right title
  let time := action.event
  let sources := [extinctPossessionSource]
  ⟨"after-possession", time, .all [guard, relevantPossession936 c title action, rightPresent c right time], sources⟩

def rightTriggers (c : Context) (right : ThirdPartyRight) (title : Acquisition) : List RightTrigger :=
  let atTitle (guard : Guard) (sources : List String) : RightTrigger := ⟨"at-title", title.event, guard, sources⟩
  match title.route with
  | .delivery => [atTitle .top []]
  | .existingPossession => [atTitle (priorOrigin c title.event [extinctPriorSource]) [extinctPriorSource]]
  | .ship | .constitutum => [laterRightTrigger c right title .top]
  | .assignment =>
    let indirect := .fact "Veräußerer war im Fall von § 931 mittelbarer Besitzer" title.indirectAtAssignment
      [extinctPossessionSource]
    [atTitle indirect [extinctPossessionSource], laterRightTrigger c right title (.deny indirect)]

private def rightBranch (right : ThirdPartyRight) (id : String) (sources : List String) (status : RightStatus)
    (event : Observation) (guard : Guard) : Branch RightEffect :=
  ⟨id, sources.eraseDups, right.id, ⟨right.id, status, event⟩, guard, event.when?.bind Moment.tick?⟩

def thirdPartyEffectsAt (c : Context) (right : ThirdPartyRight) (title : Branch Acquisition)
    (faithAt : Option Observation) :
    List (Branch RightEffect) :=
  let base := rightBase c right title
  let acquisition := title.outcome
  let retainedByHolder := thirdHolder right acquisition
  let effects := (rightTriggers c right acquisition).flatMap fun trigger =>
    let sources := title.sources ++ [extinctSource, extinctFaithSource] ++ trigger.sources
    let faith := rightBadFaith c right (faithAt.getD trigger.time)
    let premise := .all [base, trigger.guard]
    [rightBranch right (title.id ++ "-" ++ trigger.id ++ "-extinct") (thirdHolderSource :: sources)
        .extinct trigger.time (.all [premise, .deny faith, .deny retainedByHolder]),
     rightBranch right (title.id ++ "-" ++ trigger.id ++ "-known-right") sources
        .protectedByKnowledge trigger.time (.all [premise, faith])]
  let holder := if acquisition.route == .assignment then
    [rightBranch right (title.id ++ "-third-possessor-retains") [extinctSource, thirdHolderSource]
      .protectedByThirdPossession acquisition.event (.all [base, retainedByHolder])] else []
  let origin := if acquisition.route == .existingPossession then
    [rightBranch right (title.id ++ "-origin-retains") [extinctSource, extinctPriorSource]
      .protectedByPriorPossessionOrigin acquisition.event
      (.all [base, .deny (priorOrigin c acquisition.event [extinctPriorSource])])] else []
  let waiting := match acquisition.route with
    | .ship | .constitutum | .assignment =>
      let action := possessionFor936 c right acquisition
      let additional := if acquisition.route == .assignment then
        .deny (.fact "Mittelbarer Besitz des Veräußerers" acquisition.indirectAtAssignment [extinctPossessionSource])
        else .top
      [rightBranch right (title.id ++ "-awaiting-possession") [extinctSource, extinctPossessionSource]
        .stillRequiresPossession acquisition.event (.all [base, additional, .deny retainedByHolder,
          .deny (relevantPossession936 c acquisition action)])]
    | _ => []
  effects ++ holder ++ origin ++ waiting

def thirdPartyEffects (c : Context) (right : ThirdPartyRight) (title : Branch Acquisition) :
    List (Branch RightEffect) :=
  thirdPartyEffectsAt c right title none

private def acquisitionText (c : Context) (result : Acquisition) : String :=
  let basis := match result.mode with
    | .byOwner => "vom Eigentümer"
    | .goodFaith => "gutgläubig bei fehlendem Eigentum des Veräußerers"
  let date := result.event.when?.elim "mit offenem Erwerbszeitpunkt" (fun time => s!"am {time.display}")
  s!"{c.buyer} erwirbt Eigentum {basis} {date}."

private def rightText (result : RightEffect) : String :=
  match result.status with
  | .extinct => s!"Das bezeichnete Recht {result.right} erlischt."
  | .protectedByThirdPossession => s!"Das Recht {result.right} des dritten Besitzers bleibt bestehen."
  | .protectedByKnowledge => s!"Das Recht {result.right} bleibt wegen Kenntnis oder grober Fahrlässigkeit bestehen."
  | .protectedByPriorPossessionOrigin => s!"Das Recht {result.right} bleibt mangels Besitzerwerbs vom Veräußerer bestehen."
  | .stillRequiresPossession => s!"Für das Erlöschen des Rechts {result.right} bleibt weiterer Besitzerwerb erforderlich."

def demoCase (description : String) (basic : Basic) (path : Path) (rights : List ThirdPartyRight := []) : PackageCase :=
  let c := basic.context
  let titles := acquisitions basic path
  let barriers := (titles.flatMap (goodFaithBarriers basic)).filter (·.supported)
  let effects := rights.flatMap fun right => titles.flatMap (thirdPartyEffects c right)
  let deeds := match path with
    | .ship ship => shipDocumentClaims basic ship
    | .shipWithPossession ship delivery =>
      shipDocumentClaims basic ship ++ shipDeedClaims basic (byShipGoodFaith basic ship delivery) "929a-good-faith-document"
    | _ => []
  ⟨c.id, description, titles.map (Branch.map (acquisitionText c)) ++ barriers ++ deeds ++ effects.map (Branch.map rightText),
    c.asOf.tick?, [],
    ["Dingliche Einigung, Besitz und Eigentum sind getrennte Fallprämissen. Der Eigentumstatbestand dieser Route wird zum ausgewiesenen Zeitpunkt geprüft."]⟩

private def stamp (second : Fin 86400) : Moment := ⟨⟨2026, 8, 24, by decide⟩, second⟩

private def beforeAgreement := stamp 5
private def agreementTime := stamp 10
private def transferTime := stamp 20
private def laterTime := stamp 30
private def reviewTime := stamp 40
private def movable : Object := ⟨⟨"Sache A", .movable⟩, none⟩
private def shipObject : Object := ⟨⟨"Seeschiff N", .movable⟩, none⟩
private def shareObject : Object := ⟨⟨"Seeschiff N", .movable⟩, some "1/4"⟩

private def fact (time : Moment) (position : Position) (question : Question) (value : Evidence)
    (object : Object := movable) : Fact := ⟨object.key, time, position, question, value⟩

private def ownership (time : Moment) (value : Evidence) (object : Object := movable) : Fact :=
  fact time .before (.ownership "V") value object

private def titleKnowledge (time : Moment) (actual gross : Evidence) : List Fact := [
  fact time .atTime (.titleDefectKnown "E" "V") actual,
  fact time .atTime (.titleDefectGrossNegligence "E" "V") gross]

private def ownerLoss (time : Moment) (direct indirect other : Evidence) : List Fact := [
  fact time .before .lossFromOwner direct, fact time .before .ownerWasOnlyIndirectPossessor indirect,
  fact time .before .lossFromImmediatePossessor other]

private def noExceptions : Exceptions935 := ⟨.ordinary, .none⟩

private def act (object : Object) (first second : String) (time : Moment) : Act :=
  ⟨object.key, first, second, .occurred time, .yes⟩

private def scene (id : String) (facts : List Fact) (object : Object := movable) : Basic :=
  ⟨⟨id, object, "V", "E", reviewTime, .yes, facts⟩, act object "V" "E" agreementTime, .yes, noExceptions⟩

private def delivery := act movable "V" "E" transferTime
private def laterDelivery := act movable "V" "E" laterTime
private def explicitNoDelivery : Act := { laterDelivery with event := .absent }
private def sellerOwns := scene "M-929-OWNER" [ownership transferTime .yes]
private def simpleFaith (id : String) (knows negligent : Evidence) : Basic := scene id
  ([ownership transferTime .no] ++ titleKnowledge transferTime knows negligent ++ ownerLoss transferTime .no .no .no)
private def prior (id : String) (owns origin : Evidence) : Basic := scene id
  ([ownership agreementTime owns, fact agreementTime .before (.directPossession "E") .yes,
    fact agreementTime .before (.possessionFrom "E" "V") origin] ++ titleKnowledge agreementTime .no .no ++
    ownerLoss agreementTime .no .no .no)

private def atLoss (id : String) (loss indirect other : Evidence) (exceptions : Exceptions935) : Basic :=
  { scene id ([ownership transferTime .no] ++ titleKnowledge transferTime .no .no ++
      ownerLoss transferTime loss indirect other) with exceptions935 := exceptions }

private def selectedShip : ShipFacts := ⟨.yes, .yes, .yes⟩
private def shipOwner := scene "M-929A-SHIP" [ownership agreementTime .yes shipObject] shipObject
private def shareOwner := scene "M-929A-SHARE" [ownership agreementTime .yes shareObject] shareObject

private def constitutum (handover : Option Act := none) : Constitutum :=
  ⟨act movable "V" "E" transferTime, .yes, handover⟩

private def constitution (id : String) (owner knows gross : Evidence) : Basic := scene id
  ([ownership transferTime owner, fact transferTime .before (.directPossession "V") .yes] ++
    titleKnowledge transferTime .no .no ++ titleKnowledge laterTime knows gross ++ ownerLoss laterTime .no .no .no)

private def thirdDelivery := act movable "D" "E" laterTime
private def assigned (handover : Option Act := none) : Assignment := ⟨act movable "V" "E" transferTime, "D", handover⟩

private def assignmentScene (id : String) (owns mediated goodAtAssignment goodAtReceipt : Evidence) : Basic :=
  scene id ([ownership transferTime owns, fact transferTime .before (.directPossession "D") .yes,
    fact transferTime .before (.indirectPossession "V") mediated] ++
    titleKnowledge transferTime goodAtAssignment .no ++ titleKnowledge laterTime goodAtReceipt .no ++
    ownerLoss transferTime .no .no .no ++ ownerLoss laterTime .no .no .no)

private def burdens (time : Moment) (holder : String) (actual gross : Evidence)
    (object : Object := movable) : List Fact := [
  fact time .before (.rightBurden "R" holder) .yes object,
  fact time .atTime (.rightKnown "E" "R") actual object,
  fact time .atTime (.rightGrossNegligence "E" "R") gross object]

private def withFacts (basic : Basic) (id : String) (facts : List Fact) : Basic :=
  { basic with context := { basic.context with id, facts := basic.context.facts ++ facts } }

private def right (holder : String := "X") (object : Object := movable) (possession : Option Act := none) :
    ThirdPartyRight := ⟨"R", holder, object.key, .yes, possession⟩

private def rightDelayed (id : String) (base : Basic) (holder : String) (known : Evidence) : Basic :=
  withFacts base id (burdens transferTime holder .no .no ++ burdens laterTime holder known .no)

private def relatedShip := withFacts shipOwner "M-936-SHIP-LATER"
  (burdens agreementTime "X" .no .no shipObject ++ burdens laterTime "X" .no .no shipObject)

def package : Package := ⟨"movables-title", "Eigentumsübergang und Rechte Dritter an beweglichen Sachen (§§ 929–936 BGB)", [
  demoCase "Der Eigentümer und der Erwerber einigen sich dinglich. Der Eigentümer übergibt die Sache." sellerOwns (.delivery delivery),
  demoCase "Besitz ohne Einigung genügt für den Eigentumsübergang durch diesen Erwerbsweg nicht."
    { (prior "M-929-POSSESSION-ONLY" .yes .yes) with agreement := { sellerOwns.agreement with legallyQualifies := .no } }
    .existingPossession,
  demoCase "Die feststehende Übergabe betrifft eine andere Sache."
    (withFacts sellerOwns "M-929-WRONG-THING" []) (.delivery { delivery with object := ⟨"Sache B", none⟩ }),
  demoCase "Der Erwerber besitzt die Sache bereits von jemand anderem. Der Veräußerer ist Eigentümer."
    (prior "M-929-PRIOR-OWNER" .yes .no) .existingPossession,
  demoCase "Die Sache wird vom Nichteigentümer wirksam übergeben. Weder Kenntnis noch grobe Fahrlässigkeit liegen vor."
    (simpleFaith "M-932-DELIVERY" .no .no) (.delivery delivery),
  demoCase "Bei Übergabe bleibt fehlendes Eigentum infolge grober Fahrlässigkeit unbekannt."
    (simpleFaith "M-932-GROSS" .no .yes) (.delivery delivery),
  demoCase "Grobe Fahrlässigkeit beim Erwerb vom Nichteigentümer ist ungeklärt."
    (simpleFaith "M-932-OPEN" .no .unknown) (.delivery delivery),
  demoCase "Kenntnis und grobe Fahrlässigkeit wurden nur zu einem anderen Zeitpunkt geprüft."
    (scene "M-932-OTHER-TIME" ([ownership transferTime .no] ++ titleKnowledge beforeAgreement .no .no ++
      ownerLoss transferTime .no .no .no)) (.delivery delivery),
  demoCase "Zwei Feststellungen widersprechen einander zur Kenntnis beim Eigentumserwerb."
    (withFacts (simpleFaith "Z" .no .no) "M-932-DISPUTED"
      [fact transferTime .atTime (.titleDefectKnown "E" "V") .yes]) (.delivery delivery),
  demoCase "Der alte Besitz stammt vom Veräußerer. Der Erwerber ist bei dinglicher Einigung gutgläubig."
    (prior "M-932-PRIOR-GOOD" .no .yes) .existingPossession,
  demoCase "Der alte Besitz stammt von einer anderen Person als dem Veräußerer."
    (prior "M-932-PRIOR-DIFFERENT" .no .no) .existingPossession,
  demoCase "Sofortige dingliche Einigung über ein nicht eingetragenes Seeschiff." shipOwner (.ship selectedShip),
  demoCase "Sofortige dingliche Einigung über einen Anteil an einem nicht eingetragenen Seeschiff." shareOwner (.ship selectedShip),
  demoCase "Das Seeschiff ist im Schiffsregister eingetragen."
    (withFacts shipOwner "M-929A-REGISTERED" []) (.ship { selectedShip with notRegistered := .no }),
  demoCase "Der Veräußerer des nicht eingetragenen Seeschiffs ist Nichteigentümer. Der Fall setzt nur eine Einigung."
    (scene "M-929A-NONOWNER" [ownership agreementTime .no shipObject] shipObject) (.ship selectedShip),
  demoCase "Eigentümer vereinbart ein Besitzmittlungsverhältnis und der Erwerber erhält mittelbaren Besitz."
    (constitution "M-930-OWNER" .yes .unknown .unknown) (.constitutum (constitutum none)),
  demoCase "Der mittelbare Besitz ist nach vorgesehener Vereinbarung noch nicht erlangt."
    (constitution "M-930-NO-INDIRECT" .yes .unknown .unknown)
    (.constitutum { constitutum none with indirectPossessionObtained := .no }),
  demoCase "Besitzkonstitut vom Nichteigentümer. Eine spätere Übergabe ist bis zum Bezugspunkt ausgeblieben."
    (constitution "M-933-FIRST-ONLY" .no .no .no) (.constitutum (constitutum (some explicitNoDelivery))),
  demoCase "Der Nichteigentümer übergibt später. Zu diesem Zeitpunkt sind Kenntnis und grobe Fahrlässigkeit verneint."
    (constitution "M-933-AFTER-GOOD" .no .no .no) (.constitutum (constitutum (some laterDelivery))),
  demoCase "Der Erwerber erfährt erst nach dem Besitzkonstitut und vor der Übergabe vom fehlenden Eigentum."
    (constitution "M-933-AFTER-KNOWS" .no .yes .no) (.constitutum (constitutum (some laterDelivery))),
  demoCase "Die Übergabe liegt nach dem Bewertungszeitpunkt."
    (let item := constitution "M-933-BEFORE" .no .no .no
     { item with context := { item.context with asOf := transferTime } }) (.constitutum (constitutum (some laterDelivery))),
  demoCase "Ein dritter Besitzer hat die Sache. Der Eigentümer tritt den Herausgabeanspruch ab."
    (assignmentScene "M-931-OWNER" .yes .no .unknown .unknown) (.assignment (assigned none)),
  demoCase "Veräußerer ist mittelbarer Besitzer. Gutgläubigkeit bei der Abtretung steht fest. Spätere Kenntnis wird gesondert geführt."
    (assignmentScene "M-934-MEDIATE" .no .yes .no .yes) (.assignment (assigned (some thirdDelivery))),
  demoCase "Veräußerer ist kein mittelbarer Besitzer. Der gute Glaube ist beim späteren Besitzerwerb vom konkret benannten Dritten belegt."
    (assignmentScene "M-934-THIRD" .no .no .unknown .no) (.assignment (assigned (some thirdDelivery))),
  demoCase "Die spätere Besitzverschaffung stammt nicht von dem bezeichneten Dritten."
    (assignmentScene "M-934-WRONG-GIVER" .no .no .no .no) (.assignment (assigned (some laterDelivery))),
  demoCase "Im zweiten Erwerbszweig des § 934 fehlt ein Nachweis zum späteren Besitzerwerb."
    (assignmentScene "M-934-THIRD-OPEN" .no .no .no .no) (.assignment (assigned none)),
  demoCase "Die gewöhnliche Sache ist dem Eigentümer abhandengekommen."
    (atLoss "M-935-OWNER-LOST" .yes .no .no noExceptions) (.delivery delivery),
  demoCase "Der Eigentümer war nur mittelbarer Besitzer. Die Sache ging dem ihm zugeordneten Besitzer verloren."
    (atLoss "M-935-INDIRECT-LOST" .no .yes .yes noExceptions) (.delivery delivery),
  demoCase "Das Erwerbsobjekt ist abhandengekommenes Geld."
    (atLoss "M-935-CASH" .yes .no .no ⟨.money, .none⟩) (.delivery delivery),
  demoCase "Das Erwerbsobjekt ist ein abhandengekommenes Inhaberpapier."
    (atLoss "M-935-BEARER" .yes .no .no ⟨.bearerPaper, .none⟩) (.delivery delivery),
  demoCase "Die Veräußerung der abhandengekommenen Sache erfolgt im Wege öffentlicher Versteigerung."
    (atLoss "M-935-AUCTION" .yes .no .no ⟨.ordinary, .public⟩) (.delivery delivery),
  demoCase "Die Veräußerung der abhandengekommenen Sache erfolgt in einer Versteigerung nach § 979 Abs. 1a."
    (atLoss "M-935-979" .yes .no .no ⟨.ordinary, .statutory979⟩) (.delivery delivery),
  demoCase "Mit dem Eigentumserwerb erlischt das bezeichnete Recht. Kenntnis und grobe Fahrlässigkeit sind verneint."
    (withFacts sellerOwns "M-936-DELIVERY" (burdens transferTime "X" .no .no)) (.delivery delivery) [right "X"],
  demoCase "Eigentum vom Eigentümer erworben. Der Erwerber kennt das Recht eines Dritten."
    (withFacts sellerOwns "M-936-KNOWN" (burdens transferTime "X" .yes .no)) (.delivery delivery) [right "X"],
  demoCase "Eigentum vom Eigentümer erworben. Maßgebliche Tatsachen zum Recht bleiben grob fahrlässig unbekannt."
    (withFacts sellerOwns "M-936-NEGLIGENT" (burdens transferTime "X" .no .yes)) (.delivery delivery) [right "X"],
  demoCase "Schon vorhandener Besitz stammt vom Veräußerer. Der Erwerber ist auch hinsichtlich des Rechts gutgläubig."
    (withFacts (prior "Z" .yes .yes) "M-936-PRIOR-ORIGIN" (burdens agreementTime "X" .no .no)) .existingPossession [right "X"],
  demoCase "Eigentum bei früherem Besitz von einem Dritten. Der besondere Erwerbsweg für das Erlöschen greift nicht."
    (withFacts (prior "Z" .yes .no) "M-936-PRIOR-OTHER" (burdens agreementTime "X" .no .no)) .existingPossession [right "X"],
  demoCase "Eigentum durch Besitzkonstitut. Ein zusätzlicher Besitzerwerb ist bis zum Bezugspunkt ausgeblieben."
    (withFacts (constitution "Z" .yes .no .no) "M-936-930-WAIT" (burdens transferTime "X" .no .no))
    (.constitutum (constitutum (some explicitNoDelivery))) [right "X"],
  demoCase "Der angegebene spätere Besitzvorgang betrifft eine andere Sache."
    (withFacts (constitution "Z" .yes .no .no) "M-936-930-WRONG-THING" (burdens transferTime "X" .no .no))
    (.constitutum (constitutum (some { laterDelivery with object := ⟨"Sache B", none⟩ }))) [right "X"],
  demoCase "Recht bei späterem Besitzerwerb nach Besitzkonstitut zu diesem späteren Zeitpunkt bekannt."
    (rightDelayed "M-936-930-LATER-KNOWN" (constitution "Z" .yes .no .no) "X" .yes)
    (.constitutum (constitutum (some laterDelivery))) [right "X"],
  demoCase "Recht bei späterem Besitzerwerb nach Besitzkonstitut weiterhin weder bekannt noch grob fahrlässig unbekannt."
    (rightDelayed "M-936-930-LATER-GOOD" (constitution "Z" .yes .no .no) "X" .no)
    (.constitutum (constitutum (some laterDelivery))) [right "X"],
  demoCase "Eigentum am nicht eingetragenen Seeschiff schon durch Einigung. Besitzerwerb später."
    relatedShip (.ship selectedShip) [right "X" shipObject (some (act shipObject "V" "E" laterTime))],
  demoCase "Veräußerung durch Abtretung. Das Recht steht dem dritten Besitzer selbst zu."
    (withFacts (assignmentScene "Z" .yes .yes .no .no) "M-936-931-THIRD-HOLDER" (burdens transferTime "D" .no .no))
    (.assignment (assigned none)) [right "D"],
  demoCase "Das Recht des dritten Besitzers bleibt beim Erwerb nach § 931 auch ohne späteren Besitzerwerb geschützt."
    (withFacts (assignmentScene "Z" .yes .no .no .no) "M-936-931-THIRD-HOLDER-WAIT" (burdens transferTime "D" .no .no))
    (.assignment (assigned (some { thirdDelivery with event := .absent }))) [right "D"],
  demoCase "Veräußerer mittelbarer Besitzer. Das Recht steht einer weiteren Person zu."
    (withFacts (assignmentScene "Z" .yes .yes .no .no) "M-936-931-OTHER-RIGHT" (burdens transferTime "X" .no .no))
    (.assignment (assigned none)) [right "X"],
  demoCase "Veräußerer kein mittelbarer Besitzer. Erwerber erhält den maßgeblichen Besitz erst nach der Abtretung."
    (rightDelayed "M-936-931-NONMEDIATED" (assignmentScene "Z" .yes .no .no .no) "X" .no)
    (.assignment (assigned (some thirdDelivery))) [right "X"] ]⟩

private def modes (basic : Basic) (path : Path) : List Mode :=
  ((acquisitions basic path).filter (·.supported)).map (·.outcome.mode)

private def effectStates (basic : Basic) (path : Path) (burden : ThirdPartyRight) : List RightStatus :=
  (((acquisitions basic path).flatMap (thirdPartyEffects basic.context burden)).filter (·.supported)).map
    (·.outcome.status)

theorem deliveryAndExistingPossessionChecked :
    modes sellerOwns (.delivery delivery) = [.byOwner] ∧
    modes sellerOwns (.delivery { delivery with object := ⟨"Sache B", none⟩ }) = [] ∧
    modes (prior "P" .yes .no) .existingPossession = [.byOwner] ∧
    modes { (prior "P" .yes .yes) with agreement := { sellerOwns.agreement with legallyQualifies := .no } }
      .existingPossession = [] := by decide

theorem ordinaryGoodFaithChecked :
    modes (simpleFaith "F" .no .no) (.delivery delivery) = [.goodFaith] ∧
    modes (simpleFaith "F" .no .yes) (.delivery delivery) = [] ∧
    modes (prior "P" .no .yes) .existingPossession = [.goodFaith] ∧
    modes (prior "P" .no .no) .existingPossession = [] := by decide

private def ordinaryFaithCandidate (basic : Basic) : Guard :=
  ((byDelivery basic delivery).getLast?.map (·.guard)).getD .bottom

theorem missingAndDisputedKnowledgeChecked :
    (ordinaryFaithCandidate (simpleFaith "F" .no .unknown)).established = false ∧
    (ordinaryFaithCandidate (simpleFaith "F" .no .unknown)).established false = false ∧
    factAt (withFacts (simpleFaith "F" .no .no) "D"
      [fact transferTime .atTime (.titleDefectKnown "E" "V") .yes]).context (.occurred transferTime)
      .atTime (.titleDefectKnown "E" "V") = .disputed ∧
    factAt (scene "D" (titleKnowledge beforeAgreement .no .no)).context (.occurred transferTime)
      .atTime (.titleDefectKnown "E" "V") = .unknown := by decide

theorem shipAndCertificateChecked :
    (byShip shipOwner selectedShip).supported = true ∧ (byShip shareOwner selectedShip).supported = true ∧
    (byShip shipOwner { selectedShip with notRegistered := .no }).supported = false ∧
    (byShip (scene "S" [ownership agreementTime .no shipObject] shipObject) selectedShip).supported = false ∧
    (shipDocumentClaims shareOwner selectedShip).map (·.supported) = [true, true] := by decide

theorem constitutumRoutesChecked :
    modes (constitution "C" .yes .unknown .unknown) (.constitutum (constitutum none)) = [.byOwner] ∧
    modes (constitution "C" .yes .unknown .unknown)
      (.constitutum { constitutum none with indirectPossessionObtained := .no }) = [] ∧
    modes (constitution "C" .no .no .no) (.constitutum (constitutum (some explicitNoDelivery))) = [] ∧
    modes (constitution "C" .no .no .no) (.constitutum (constitutum (some laterDelivery))) = [.goodFaith] ∧
    modes (constitution "C" .no .yes .no) (.constitutum (constitutum (some laterDelivery))) = [] := by decide

theorem assignmentRoutesChecked :
    modes (assignmentScene "A" .yes .no .unknown .unknown) (.assignment (assigned none)) = [.byOwner] ∧
    modes (assignmentScene "A" .no .yes .no .yes) (.assignment (assigned (some thirdDelivery))) = [.goodFaith] ∧
    modes (assignmentScene "A" .no .no .unknown .no) (.assignment (assigned (some thirdDelivery))) = [.goodFaith] ∧
    modes (assignmentScene "A" .no .no .no .no) (.assignment (assigned (some laterDelivery))) = [] :=
  by decide

theorem acquisitionTimeCasesChecked :
    ((byConstitutum (constitution "C" .no .no .no) (constitutum (some laterDelivery))).filter (·.supported)).map
      (·.eventAt) = [laterTime.tick?] ∧
    ((byAssignment (assignmentScene "A" .no .yes .no .yes) (assigned (some thirdDelivery))).filter (·.supported)).map
      (·.eventAt) = [transferTime.tick?] ∧
    ((byAssignment (assignmentScene "A" .no .no .unknown .no) (assigned (some thirdDelivery))).filter (·.supported)).map
      (·.eventAt) = [laterTime.tick?] := by decide

theorem lossAndExceptionsChecked :
    modes (atLoss "L" .yes .no .no noExceptions) (.delivery delivery) = [] ∧
    modes (atLoss "L" .no .yes .yes noExceptions) (.delivery delivery) = [] ∧
    modes (atLoss "L" .yes .no .no ⟨.money, .none⟩) (.delivery delivery) = [.goodFaith] ∧
    modes (atLoss "L" .yes .no .no ⟨.bearerPaper, .none⟩) (.delivery delivery) = [.goodFaith] ∧
    modes (atLoss "L" .yes .no .no ⟨.ordinary, .public⟩) (.delivery delivery) = [.goodFaith] ∧
    modes (atLoss "L" .yes .no .no ⟨.ordinary, .statutory979⟩) (.delivery delivery) = [.goodFaith] := by decide

private def supportedBarriers (basic : Basic) : List String :=
  (((byDelivery basic delivery).flatMap (goodFaithBarriers basic)).filter (·.supported)).map (·.id)

theorem goodFaithBarriersChecked :
    supportedBarriers (simpleFaith "F" .no .yes) = ["932-delivery-good-faith-bad-faith"] ∧
    supportedBarriers (atLoss "L" .yes .no .no noExceptions) = ["932-delivery-good-faith-owner-loss"] ∧
    supportedBarriers (atLoss "L" .no .yes .yes noExceptions) = ["932-delivery-good-faith-possessor-loss"] ∧
    supportedBarriers (atLoss "L" .yes .no .no ⟨.money, .none⟩) = [] := by decide

theorem thirdPartyRightByDeliveryChecked :
    effectStates (withFacts sellerOwns "R" (burdens transferTime "X" .no .no)) (.delivery delivery) (right "X") =
      [.extinct] ∧
    effectStates (withFacts sellerOwns "R" (burdens transferTime "X" .yes .no)) (.delivery delivery) (right "X") =
      [.protectedByKnowledge] ∧
    effectStates (withFacts sellerOwns "R" (burdens transferTime "X" .no .yes)) (.delivery delivery) (right "X") =
      [.protectedByKnowledge] ∧
    effectStates (withFacts sellerOwns "R" (burdens transferTime "X" .no .no)) (.delivery delivery)
      (right "X" shipObject) = [] := by decide

theorem thirdPartyRightByPriorPossessionChecked :
    effectStates (withFacts (prior "P" .yes .yes) "R" (burdens agreementTime "X" .no .no))
      .existingPossession (right "X") = [.extinct] ∧
    effectStates (withFacts (prior "P" .yes .no) "R" (burdens agreementTime "X" .no .no))
      .existingPossession (right "X") = [.protectedByPriorPossessionOrigin] := by decide

theorem thirdPartyRightByLaterPossessionChecked :
    effectStates (withFacts (constitution "C" .yes .no .no) "R" (burdens transferTime "X" .no .no))
      (.constitutum (constitutum (some explicitNoDelivery))) (right "X") = [.stillRequiresPossession] ∧
    effectStates (withFacts (constitution "C" .yes .no .no) "R" (burdens transferTime "X" .no .no))
      (.constitutum (constitutum (some { laterDelivery with object := ⟨"Sache B", none⟩ }))) (right "X") =
      [.stillRequiresPossession] ∧
    effectStates (rightDelayed "R" (constitution "C" .yes .no .no) "X" .yes)
      (.constitutum (constitutum (some laterDelivery))) (right "X") = [.protectedByKnowledge] ∧
    effectStates (rightDelayed "R" (constitution "C" .yes .no .no) "X" .no)
      (.constitutum (constitutum (some laterDelivery))) (right "X") = [.extinct] ∧
    effectStates relatedShip (.ship selectedShip) (right "X" shipObject (some (act shipObject "V" "E" laterTime))) =
      [.extinct] := by decide

theorem thirdPartyRightByAssignmentChecked :
    effectStates (withFacts (assignmentScene "A" .yes .yes .no .no) "R" (burdens transferTime "D" .no .no))
      (.assignment (assigned none)) (right "D") = [.protectedByThirdPossession] ∧
    effectStates (withFacts (assignmentScene "A" .yes .no .no .no) "R" (burdens transferTime "D" .no .no))
      (.assignment (assigned (some { thirdDelivery with event := .absent }))) (right "D") =
      [.protectedByThirdPossession] ∧
    effectStates (withFacts (assignmentScene "A" .yes .yes .no .no) "R" (burdens transferTime "X" .no .no))
      (.assignment (assigned none)) (right "X") = [.extinct] ∧
    effectStates (rightDelayed "R" (assignmentScene "A" .yes .no .no .no) "X" .no)
      (.assignment (assigned (some thirdDelivery))) (right "X") = [.extinct] := by decide

end GermanLegalLean.BGB.MovablesTitle
