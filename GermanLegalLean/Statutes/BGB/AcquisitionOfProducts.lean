import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.AcquisitivePrescription

namespace GermanLegalLean.BGB.AcquisitionOfProducts

open AvoidanceGrounds (Moment Observation)

def noteOwnerSource := "bgb.952.1.1.creditor-document"
def noteRightSource := "bgb.952.1.2.third-right"
def otherDocumentSource := "bgb.952.2.1.other-document"
def ownerSource := "bgb.953.1.owner-after-separation"
def rightSource := "bgb.954.1.acquisition-by-right"
def possessorSource := "bgb.955.1.1.own-possession-fruits"
def possessorDefectSource := "bgb.955.1.2.defect-and-faith"
def usePossessionSource := "bgb.955.2.1.use-possessor"
def recoverySource := "bgb.955.3.1.loss-recovery-reference"
def permissionSource := "bgb.956.1.1.delivery-or-seizure"
def protectedPermissionSource := "bgb.956.1.2.protected-permission"
def futureOwnerSource := "bgb.956.2.1.post-separation-owner"
def unauthorizedPermissionSource := "bgb.957.1.unauthorized-permission"

inductive DocumentKind where
  | debtNote | mortgageLetter | landChargeLetter | annuityLandChargeLetter
  | otherPerformanceDocument | outside | unknown | disputed
  deriving Repr

structure Document where
  paper : Possession.Thing
  kind : DocumentKind
  right : String
  holder : String
  issuedAboutRight : Evidence := .unknown
  holderOfRight : Evidence := .unknown
  rightEntitlesToDemandPerformance : Evidence := .unknown
  deriving Repr

structure ThirdPartyRight where
  id : String
  holder : String
  underlyingRight : String
  rightExists : Evidence := .unknown
  deriving Repr

inductive DocumentEffect where
  | ownership (holder : String)
  | rightExtends (right holder : String)
  deriving Repr

def DocumentEffect.text : DocumentEffect → String
  | .ownership holder => s!"Die Urkunde steht im Eigentum von {holder}."
  | .rightExtends right holder => s!"Das Recht {right} von {holder} erstreckt sich auf die Urkunde."

private def Document.inCategory (f : Document) (debtNote : Bool) : Evidence :=
  match f.kind with
  | .unknown => .unknown | .disputed => .disputed
  | .outside => .no
  | .debtNote => if debtNote then .yes else .no
  | _ => if debtNote then .no else .yes

def documentRules (f : Document) (rights : List ThirdPartyRight) : List (Branch DocumentEffect) :=
  let base := Guard.all [f.paper.identified, f.paper.isKind .movable noteOwnerSource,
    .check "Das der konkreten Urkunde zugeordnete Recht ist bezeichnet" !f.right.isEmpty,
    .fact "Urkunde wurde über das genau bezeichnete Recht ausgestellt" f.issuedAboutRight]
  let note := Guard.all [base, .fact "Schuldschein über eine Forderung" (f.inCategory true) [noteOwnerSource]]
  let other := Guard.all [base,
    .fact "Urkunde über eines der weiteren Rechte in § 952 Absatz 2" (f.inCategory false) [otherDocumentSource],
    .fact "Kraft dieses weiteren Rechts kann eine Leistung gefordert werden"
      f.rightEntitlesToDemandPerformance [otherDocumentSource]]
  let own := Guard.all [.check "Der Rechtsinhaber ist benannt" !f.holder.isEmpty,
    .fact s!"{f.holder} ist Inhaber des verbrieften Rechts" f.holderOfRight]
  let extendsRight (r : ThirdPartyRight) := Guard.all [
    .check s!"Recht {r.id} von {r.holder} betrifft genau das verbriefte Recht {f.right}"
      (!r.id.isEmpty && !r.holder.isEmpty && r.underlyingRight == f.right),
    if r.holder == f.holder then
      .deny (.fact "Der beanspruchte Drittberechtigte ist selbst Inhaber des verbrieften Rechts" f.holderOfRight)
    else .top,
    .fact "Das konkrete Recht eines Dritten an dem verbrieften Recht besteht" r.rightExists [noteRightSource]]
  [⟨"952-note-owner", [noteOwnerSource], f.paper.id, .ownership f.holder, .all [note, own], none⟩,
   ⟨"952-other-document-owner", [otherDocumentSource], f.paper.id, .ownership f.holder,
      .all [other, own], none⟩] ++ rights.flatMap fun r =>
  [⟨"952-note-right", [noteRightSource], f.paper.id, .rightExtends r.id r.holder,
      .all [note, extendsRight r], none⟩,
   ⟨"952-other-document-right", [otherDocumentSource], f.paper.id, .rightExtends r.id r.holder,
      .all [other, extendsRight r], none⟩]

structure Context where
  origin : Possession.Thing
  product : Possession.Thing
  originOwner : String := ""
  ownerAtSeparation : Evidence := .unknown
  separation : Observation := .unknown
  productOrComponent : Evidence := .unknown
  applicable : Evidence := .unknown
  asOf : Moment
  deriving Repr

def Context.guard (c : Context) : Guard := .all [c.origin.identified, c.product.identified,
  c.product.isKind .movable ownerSource,
  .check "Ursprungssache und abgetrennter Gegenstand sind verschieden" (c.origin.id != c.product.id),
  .fact "Der Gegenstand war vor der Trennung Erzeugnis oder sonstiger Bestandteil genau dieser Sache"
    c.productOrComponent [ownerSource],
  .fact "Der Ausschnitt §§ 953 bis 957 gilt für diese Trennung" c.applicable,
  c.separation.seen c.asOf "Trennung von der Ursprungssache" [ownerSource]]

private def ordered (label : String) (first second : Observation)
    (strict : Bool) (refs : List String) : Guard :=
  match first, second with
  | .occurred a, .occurred b =>
    if strict && a.noLaterThan b && b.noLaterThan a then .fact label .unknown refs
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => .fact label .disputed refs
  | .absent, _ | _, .absent => .fact label .no refs
  | _, _ => .fact label .unknown refs

private def matching (c : Context) (origin product beneficiary : String) : Guard :=
  .check s!"Vorgang von {beneficiary} bezieht sich auf {c.product.id} aus {c.origin.id}"
    (origin == c.origin.id && product == c.product.id && !beneficiary.isEmpty)

inductive Route where
  | originOwner | right | possessor | permission | unauthorizedPermission
  deriving BEq, Repr

def Route.text : Route → String
  | .originOwner => "Eigentum an der Ursprungssache nach § 953"
  | .right => "Aneignungsrecht an fremder Sache nach § 954"
  | .possessor => "Eigenbesitz oder gleichgestellter Besitz nach § 955"
  | .permission => "Aneignungsgestattung nach § 956"
  | .unauthorizedPermission => "Aneignungsgestattung durch einen Nichtberechtigten nach § 957"

structure Title where
  holder : String
  route : Route
  deriving BEq, Repr

private def title (c : Context) (id : String) (refs : List String) (holder : String)
    (route : Route) (guard : Guard) (event : Observation) : Branch Title :=
  ⟨id, refs, c.product.id, ⟨holder, route⟩, guard, event.when?.bind Moment.tick?⟩

def ownerCandidate (c : Context) : Branch Title :=
  title c "953-owner-after-separation" [ownerSource] c.originOwner .originOwner
    (.all [c.guard, .check "Eigentümer zur Trennung ist bezeichnet" !c.originOwner.isEmpty,
      .fact s!"{c.originOwner} war bei der Trennung Eigentümer der Ursprungssache" c.ownerAtSeparation [ownerSource]])
    c.separation

structure AppropriationRight where
  id : String
  origin : String
  product : String
  holder : String
  originIsForeignToHolder : Evidence := .unknown
  rightInThingAtSeparation : Evidence := .unknown
  appropriationWithinRight : Evidence := .unknown
  deriving Repr

def rightCandidate (c : Context) (f : AppropriationRight) : Branch Title :=
  title c "954-appropriation-by-right" [rightSource] f.holder .right (.all [c.guard,
    matching c f.origin f.product f.holder, .check "Das konkrete Recht an der Sache ist bezeichnet" !f.id.isEmpty,
    .fact "Die Sache ist dem Rechtsinhaber fremd" f.originIsForeignToHolder [rightSource],
    .fact s!"{f.holder} hatte bei der Trennung das Recht {f.id} an der Ursprungssache"
      f.rightInThingAtSeparation [rightSource],
    .fact "Das Recht umfasst die Aneignung genau dieses Erzeugnisses oder Bestandteils"
      f.appropriationWithinRight [rightSource],
    if f.holder == c.originOwner then
      .deny (.fact "Der benannte Rechtsinhaber ist bei der Trennung Eigentümer der Ursprungssache"
        c.ownerAtSeparation [ownerSource])
    else .top]) c.separation

structure FaithAssessment where
  assessedAt : Observation := .unknown
  goodFaith : Evidence := .unknown
  learnedDefect : Observation := .unknown
  deriving Repr

private def FaithAssessment.atEvent (f : FaithAssessment) (event : Observation)
    (asOf : Moment) (defect : String) (refs : List String) : Guard :=
  .fact s!"Guter Glaube hinsichtlich {defect} zum maßgeblichen Ereignis" (match f.assessedAt, event with
    | .disputed, _ | _, .disputed => .disputed
    | .occurred reported, .occurred relevant =>
      if reported.noLaterThan relevant && relevant.noLaterThan reported && reported.noLaterThan asOf
      then f.goodFaith else .unknown
    | _, _ => .unknown) refs

private def FaithAssessment.defectBlocks (f : FaithAssessment) (atEvent separation : Observation)
    (asOf : Moment) (defect : String) (refs : List String) : Guard := .any [
  .deny (f.atEvent atEvent asOf defect refs),
  .all [f.learnedDefect.seen asOf s!"Tatsächlich vom Mangel {defect} erfahren" refs,
    ordered "Kenntnis wurde vor der Trennung erlangt" f.learnedDefect separation true refs]]

private def FaithAssessment.clearToAcquire (f : FaithAssessment) (atEvent separation : Observation)
    (asOf : Moment) (defect : String) (refs : List String) : Guard := .all [
  f.atEvent atEvent asOf defect refs,
  .deny (.all [f.learnedDefect.seen asOf s!"Tatsächlich vom Mangel {defect} erfahren" refs,
    ordered "Kenntnis wurde vor der Trennung erlangt" f.learnedDefect separation true refs])]

inductive PossessionKind where
  | own | forExerciseOfUseRight
  deriving BEq, Repr

structure FruitPossession where
  origin : String
  holder : String
  kind : PossessionKind
  fruits : Objects.YieldFacts
  acquired : Observation := .unknown
  qualifiedPossessionAcquired : Evidence := .unknown
  heldAtSeparation : Evidence := .unknown
  entitledToPosition : Evidence := .unknown
  anotherEntitledToFruitsByRight : Evidence := .unknown
  positionFaith : FaithAssessment := {}
  fruitRightFaith : FaithAssessment := {}
  loss : Option AcquisitivePrescription.Loss := none
  deriving Repr

private def materialFruit (c : Context) (f : Objects.YieldFacts) : Guard := .all [
  .check "Beurteilung nach § 99 betrifft genau das getrennte Erzeugnis und seine Ursprungssache"
    (f.origin == c.origin.id && f.yieldItem == c.product.id),
  .any (((Objects.yieldRules f).filter fun b => b.id == "material-fruit").map Branch.guard)]

private def FruitPossession.refs (f : FruitPossession) : List String :=
  if f.kind == .own then [possessorSource] else [possessorSource, usePossessionSource]

private def applyToUsePossession : Guard → Guard
  | .atom p => .atom { p with label := (p.label.replace "Eigenbesitzers" "Besitzers").replace "Eigenbesitz" "Besitz zur Ausübung des Nutzungsrechts" }
  | .neg condition => .neg (applyToUsePossession condition)
  | .conj left right => .conj (applyToUsePossession left) (applyToUsePossession right)
  | .disj left right => .disj (applyToUsePossession left) (applyToUsePossession right)
  | .constant value => .constant value

def continuedPossession (c : Context) (f : FruitPossession) : Guard :=
  match f.loss with
  | none => .bottom
  | some loss => .all [
      .check "Verlust und Wiedererlangung betreffen dieselbe Sache und die geprüfte Besitzperson"
        (loss.scope == ⟨c.origin.id, f.holder, .ownership⟩),
      .fact "Die bezeichnete Eigenbesitzposition oder gleichgestellte Besitzposition ist verloren gegangen"
        loss.lostEigenpossession [recoverySource],
      loss.event.seen c.asOf "Verlust der Besitzposition" [recoverySource],
      ordered "Der Verlust nach Beginn der Besitzposition lag vor der Trennung" loss.event c.separation true [recoverySource],
      ordered "Die Besitzposition bestand beim Verlust bereits" f.acquired loss.event true [recoverySource],
      let cure := AcquisitivePrescription.curedLoss
        { id := c.product.id, thing := c.origin, possessor := f.holder,
          against := c.originOwner, atTime := c.asOf, applicable := c.applicable } loss
      if f.kind == .forExerciseOfUseRight then applyToUsePossession cure else cure]

private def FruitPossession.base (c : Context) (f : FruitPossession) : Guard := .all [c.guard,
  matching c f.origin f.fruits.yieldItem f.holder,
  materialFruit c f.fruits,
  .fact (if f.kind == .own then "Besitz der Sache als eigene Sache bei Besitzerwerb"
    else "Besitz der Sache zum Zweck der Ausübung ihres Nutzungsrechts bei Besitzerwerb")
      f.qualifiedPossessionAcquired f.refs,
  f.acquired.seen c.asOf "Erwerb der qualifizierten Besitzposition" f.refs,
  ordered "Die Besitzposition war spätestens bei der Trennung erworben" f.acquired c.separation false f.refs]

private def FruitPossession.inPosition (c : Context) (f : FruitPossession) : Guard := .all [f.base c,
  .any [.fact s!"{f.holder} hatte die qualifizierte Besitzposition bei der Trennung"
      f.heldAtSeparation f.refs, continuedPossession c f]]

def fruitDefect (c : Context) (f : FruitPossession) : Guard :=
  let refs := [possessorDefectSource]
  let bad (faith : FaithAssessment) (subject : String) :=
    faith.defectBlocks f.acquired c.separation c.asOf subject refs
  .any [
    .all [.deny (.fact "Berechtigung zur Eigenbesitzposition oder zur gleichgestellten Position"
      f.entitledToPosition refs), bad f.positionFaith "eigene Besitzberechtigung"],
    .all [.fact "Ein anderer ist kraft Rechts an der Sache zum Fruchtbezug berechtigt"
      f.anotherEntitledToFruitsByRight refs, bad f.fruitRightFaith "fremdes Recht auf Fruchtbezug"]]

private def FruitPossession.clear (c : Context) (f : FruitPossession) : Guard :=
  let refs := [possessorDefectSource]
  let clear (faith : FaithAssessment) (subject : String) :=
    faith.clearToAcquire f.acquired c.separation c.asOf subject refs
  .all [
    .any [.fact "Berechtigung zur Eigenbesitzposition oder zur gleichgestellten Position"
      f.entitledToPosition refs, clear f.positionFaith "eigene Besitzberechtigung"],
    .any [.deny (.fact "Ein anderer ist kraft Rechts an der Sache zum Fruchtbezug berechtigt"
      f.anotherEntitledToFruitsByRight refs), clear f.fruitRightFaith "fremdes Recht auf Fruchtbezug"]]

def possessorCandidate (c : Context) (f : FruitPossession) : Branch Title :=
  title c "955-possession-fruit" f.refs f.holder .possessor
    (.all [f.inPosition c, f.clear c]) c.separation

def possessionFindings (c : Context) (f : FruitPossession) : List (Branch String) :=
  [⟨"955-defect-excludes-acquisition", [possessorDefectSource], c.product.id,
      s!"Ein festgestellter Rechtsmangel und fehlender guter Glaube oder rechtzeitige Kenntnis schließen den Erwerb von {f.holder} aus.",
      .all [f.inPosition c, fruitDefect c f], c.separation.when?.bind Moment.tick?⟩,
   ⟨"955-deemed-continuation", [recoverySource], c.origin.id,
      "Der bezeichnete Besitzverlust ist für diesen Fruchterwerb entsprechend § 940 Absatz 2 unschädlich.",
      .all [f.base c, continuedPossession c f], f.loss.bind (fun loss => loss.regained.when?.bind Moment.tick?)⟩]

inductive Grantor where
  | owner | entitledAtSeparation | unauthorized | unknown | disputed
  deriving BEq, Repr

structure Permission where
  id : String
  origin : String
  product : String
  giver : String
  recipient : String
  authority : Grantor
  granted : Observation := .unknown
  validApartFromAuthority : Evidence := .unknown
  sourcePossessionDelivered : Observation := .unknown
  entrustedAtSeparation : Evidence := .unknown
  productPossessionTaken : Observation := .unknown
  properProductSeizure : Evidence := .unknown
  revoked : Observation := .unknown
  validRevocationApartFromProtection : Evidence := .unknown
  giverObliged : Evidence := .unknown
  stillEntrustedAtRevocation : Evidence := .unknown
  faith : FaithAssessment := {}
  deriving Repr

private def Permission.authorityIs (p : Permission) (authority : Grantor) (refs : List String) : Guard :=
  let description := match authority with
    | .owner => "Gestattender war zur Gestattung Eigentümer der Ursprungssache"
    | .entitledAtSeparation => "Gestattendem stehen die Bestandteile bei Trennung aufgrund einer eigenen Rechtsposition zu"
    | .unauthorized => "Gestattender war zur konkreten Gestattung nicht berechtigt"
    | .unknown | .disputed => "Berechtigung zur Gestattung"
  .fact description (match p.authority with
    | .unknown => .unknown | .disputed => .disputed
    | known => if known == authority then .yes else .no) refs

private def Permission.scope (c : Context) (p : Permission) : Guard := .all [c.guard,
  matching c p.origin p.product p.recipient,
  .check "Gestattung und Gestattender sind bezeichnet, Empfänger ist eine andere Person"
    (!p.id.isEmpty && !p.giver.isEmpty && p.giver != p.recipient),
  .fact "Auf die Auseinandersetzung um genau diesen Gegenstand bezogene Gestattung ist im Übrigen wirksam"
    p.validApartFromAuthority [permissionSource],
  p.granted.seen c.asOf s!"Gestattung {p.id} von {p.giver} für {p.recipient}" [permissionSource],
  ordered "Anwendungsbereich des Pakets: Gestattung für den noch verbundenen Gegenstand"
    p.granted c.separation true [permissionSource]]

private def Permission.delivered (c : Context) (p : Permission) (limit : Observation) : Guard := .all [
  p.sourcePossessionDelivered.seen c.asOf "Besitz der Ursprungssache an den Empfänger überlassen" [permissionSource],
  ordered "Der Besitz war bis zum bezeichneten Ereignis bereits überlassen" p.sourcePossessionDelivered limit false
    [permissionSource]]

private def Permission.revocation (c : Context) (p : Permission) : Guard := .all [
  p.revoked.seen c.asOf "Widerruf der konkreten Gestattung" [protectedPermissionSource],
  ordered "Der Widerruf erging nach der Gestattung" p.granted p.revoked true [protectedPermissionSource],
  .fact "Bezeichneter Widerruf erfüllt die sonstigen Voraussetzungen"
    p.validRevocationApartFromProtection [protectedPermissionSource]]

def revocationProtection (c : Context) (p : Permission) : Guard := .all [p.delivered c p.revoked,
  .fact "Der Gestattende ist zur konkreten Gestattung verpflichtet" p.giverObliged [protectedPermissionSource],
  .fact "Empfänger war beim Widerruf weiterhin im ihm überlassenen Besitz der Ursprungssache"
    p.stillEntrustedAtRevocation [protectedPermissionSource]]

private def Permission.notRevoked (c : Context) (p : Permission) (acquisition : Observation) : Guard := .any [
  .deny (.all [p.revocation c,
    ordered "Ein Widerruf vor Erwerb liegt vor" p.revoked acquisition true [protectedPermissionSource]]),
  revocationProtection c p]

private def Permission.bySeparation (c : Context) (p : Permission) : Guard :=
  let stillHeld := Guard.fact "Empfänger hatte bei Trennung den ihm überlassenen Besitz an der Ursprungssache"
    p.entrustedAtSeparation [permissionSource]
  .all [p.delivered c c.separation,
    .any [stillHeld, .all [.deny stillHeld,
      .fact "Auswirkung eines vor der Trennung beendeten überlassenen Besitzes bleibt außerhalb der Besitzmodelle"
        .unknown [permissionSource]]],
    p.notRevoked c c.separation]

private def Permission.bySeizure (c : Context) (p : Permission) : Guard := .all [
  .deny (p.delivered c c.separation),
  p.productPossessionTaken.seen c.asOf "Besitz des bereits getrennten Gegenstands ergriffen" [permissionSource],
  ordered "Ergriffen wurde der bereits getrennte Gegenstand" c.separation p.productPossessionTaken false
    [permissionSource],
  .fact "Besitzergreifung durch den Empfänger am konkret getrennten Gegenstand ist rechtlich maßgeblich"
    p.properProductSeizure [permissionSource],
  p.notRevoked c p.productPossessionTaken]

/-- Gestattung und Überlassung der Ursprungssache sowie die Besitzergreifung des
    abgetrennten Gegenstands sind drei verschiedene Ereignisse. -/
def permissionCandidates (c : Context) (p : Permission) : List (Branch Title) :=
  let split (name : String) (grantor : Grantor) (route : Route) (refs : List String) :=
    let base := Guard.all [p.scope c, p.authorityIs grantor refs]
    let faith (anchor : Observation) := if grantor == .unauthorized then
        p.faith.clearToAcquire anchor c.separation c.asOf "fehlende Gestattungsbefugnis"
          [unauthorizedPermissionSource] else .top
    [title c s!"{name}-at-separation" refs p.recipient route
       (.all [base, p.bySeparation c, faith p.sourcePossessionDelivered]) c.separation,
     title c s!"{name}-at-seizure" refs p.recipient route
       (.all [base, p.bySeizure c, faith p.productPossessionTaken]) p.productPossessionTaken]
  split "956-owner" .owner .permission [permissionSource] ++
    split "956-entitled" .entitledAtSeparation .permission [permissionSource, futureOwnerSource] ++
    split "957-unauthorized" .unauthorized .unauthorizedPermission [permissionSource, unauthorizedPermissionSource]

def permissionFindings (c : Context) (p : Permission) : List (Branch String) :=
  let refs := [protectedPermissionSource]
  let authority := Guard.any [p.authorityIs .owner refs, p.authorityIs .entitledAtSeparation [futureOwnerSource],
    .all [p.authorityIs .unauthorized [unauthorizedPermissionSource],
      p.faith.clearToAcquire p.sourcePossessionDelivered c.separation c.asOf "fehlende Gestattungsbefugnis"
        [unauthorizedPermissionSource]]]
  let facts := Guard.all [p.scope c, p.revocation c, authority]
  [⟨"956-protected-against-revocation", refs, c.product.id,
      "Die Verpflichtung zur Gestattung und der fortdauernde überlassene Besitz sperren den Widerruf.",
      .all [facts, revocationProtection c p], p.revoked.when?.bind Moment.tick?⟩,
   ⟨"956-effective-revocation-before-separation", refs, c.product.id,
      "Der wirksame Widerruf erfolgte vor der Trennung ohne Widerrufssperre.",
      .all [facts, .deny (revocationProtection c p),
        ordered "Widerruf vor der Trennung" p.revoked c.separation true refs], p.revoked.when?.bind Moment.tick?⟩]

structure Docket where
  rights : List AppropriationRight := []
  possessors : List FruitPossession := []
  permissions : List Permission := []
  allRelevantRoutesRecorded : Evidence := .unknown
  deriving Repr

def candidates (c : Context) (d : Docket) : List (Branch Title) :=
  ownerCandidate c :: (d.rights.map (rightCandidate c) ++ d.possessors.map (possessorCandidate c) ++
    d.permissions.flatMap (permissionCandidates c))

/-- Ausdrücklicher Ausnahmebereich von §§ 953, 954 und 955 Absatz 1 Satz 1.
    Gestattung und Gutglaubenserwerb nach §§ 956, 957 bleiben untereinander gleichrangig. -/
def statutoryPriority (favored general : Route) : Bool :=
  match favored, general with
  | .right, .originOwner | .possessor, .originOwner | .possessor, .right => true
  | .permission, .originOwner | .permission, .right | .permission, .possessor => true
  | .unauthorizedPermission, .originOwner | .unauthorizedPermission, .right
  | .unauthorizedPermission, .possessor => true
  | _, _ => false

private def outranks (first second : Branch Title) : Bool :=
  statutoryPriority first.outcome.route second.outcome.route

private def independentSamePriority (first second : Branch Title) : Bool :=
  first.outcome.holder != second.outcome.holder && !outranks first second && !outranks second first

private def undefeated (allRoutes : List (Branch Title)) (finding : Branch Title) : Guard := .all [finding.guard,
  .deny (.any ((allRoutes.filter fun other => outranks other finding).map Branch.guard))]

def ownershipFindings (c : Context) (d : Docket) : List (Branch Title) :=
  let allRoutes := candidates c d
  let complete := Guard.fact "Der Aktenausschnitt enthält alle für diesen Eigentumswechsel relevanten Erwerbswege"
    d.allRelevantRoutesRecorded
  allRoutes.map fun b => { b with
    id := b.id ++ "-effective"
    guard := .all [undefeated allRoutes b, complete,
      .deny (.any ((allRoutes.filter fun other => independentSamePriority other b).map Branch.guard))] }

def priorityFindings (c : Context) (d : Docket) : List (Branch String) :=
  let allRoutes := candidates c d
  allRoutes.flatMap fun general => (allRoutes.filter fun special => outranks special general).map fun special =>
    ⟨"953-957-statutory-exception", general.sources ++ special.sources, c.product.id,
      s!"{special.outcome.route.text} für {special.outcome.holder} verdrängt im geprüften Zeitraum den Weg {general.outcome.route.text} für {general.outcome.holder}.",
      .all [general.guard, special.guard], special.eventAt⟩

def conflictFindings (c : Context) (d : Docket) : List (Branch String) :=
  let allRoutes := candidates c d
  let complete := Guard.fact "Der Aktenausschnitt enthält alle für diesen Eigentumswechsel relevanten Erwerbswege"
    d.allRelevantRoutesRecorded
  allRoutes.flatMap fun first =>
    (allRoutes.filter fun second => independentSamePriority first second && first.outcome.holder < second.outcome.holder).map
      fun second => ⟨"953-957-competing-exclusive-title", first.sources ++ second.sources, c.product.id,
        s!"Gleichrangige Wege stützen zugleich ausschließliches Eigentum von {first.outcome.holder} und {second.outcome.holder}.",
        .all [undefeated allRoutes first, undefeated allRoutes second, complete], none⟩

def findings (c : Context) (d : Docket) : List (Branch String) :=
  (candidates c d).map (fun b => b.map fun t => s!"Bedingter Erwerbsweg für {t.holder}: {t.route.text}.") ++
  (ownershipFindings c d).map (fun b => b.map fun t =>
    s!"Ausschließliches Eigentum von {t.holder} am Prüfzeitpunkt aus {t.route.text}.") ++
  priorityFindings c d ++ conflictFindings c d ++
  d.possessors.flatMap (possessionFindings c) ++ d.permissions.flatMap (permissionFindings c)

private def has (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && b.supported

private def unresolved (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && !b.supported && !(Guard.deny b.guard).established

private def demoDay (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip 2026 month day

private def mark (second : Fin 86400) : Moment := ⟨demoDay 5 1, second⟩

private def occurred (second : Fin 86400) : Observation := .occurred (mark second)

private def note : Document :=
  { paper := ⟨"Schuldschein S", .movable⟩, kind := .debtNote, right := "Darlehensforderung F",
    holder := "G", issuedAboutRight := .yes, holderOfRight := .yes }

private def pledge : ThirdPartyRight := ⟨"Pfandrecht P", "D", note.right, .yes⟩

private def letter (kind : DocumentKind) : Document :=
  { note with
    paper := ⟨"Brief B", .movable⟩
    kind
    right := "Grundpfandrecht H"
    rightEntitlesToDemandPerformance := .yes }

private def orchard : Context :=
  { origin := ⟨"Obstgrundstück O", .land⟩, product := ⟨"Apfelpartie A", .movable⟩, originOwner := "E",
    ownerAtSeparation := .yes, separation := occurred 100, productOrComponent := .yes,
    applicable := .yes, asOf := mark 150 }

private def closed : Docket := { allRelevantRoutesRecorded := .yes }

private def usufruct : AppropriationRight :=
  ⟨"R", orchard.origin.id, orchard.product.id, "N", .yes, .yes, .yes⟩

private def fruitPossession : FruitPossession :=
  { origin := orchard.origin.id, holder := "P", kind := .own,
    fruits := {
      yieldItem := orchard.product.id
      origin := orchard.origin.id
      originKind := .thing
      naturalProductOfThing := .yes
      proceedsAsIntended := .yes }
    acquired := occurred 10
    qualifiedPossessionAcquired := .yes, heldAtSeparation := .yes,
    entitledToPosition := .yes, anotherEntitledToFruitsByRight := .no }

private def initialGoodFaith : FaithAssessment := ⟨occurred 10, .yes, .absent⟩

private def wrongButIgnorant : FruitPossession :=
  { fruitPossession with entitledToPosition := .no, positionFaith := initialGoodFaith }

private def badPossessor : FruitPossession :=
  { wrongButIgnorant with positionFaith := { initialGoodFaith with goodFaith := .no } }

private def otherRightLearned : FruitPossession :=
  { fruitPossession with
    anotherEntitledToFruitsByRight := .yes
    fruitRightFaith := { initialGoodFaith with learnedDefect := occurred 70 } }

private def useRightPossession : FruitPossession := { fruitPossession with kind := .forExerciseOfUseRight }

private def recovered : FruitPossession :=
  { useRightPossession with
    heldAtSeparation := .no
    loss := some {
      scope := ⟨orchard.origin.id, fruitPossession.holder, .ownership⟩
      event := occurred 60
      lostEigenpossession := .yes
      involuntary := .yes
      regained := .occurred ⟨demoDay 5 2, 0⟩
      regainedEigenpossession := .yes
      actionFiled := .absent
      windowsResolved := .yes } }

private def researchCure : Context := { orchard with asOf := ⟨demoDay 5 3, 0⟩ }

private def noRecovery : FruitPossession :=
  { recovered with loss := recovered.loss.map fun loss => { loss with regained := .absent } }

private def grant : Permission :=
  { id := "Gestattung G", origin := orchard.origin.id, product := orchard.product.id, giver := "E", recipient := "K",
    authority := .owner, granted := occurred 20, validApartFromAuthority := .yes,
    sourcePossessionDelivered := occurred 30, entrustedAtSeparation := .yes,
    productPossessionTaken := .absent, properProductSeizure := .no, revoked := .absent,
    validRevocationApartFromProtection := .no, giverObliged := .no, stillEntrustedAtRevocation := .no }

private def grantForSeizure : Permission :=
  { grant with
    sourcePossessionDelivered := .absent
    entrustedAtSeparation := .no
    productPossessionTaken := occurred 120
    properProductSeizure := .yes }

private def protectedGrant : Permission :=
  { grant with
    revoked := occurred 80
    validRevocationApartFromProtection := .yes
    giverObliged := .yes
    stillEntrustedAtRevocation := .yes }

private def unprotectedGrant : Permission :=
  { protectedGrant with stillEntrustedAtRevocation := .no, entrustedAtSeparation := .no }

private def lateRevocation : Permission :=
  { protectedGrant with revoked := occurred 130, stillEntrustedAtRevocation := .no }

private def futureOwnerGrant : Permission := { grant with giver := usufruct.holder, authority := .entitledAtSeparation }

private def unauthorizedGrant : Permission :=
  { grant with giver := "U", authority := .unauthorized, faith := ⟨occurred 30, .yes, .absent⟩ }

private def unauthorizedForSeizure : Permission :=
  { grantForSeizure with giver := "U", authority := .unauthorized, faith := ⟨occurred 120, .yes, .absent⟩ }

theorem documentRightsFollowUnderlyingRights :
    has (documentRules note [pledge]) "952-note-owner" = true ∧
    has (documentRules note [pledge]) "952-note-right" = true ∧
    has (documentRules note [{ pledge with underlyingRight := "Fremde Forderung" }]) "952-note-right" = false ∧
    has (documentRules (letter .mortgageLetter) [{ pledge with underlyingRight := (letter .mortgageLetter).right }])
      "952-other-document-right" = true ∧
    unresolved (documentRules { (letter .otherPerformanceDocument) with rightEntitlesToDemandPerformance := .unknown } [])
      "952-other-document-owner" = true := by decide

theorem ownerAndRightExceptionChecked :
    has (ownershipFindings orchard closed) "953-owner-after-separation-effective" = true ∧
    has (ownershipFindings orchard { closed with rights := [usufruct] }) "954-appropriation-by-right-effective" = true ∧
    has (priorityFindings orchard { closed with rights := [usufruct] }) "953-957-statutory-exception" = true ∧
    has (conflictFindings orchard { closed with rights := [usufruct] }) "953-957-competing-exclusive-title" = false ∧
    unresolved (ownershipFindings orchard {}) "953-owner-after-separation-effective" = true := by decide

theorem qualifyingPossessionAndGoodFaithChecked :
    (possessorCandidate orchard fruitPossession).supported = true ∧
    (possessorCandidate orchard wrongButIgnorant).supported = true ∧
    (possessorCandidate orchard useRightPossession).supported = true ∧
    (possessorCandidate orchard badPossessor).supported = false ∧
    has (possessionFindings orchard badPossessor) "955-defect-excludes-acquisition" = true ∧
    has (possessionFindings orchard otherRightLearned) "955-defect-excludes-acquisition" = true ∧
    unresolved [possessorCandidate orchard { wrongButIgnorant with positionFaith := {} }] "955-possession-fruit" = true := by decide

theorem fruitScopeAndSeparateDefectsChecked :
    (possessorCandidate orchard { fruitPossession with
      fruits := { fruitPossession.fruits with originKind := .right, legalRelationshipProceeds := .yes } }).supported = false ∧
    (possessorCandidate orchard { fruitPossession with
      fruits := { fruitPossession.fruits with
        naturalProductOfThing := .no
        proceedsAsIntended := .no
        benefitFromUse := .yes } }).supported = false ∧
    (possessorCandidate orchard { fruitPossession with
      positionFaith := { initialGoodFaith with goodFaith := .no } }).supported = true ∧
    (possessorCandidate orchard { otherRightLearned with
      fruitRightFaith := { initialGoodFaith with learnedDefect := occurred 130 } }).supported = true := by decide

set_option maxRecDepth 8192 in
theorem recoveryAnalogyChecked :
    (possessorCandidate researchCure recovered).supported = true ∧
    has (possessionFindings researchCure recovered) "955-deemed-continuation" = true ∧
    (possessorCandidate researchCure noRecovery).supported = false ∧
    (possessorCandidate researchCure { recovered with loss := recovered.loss.map fun loss =>
      { loss with scope := { loss.scope with thing := "Andere Sache" } } }).supported = false := by decide

theorem possessionDeliveryAndLaterSeizureChecked :
    has (permissionCandidates orchard grant) "956-owner-at-separation" = true ∧
    has (permissionCandidates orchard grantForSeizure) "956-owner-at-seizure" = true ∧
    has (permissionCandidates orchard grantForSeizure) "956-owner-at-separation" = false ∧
    has (ownershipFindings { orchard with asOf := mark 110 }
      { closed with permissions := [grantForSeizure] }) "953-owner-after-separation-effective" = true ∧
    has (ownershipFindings orchard { closed with permissions := [grantForSeizure] }) "956-owner-at-seizure-effective" = true ∧
    has (conflictFindings orchard { closed with permissions := [grantForSeizure] }) "953-957-competing-exclusive-title" = false := by decide

theorem lateDeliveryDoesNotReplaceProductSeizure :
    let lateDelivery := { grantForSeizure with sourcePossessionDelivered := occurred 110 }
    has (permissionCandidates orchard lateDelivery) "956-owner-at-separation" = false ∧
    has (permissionCandidates orchard lateDelivery) "956-owner-at-seizure" = true := by decide

theorem revocationAndEntitledGrantorChecked :
    has (permissionFindings orchard protectedGrant) "956-protected-against-revocation" = true ∧
    has (permissionCandidates orchard protectedGrant) "956-owner-at-separation" = true ∧
    has (permissionFindings orchard unprotectedGrant) "956-effective-revocation-before-separation" = true ∧
    has (permissionCandidates orchard unprotectedGrant) "956-owner-at-separation" = false ∧
    has (permissionCandidates orchard lateRevocation) "956-owner-at-separation" = true ∧
    has (ownershipFindings orchard { closed with rights := [usufruct], permissions := [futureOwnerGrant] })
      "956-entitled-at-separation-effective" = true := by decide

theorem unauthorizedGrantNeedsFaithAtItsEvent :
    has (permissionCandidates orchard unauthorizedGrant) "957-unauthorized-at-separation" = true ∧
    has (permissionCandidates orchard unauthorizedForSeizure) "957-unauthorized-at-seizure" = true ∧
    has (permissionCandidates orchard { unauthorizedGrant with faith :=
      { unauthorizedGrant.faith with learnedDefect := occurred 90 } }) "957-unauthorized-at-separation" = false ∧
    unresolved (permissionCandidates orchard { unauthorizedGrant with faith :=
      { unauthorizedGrant.faith with assessedAt := occurred 100 } }) "957-unauthorized-at-separation" = true ∧
    has (permissionCandidates orchard { unauthorizedForSeizure with faith :=
      { unauthorizedForSeizure.faith with goodFaith := .no } }) "957-unauthorized-at-seizure" = false := by decide

theorem priorityHasNoReverseEdge (a b : Route) :
    statutoryPriority a b = true → statutoryPriority b a = false := by
  cases a <;> cases b <;> decide

theorem supportedTitleHasCandidate (c : Context) (d : Docket) (result : Branch Title)
    (reported : result ∈ ownershipFindings c d) (supported : result.supported = true) :
    ∃ basis ∈ candidates c d, basis.outcome = result.outcome ∧ basis.guard.Holds true := by
  unfold ownershipFindings at reported
  obtain ⟨basis, inCandidates, rfl⟩ := List.mem_map.mp reported
  have semantics := (Branch.supported_iff _).1 supported
  exact ⟨basis, inCandidates, rfl, semantics.1.1⟩

theorem competingSamePriorityIsVisible :
    has (conflictFindings orchard { closed with rights := [usufruct, { usufruct with id := "R2", holder := "Q" }] })
      "953-957-competing-exclusive-title" = true ∧
    has (ownershipFindings orchard { closed with rights := [usufruct, { usufruct with id := "R2", holder := "Q" }] })
      "954-appropriation-by-right-effective" = false := by decide

private def documentCase (id description : String) (d : Document) (rights : List ThirdPartyRight := []) : PackageCase :=
  { id, description, findings := (documentRules d rights).map (fun b => b.map DocumentEffect.text),
    issues := ["Verbriefte Rechtsinhaberschaft zum Prüfzeitpunkt und Berechtigung Dritter sind gesonderte Feststellungen."] }

private def productCase (id description : String) (c : Context) (d : Docket) : PackageCase :=
  { id, description, asOf := c.asOf.tick?, findings := findings c d,
    premises := [⟨"Die unter den Ableitungen sichtbaren Ereigniszeiten sind ausdrücklich feststehende Fallangaben",
      .yes, .casePremise, []⟩],
    issues := ["Geprüft sind Erwerb und Fortbestand im bezeichneten Ausschnitt. Andere Erwerbs- und Verlustgründe bleiben gesonderte Fragen."] }

private def withPossessor (p : FruitPossession) : Docket := { closed with possessors := [p] }

private def withPermission (p : Permission) : Docket := { closed with permissions := [p] }

private def removedSupport : Context :=
  { orchard with origin := ⟨"Förderanlage F", .movable⟩, product := ⟨"Schiene S", .movable⟩ }

private def supportPossession : FruitPossession :=
  { fruitPossession with
    origin := removedSupport.origin.id
    fruits := {
      yieldItem := removedSupport.product.id
      origin := removedSupport.origin.id
      originKind := .thing
      naturalProductOfThing := .no
      proceedsAsIntended := .no
      benefitFromUse := .yes } }

def package : Package where
  id := "acquisition-of-products"
  title := "§§ 952–957 BGB: Urkunden, Trennung, Aneignung und Fruchterwerb"
  cases := [
    documentCase "V-952-NOTE" "G ist Darlehensgläubiger, B verwahrt nur den über die Forderung ausgestellten Schuldschein. D hat ein Pfandrecht an dieser Forderung." note [pledge],
    documentCase "V-952-WRONG-RIGHT" "D hat ein Pfandrecht an einer anderen Forderung als der im Schuldschein bezeichneten." note [{ pledge with underlyingRight := "Andere Forderung" }],
    documentCase "V-952-MORTGAGE" "Verbriefte Hypothek H mit einem eigenen Recht von D an der Hypothek." (letter .mortgageLetter) [{ pledge with underlyingRight := (letter .mortgageLetter).right }],
    documentCase "V-952-LAND-CHARGE" "Grundschuldbrief über das Recht des bezeichneten Gläubigers." (letter .landChargeLetter),
    documentCase "V-952-ANNUITY" "Rentenschuldbrief über das Recht des bezeichneten Gläubigers." (letter .annuityLandChargeLetter),
    documentCase "V-952-OTHER-OPEN" "Bei der Urkunde über ein anderes Recht ist dessen Leistungsbezug offen." { (letter .otherPerformanceDocument) with rightEntitlesToDemandPerformance := .unknown },
    productCase "V-953-OWNER" "Die getrennten Äpfel bleiben beim Eigentümer E. Die möglichen Ausnahmen sind für diesen Sachverhalt ausgeschlossen." orchard closed,
    productCase "V-953-OPEN" "Für weitere Aneignungswege liegen noch keine vollständigen Angaben vor." orchard {},
    productCase "V-954-RIGHT" "N darf sich die Äpfel aufgrund seines Rechts an Es Grundstück aneignen." orchard { closed with rights := [usufruct] },
    productCase "V-954-WRONG-SCOPE" "Ns Recht ist belegt, umfasst aber nur andere Erzeugnisse." orchard { closed with rights := [{ usufruct with appropriationWithinRight := .no }] },
    productCase "V-954-COMPETING" "Künstlicher Prüfdatensatz mit zwei zugleich behaupteten exklusiven Aneignungsrechten und ohne auflösenden Befund." orchard { closed with rights := [usufruct, { usufruct with id := "R2", holder := "Q" }] },
    productCase "V-955-OWN" "P besitzt das Grundstück als eigenes. Die konkrete Partie ist eine Sachfrucht." orchard (withPossessor fruitPossession),
    productCase "V-955-INITIAL-FAITH" "P fehlt das Recht zum Eigenbesitz. P war beim Besitzerwerb gutgläubig und erfährt bis zur Trennung nichts von dem Mangel." orchard (withPossessor wrongButIgnorant),
    productCase "V-955-BAD-FAITH" "Das Recht zum Eigenbesitz fehlt und P war im Erwerbszeitpunkt insoweit bösgläubig." orchard (withPossessor badPossessor),
    productCase "V-955-OTHER-RIGHT" "N ist kraft Rechts zum Fruchtbezug berechtigt. P erfährt vor der Trennung davon." orchard { closed with rights := [usufruct], possessors := [otherRightLearned] },
    productCase "V-955-FAITH-OPEN" "P fehlt das Recht zum Eigenbesitz. Guter Glaube und spätere Kenntnis sind offen." orchard (withPossessor { wrongButIgnorant with positionFaith := {} }),
    productCase "V-955-ONLY-BENEFIT" "Die getrennte Schiene war Bestandteil der Förderanlage und hatte einen Gebrauchsvorteil. Sie war kein Erzeugnis und keine bestimmungsgemäße Ausbeute der Anlage." removedSupport (withPossessor supportPossession),
    productCase "V-955-USE-RIGHT" "P besitzt für die Ausübung seines Nutzungsrechts und erfüllt die übrigen Voraussetzungen." orchard (withPossessor useRightPossession),
    productCase "V-955-RECOVERY" "P hatte Besitz für die Ausübung seines Nutzungsrechts, verliert ihn gegen seinen Willen und erlangt ihn am Folgetag innerhalb der Jahresfrist zurück." researchCure (withPossessor recovered),
    productCase "V-955-NO-RECOVERY" "Die Feststellungen belegen einen unfreiwilligen Verlust. P erlangt die Sache bis zum Prüfzeitpunkt nicht zurück." researchCure (withPossessor noRecovery),
    productCase "V-956-ENTRUSTED" "E überlässt K den Besitz der Ursprungssache vor der Trennung und gestattet die Aneignung der Äpfel." orchard (withPermission grant),
    productCase "V-956-WAIT" "K erhält keinen Besitz der Ursprungssache. Die spätere Besitzergreifung der Äpfel liegt nach dem Prüfzeitpunkt." { orchard with asOf := mark 110 } (withPermission grantForSeizure),
    productCase "V-956-SEIZURE" "K erhält keinen Besitz der Ursprungssache, ergreift aber nach der Trennung Besitz an der Apfelpartie." orchard (withPermission grantForSeizure),
    productCase "V-956-LATE-DELIVERY" "K erhält den Besitz der Ursprungssache erstmals nach der Trennung und ergreift erst danach die getrennte Apfelpartie." orchard (withPermission { grantForSeizure with sourcePossessionDelivered := occurred 110 }),
    productCase "V-956-PROTECTED" "E versucht den Widerruf in einem Zeitpunkt, zu dem E verpflichtet ist und K noch im überlassenen Besitz steht." orchard (withPermission protectedGrant),
    productCase "V-956-REVOKED" "E ist verpflichtet, K hat zum Widerrufszeitpunkt vor der Trennung aber den überlassenen Besitz verloren." orchard (withPermission unprotectedGrant),
    productCase "V-956-LATE-REVOCATION" "K erwirbt bei der Trennung. Ein sonst qualifizierter Widerruf folgt zeitlich darauf." orchard (withPermission lateRevocation),
    productCase "V-956-ENTITLED" "N hätte bei Trennung aufgrund seines eigenen Aneignungsrechts Eigentum. N gestattet K die Aneignung und überlässt K den Besitz." orchard { closed with rights := [usufruct], permissions := [futureOwnerGrant] },
    productCase "V-957-DELIVERED" "U darf die Aneignung nicht gestatten. K ist bei der Überlassung der Ursprungssache gutgläubig und erfährt vor der Trennung nichts vom Mangel." orchard (withPermission unauthorizedGrant),
    productCase "V-957-SEIZURE" "U ist unberechtigt. K erhält keinen Besitz der Ursprungssache und ist bei der späteren Besitzergreifung der Bestandteile gutgläubig." orchard (withPermission unauthorizedForSeizure),
    productCase "V-957-LEARNED" "K ist zunächst gutgläubig bei Überlassung der Ursprungssache und erfährt den Mangel danach vor der Trennung." orchard (withPermission { unauthorizedGrant with faith := { unauthorizedGrant.faith with learnedDefect := occurred 90 } }),
    productCase "V-957-WRONG-TIME" "Bei überlassenem Besitz ist guter Glaube nur zur Trennung beurteilt. Die Gestattung stammt von U ohne Berechtigung." orchard (withPermission { unauthorizedGrant with faith := { unauthorizedGrant.faith with assessedAt := occurred 100 } }),
    productCase "V-957-BAD-AT-SEIZURE" "Ohne Überlassung der Ursprungssache fehlt K bei der späteren Besitzergreifung der gute Glaube an die Gestattungsbefugnis." orchard (withPermission { unauthorizedForSeizure with faith := { unauthorizedForSeizure.faith with goodFaith := .no } })]

end GermanLegalLean.BGB.AcquisitionOfProducts
