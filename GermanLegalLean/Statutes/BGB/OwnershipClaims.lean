import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.Possession

namespace GermanLegalLean.BGB.OwnershipClaims

open AvoidanceGrounds (Moment Observation)

def vindicationSource := "bgb.985.1.owner-claims-delivery"
def possessionDefenseSource := "bgb.986.1.1.possession-defense"
def unauthorizedGrantSource := "bgb.986.1.2.unauthorized-transfer-of-possession"
def assignmentDefenseSource := "bgb.986.2.1.defenses-against-assigned-claim"
def accruedUseSource := "bgb.987.1.1.uses-after-litigation"
def omittedUseSource := "bgb.987.2.1.culpably-omitted-uses"
def gratuitousSource := "bgb.988.1.gratuitous-possession"
def litigationDamageSource := "bgb.989.1.damage-after-litigation"
def acquisitionFaithSource := "bgb.990.1.1.bad-faith-at-acquisition"
def subsequentKnowledgeSource := "bgb.990.1.2.actual-knowledge-later"
def delaySource := "bgb.990.2.1.additional-default-liability"
def intermediaryUseSource := "bgb.991.1.1.restriction-for-mediated-uses"
def intermediaryDamageSource := "bgb.991.2.1.internal-liability-of-mediated-possessor"
def tortSource := "bgb.992.1.tortious-acquisition-of-possession"
def abnormalFruitSource := "bgb.993.1.1.abnormal-fruits"
def residualSource := "bgb.993.1.1.no-other-restitution-or-damages"
def allocationSource := "bgb.993.2.1.allocation-of-retained-fruits"

structure Position where
  thing : String
  owner : String
  possessor : String
  deriving BEq, Repr

structure Context where
  thing : Possession.Thing
  owner : String
  possessor : String
  asOf : Moment
  applicable : Evidence := .unknown
  deriving Repr

def Context.position (c : Context) : Position := ⟨c.thing.id, c.owner, c.possessor⟩

private def Context.identity (c : Context) : Guard := .all [c.thing.identified,
  .check "Eigentümer und Besitzer sind konkret bezeichnet und verschieden"
    (!c.owner.isEmpty && !c.possessor.isEmpty && c.owner != c.possessor),
  .fact "Zeitlicher und sachlicher Bezug der bezeichneten Eigentümer-Besitzer-Regel ist festgestellt" c.applicable]

private def branch (c : Context) (id : String) (refs : List String) (outcome : α) (guard : Guard)
    (event : Observation := .unknown) (subject : String := c.thing.id) : Branch α :=
  ⟨id, refs, subject, outcome, guard, event.when?.bind Moment.tick?⟩

private def ordered (label : String) (earlier later : Observation) (strict : Bool)
    (refs : List String) : Guard :=
  match earlier, later with
  | .occurred first, .occurred second =>
    if strict && first.noLaterThan second && second.noLaterThan first then .fact label .unknown refs
    else .check label (first.noLaterThan second)
  | .disputed, _ | _, .disputed => .fact label .disputed refs
  | .absent, _ | _, .absent => .fact label .no refs
  | _, _ => .fact label .unknown refs

private def sameInstant (assessed event : Observation) (refs : List String) : Guard :=
  let description := "Beurteilung liegt für den genauen maßgeblichen Zeitpunkt vor"
  .fact description (match assessed, event with
  | .occurred a, .occurred b => if a.noLaterThan b && b.noLaterThan a then .yes else .unknown
  | .disputed, _ | _, .disputed => .disputed
  | _, _ => .unknown) refs

private def complete (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  let stated := Guard.fact label evidence refs
  .any [stated, .all [.deny stated,
    .fact "Wegen ausdrücklich unvollständiger Feststellungen bleiben weitere Fallmerkmale zu klären" .unknown refs]]

structure Snapshot where
  position : Position
  assessedAt : Observation := .unknown
  ownsThing : Evidence := .unknown
  holdsThing : Evidence := .unknown
  noRightToPossessAgainstOwner : Evidence := .unknown
  deriving Repr

def Snapshot.ownerPossessor (c : Context) (f : Snapshot) (event : Observation) (refs : List String) : Guard := .all [
  c.identity, .check "Beurteilung betrifft genau denselben Gegenstand, Eigentümer und Besitzer" (f.position == c.position),
  sameInstant f.assessedAt event refs,
  .fact s!"{c.owner} war im maßgeblichen Zeitpunkt Eigentümer der Sache" f.ownsThing refs,
  .fact s!"{c.possessor} war im maßgeblichen Zeitpunkt Besitzer der Sache" f.holdsThing refs]

def Snapshot.vindicationSituation (c : Context) (f : Snapshot) (event : Observation) (refs : List String) : Guard := .all [
  f.ownerPossessor c event refs,
  .fact "Der Besitzer hatte in diesem Zeitpunkt gegenüber dem Eigentümer kein Recht zum Besitz"
    f.noRightToPossessAgainstOwner refs]

structure Intermediary where
  position : Position
  intermediary : String
  derivesPossessionFromIntermediary : Evidence := .unknown
  intermediaryHasRightAgainstOwner : Evidence := .unknown
  grantToPossessorAuthorized : Evidence := .unknown
  wantsPossessionBack : Evidence := .unknown
  canTakePossessionBack : Evidence := .unknown
  deriving Repr

inductive Mediation where
  | none | through (intermediary : Intermediary) | unknown | disputed
  deriving Repr

private def Intermediary.scope (c : Context) (f : Intermediary) (refs : List String) : Guard := .all [
  .check "Mittelbarer und unmittelbarer Beteiligter betreffen denselben Besitzverband und sind verschieden"
    (f.position == c.position && !f.intermediary.isEmpty && f.intermediary != c.possessor),
  .fact s!"{c.possessor} leitet den Besitz in diesem Verhältnis von {f.intermediary} ab"
    f.derivesPossessionFromIntermediary refs]

private def Mediation.exists (c : Context) (d : Mediation) (refs : List String) : Guard :=
  match d with
  | .none => .fact "Ein abgeleitetes mittelbares Besitzverhältnis ist ausgeschlossen" .no refs
  | .through f => f.scope c refs
  | .unknown => .fact "Bezeichnetes mittelbares Besitzverhältnis" .unknown refs
  | .disputed => .fact "Bezeichnetes mittelbares Besitzverhältnis" .disputed refs

structure AssignedObjection where
  position : Position
  assignedClaim : String
  acquiredUnder931 : Evidence := .unknown
  objectionAgainstAssignedClaim : Evidence := .unknown
  barsDeliveryInConsideredScope : Evidence := .unknown
  deriving Repr

inductive Assignment where
  | none | recorded (facts : AssignedObjection) | unknown | disputed
  deriving Repr

private def Assignment.objection (c : Context) (f : Assignment) : Guard :=
  let refs := [assignmentDefenseSource]
  match f with
  | .none => .fact "Eine relevante Einwendung aus einer Veräußerung nach § 931 ist ausgeschlossen" .no refs
  | .unknown => .fact "Erhebliche Einwendung gegen einen abgetretenen Herausgabeanspruch" .unknown refs
  | .disputed => .fact "Erhebliche Einwendung gegen einen abgetretenen Herausgabeanspruch" .disputed refs
  | .recorded a => .all [
      c.thing.isKind .movable assignmentDefenseSource,
      .check "Einwendung ist demselben Gegenstand und den Beteiligten genau zugeordnet"
        (a.position == c.position && !a.assignedClaim.isEmpty),
      .fact "Neuer Eigentümer erwarb nach § 931 durch Abtretung genau dieses Herausgabeanspruchs" a.acquiredUnder931 refs,
      .fact s!"Besitzer hat gegen {a.assignedClaim} eine ihm zustehende Einwendung"
        a.objectionAgainstAssignedClaim refs]

private def Assignment.bar (c : Context) (f : Assignment) : Guard :=
  match f with
  | .recorded a => .all [f.objection c, .fact "Einwendung sperrt die Herausgabe gerade im geprüften Umfang"
      a.barsDeliveryInConsideredScope [assignmentDefenseSource]]
  | _ => f.objection c

structure Recovery where
  status : Snapshot
  directRightAgainstOwner : Evidence := .unknown
  mediation : Mediation := .unknown
  assignment : Assignment := .unknown
  allRelevantDefensesAssessed : Evidence := .unknown
  deriving Repr

private def Recovery.indirectScope (c : Context) (f : Recovery) : Guard := .all [
  f.mediation.exists c [possessionDefenseSource],
  match f.mediation with
  | .through link => .fact "Mittelbarer Besitzer ist gegenüber dem Eigentümer zum Besitz berechtigt"
      link.intermediaryHasRightAgainstOwner [possessionDefenseSource]
  | _ => .top]

private def Recovery.authorizedGrant (f : Recovery) : Guard :=
  match f.mediation with
  | .through link => .fact "Mittelbarer Besitzer durfte gerade diesem Besitzer den Besitz überlassen"
      link.grantToPossessorAuthorized [unauthorizedGrantSource]
  | _ => .top

inductive DeliveryEffect where
  | ownerAgainstPossessor | ownRightDefense | derivativeDefense | assignmentObjection
  | deliveryToOwner | deliveryToIntermediary (holder : String)
  deriving Repr

def DeliveryEffect.text : DeliveryEffect → String
  | .ownerAgainstPossessor => "Eigentum des Anspruchstellers und Besitz des Anspruchsgegners tragen den Grundtatbestand des Herausgabeanspruchs."
  | .ownRightDefense => "Der Besitzer darf die Herausgabe wegen seines eigenen Besitzrechts verweigern."
  | .derivativeDefense => "Der Besitzer darf die Herausgabe aufgrund des in diesem Umfang abgeleiteten Besitzrechts verweigern."
  | .assignmentObjection => "Die konkret bezeichnete Einwendung gegen den abgetretenen Anspruch kann dem neuen Eigentümer entgegengehalten werden."
  | .deliveryToOwner => "Der Eigentümer kann die Herausgabe der bezeichneten Sache an sich verlangen."
  | .deliveryToIntermediary holder => s!"Der Eigentümer kann die Herausgabe an den mittelbaren Besitzer {holder} verlangen."

def recoveryRules (c : Context) (f : Recovery) : List (Branch DeliveryEffect) :=
  let root := f.status.ownerPossessor c (.occurred c.asOf) [vindicationSource]
  let direct := Guard.fact "Der Besitzer ist dem Eigentümer gegenüber selbst zum Besitz berechtigt"
    f.directRightAgainstOwner [possessionDefenseSource]
  let derivative := Guard.all [f.indirectScope c, f.authorizedGrant]
  let noFurther := Guard.all [root, .deny direct, .deny (f.assignment.bar c),
    complete "Alle für den Fall relevanten Einwendungen gegen die konkrete Herausgabe sind erfasst"
      f.allRelevantDefensesAssessed [possessionDefenseSource]]
  let special := match f.mediation with
    | .through link =>
      let context := Guard.all [noFurther, f.indirectScope c, .deny f.authorizedGrant]
      let willing := Guard.fact "Mittelbarer Besitzer will die Sache wieder übernehmen" link.wantsPossessionBack [unauthorizedGrantSource]
      let able := Guard.fact "Mittelbarer Besitzer kann die Sache wieder übernehmen" link.canTakePossessionBack [unauthorizedGrantSource]
      [branch c "986-return-to-intermediary" [unauthorizedGrantSource] (.deliveryToIntermediary link.intermediary)
          (.all [context, willing, able]),
       branch c "986-return-to-owner" [unauthorizedGrantSource] .deliveryToOwner
          (.all [context, .any [.deny willing, .deny able]])]
    | _ => []
  [branch c "985-owner-and-possessor" [vindicationSource] .ownerAgainstPossessor root,
   branch c "986-own-possession-defense" [possessionDefenseSource] .ownRightDefense (.all [root, direct]),
   branch c "986-derivative-possession-defense" [possessionDefenseSource] .derivativeDefense (.all [root, derivative]),
   branch c "986-assigned-claim-objection" [assignmentDefenseSource] .assignmentObjection (.all [root, f.assignment.objection c]),
   branch c "985-delivery-to-owner" [vindicationSource, possessionDefenseSource] .deliveryToOwner
      (.all [noFurther, .deny (f.indirectScope c)])] ++ special

structure Litigation where
  event : Observation := .unknown
  legallyPendingAgainstThisPossessor : Evidence := .unknown
  deriving Repr

structure PossessionHistory where
  position : Position
  acquired : Observation := .unknown
  acquisitionConcernsThisPossession : Evidence := .unknown
  faithAssessedAt : Observation := .unknown
  initiallyGoodFaithAsToPossessionRight : Evidence := .unknown
  knowledge : Observation := .unknown
  actuallyLearnedLackOfRight : Evidence := .unknown
  litigation : Litigation := {}
  deriving Repr

def PossessionHistory.base (c : Context) (h : PossessionHistory) (e : Observation) (refs : List String) : Guard := .all [
  .check "Besitzgeschichte ist gerade dem geprüften Besitzverhältnis zugeordnet" (h.position == c.position),
  h.acquired.seen c.asOf "Erwerb dieses Besitzes" refs,
  .fact "Besitzerwerb gehört zu dieser Besitzgeschichte" h.acquisitionConcernsThisPossession refs,
  ordered "Der Besitzerwerb ging dem geprüften Vorgang voraus oder fiel mit ihm zusammen" h.acquired e false refs]

def PossessionHistory.faith (h : PossessionHistory) : Guard :=
  let refs := [acquisitionFaithSource]
  let known := match h.faithAssessedAt, h.acquired with
    | .occurred assessment, .occurred acquisition =>
      if assessment.noLaterThan acquisition && acquisition.noLaterThan assessment
      then h.initiallyGoodFaithAsToPossessionRight else .unknown
    | .disputed, _ | _, .disputed => .disputed
    | _, _ => .unknown
  .fact "Guter Glaube bezüglich der Besitzberechtigung beim maßgeblichen Besitzerwerb" known refs

def PossessionHistory.knowledgeAt (c : Context) (h : PossessionHistory) (e : Observation) : Guard := .all [
  h.knowledge.seen c.asOf "Besitzer erlangte tatsächlich Kenntnis von seiner fehlenden Besitzberechtigung"
    [subsequentKnowledgeSource],
  ordered "Die später erlangte Kenntnis folgte dem Besitzerwerb" h.acquired h.knowledge true [subsequentKnowledgeSource],
  ordered "Der geprüfte Vorgang erfolgte ab Erlangung dieser Kenntnis" h.knowledge e false [subsequentKnowledgeSource],
  .fact "Feststellung ist tatsächliche Kenntnis der fehlenden Besitzberechtigung in diesem Verhältnis"
    h.actuallyLearnedLackOfRight [subsequentKnowledgeSource]]

def Litigation.before (c : Context) (l : Litigation) (e : Observation) (strict : Bool)
    (refs : List String) : Guard := .all [l.event.seen c.asOf "Eintritt der Rechtshängigkeit für das bezeichnete Besitzverhältnis" refs,
  .fact "Rechtshängigkeit ist bezüglich dieses Herausgabeanspruchs und dieses Besitzers wirksam"
    l.legallyPendingAgainstThisPossessor refs,
  ordered "Rechtshängigkeit liegt vor beziehungsweise im maßgeblichen Prüfzeitpunkt" l.event e strict refs]

structure IntermediaryHistory where
  intermediary : Intermediary
  history : PossessionHistory
  deriving Repr

inductive MediationHistory where
  | none | through (facts : IntermediaryHistory) | unknown | disputed
  deriving Repr

private def MediationHistory.scope (c : Context) (f : MediationHistory) : Guard :=
  match f with
  | .none => .bottom
  | .through history => history.intermediary.scope c [intermediaryUseSource, intermediaryDamageSource]
  | .unknown => .fact "Bezug zum mittelbaren Besitzer" .unknown [intermediaryUseSource]
  | .disputed => .fact "Bezug zum mittelbaren Besitzer" .disputed [intermediaryUseSource]

private def MediationHistory.inEffect (c : Context) (f : MediationHistory) (event : Observation) (refs : List String) : Guard :=
  match f with
  | .through facts => .all [facts.intermediary.scope c refs,
      facts.history.base { c with possessor := facts.intermediary.intermediary } event refs]
  | _ => f.scope c

private def MediationHistory.allows990Uses (c : Context) (f : MediationHistory) (event : Observation) : Guard :=
  match f with
  | .none => .top
  | .unknown => .fact "Bezug zum mittelbaren Besitzer für den § 990-Nutzungspfad" .unknown [intermediaryUseSource]
  | .disputed => .fact "Bezug zum mittelbaren Besitzer für den § 990-Nutzungspfad" .disputed [intermediaryUseSource]
  | .through facts =>
    let mid := { c with possessor := facts.intermediary.intermediary }
    let refs := [intermediaryUseSource]
    .all [f.inEffect c event refs,
      .any [.deny facts.history.faith, facts.history.knowledgeAt mid event,
        facts.history.litigation.before mid event false refs]]

inductive UseOfPossession where
  | asOwn | toExercisePurportedUseRight | other | unknown | disputed
  deriving Repr

structure GratuitousPossession where
  acquisitionGratuitous : Evidence := .unknown
  intent : UseOfPossession := .unknown
  purportedUseRightActuallyAbsent : Evidence := .unknown
  deriving Repr

private def GratuitousPossession.guard (f : GratuitousPossession) : Guard := .all [
  .fact "Besitzer erlangte den konkreten Besitz unentgeltlich" f.acquisitionGratuitous [gratuitousSource],
  match f.intent with
  | .asOwn => .fact "Person besitzt die Sache als eigene Sache" .yes [gratuitousSource]
  | .toExercisePurportedUseRight => .fact "Besitz dient der Ausübung eines tatsächlich nicht zustehenden Nutzungsrechts"
      f.purportedUseRightActuallyAbsent [gratuitousSource]
  | .other => .fact "Besitz erfolgt als eigene Sache oder zur Ausübung eines vermeintlichen Nutzungsrechts" .no [gratuitousSource]
  | .unknown => .fact "Zweck des unentgeltlichen Besitzes" .unknown [gratuitousSource]
  | .disputed => .fact "Zweck des unentgeltlichen Besitzes" .disputed [gratuitousSource]]

structure TortiousAcquisition where
  throughForbiddenSelfHelp : Evidence := .unknown
  throughCriminalAct : Evidence := .unknown
  deriving Repr

private def TortiousAcquisition.guard (f : TortiousAcquisition) : Guard := .any [
  .fact "Durch die bezeichnete verbotene Eigenmacht wurde dieser Besitz verschafft"
    f.throughForbiddenSelfHelp [tortSource],
  .fact "Durch die bezeichnete Straftat wurde dieser Besitz verschafft" f.throughCriminalAct [tortSource]]

structure Liability where
  history : PossessionHistory
  mediation : MediationHistory := .unknown
  gratuitous : GratuitousPossession := {}
  tortiousAcquisition : TortiousAcquisition := {}
  allRelevantLiabilityBasesAssessed : Evidence := .unknown
  deriving Repr

structure Occurrence where
  id : String
  event : Observation := .unknown
  startingPosition : Snapshot
  deriving Repr

def Occurrence.at (c : Context) (f : Occurrence) (h : PossessionHistory) (refs : List String) : Guard := .all [
  .check "Rechtsereignis ist bezeichnet" !f.id.isEmpty,
  f.event.seen c.asOf "Maßgebliches Ereignis im Eigentümer-Besitzer-Verhältnis" refs,
  f.startingPosition.vindicationSituation c f.event refs,
  h.base c f.event refs]

structure ActualUse where
  occurrence : Occurrence
  qualification : Objects.YieldFacts
  drawnByPossessor : Evidence := .unknown
  ordinaryFruitYield : Evidence := .unknown
  restitutionUnderEnrichmentRules : Evidence := .unknown
  deriving Repr

structure OmittedUse where
  occurrence : Occurrence
  qualification : Objects.YieldFacts
  obtainableInOrdinaryEconomy : Evidence := .unknown
  notDrawn : Evidence := .unknown
  culpablyOmitted : Evidence := .unknown
  deriving Repr

inductive HarmKind where
  | deterioration | loss | otherwiseCannotReturn | outside | unknown | disputed
  deriving Repr

structure Harm where
  occurrence : Occurrence
  kind : HarmKind := .unknown
  damageCausedByHarm : Evidence := .unknown
  culpableHarm : Evidence := .unknown
  responsibleToIntermediaryToThisExtent : Evidence := .unknown
  tortCompensationRequirements : Evidence := .unknown
  widerDelayLiabilityEstablished : Evidence := .unknown
  deriving Repr

private def yieldGuard (c : Context) (f : Objects.YieldFacts) (branchNames : List String) : Guard := .all [
  .check "Frucht oder Gebrauchsvorteil ist der bezeichneten Sache konkret zugeordnet" (f.origin == c.thing.id),
  .any (((Objects.yieldRules f).filter fun b => branchNames.contains b.id).map Branch.guard)]

private def ActualUse.base (c : Context) (f : ActualUse) (d : Liability) (refs : List String) : Guard := .all [
  f.occurrence.at c d.history refs,
  yieldGuard c f.qualification ["fruit-is-benefit", "use-provides-benefit"],
  .fact "Besitzer hat die konkrete Nutzung tatsächlich gezogen" f.drawnByPossessor refs]

private def OmittedUse.base (c : Context) (f : OmittedUse) (d : Liability) (refs : List String) : Guard := .all [
  f.occurrence.at c d.history refs,
  yieldGuard c f.qualification ["fruit-is-benefit", "use-provides-benefit"],
  .fact "Nutzung hätte nach ordnungsmäßiger Wirtschaft gezogen werden können" f.obtainableInOrdinaryEconomy refs,
  .fact "Besitzer hat diese mögliche Nutzung nicht gezogen" f.notDrawn refs]

private def Harm.base (c : Context) (f : Harm) (d : Liability) (refs : List String) : Guard := .all [
  f.occurrence.at c d.history refs,
  .fact "Sache verschlechterte sich, ging unter oder kann aus anderem Grund nicht herausgegeben werden"
    (match f.kind with
      | .deterioration | .loss | .otherwiseCannotReturn => .yes
      | .unknown => .unknown | .disputed => .disputed | .outside => .no) refs,
  .fact "Der konkret bezeichnete Schaden entstand infolge der Verschlechterung, des Untergangs oder der Unmöglichkeit"
    f.damageCausedByHarm refs]

inductive LiabilityEffect where
  | surrenderUses | replaceOmittedUses | reimburseDamage | surrenderByEnrichment | tortLawApplies
  | delayedDamage | noFurtherUseSurrender | noFurtherDamages | mediatedUseRestriction
  deriving BEq, Repr

def LiabilityEffect.text : LiabilityEffect → String
  | .surrenderUses => "Der Besitzer muss die konkret gezogene Nutzung dem Eigentümer herausgeben."
  | .replaceOmittedUses => "Der Besitzer muss dem Eigentümer die schuldhaft nicht gezogene Nutzung ersetzen."
  | .reimburseDamage => "Der Besitzer hat den bezeichneten Schaden im nachgewiesenen Haftungsumfang zu ersetzen."
  | .surrenderByEnrichment => "Die bezeichnete Nutzung oder Frucht ist nach den Regeln über ungerechtfertigte Bereicherung herauszugeben."
  | .tortLawApplies => "Für den Erwerb dieses Besitzes durch verbotene Eigenmacht oder Straftat gilt der deliktische Haftungsmaßstab."
  | .delayedDamage => "Die weitergehende, gesondert belegte Verzugshaftung bleibt unberührt."
  | .noFurtherUseSurrender => "Für die bezeichnete Nutzung entsteht im geprüften Restbereich keine Herausgabepflicht aus dem Eigentümer-Besitzer-Verhältnis."
  | .noFurtherDamages => "Für den bezeichneten Umfang entsteht im geprüften Restbereich keine Schadensersatzpflicht aus dem Eigentümer-Besitzer-Verhältnis."
  | .mediatedUseRestriction => "Die Voraussetzungen beim mittelbaren Besitzer begrenzen den § 990-Nutzungspfad in diesem Fall."

private def fromStart (c : Context) (d : Liability) (e : Occurrence) (make : String → List String → Guard → Branch LiabilityEffect)
    (base : Guard) (extra : Guard) (refs : List String) (key : String) : List (Branch LiabilityEffect) :=
  [make ("990-bad-faith-" ++ key) (acquisitionFaithSource :: refs)
      (.all [base, .deny d.history.faith, extra]),
   make ("990-known-later-" ++ key) (subsequentKnowledgeSource :: refs)
      (.all [base, d.history.knowledgeAt c e.event, extra])]

private def residualGuard (c : Context) (d : Liability) (e : Occurrence)
    (alternatives : List (Branch LiabilityEffect)) (refs : List String) : Guard := .all [
  e.at c d.history refs,
  complete "Die fallbezogen maßgeblichen Haftungsvoraussetzungen der §§ 987 bis 992 sind vollständig geprüft"
    d.allRelevantLiabilityBasesAssessed refs,
  .deny (d.history.litigation.before c e.event false refs), d.history.faith,
  .deny (d.history.knowledgeAt c e.event),
  .deny (.any (alternatives.map Branch.guard)), .deny d.tortiousAcquisition.guard]

def actualUseRules (c : Context) (d : Liability) (f : ActualUse) : List (Branch LiabilityEffect) :=
  let e := f.occurrence
  let subject := f.qualification.yieldItem
  let law := [accruedUseSource]
  let base := f.base c d law
  let allowUses := d.mediation.allows990Uses c e.event
  let fromLitigation := branch c "987-drawn-uses-after-litigation" law .surrenderUses
    (.all [base, d.history.litigation.before c e.event true law]) e.event subject
  let benefits990 := fromStart c d e (fun id refs guard => branch c id refs .surrenderUses guard e.event subject)
    base allowUses law "uses"
  let beforeLitigation := Guard.deny (d.history.litigation.before c e.event false [gratuitousSource])
  let gratuitous := branch c "988-restitution-of-gratuitous-uses" [gratuitousSource] .surrenderByEnrichment
    (.all [base, beforeLitigation, d.gratuitous.guard,
      .fact "Herausgabe der Nutzung ist nach dem Bereicherungsrecht geschuldet"
        f.restitutionUnderEnrichmentRules [gratuitousSource]]) e.event subject
  let other := fromLitigation :: (gratuitous :: benefits990)
  let remaining := Guard.all [residualGuard c d e other [residualSource], .deny d.gratuitous.guard]
  let unusual := Guard.all [yieldGuard c f.qualification ["material-fruit", "fruit-of-right", "fruit-of-legal-relationship"],
    .deny (.fact "Gezogene Frucht ist nach ordnungsmäßiger Wirtschaft als Ertrag der Sache anzusehen"
      f.ordinaryFruitYield [abnormalFruitSource])]
  other ++
    [branch c "991-mediated-use-restriction" [intermediaryUseSource] .mediatedUseRestriction
        (.all [base, d.mediation.scope c, .deny allowUses,
          .any [.deny d.history.faith, d.history.knowledgeAt c e.event]]) e.event subject,
     branch c "993-abnormal-fruits-restitution" [abnormalFruitSource] .surrenderByEnrichment
        (.all [base, remaining, unusual,
          .fact "Herausgabe der gezogenen ungewöhnlichen Frucht ist nach dem Bereicherungsrecht geschuldet"
            f.restitutionUnderEnrichmentRules [abnormalFruitSource]]) e.event subject,
     branch c "993-remaining-use-retained" [residualSource] .noFurtherUseSurrender
        (.all [base, remaining, .deny unusual]) e.event subject]

def omittedUseRules (c : Context) (d : Liability) (f : OmittedUse) : List (Branch LiabilityEffect) :=
  let e := f.occurrence
  let law := [omittedUseSource]
  let subject := f.qualification.yieldItem
  let base := f.base c d law
  let culpable := Guard.all [base,
    .fact "Verschulden des Besitzers bezieht sich auf den bezeichneten Ausfall" f.culpablyOmitted law]
  let allowUses := d.mediation.allows990Uses c e.event
  let fromLitigation := branch c "987-omitted-uses-after-litigation" law .replaceOmittedUses
    (.all [culpable, d.history.litigation.before c e.event true law]) e.event subject
  let benefits990 := fromStart c d e (fun id refs guard => branch c id refs .replaceOmittedUses guard e.event subject)
    culpable allowUses law "omitted-uses"
  let other := fromLitigation :: benefits990
  other ++ [branch c "993-no-replacement-for-omitted-use" [residualSource] .noFurtherDamages
    (.all [base, residualGuard c d e other [residualSource]]) e.event subject]

def damageRules (c : Context) (d : Liability) (f : Harm) : List (Branch LiabilityEffect) :=
  let e := f.occurrence
  let law := [litigationDamageSource]
  let base := f.base c d law
  let culpa := Guard.fact "Der Besitzer verursachte den bezeichneten schädigenden Vorgang schuldhaft"
    f.culpableHarm law
  let fromLitigation := branch c "989-damage-after-litigation" law .reimburseDamage
    (.all [base, culpa, d.history.litigation.before c e.event false law]) e.event e.id
  let damage990 := fromStart c d e (fun id refs guard => branch c id refs .reimburseDamage guard e.event e.id)
    (.all [base, culpa]) .top law "damage"
  let intermediary := branch c "991-internal-liability-for-damage" [intermediaryDamageSource] .reimburseDamage
    (.all [base, d.mediation.inEffect c e.event [intermediaryDamageSource], d.history.faith,
      .fact "Besitzer ist dem mittelbaren Besitzer gerade für diesen Schaden und Umfang verantwortlich"
        f.responsibleToIntermediaryToThisExtent [intermediaryDamageSource]]) e.event e.id
  let tort := branch c "992-tort-based-compensation" [tortSource] .reimburseDamage
    (.all [e.at c d.history [tortSource], d.tortiousAcquisition.guard,
      .fact "Konkreter Schadensersatzanspruch nach den Vorschriften über unerlaubte Handlungen ist rechtlich belegt"
        f.tortCompensationRequirements [tortSource]]) e.event e.id
  let delay := branch c "990-further-delay-damage" [delaySource] .delayedDamage
    (.all [e.at c d.history [delaySource], .fact "Weitergehende Verzugshaftung für genau diesen Schaden ist gesondert festgestellt"
      f.widerDelayLiabilityEstablished [delaySource]]) e.event e.id
  let other := [fromLitigation, intermediary, tort, delay] ++ damage990
  other ++
    [branch c "992-tort-requirements-apply" [tortSource] .tortLawApplies
        (.all [e.at c d.history [tortSource], d.tortiousAcquisition.guard]) d.history.acquired e.id,
     branch c "993-no-other-ebv-damages" [residualSource] .noFurtherDamages
        (.all [base, residualGuard c d e other [residualSource]]) e.event e.id]

/-- Bereits rechtlich feststehender Bezugszeitraum, in vollständigen Kalendertagen. -/
structure DayInterval where
  firstDay : Deadlines.Date
  firstDayAfter : Deadlines.Date
  deriving Repr

def DayInterval.numberOfDays (d : DayInterval) : Nat :=
  (d.firstDayAfter.toDaysSinceUNIXEpoch.val - d.firstDay.toDaysSinceUNIXEpoch.val).toNat

def DayInterval.commonDays (a b : DayInterval) : Nat :=
  let first := max a.firstDay.toDaysSinceUNIXEpoch.val b.firstDay.toDaysSinceUNIXEpoch.val
  let after := min a.firstDayAfter.toDaysSinceUNIXEpoch.val b.firstDayAfter.toDaysSinceUNIXEpoch.val
  (after - first).toNat

def DayInterval.contains (d : DayInterval) (day : Deadlines.Date) : Bool :=
  (compare d.firstDay day).isLE && (compare day d.firstDayAfter).isLT

inductive FruitKind where
  | productOrComponent | otherNonRecurring | regularlyRecurring | unknown | disputed
  deriving BEq, Repr

structure FruitAllocation where
  position : Position
  qualification : Objects.YieldFacts
  retainedUses : DayInterval
  useRetentionInPeriodEstablished : Evidence := .unknown
  specialDistributionApplies : Evidence := .unknown
  kind : FruitKind
  categoryLegallyEstablished : Evidence := .unknown
  separation : Observation := .unknown
  maturity : Observation := .unknown
  accrualPeriod : Option DayInterval := none
  legalDailyAllocation : Evidence := .unknown
  deriving Repr

private def FruitAllocation.caseGuard (f : FruitAllocation) (kind : FruitKind) : Guard :=
  .fact "Einschlägige Fruchtart für die Verteilung nach § 101" (match f.kind with
  | .unknown => .unknown | .disputed => .disputed | actual => if actual == kind then .yes else .no) [allocationSource]

private def withinInterval (c : Context) (e : Observation) (d : DayInterval) (label : String) : Guard := .all [
  e.seen c.asOf label [allocationSource],
  match e with
  | .occurred t => .check "Ereignis lag im belegten Bezugszeitraum" (d.contains t.day)
  | .disputed => .fact "Zeitliche Zuordnung im Bezugszeitraum" .disputed [allocationSource]
  | .absent => .bottom
  | .unknown => .fact "Zeitliche Zuordnung im Bezugszeitraum" .unknown [allocationSource]]

structure Fraction where
  numerator : Nat
  denominator : Nat
  deriving BEq, DecidableEq, Repr

def timeShare (entitled earned : DayInterval) : Fraction :=
  ⟨entitled.commonDays earned, earned.numberOfDays⟩

def retainedFruitRules (c : Context) (f : FruitAllocation) : List (Branch String) :=
  let refs := [allocationSource]
  let item := f.qualification.yieldItem
  let base := Guard.all [c.identity,
    .check "Bezeichneter Bezugszeitraum gilt für denselben Besitzer und dieselbe Sache" (c.position == f.position),
    yieldGuard c f.qualification ["material-fruit", "fruit-of-right", "fruit-of-legal-relationship"],
    .check "Belegter Bezugszeitraum umfasst mindestens einen vollen Kalendertag" (0 < f.retainedUses.numberOfDays),
    .fact "In genau diesem Zeitraum verbleiben diesem Besitzer nach § 993 die Nutzungen"
      f.useRetentionInPeriodEstablished refs,
    .deny (.fact "Es gilt eine andere gesetzliche oder rechtlich maßgebliche Verteilungsregel"
      f.specialDistributionApplies refs),
    .fact "Einordnung der Frucht in die bezeichnete Gruppe des § 101 ist rechtlich belegt"
      f.categoryLegallyEstablished refs]
  let share := f.accrualPeriod.map (timeShare f.retainedUses)
  let periodic := match f.accrualPeriod with
    | none => .fact "Rechtlich bestimmter Ertragszeitraum für regelmäßige Früchte" .unknown refs
    | some earned => .all [.check "Der Ertragszeitraum umfasst eine positive Zahl von Kalendertagen" (0 < earned.numberOfDays),
        .fact "Daueranteil wird im konkreten Ertragszeitraum nach vollen Tagen bemessen" f.legalDailyAllocation refs]
  let rendered := share.map fun fraction => s!"Dem Besitzer gebührt an der regelmäßig wiederkehrenden Frucht der Zeitanteil {fraction.numerator}/{fraction.denominator}."
  [branch c "993-101-production-during-retention" refs
      "Dem Besitzer gebührt im belegten Zeitraum die bei Trennung zugeordnete Frucht."
      (.all [base, f.caseGuard .productOrComponent,
        withinInterval c f.separation f.retainedUses "Erzeugnis oder Bestandteil wurde getrennt"]) f.separation item,
   branch c "993-101-maturity-during-retention" refs
      "Dem Besitzer gebührt die während der Berechtigung fällig gewordene andere Frucht."
      (.all [base, f.caseGuard .otherNonRecurring,
        withinInterval c f.maturity f.retainedUses "Andere Frucht wurde fällig"]) f.maturity item,
   branch c "993-101-time-share" refs (rendered.getD "Der Zeitanteil der regelmäßig wiederkehrenden Frucht ist offen.")
      (.all [base, f.caseGuard .regularlyRecurring, periodic]) (subject := item)]

private def has (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && b.supported

private def unresolved (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && !b.supported && !(Guard.deny b.guard).established

private def date (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip 2026 month day

private def time (sec : Fin 86400) : Moment := ⟨date 1 1, sec⟩
private def observed (sec : Fin 86400) : Observation := .occurred (time sec)
private def onDay (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation := .occurred ⟨date month day, 0⟩

private def orchard : Context := ⟨⟨"Obstgrundstück G", .land⟩, "E", "B", time 250, .yes⟩
private def wagon : Context := { orchard with thing := ⟨"Erntewagen W", .movable⟩ }
private def snapshot (c : Context) (examined : Observation) : Snapshot := ⟨c.position, examined, .yes, .yes, .yes⟩
private def transaction (id : String) (second : Fin 86400) : Occurrence :=
  ⟨id, observed second, snapshot orchard (observed second)⟩

private def intermediary : Intermediary := ⟨orchard.position, "M", .yes, .no, .no, .yes, .yes⟩
private def deliveryIntermediary : Intermediary :=
  { intermediary with position := wagon.position, intermediaryHasRightAgainstOwner := .yes }

private def recovery : Recovery :=
  ⟨{ snapshot wagon (.occurred wagon.asOf) with noRightToPossessAgainstOwner := .unknown }, .no, .none, .none, .yes⟩

private def adverseAssignment : Recovery :=
  { recovery with assignment := .recorded ⟨wagon.position, "Abgetretener Anspruch A", .yes, .yes, .yes⟩ }

private def simpleHistory : PossessionHistory :=
  ⟨orchard.position, observed 10, .yes, observed 10, .yes, .absent, .no, ⟨.absent, .no⟩⟩

private def quiet : Liability := {
  history := simpleHistory, mediation := .none,
  gratuitous := ⟨.no, .other, .no⟩, tortiousAcquisition := ⟨.no, .no⟩, allRelevantLiabilityBasesAssessed := .yes }

private def pending : Liability := { quiet with history := { simpleHistory with litigation := ⟨observed 100, .yes⟩ } }

private def firstBad : Liability := { quiet with history := { simpleHistory with initiallyGoodFaithAsToPossessionRight := .no } }

private def learnsLater : Liability :=
  { quiet with history := { simpleHistory with knowledge := observed 90, actuallyLearnedLackOfRight := .yes } }

private def midHistory : PossessionHistory :=
  { simpleHistory with
    position := { orchard.position with possessor := intermediary.intermediary }
    acquired := observed 5
    faithAssessedAt := observed 5 }

private def mediatedBad : Liability := { firstBad with mediation := .through ⟨intermediary, midHistory⟩ }

private def bothKnow : Liability :=
  { mediatedBad with mediation := .through ⟨intermediary, { midHistory with
      knowledge := observed 80
      actuallyLearnedLackOfRight := .yes }⟩ }

private def fruit : Objects.YieldFacts :=
  ⟨"Apfelpartie A", orchard.thing.id, .thing, .yes, .yes, .no, .no, .no⟩

private def useBenefit : Objects.YieldFacts :=
  ⟨"Eigennutzung N", orchard.thing.id, .thing, .no, .no, .no, .no, .yes⟩

private def harvested : ActualUse := ⟨transaction "Ernte V" 120, fruit, .yes, .yes, .yes⟩
private def beforeLitigation : ActualUse := { harvested with occurrence := transaction "Frühere Ernte R" 60 }
private def skipped : OmittedUse := ⟨transaction "Ausgebliebene Ernte A" 130, fruit, .yes, .yes, .yes⟩
private def damaged : Harm := ⟨transaction "Beschädigung S" 125, .deterioration, .yes, .yes, .no, .no, .no⟩
private def earlyDamage : Harm := { damaged with occurrence := transaction "Frühe Beschädigung S2" 55 }

private def internalDamage : Harm := { earlyDamage with culpableHarm := .no, responsibleToIntermediaryToThisExtent := .yes }

private def lateIntermediary : Liability :=
  { quiet with mediation := .through ⟨intermediary, { midHistory with acquired := observed 65, faithAssessedAt := observed 65 }⟩ }

private def freeOwnership : Liability := { quiet with gratuitous := ⟨.yes, .asOwn, .no⟩ }
private def freePurportedUse : Liability := { quiet with gratuitous := ⟨.yes, .toExercisePurportedUseRight, .yes⟩ }

private def overYield : ActualUse := { harvested with ordinaryFruitYield := .no }
private def livedThere : ActualUse := { harvested with qualification := useBenefit, ordinaryFruitYield := .unknown }

private def allocationContext : Context := { orchard with asOf := ⟨date 2 3, 0⟩ }
private def days : DayInterval := ⟨date 1 10, date 1 20⟩
private def january : DayInterval := ⟨date 1 1, date 2 1⟩

private def rentFruit : Objects.YieldFacts :=
  ⟨"Regelmäßiges Nutzungsentgelt R", orchard.thing.id, .thing, .no, .no, .no, .yes, .no⟩

private def retained : FruitAllocation :=
  { position := orchard.position, qualification := fruit, retainedUses := days, useRetentionInPeriodEstablished := .yes,
    specialDistributionApplies := .no, kind := .productOrComponent, categoryLegallyEstablished := .yes,
    separation := onDay 1 15 }

private def dueFruit : FruitAllocation :=
  { retained with
    qualification := { rentFruit with yieldItem := "Einmaliger Ertrag E" }
    kind := .otherNonRecurring
    maturity := onDay 1 17 }

private def proportionalFruit : FruitAllocation :=
  { retained with
    qualification := rentFruit
    kind := .regularlyRecurring
    accrualPeriod := some january
    legalDailyAllocation := .yes }

theorem recoveryRightsAndDirectionsChecked :
    has (recoveryRules wagon recovery) "985-delivery-to-owner" = true ∧
    has (recoveryRules wagon { recovery with directRightAgainstOwner := .yes }) "986-own-possession-defense" = true ∧
    has (recoveryRules wagon { recovery with directRightAgainstOwner := .yes }) "985-delivery-to-owner" = false ∧
    has (recoveryRules wagon { recovery with mediation := .through { deliveryIntermediary with grantToPossessorAuthorized := .yes } })
      "986-derivative-possession-defense" = true ∧
    has (recoveryRules wagon { recovery with mediation := .through deliveryIntermediary }) "986-return-to-intermediary" = true ∧
    has (recoveryRules wagon { recovery with mediation := .through deliveryIntermediary }) "986-return-to-owner" = false ∧
    has (recoveryRules wagon { recovery with mediation := .through { deliveryIntermediary with wantsPossessionBack := .no } })
      "986-return-to-owner" = true ∧
    unresolved (recoveryRules wagon { recovery with mediation := .through { deliveryIntermediary with wantsPossessionBack := .unknown } })
      "986-return-to-intermediary" = true ∧
    has (recoveryRules wagon adverseAssignment) "986-assigned-claim-objection" = true ∧
    has (recoveryRules wagon adverseAssignment) "985-delivery-to-owner" = false := by decide

theorem litigationRequiresRelevantEventAndFault :
    has (actualUseRules orchard pending harvested) "987-drawn-uses-after-litigation" = true ∧
    has (actualUseRules orchard pending beforeLitigation) "987-drawn-uses-after-litigation" = false ∧
    has (omittedUseRules orchard pending skipped) "987-omitted-uses-after-litigation" = true ∧
    has (omittedUseRules orchard pending { skipped with culpablyOmitted := .no }) "987-omitted-uses-after-litigation" = false ∧
    has (damageRules orchard pending damaged) "989-damage-after-litigation" = true ∧
    has (damageRules orchard pending earlyDamage) "989-damage-after-litigation" = false ∧
    has (damageRules orchard pending { damaged with damageCausedByHarm := .no }) "989-damage-after-litigation" = false := by decide

theorem gratuitousPossessionRequiresScopeAndValuation :
    has (actualUseRules orchard freeOwnership beforeLitigation) "988-restitution-of-gratuitous-uses" = true ∧
    has (actualUseRules orchard freePurportedUse beforeLitigation) "988-restitution-of-gratuitous-uses" = true ∧
    has (actualUseRules orchard { freePurportedUse with gratuitous := ⟨.yes, .toExercisePurportedUseRight, .no⟩ } beforeLitigation)
      "988-restitution-of-gratuitous-uses" = false ∧
    has (actualUseRules orchard quiet beforeLitigation) "988-restitution-of-gratuitous-uses" = false ∧
    unresolved (actualUseRules orchard freeOwnership { beforeLitigation with restitutionUnderEnrichmentRules := .unknown })
      "988-restitution-of-gratuitous-uses" = true := by decide

theorem knowledgeOnlyChangesLaterLiability :
    has (actualUseRules orchard firstBad beforeLitigation) "990-bad-faith-uses" = true ∧
    has (actualUseRules orchard learnsLater beforeLitigation) "990-known-later-uses" = false ∧
    has (actualUseRules orchard learnsLater harvested) "990-known-later-uses" = true ∧
    has (damageRules orchard learnsLater earlyDamage) "990-known-later-damage" = false ∧
    has (damageRules orchard learnsLater damaged) "990-known-later-damage" = true ∧
    has (damageRules orchard quiet { damaged with widerDelayLiabilityEstablished := .yes }) "990-further-delay-damage" = true := by decide

theorem intermediaryRestrictionDoesNotEraseDamage :
    has (actualUseRules orchard mediatedBad harvested) "991-mediated-use-restriction" = true ∧
    has (actualUseRules orchard mediatedBad harvested) "990-bad-faith-uses" = false ∧
    has (actualUseRules orchard bothKnow harvested) "990-bad-faith-uses" = true ∧
    has (damageRules orchard mediatedBad damaged) "990-bad-faith-damage" = true ∧
    has (damageRules orchard { quiet with mediation := .through ⟨intermediary, midHistory⟩ } internalDamage)
      "991-internal-liability-for-damage" = true ∧
    has (damageRules orchard { quiet with mediation := .through ⟨intermediary, midHistory⟩ }
      { internalDamage with responsibleToIntermediaryToThisExtent := .no }) "991-internal-liability-for-damage" = false ∧
    has (damageRules orchard lateIntermediary internalDamage) "991-internal-liability-for-damage" = false := by decide

theorem tortAndResidualEffectsChecked :
    has (damageRules orchard { quiet with tortiousAcquisition := ⟨.yes, .no⟩ } damaged) "992-tort-requirements-apply" = true ∧
    has (damageRules orchard { quiet with tortiousAcquisition := ⟨.no, .yes⟩ }
      { damaged with tortCompensationRequirements := .yes }) "992-tort-based-compensation" = true ∧
    has (actualUseRules orchard quiet harvested) "993-remaining-use-retained" = true ∧
    has (actualUseRules orchard quiet overYield) "993-abnormal-fruits-restitution" = true ∧
    has (actualUseRules orchard quiet livedThere) "993-abnormal-fruits-restitution" = false ∧
    has (actualUseRules orchard quiet livedThere) "993-remaining-use-retained" = true ∧
    has (damageRules orchard quiet damaged) "993-no-other-ebv-damages" = true ∧
    unresolved (actualUseRules orchard { quiet with allRelevantLiabilityBasesAssessed := .no } harvested)
      "993-remaining-use-retained" = true ∧
    has (actualUseRules orchard pending harvested) "993-remaining-use-retained" = false ∧
    has (damageRules orchard pending { damaged with culpableHarm := .no }) "993-no-other-ebv-damages" = false := by decide

set_option maxRecDepth 8192 in
theorem retainedFruitsDistinguishSeparationMaturityAndTimeShare :
    has (retainedFruitRules allocationContext retained) "993-101-production-during-retention" = true ∧
    has (retainedFruitRules allocationContext { retained with separation := onDay 1 20 }) "993-101-production-during-retention" = false ∧
    has (retainedFruitRules allocationContext dueFruit) "993-101-maturity-during-retention" = true ∧
    has (retainedFruitRules allocationContext { dueFruit with maturity := onDay 1 20 }) "993-101-maturity-during-retention" = false ∧
    has (retainedFruitRules allocationContext proportionalFruit) "993-101-time-share" = true ∧
    timeShare days january = ⟨10, 31⟩ ∧
    unresolved (retainedFruitRules allocationContext { proportionalFruit with useRetentionInPeriodEstablished := .unknown })
      "993-101-time-share" = true := by decide

private def demo (id description : String) (c : Context) (findings : List (Branch String)) : PackageCase :=
  { id, description, findings, asOf := c.asOf.tick?,
    issues := ["Geprüft sind die bezeichnete Sache, Besitzposition und Rechtsfolge. Anspruchsumfang und Ansprüche aus anderen Rechtsverhältnissen sind getrennt zu beurteilen."] }

private def retrieval (id description : String) (f : Recovery) : PackageCase :=
  demo id description wagon ((recoveryRules wagon f).map (·.map DeliveryEffect.text))

private def assessedUses (id description : String) (d : Liability) (f : ActualUse) : PackageCase :=
  demo id description orchard ((actualUseRules orchard d f).map (·.map LiabilityEffect.text))

private def assessedHarm (id description : String) (d : Liability) (f : Harm) : PackageCase :=
  demo id description orchard ((damageRules orchard d f).map (·.map LiabilityEffect.text))

def package : Package where
  id := "ownership-claims"
  title := "§§ 985–993 BGB: Herausgabe, Nutzungen und Schäden im Eigentümer-Besitzer-Verhältnis"
  cases := [
    retrieval "V-985-DELIVERY" "E ist Eigentümer, B Besitzer. Im vollständig beurteilten Sachverhalt steht kein einschlägiges Besitzrecht oder Abtretungshindernis entgegen." recovery,
    retrieval "V-985-OWNERSHIP-OPEN" "Der aktuelle Besitz von B ist belegt. Das Eigentum von E ist noch ungeklärt." { recovery with status := { recovery.status with ownsThing := .unknown } },
    retrieval "V-986-DIRECT-RIGHT" "B hat ein eigenes Besitzrecht gegenüber Eigentümer E." { recovery with directRightAgainstOwner := .yes },
    retrieval "V-986-DERIVED-RIGHT" "B leitet den Besitz von M ab. M ist gegenüber E berechtigt und darf B den Besitz überlassen." { recovery with mediation := .through { deliveryIntermediary with grantToPossessorAuthorized := .yes } },
    retrieval "V-986-RETURN-TO-INTERMEDIARY" "M ist gegenüber E zum Besitz berechtigt, durfte B den Besitz aber nicht überlassen. M kann und will die Sache wieder übernehmen." { recovery with mediation := .through deliveryIntermediary },
    retrieval "V-986-RETURN-TO-OWNER" "M durfte den Besitz nicht weiterüberlassen und will ihn nach belegten Umständen nicht wieder übernehmen." { recovery with mediation := .through { deliveryIntermediary with wantsPossessionBack := .no } },
    retrieval "V-986-DIRECTION-OPEN" "Die Besitzüberlassung war unbefugt. Ob M den Besitz wieder übernehmen will, bleibt offen." { recovery with mediation := .through { deliveryIntermediary with wantsPossessionBack := .unknown } },
    retrieval "V-986-ASSIGNMENT-OBJECTION" "E erwarb nach § 931. B hat gegen den abgetretenen Herausgabeanspruch eine rechtlich zugeordnete und für den geprüften Umfang sperrende Einwendung." adverseAssignment,
    assessedUses "V-987-DRAWN-AFTER-LITIGATION" "B zieht die bezeichnete Frucht nach Eintritt der Rechtshängigkeit des Herausgabeanspruchs." pending harvested,
    assessedUses "V-987-EARLIER-DRAW" "Bei sonst gleichen Beurteilungen liegt die Ernte vor dem gerichtlichen Zeitpunkt." pending beforeLitigation,
    demo "V-987-OMITTED" "B versäumt nach Eintritt der Rechtshängigkeit schuldhaft die Gelegenheit zu einer ordnungsmäßig möglichen Einnahme der Ernte." orchard
      ((omittedUseRules orchard pending skipped).map (·.map LiabilityEffect.text)),
    demo "V-987-NO-FAULT" "Bei der nach Rechtshängigkeit unterbliebenen Ernte ist ein Verschulden ausdrücklich verneint." orchard
      ((omittedUseRules orchard pending { skipped with culpablyOmitted := .no }).map (·.map LiabilityEffect.text)),
    assessedUses "V-988-GRATUITOUS-OWN" "B hat den Besitz unentgeltlich erlangt, besitzt als eigene Sache und zieht eine Nutzung vor Rechtshängigkeit. Die bereicherungsrechtlichen Rückgabevoraussetzungen sind belegt." freeOwnership beforeLitigation,
    assessedUses "V-988-PURPORTED-USE" "B erlangt den Besitz unentgeltlich zur Ausübung eines tatsächlich nicht bestehenden Nutzungsrechts." freePurportedUse beforeLitigation,
    assessedUses "V-988-ENRICHMENT-OPEN" "Besitz ist unentgeltlich und wird als eigene Sache ausgeübt. Der bereicherungsrechtliche Umfang ist offen." freeOwnership { beforeLitigation with restitutionUnderEnrichmentRules := .unknown },
    assessedHarm "V-989-DAMAGE" "B verschlechtert die Sache schuldhaft nach Rechtshängigkeit. Der dadurch verursachte Schaden ist festgestellt." pending damaged,
    assessedHarm "V-989-EARLY-DAMAGE" "Die vergleichbare Beschädigung geschieht vor Rechtshängigkeit." pending earlyDamage,
    assessedHarm "V-989-NO-CAUSATION" "Verschlechterung und Nachteil sind belegt, ein ursächlicher Zusammenhang ist aber ausdrücklich verneint." pending { damaged with damageCausedByHarm := .no },
    assessedUses "V-990-INITIAL-BAD-FAITH" "B war beim Besitzerwerb hinsichtlich des Besitzrechts bösgläubig. Rechtshängigkeit ist noch nicht eingetreten." firstBad beforeLitigation,
    assessedHarm "V-990-INITIAL-BAD-DAMAGE" "Bei bösgläubigem Besitzerwerb verursacht B einen schuldhaften Schaden in der Zeit nach Besitzerwerb." firstBad earlyDamage,
    assessedUses "V-990-LATER-KNOWLEDGE" "B erfährt später tatsächlich, dass B kein Besitzrecht hat. Die Nutzung wird nach diesem Zeitpunkt gezogen." learnsLater harvested,
    assessedHarm "V-990-NO-RETROACTIVITY" "Der Schaden tritt vor der erst später erlangten tatsächlichen Kenntnis von der fehlenden Besitzberechtigung ein." learnsLater earlyDamage,
    assessedHarm "V-990-ADDITIONAL-DELAY" "Eine weitergehende Haftung wegen Verzugs ist für den konkret bezeichneten Schaden gesondert festgestellt." quiet { damaged with widerDelayLiabilityEstablished := .yes },
    demo "V-991-MEDIATED-USES" "Besitzmittler B ist bösgläubig. M ist gutgläubig und ihm gegenüber liegt keine Rechtshängigkeit vor. Die gezogene Nutzung und der verursachte Schaden werden gesondert geprüft." orchard
      ((actualUseRules orchard mediatedBad harvested ++ damageRules orchard mediatedBad damaged).map (·.map LiabilityEffect.text)),
    assessedUses "V-991-MEDIATED-BOTH-KNOW" "B ist beim Erwerb bösgläubig. Vor der Ernte erfährt auch M, dass M kein Recht zum Besitz hat." bothKnow harvested,
    assessedHarm "V-991-INTERNAL-DAMAGE" "Der zunächst gutgläubige Besitzmittler muss für den bezeichneten Schaden im Verhältnis zu M einstehen. Dieser konkrete Haftungsumfang wird geprüft."
      { quiet with mediation := .through ⟨intermediary, midHistory⟩ } internalDamage,
    assessedHarm "V-991-MEDIATION-BEGAN-LATER" "Der Schaden ist bereits eingetreten, als das bezeichnete mittelbare Besitzverhältnis erst beginnt. Abschnitt und Zeitpunkt der behaupteten Innenhaftung sind verschieden."
      lateIntermediary internalDamage,
    assessedHarm "V-992-FORBIDDEN-ACQUISITION" "Die bezeichnete verbotene Eigenmacht führte zur Besitzverschaffung. Weitere Voraussetzungen des konkreten Deliktsanspruchs sind gesondert belegt."
      { quiet with tortiousAcquisition := ⟨.yes, .no⟩ } { damaged with tortCompensationRequirements := .yes },
    assessedHarm "V-992-CRIMINAL-ACQUISITION" "Die Besitzverschaffung beruht nach der rechtlichen Fallfeststellung auf einer Straftat. Untersucht wird der deliktische Anspruchsmaßstab."
      { quiet with tortiousAcquisition := ⟨.no, .yes⟩ } { damaged with tortCompensationRequirements := .unknown },
    assessedUses "V-993-OVER-YIELD" "Eine gezogene Frucht gilt wegen des belegten Übermaßes nicht als ordnungsmäßiger Ertrag der Sache. Der Bereicherungspfad ist rechtlich belegt." quiet overYield,
    assessedUses "V-993-ORDINARY-YIELD" "Die gezogene Nutzung ist ordnungsmäßiger Ertrag der Sache. Die anderen maßgeblichen Haftungsvoraussetzungen sind geprüft und fehlen." quiet harvested,
    assessedUses "V-993-USE-NOT-FRUIT" "Der tatsächlich gezogene Gebrauchsvorteil ist keine Frucht. Die übrigen Haftungsvoraussetzungen fehlen." quiet livedThere,
    assessedHarm "V-993-ORDINARY-POSSESSOR-DAMAGE" "Die konkrete EBV-Schadensfrage ist geprüft. Rechtshängigkeit, Bösgläubigkeit, Kenntnis und sonstige Haftungsgründe fehlen im maßgeblichen Zeitraum." quiet damaged,
    assessedUses "V-993-ASSESSMENT-OPEN" "Für die gezogene Nutzung ist die Erhebung der sonstigen Haftungsgrundlagen ausdrücklich noch unvollständig." { quiet with allRelevantLiabilityBasesAssessed := .no } harvested,
    demo "V-993-101-SEPARATION" "Die Nutzungen verbleiben dem Besitzer im festgestellten Bezugszeitraum. Der Bestandteil wird innerhalb dieses Zeitraums getrennt." allocationContext
      (retainedFruitRules allocationContext retained),
    demo "V-993-101-DUE" "Die andere, einmalige Frucht wird innerhalb des festgestellten Bezugszeitraums fällig." allocationContext
      (retainedFruitRules allocationContext dueFruit),
    demo "V-993-101-PROPORTIONAL" "Ein regelmäßig wiederkehrender Januarertrag steht dem Besitzer zeitanteilig für den belegten Bezugszeitraum vom 10. bis vor den 20. Januar zu." allocationContext
      (retainedFruitRules allocationContext proportionalFruit),
    demo "V-993-101-RETENTION-OPEN" "Die Kalendertage sind bekannt. Offen bleibt, ob dem Besitzer in diesem Zeitraum die Nutzungen verbleiben." allocationContext
      (retainedFruitRules allocationContext { proportionalFruit with useRetentionInPeriodEstablished := .unknown })]

end GermanLegalLean.BGB.OwnershipClaims
