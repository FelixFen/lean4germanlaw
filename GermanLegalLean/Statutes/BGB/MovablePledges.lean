import GermanLegalLean.Statutes.BGB.MovablesTitle

namespace GermanLegalLean.BGB.MovablePledges

open AvoidanceGrounds (Moment Observation)
open MovablesTitle (Object ObjectKey Fact Act Exceptions935)

abbrev movableSecuritySource := "bgb.1204.1.1.satisfaction-from-pledged-movable-thing"
abbrev futureClaimSource := "bgb.1204.2.1.pledge-may-secure-future-claim"
abbrev contingentClaimSource := "bgb.1204.2.1.pledge-may-secure-contingent-claim"
abbrev deliverySource := "bgb.1205.1.1.owner-delivery-and-pledge-agreement"
abbrev alreadyPossessedSource := "bgb.1205.1.2.agreement-suffices-for-creditor-already-in-possession"
abbrev indirectPossessionSource := "bgb.1205.2.1.transfer-indirect-possession-and-notice-to-possessor"
abbrev jointControlSource := "bgb.1206.1.co-possession-under-creditors-joint-control"
abbrev jointThirdDeliverySource := "bgb.1206.1.third-possessor-may-deliver-only-jointly"
abbrev nonOwnerGoodFaithSource := "bgb.1207.1.corresponding-good-faith-acquisition-on-pledge-by-nonowner"
abbrev goodFaithPreferenceSource := "bgb.1208.1.pledge-may-rank-before-existing-third-right"
abbrev knowledgeOfBurdenSource := "bgb.1208.1.no-preference-with-bad-faith-concerning-third-right"
abbrev previousOriginSource := "bgb.1208.2.corresponding-932-first-paragraph-sentence-2"
abbrev lossRestrictionSource := "bgb.1208.2.corresponding-935-restrictions-and-exceptions"
abbrev thirdPossessorProtectionSource := "bgb.1208.2.corresponding-936-third-paragraph"
abbrev creationRankSource := "bgb.1209.1.creation-determines-rank-including-future-or-contingent-claim"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def latest (x y : Observation) : Observation :=
  match x, y with
  | .occurred a, .occurred b => .occurred (if a.noLaterThan b then b else a)
  | .disputed, _ | _, .disputed => .disputed
  | .absent, _ | _, .absent => .absent
  | _, _ => .unknown

private def ordered (label : String) (refs : List String) (x y : Observation) (accept : Moment → Moment → Bool) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => .bottom
  | _, _ => gap label refs

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, sources.eraseDups, subject, outcome, guard, if guard.established then t else none⟩

structure PledgeContext where
  id : String
  object : Object
  pledgor : String
  creditor : String
  asOf : Moment
  pinnedLawAppliesToThisCase : Evidence := .unknown
  facts : List Fact := []
  deriving Repr

def PledgeContext.movablesFacts (c : PledgeContext) : MovablesTitle.Context :=
  ⟨c.id, c.object, c.pledgor, c.creditor, c.asOf, c.pinnedLawAppliesToThisCase, c.facts⟩

def PledgeContext.scope (c : PledgeContext) : Guard :=
  let refs := [movableSecuritySource]
  .all [c.object.thing.identified, c.object.thing.isKind .movable movableSecuritySource,
    .check "Geprüfter Gegenstand ist eine einzelne ganze bewegliche Sache" c.object.share.isNone,
    .check "Bestellvorgang, Pfandgeber und Pfandgläubiger sind bestimmt"
      (!c.id.isEmpty && !c.pledgor.isEmpty && !c.creditor.isEmpty && c.pledgor != c.creditor),
    premise "Gepinnter Wortlaut passt zur rechtlich bestimmten Fallzeit und Rechtsfrage"
      c.pinnedLawAppliesToThisCase refs]

private def PledgeContext.factAt (c : PledgeContext) (event : Observation)
    (position : MovablesTitle.Position) (question : MovablesTitle.Question)
    (label : String) (refs : List String) : Guard :=
  premise (event.when?.elim label (fun t => s!"{label}, Bezug {t.display}"))
    (MovablesTitle.factAt c.movablesFacts event position question) refs

inductive SecuredClaimKind where
  | present (legallyExistsAtCompletion : Evidence)
  | future (legalFutureClaimForThisTransaction : Evidence)
  | contingent (condition : String) (conditionalClaimForThisTransaction : Evidence)
  | unknown | disputed
  deriving Repr

structure SecuredClaim where
  id : String
  debtor : String
  creditor : String
  sufficientLegalIdentificationOfClaim : Evidence := .unknown
  kind : SecuredClaimKind
  deriving Repr

def SecuredClaim.scope (s : SecuredClaim) (c : PledgeContext) : Guard :=
  let refs := [movableSecuritySource]
  .all [.check "Sicherungsforderung und die zugeordneten Schuldner- und Gläubigerpersonen sind bestimmt"
      (!s.id.isEmpty && !s.debtor.isEmpty && s.creditor == c.creditor && s.debtor != c.creditor),
    premise "Gesicherte Forderung, Anspruchsgrund und ihr rechtlicher Umfang sind für diese Verpfändung hinreichend bestimmt"
      s.sufficientLegalIdentificationOfClaim refs,
    match s.kind with
    | .present e => premise "Die konkret bezeichnete Forderung besteht bei der Pfandbestellung" e refs
    | .future e => premise "Künftige Forderung ist rechtlich als zu sichernde Forderung geprüft" e [futureClaimSource]
    | .contingent condition e => .all [.check "Die rechtlich maßgebliche Forderungsbedingung ist bezeichnet" !condition.isEmpty,
        premise "Eine bedingte Forderung ist gerade diesem Sicherungsumfang rechtlich zugeordnet" e [contingentClaimSource]]
    | .unknown => gap "Bestehende, künftige oder bedingte Forderung" refs
    | .disputed => premise "Der rechtlich für die Sicherung maßgebliche Forderungstyp ist streitig" .disputed refs]

structure PledgeAgreement where
  consent : Act
  claim : String
  agreesToPledgeForThatClaim : Evidence := .unknown
  agreementContinuesAtCompletion : Evidence := .unknown
  deriving Repr

inductive DeliveryActor where
  | pledgor
  | thirdPossessorActingForPledgor (possessor : String) (legallyActsForPledgorInThisDelivery : Evidence)
  deriving Repr

structure Delivery where
  transfer : Act
  actualDeliveryActor : DeliveryActor := .pledgor
  pledgorGivesUpPossessionInThisProcess : Evidence := .unknown
  creditorTakesPossessionBecauseOfTheTransfer : Evidence := .unknown
  deriving Repr

structure IndirectTransfer where
  thirdPossessor : String
  transfer : Act
  noticeToPossessor : Act
  effectivelyTransfersSameIndirectPossession : Evidence := .unknown
  actualNoticeIdentifiesThisPledge : Evidence := .unknown
  creditorHoldsIndirectPossessionAtCompletion : Evidence := .unknown
  deriving Repr

inductive JointAccess where
  | underJointLock (removalLegallySubjectToCreditorJointControl : Evidence)
  | thirdDeliversOnlyToBoth (possessor : String) (jointDeliveryConditionLegallyEffective : Evidence)
  | freelyRemovable | unknown | disputed
  deriving Repr

structure JointPossessionGrant where
  grant : Act
  mode : JointAccess
  actualCoPossessionGivenToCreditor : Evidence := .unknown
  actualCoPossessionAndAccessContinueAtCompletion : Evidence := .unknown
  deriving Repr

structure AcquisitionFromThird where
  thirdPossessor : String
  assignedRecoveryClaim : Act
  noticeToPossessor : Act
  obtainedPossession : Act
  legallyReceivesPossessionThroughTheAssignment : Evidence := .unknown
  deriving Repr

inductive CreditorPossession where
  | direct | indirect
  | qualifiedCoPossession (existsThroughTheAgreement : Evidence)
  | unknown | disputed
  deriving Repr

inductive PossessionRoute where
  | delivery (facts : Delivery)
  | previouslyPossessed (possession : CreditorPossession)
  | indirectTransfer (facts : IndirectTransfer)
  | jointPossession (facts : JointPossessionGrant)
  | laterDeliveryFromThird (facts : AcquisitionFromThird)
  | unknown | disputed
  deriving Repr

structure PledgeCase where
  context : PledgeContext
  claim : SecuredClaim
  agreement : PledgeAgreement
  route : PossessionRoute
  exceptionsToLoss : Exceptions935 := {}
  timeForGoodFaithLegallyConfirmed : Evidence := .unknown
  jointPossessionQualifiesInThisAnalogue : Evidence := .unknown
  deriving Repr

private def PledgeCase.hasAgreement (f : PledgeCase) (refs : List String) : Guard :=
  let c := f.context
  .all [c.scope, f.claim.scope c,
    .check "Dingliche Einigung ist für die ganz bestimmte Forderung und ihren Sicherungsumfang erklärt"
      (f.agreement.claim == f.claim.id),
    f.agreement.consent.guard c.movablesFacts c.pledgor c.creditor "Dingliche Einigung über die Verpfändung" refs,
    premise "Einigung bestimmt gerade ein Pfandrecht an dieser Sache für die bezeichnete Forderung"
      f.agreement.agreesToPledgeForThatClaim refs]

private def PledgeCase.consensusAt (f : PledgeCase) (when : Observation) (refs : List String) : Guard :=
  let continued := premise "Dingliche Einigung besteht beim Abschluss der tatbestandlichen Besitzvorgänge rechtlich fort"
    f.agreement.agreementContinuesAtCompletion refs
  let agreementAt := match f.agreement.consent.event, when with
    | .occurred agreed, .occurred finished =>
      if same agreed finished then
        match f.agreement.agreementContinuesAtCompletion with
        | .yes | .unknown => Guard.top
        | _ => premise "Wirksame Einigung und behauptete Beendigung haben dieselbe Belegzeit und sind widersprüchlich" .disputed refs
      else continued
    | _, _ => continued
  .all [f.hasAgreement refs,
    when.seen f.context.asOf "Bestellungszeitpunkt des konkret geprüften Pfandrechts" refs,
    ordered "Dingliche Einigung besteht spätestens im Vollzugszeitpunkt" refs f.agreement.consent.event when Moment.noLaterThan,
    agreementAt]

private def PledgeContext.third (c : PledgeContext) (third : String) : Guard :=
  .check "Der unmittelbare Besitzer ist ein von Pfandgeber und Pfandgläubiger verschiedener bestimmter Dritter"
    (!third.isEmpty && third != c.pledgor && third != c.creditor)

private structure PossessionStep where
  label : String
  event : Observation
  conditions : Guard
  sources : List String
  thirdPossessor : Option String := none

private def PledgeCase.deliveryStep (f : PledgeCase) (d : Delivery) : PossessionStep :=
  let c := f.context
  let refs := [deliverySource]
  let transfer := d.transfer.event
  let obtains := latest f.agreement.consent.event transfer
  let (actor, ownershipOfAction) := match d.actualDeliveryActor with
    | .pledgor => (c.pledgor, Guard.top)
    | .thirdPossessorActingForPledgor a proved => (a, Guard.all [c.third a,
        premise "Übergabe durch den konkret handelnden Besitzer wird dem Pfandgeber rechtlich zugeordnet" proved refs])
  ⟨"delivery", obtains, .all [f.consensusAt obtains refs,
    d.transfer.guard c.movablesFacts actor c.creditor "Übergabe unter Verschaffung des Besitzes" refs, ownershipOfAction,
    c.factAt transfer .before (.directPossession actor) "Die übergebende Person hatte zuvor die tatsächliche Sachherrschaft" refs,
    c.factAt transfer .atTime (.directPossession c.creditor) "Pfandgläubiger erhält unmittelbaren Besitz durch die Übergabe" refs,
    premise "Pfandgeber gibt in der konkret bezeichneten Übergabe den Besitz auf" d.pledgorGivesUpPossessionInThisProcess refs,
    premise "Gerade diese Übergabe verschafft den Besitz an der Pfandsache bis zum Vollzug der Bestellung"
      d.creditorTakesPossessionBecauseOfTheTransfer refs], refs, none⟩

private def PledgeCase.possessedStep (f : PledgeCase) (p : CreditorPossession) : PossessionStep :=
  let c := f.context
  let refs := [alreadyPossessedSource]
  let when := f.agreement.consent.event
  let sameExistingPossession := match p with
    | .direct => .all [
        c.factAt when .before (.directPossession c.creditor) "Pfandgläubiger hat vor der Einigung bereits unmittelbaren Besitz an der Sache" refs,
        c.factAt when .atTime (.directPossession c.creditor) "Pfandgläubiger besitzt die Sache bei der Einigung weiterhin unmittelbar" refs]
    | .indirect => .all [
        c.factAt when .before (.indirectPossession c.creditor) "Pfandgläubiger hat vor der Einigung bereits mittelbaren Besitz an der Sache" refs,
        c.factAt when .atTime (.indirectPossession c.creditor) "Pfandgläubiger besitzt die Sache bei der Einigung weiterhin mittelbar" refs]
    | .qualifiedCoPossession verified => premise "Schon vorhandener Mitbesitz genügt im konkret rechtlich geprüften Fall und besteht bei der Einigung fort" verified refs
    | .unknown => gap "Einschlägiger vorhandener Besitz des Pfandgläubigers bei der Einigung" refs
    | .disputed => premise "Besitz des Pfandgläubigers bei der Einigung ist streitig" .disputed refs
  ⟨"existing-possession", when, .all [f.consensusAt when refs, sameExistingPossession], refs, none⟩

private def PledgeCase.indirectStep (f : PledgeCase) (p : IndirectTransfer) : PossessionStep :=
  let c := f.context
  let refs := [indirectPossessionSource]
  let transfer := p.transfer.event
  let notified := p.noticeToPossessor.event
  let when := latest (latest transfer notified) f.agreement.consent.event
  ⟨"indirect-possession-and-notice", when, .all [f.consensusAt when refs, c.third p.thirdPossessor,
    c.factAt transfer .before (.indirectPossession c.pledgor) "Pfandgeber besitzt die Sache vor der Übertragung rechtlich mittelbar" refs,
    c.factAt transfer .before (.directPossession p.thirdPossessor) "Der konkret bezeichnete Dritte besitzt die Sache unmittelbar" refs,
    p.transfer.guard c.movablesFacts c.pledgor c.creditor "Übertragung des konkreten mittelbaren Besitzes" refs,
    premise "Mittelbarer Besitz dieser Sache wird von diesem Pfandgeber auf diesen Pfandgläubiger wirksam übertragen"
      p.effectivelyTransfersSameIndirectPossession refs,
    p.noticeToPossessor.guard c.movablesFacts c.pledgor p.thirdPossessor "Anzeige der Verpfändung gegenüber dem unmittelbaren Besitzer" refs,
    premise "Die wirksam zugegangene Anzeige betrifft exakt diese Verpfändung" p.actualNoticeIdentifiesThisPledge refs,
    c.factAt when .atTime (.directPossession p.thirdPossessor) "Der bezeichnete Dritte bleibt beim Vollzug unmittelbarer Besitzer" refs,
    premise "Der Pfandgläubiger hält den übertragenen mittelbaren Besitz beim Vollzug weiterhin"
      p.creditorHoldsIndirectPossessionAtCompletion refs], refs, some p.thirdPossessor⟩

private def PledgeCase.jointStep (f : PledgeCase) (p : JointPossessionGrant) : PossessionStep :=
  let c := f.context
  let when := latest f.agreement.consent.event p.grant.event
  let (label, refs, mode, third) := match p.mode with
    | .underJointLock qualified => ("joint-lock", [jointControlSource],
        premise "Sachzugriff steht unter rechtlich zugeordnetem Mitverschluss des Pfandgläubigers" qualified [jointControlSource], none)
    | .thirdDeliversOnlyToBoth possessor qualified => ("joint-delivery-by-third", [jointThirdDeliverySource],
        .all [c.third possessor, c.factAt when .atTime (.directPossession possessor)
          "Die Sache bleibt im unmittelbaren Besitz dieses Dritten" [jointThirdDeliverySource],
          premise "Der Dritte darf die Sache nur an Eigentümer und Pfandgläubiger gemeinschaftlich herausgeben"
            qualified [jointThirdDeliverySource]], some possessor)
    | .freelyRemovable => ("joint-possession", [jointControlSource, jointThirdDeliverySource], Guard.bottom, none)
    | .unknown => ("joint-possession", [jointControlSource, jointThirdDeliverySource],
        gap "Mitverschluss oder nur gemeinschaftliche Herausgabe ist rechtlich festzustellen" [jointControlSource, jointThirdDeliverySource], none)
    | .disputed => ("joint-possession", [jointControlSource, jointThirdDeliverySource],
        premise "Rechtlich erheblicher Mitverschluss oder gemeinschaftliche Herausgabe ist streitig" .disputed
          [jointControlSource, jointThirdDeliverySource], none)
  ⟨label, when, .all [f.consensusAt when refs,
    p.grant.guard c.movablesFacts c.pledgor c.creditor "Einräumung von Mitbesitz" refs,
    premise "Vorgang verschafft tatsächlich Mitbesitz des Pfandgläubigers an derselben Sache" p.actualCoPossessionGivenToCreditor refs,
    premise "Mitbesitz und die rechtlich eingeschränkte Zugriffslage bestehen auch beim Vollzug"
      p.actualCoPossessionAndAccessContinueAtCompletion refs, mode], refs, third⟩

private def PledgeCase.laterThirdStep (f : PledgeCase) (p : AcquisitionFromThird) : PossessionStep :=
  let c := f.context
  let refs := [indirectPossessionSource, nonOwnerGoodFaithSource, MovablesTitle.faithAssignmentThirdSource]
  let assignment := p.assignedRecoveryClaim.event
  let actualReceipt := p.obtainedPossession.event
  let when := latest (latest actualReceipt p.noticeToPossessor.event) f.agreement.consent.event
  ⟨"later-possession-from-third", when, .all [f.consensusAt when refs, c.third p.thirdPossessor,
    .deny (c.factAt assignment .before (.indirectPossession c.pledgor)
      "Pfandgeber hatte vor der Abtretung mittelbaren Besitz an der Sache" refs),
    c.factAt assignment .before (.directPossession p.thirdPossessor) "Der bezeichnete Dritte ist unmittelbarer Besitzer" refs,
    p.assignedRecoveryClaim.guard c.movablesFacts c.pledgor c.creditor "Abtretung des Herausgabeanspruchs gegenüber diesem Dritten" refs,
    p.noticeToPossessor.guard c.movablesFacts c.pledgor p.thirdPossessor "Zugeordnete Anzeige der Verpfändung an den Dritten" refs,
    ordered "Tatsächlicher Besitzerwerb vom Dritten erfolgt bei oder nach der Abtretung" refs assignment actualReceipt Moment.noLaterThan,
    p.obtainedPossession.guard c.movablesFacts p.thirdPossessor c.creditor "Tatsächlicher Besitzerwerb vom bezeichneten Dritten" refs,
    c.factAt when .atTime (.directPossession c.creditor) "Pfandgläubiger besitzt die Sache beim Erwerb unmittelbar" refs,
    premise "Besitz vom Dritten wird gerade aufgrund der zugeordneten Abtretung für die Pfandbestellung erlangt"
      p.legallyReceivesPossessionThroughTheAssignment refs], refs, some p.thirdPossessor⟩

private def PledgeCase.possessionStep (f : PledgeCase) : PossessionStep :=
  match f.route with
  | .delivery d => f.deliveryStep d
  | .previouslyPossessed p => f.possessedStep p
  | .indirectTransfer p => f.indirectStep p
  | .jointPossession j => f.jointStep j
  | .laterDeliveryFromThird p => f.laterThirdStep p
  | .unknown => ⟨"unconfirmed-possession", .unknown,
      gap "Einschlägiger Besitzvorgang für die Pfandbestellung ist offen" [deliverySource, indirectPossessionSource],
      [deliverySource], none⟩
  | .disputed => ⟨"disputed-possession", .disputed,
      premise "Einschlägiger Besitzvorgang für die Pfandbestellung ist streitig" .disputed [deliverySource],
      [deliverySource], none⟩

inductive PledgeMode where
  | byOwner | byGoodFaith
  deriving BEq, Repr

def PledgeCase.completed (f : PledgeCase) : Observation := f.possessionStep.event

private def PledgeCase.ownerAtCompletion (f : PledgeCase) (refs : List String) : Guard :=
  f.context.factAt f.completed .before (.ownership f.context.pledgor)
    "Pfandgeber ist unmittelbar bei Vollendung des Bestellvorgangs Eigentümer dieser beweglichen Sache" refs

private def PledgeCase.possessionOriginIfRequired (f : PledgeCase) (refs : List String) : Guard :=
  match f.route with
  | .previouslyPossessed _ =>
    let c := f.context
    c.factAt f.completed .before (.possessionFrom c.creditor c.pledgor)
      "Für bereits vorhandenen Besitz ist die Verschaffung gerade durch diesen Pfandgeber festgestellt" refs
  | .delivery _ | .indirectTransfer _ | .jointPossession _ | .laterDeliveryFromThird _ => Guard.top
  | .unknown => gap "Einschlägige Besitzherkunft nach der konkreten Verpfändungsform" refs
  | .disputed => premise "Besitzherkunft nach der konkreten Verpfändungsform ist streitig" .disputed refs

private def PledgeCase.goodFaithRoute (f : PledgeCase) (refs : List String) : Guard :=
  match f.route with
  | .jointPossession _ => premise "Die konkret eingeräumte Mitbesitzform trägt im rechtlich beurteilten Umfang die entsprechende Gutglaubensprüfung"
      f.jointPossessionQualifiesInThisAnalogue refs
  | _ => f.possessionOriginIfRequired refs

private def PledgeCase.ownerRoute (f : PledgeCase) : Guard :=
  match f.route with
  | .laterDeliveryFromThird _ => Guard.bottom
  | _ => .top

private def PledgeCase.goodFaithSources (f : PledgeCase) : List String :=
  let routes := match f.route with
    | .previouslyPossessed _ => [MovablesTitle.faithPriorSource]
    | .indirectTransfer _ => [MovablesTitle.faithAssignmentIndirectSource]
    | .laterDeliveryFromThird _ => [MovablesTitle.faithAssignmentThirdSource]
    | _ => [MovablesTitle.faith929Source]
  [nonOwnerGoodFaithSource, MovablesTitle.knowledgeSource, MovablesTitle.lossOwnerSource, MovablesTitle.lossPossessorSource,
    MovablesTitle.cashSource, MovablesTitle.auctionSource] ++ routes

def PledgeCase.establishedBy (f : PledgeCase) (method : PledgeMode) : Guard :=
  let step := f.possessionStep
  let c := f.context
  match method with
  | .byOwner => .all [step.conditions, f.ownerRoute, f.ownerAtCompletion step.sources]
  | .byGoodFaith =>
    let refs := f.goodFaithSources
    .all [step.conditions, .deny (f.ownerAtCompletion refs), f.goodFaithRoute refs,
      premise "Gutglaube für die konkrete Verpfändungsform ist beim bezeichneten Vollzugsereignis rechtlich zu beurteilen"
        f.timeForGoodFaithLegallyConfirmed refs,
      .deny (MovablesTitle.titleBadFaith c.movablesFacts step.event),
      MovablesTitle.clear935 c.movablesFacts step.event f.exceptionsToLoss]

def establishmentRules (f : PledgeCase) : List (Branch String) :=
  let c := f.context
  let step := f.possessionStep
  let future := match f.claim.kind with | .future _ | .unknown | .disputed => f.claim.scope c | _ => Guard.bottom
  let contingent := match f.claim.kind with | .contingent .. | .unknown | .disputed => f.claim.scope c | _ => Guard.bottom
  [branch "1204-movable-thing-may-secure-the-identified-claim" [movableSecuritySource] c.id
    "Die konkret bezeichnete bewegliche Sache kann zur dinglichen Sicherung der hinreichend bestimmten Forderung belastet werden."
    (.all [c.scope, f.claim.scope c]),
   branch "1204-sufficiently-identified-future-claim-may-be-secured" [futureClaimSource] c.id
    "Die konkret bezeichnete künftige Forderung kann Gegenstand der Pfandbestellung sein. Entstehen und Befriedigungsrecht werden gesondert geprüft."
    (.all [c.scope, future]),
   branch "1204-sufficiently-identified-contingent-claim-may-be-secured" [contingentClaimSource] c.id
    "Die rechtlich bestimmte bedingte Forderung kann Gegenstand der Pfandbestellung sein. Bedingungseintritt und Befriedigungsrecht werden gesondert geprüft."
    (.all [c.scope, contingent]),
   branch ("1205-1206-owner-completes-pledge-by-" ++ step.label) (step.sources ++ [movableSecuritySource]) c.id
    "Die auf diese Forderung bezogene dingliche Pfandbestellung durch den Eigentümer ist in der konkret bezeichneten Besitzform vollzogen."
    (f.establishedBy .byOwner) (tick step.event),
   branch ("1207-good-faith-completes-pledge-by-" ++ step.label) (step.sources ++ f.goodFaithSources) c.id
    "Die Pfandbestellung durch den Nichteigentümer trägt im konkret belegten Umfang der entsprechenden Gutglaubensregeln."
    (f.establishedBy .byGoodFaith) (tick step.event)]

structure SecuredClaimActivation where
  pledge : String
  claim : String
  becameSecuredDebt : Observation := .unknown
  actualQualifyingDebtLegallyArises : Evidence := .unknown
  exactClaimStillSecuredInThisReview : Evidence := .unknown
  deriving Repr

private def SecuredClaimActivation.effectiveAt (a : SecuredClaimActivation) (f : PledgeCase)
    (refs : List String) : Observation × Guard :=
  let c := f.context
  let continuation := premise "Die konkret geprüfte Forderung besteht im maßgeblichen Prüfzeitraum im zugeordneten Sicherungsumfang"
    a.exactClaimStillSecuredInThisReview refs
  let corresponding := Guard.all [.check "Forderung und Ausübungsakte sind genau der Bestellung zugeordnet"
      (a.pledge == c.id && a.claim == f.claim.id), continuation]
  match f.claim.kind with
  | .present _ => (f.completed, corresponding)
  | .future _ | .contingent .. =>
    let time := latest f.completed a.becameSecuredDebt
    (time, .all [corresponding,
      a.becameSecuredDebt.seen c.asOf "Die zugeordnete künftige oder bedingte Forderung ist tatsächlich entstanden" refs,
      ordered "Der nachgewiesene Forderungseintritt liegt bei oder nach der auf eine künftige oder bedingte Forderung bezogenen Einigung"
        refs f.agreement.consent.event a.becameSecuredDebt Moment.noLaterThan,
      premise "Die Forderung erlangt im konkret bezeichneten Umfang die für das Pfandrecht maßgebliche rechtliche Wirkung"
        a.actualQualifyingDebtLegallyArises refs,
      time.seen c.asOf "Entstehung der gesicherten Forderung und Vollzug der Pfandbestellung liegen vor" refs])
  | .unknown => (.unknown, gap "Rechtlich erheblicher Forderungstyp im geprüften Zeitraum" refs)
  | .disputed => (.disputed, premise "Rechtlich erheblicher Forderungstyp im geprüften Zeitraum ist streitig" .disputed refs)

def securedSatisfactionRule (f : PledgeCase) (method : PledgeMode) (activation : SecuredClaimActivation) : Branch String :=
  let refs := [movableSecuritySource] ++ (match f.claim.kind with
    | .future _ => [futureClaimSource]
    | .contingent .. => [contingentClaimSource]
    | _ => [])
  let (time, actual) := activation.effectiveAt f refs
  branch "1204-secured-satisfaction-position-on-the-exact-movable-thing" refs f.context.id
    "Der Gläubiger hat für die konkret gesicherte Forderung eine dingliche Befriedigungsposition aus dieser Sache. Voraussetzungen und Durchführung einer Pfandverwertung werden gesondert geprüft."
    (.all [f.establishedBy method, actual]) (tick time)

inductive PriorityLossBasis where
  | ownerAndPossessorHistory (historyLegallyRelevantToThisRight : Evidence)
  | specificallyAssessed (statutoryLossInThisRightContext : Evidence)
  | unknown | disputed
  deriving Repr

structure ExistingThirdRight where
  id : String
  holder : String
  object : ObjectKey
  fallsWithinPriorityRule : Evidence := .unknown
  protectionOfThirdPossessorLegallyApplies : Evidence := .unknown
  lossForThisRight : PriorityLossBasis := .unknown
  deriving Repr

private def ExistingThirdRight.priorityScope (r : ExistingThirdRight) (f : PledgeCase) (method : PledgeMode) : Guard :=
  let c := f.context
  let refs := [goodFaithPreferenceSource]
  .all [f.establishedBy method,
    .check "Rangprüfung betrifft ein anderes genau bezeichnetes Recht eines Dritten an derselben Sache"
      (r.object == c.object.key && !r.id.isEmpty && r.id != c.id && !r.holder.isEmpty && r.holder != c.pledgor && r.holder != c.creditor),
    c.factAt f.completed .before (.rightBurden r.id r.holder) "Das bezeichnete Recht dieses Dritten belastet die Sache bereits vor der Pfandbestellung" refs,
    premise "Gerade dieses Drittrecht fällt in die Rangfrage des § 1208" r.fallsWithinPriorityRule refs]

private def ExistingThirdRight.badFaith (r : ExistingThirdRight) (f : PledgeCase) : Guard :=
  let c := f.context
  let refs := [knowledgeOfBurdenSource, MovablesTitle.extinctFaithSource]
  .any [c.factAt f.completed .atTime (.rightKnown c.creditor r.id)
      "Pfandgläubiger kennt gerade das andere bezeichnete Recht beim Pfanderwerb" refs,
    c.factAt f.completed .atTime (.rightGrossNegligence c.creditor r.id)
      "Gerade dieses andere Recht bleibt dem Pfandgläubiger beim Pfanderwerb infolge grober Fahrlässigkeit unbekannt" refs]

private def ExistingThirdRight.thirdPossessorProtection (r : ExistingThirdRight) (f : PledgeCase) : Guard :=
  let refs := [thirdPossessorProtectionSource, MovablesTitle.thirdHolderSource]
  if f.possessionStep.thirdPossessor == some r.holder then
    premise "Das Recht steht dem im konkreten Erwerbsweg entsprechend § 936 Absatz 3 geschützten dritten Besitzer zu"
      r.protectionOfThirdPossessorLegallyApplies refs
  else .bottom

private def ExistingThirdRight.clearLossRestriction (r : ExistingThirdRight) (f : PledgeCase) : Guard :=
  let refs := [lossRestrictionSource]
  let loss := match r.lossForThisRight with
    | .ownerAndPossessorHistory .yes => MovablesTitle.loss935 f.context.movablesFacts f.completed
    | .ownerAndPossessorHistory .disputed | .disputed =>
      premise "Die entsprechende Abhandenkommensprüfung für gerade dieses Drittrecht ist streitig" .disputed refs
    | .specificallyAssessed e => premise "Für dieses Drittrecht ist das entsprechende Abhandenkommen rechtlich gesondert beurteilt" e refs
    | .unknown | .ownerAndPossessorHistory _ => gap "Einschlägiges Abhandenkommen in der konkreten Rangfrage dieses Drittrechts" refs
  .any [.deny loss, f.exceptionsToLoss.guard]

def thirdRightPriorityRules (f : PledgeCase) (method : PledgeMode) (r : ExistingThirdRight) : List (Branch String) :=
  let subject := r.id
  let event := tick f.completed
  let common := r.priorityScope f method
  let goodFaithTiming := premise "Gutgläubigkeit in Ansehung des Drittrechts ist beim bezeichneten vollendeten Bestellvorgang rechtlich zu beurteilen"
    f.timeForGoodFaithLegallyConfirmed [goodFaithPreferenceSource, knowledgeOfBurdenSource]
  let knowledge := r.badFaith f
  let origin := f.possessionOriginIfRequired [previousOriginSource, MovablesTitle.faithPriorSource]
  let cleared := r.clearLossRestriction f
  let protectedThird := r.thirdPossessorProtection f
  [branch "1208-pledge-ranks-before-existing-third-right-in-this-scope"
    [goodFaithPreferenceSource, knowledgeOfBurdenSource, previousOriginSource, lossRestrictionSource, thirdPossessorProtectionSource] subject
    "Das wirksam bestellte Pfandrecht geht dem konkret bezeichneten anderen Recht im Rang vor."
    (.all [common, goodFaithTiming, .deny knowledge, origin, cleared, .deny protectedThird]) event,
   branch "1208-bad-faith-concerning-this-right-prevents-preference"
    [knowledgeOfBurdenSource] subject
    "Wegen Kenntnis oder grob fahrlässiger Unkenntnis gerade dieses Rechts tritt der gesetzliche Rangvorrang hier nicht ein."
    (.all [common, goodFaithTiming, knowledge]) event,
   branch "1208-existing-possession-from-another-source-prevents-preference"
    [previousOriginSource, MovablesTitle.faithPriorSource] subject
    "Die besondere Vorbesitzvoraussetzung für den Rangvorrang fehlt bei der konkret geprüften Bestellung allein durch Einigung."
    (.all [common, .deny origin]) event,
   branch "1208-loss-without-statutory-exception-prevents-preference"
    [lossRestrictionSource, MovablesTitle.lossOwnerSource, MovablesTitle.lossPossessorSource] subject
    "Das belegt einschlägige Abhandenkommen sperrt den Rangvorrang ohne anwendbare gesetzliche Ausnahme."
    (.all [common, .deny cleared]) event,
   branch "1208-right-of-protected-third-possessor-is-not-subordinated"
    [thirdPossessorProtectionSource, MovablesTitle.thirdHolderSource] subject
    "Das Recht des konkret geschützten dritten Besitzers unterliegt hier dem in § 1208 geregelten Vorrang des Pfandrechts nicht."
    (.all [common, protectedThird]) event]

def creationRankRule (f : PledgeCase) (method : PledgeMode) : Branch String :=
  branch "1209-rank-anchor-is-time-of-completed-creation" [creationRankSource] f.context.id
    "Für die zeitliche Rangbestimmung ist der Vollzug der konkreten Pfandbestellung maßgebend. Das gilt auch für eine künftige oder bedingte Forderung."
    (f.establishedBy method) (tick f.completed)

structure PledgeRankComparison where
  first : PledgeCase
  firstMode : PledgeMode
  other : PledgeCase
  otherMode : PledgeMode
  exceptionallyDifferentPriorityExcluded : Evidence := .unknown
  deriving Repr

def comparativeRankRules (r : PledgeRankComparison) : List (Branch String) :=
  let a := r.first.context
  let b := r.other.context
  let refs := [creationRankSource]
  let common := Guard.all [r.first.establishedBy r.firstMode, r.other.establishedBy r.otherMode,
    .check "Rangprüfung betrifft zwei verschiedene Pfandbestellungen an derselben Sache im gleichen Bewertungsrahmen"
      (a.id != b.id && a.object.key == b.object.key && same a.asOf b.asOf)]
  let noSpecial := premise "Eine das Verhältnis ändernde gesetzliche oder rechtlich geprüfte Vorrangbeziehung ist für dieses Pfandrechtsverhältnis ausgeschlossen"
    r.exceptionallyDifferentPriorityExcluded refs
  let firstEvent := r.first.completed
  let otherEvent := r.other.completed
  [branch "1209-first-created-pledge-ranks-first-without-special-priority" refs a.id
    "Beim Bestand beider Pfandrechte und gesicherten Forderungen trägt der frühere Bestellzeitpunkt den zeitlichen Vorrang der ersten Bestellung."
    (.all [common, noSpecial, ordered "Erste Bestellung ist vor der anderen Bestellung vollzogen" refs firstEvent otherEvent before]),
   branch "1209-other-created-pledge-ranks-first-without-special-priority" refs b.id
    "Beim Bestand beider Pfandrechte und gesicherten Forderungen trägt der frühere Bestellzeitpunkt den zeitlichen Vorrang der anderen Bestellung."
    (.all [common, noSpecial, ordered "Andere Bestellung ist vor der ersten Bestellung vollzogen" refs otherEvent firstEvent before]),
   branch "1209-equal-time-does-not-establish-chronological-precedence" refs a.id
    "Die beiden Bestellungen haben dieselbe belegte Zeitmarke. Aus dem zeitlichen Kriterium ist kein bestimmter Vorrang abzuleiten."
    (.all [common, ordered "Die ermittelten Zeitmarken sind gleich" refs firstEvent otherEvent same])]

private def day (month : Std.Time.Month.Ordinal) (value : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2028 month value, 0⟩
private def happened (month : Std.Time.Month.Ordinal) (value : Std.Time.Day.Ordinal) : Observation := .occurred (day month value)
private def pick (rules : List (Branch String)) (id subject : String) : Option (Branch String) :=
  rules.find? fun b => b.id == id && b.subject == subject
private def has (rules : List (Branch String)) (id subject : String) : Bool :=
  ((pick rules id subject).map (·.supported)).getD false
private def refutes (rules : List (Branch String)) (id subject : String) : Bool :=
  ((pick rules id subject).map (·.guard.established false)).getD false
private def isOpen (rules : List (Branch String)) (id subject : String) : Bool :=
  ((pick rules id subject).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def effect (rules : List (Branch String)) (id subject : String) : Option Tick := (pick rules id subject).bind (·.eventAt)

private def now := day 8 20
private def object : Object := ⟨⟨"Beweglicher Gegenstand M4", .movable⟩, none⟩
private def owner := "Selma"
private def creditor := "Kreditgeberin Leyla"
private def third := "Verwahrer Viktor"
private def pledgeId := "Pfandbestellung P17"
private def claim : SecuredClaim := ⟨"Forderung F7", "Persönlicher Schuldner D", creditor, .yes, .present .yes⟩
private def agreement : PledgeAgreement := ⟨⟨object.key, owner, creditor, happened 3 5, .yes⟩, claim.id, .yes, .yes⟩
private def act (fromParty toParty : String) (when : Observation) : Act := ⟨object.key, fromParty, toParty, when, .yes⟩
private def fact (when : Moment) (position : MovablesTitle.Position) (question : MovablesTitle.Question) (e : Evidence) : Fact :=
  ⟨object.key, when, position, question, e⟩
private def relation (facts : List Fact) : PledgeContext := ⟨pledgeId, object, owner, creditor, now, .yes, facts⟩
private def titleAt (when : Moment) (known : Evidence) : Fact := fact when .before (.ownership owner) known
private def bonaFideTitle (when : Moment) (known negligent : Evidence) : List Fact :=
  [fact when .atTime (.titleDefectKnown creditor owner) known,
   fact when .atTime (.titleDefectGrossNegligence creditor owner) negligent]
private def lossHistory (when : Moment) (lost directlyIndirect lostFromHolder : Evidence) : List Fact :=
  [fact when .before .lossFromOwner lost, fact when .before .ownerWasOnlyIndirectPossessor directlyIndirect,
   fact when .before .lossFromImmediatePossessor lostFromHolder]
private def noExceptions : Exceptions935 := ⟨.ordinary, .none⟩
private def handover : Delivery := ⟨act owner creditor (happened 3 7), .pledgor, .yes, .yes⟩
private def physicalFacts : List Fact := [fact (day 3 7) .before (.directPossession owner) .yes,
  fact (day 3 7) .atTime (.directPossession creditor) .yes]
private def transferByOwner : PledgeCase := ⟨relation (physicalFacts ++ [titleAt (day 3 7) .yes]), claim, agreement,
  .delivery handover, noExceptions, .yes, .unknown⟩
private def lateAgreement : PledgeCase := { transferByOwner with
  context := relation (physicalFacts ++ [titleAt (day 3 12) .yes])
  agreement := { agreement with consent := act owner creditor (happened 3 12) } }
private def viaPossessor : PledgeCase := { transferByOwner with
  context := relation (physicalFacts ++ [fact (day 3 7) .before (.directPossession third) .yes, titleAt (day 3 7) .yes])
  route := .delivery { handover with transfer := act third creditor (happened 3 7), actualDeliveryActor := .thirdPossessorActingForPledgor third .yes } }
private def consentOnlyDirect : List Fact := [fact (day 3 5) .before (.directPossession creditor) .yes,
  fact (day 3 5) .atTime (.directPossession creditor) .yes]
private def existingPossession : PledgeCase := { transferByOwner with
  context := relation (consentOnlyDirect ++ [titleAt (day 3 5) .yes]), route := .previouslyPossessed .direct }
private def existingIndirect : PledgeCase := { existingPossession with
  context := relation [titleAt (day 3 5) .yes, fact (day 3 5) .before (.indirectPossession creditor) .yes,
    fact (day 3 5) .atTime (.indirectPossession creditor) .yes]
  route := .previouslyPossessed .indirect }
private def indirectTransfer : IndirectTransfer :=
  ⟨third, act owner creditor (happened 3 7), act owner third (happened 3 12), .yes, .yes, .yes⟩
private def indirectFacts : List Fact :=
  [fact (day 3 7) .before (.indirectPossession owner) .yes, fact (day 3 7) .before (.directPossession third) .yes,
   fact (day 3 12) .atTime (.directPossession third) .yes]
private def indirectOwner : PledgeCase := { transferByOwner with
  context := relation (indirectFacts ++ [titleAt (day 3 12) .yes])
  route := .indirectTransfer indirectTransfer }
private def missingNotice : PledgeCase := { indirectOwner with
  route := .indirectTransfer { indirectTransfer with noticeToPossessor := act owner third .absent } }
private def wrongNoticeRecipient : PledgeCase := { indirectOwner with
  route := .indirectTransfer { indirectTransfer with noticeToPossessor := act owner "Anderer Besitzer" (happened 3 12) } }
private def jointGrant : JointPossessionGrant := ⟨act owner creditor (happened 3 8), .underJointLock .yes, .yes, .yes⟩
private def jointOwner : PledgeCase := { transferByOwner with
  context := relation [titleAt (day 3 8) .yes], route := .jointPossession jointGrant }
private def jointByThird : PledgeCase := { jointOwner with
  context := relation [titleAt (day 3 8) .yes, fact (day 3 8) .atTime (.directPossession third) .yes]
  route := .jointPossession { jointGrant with mode := .thirdDeliversOnlyToBoth third .yes } }

private def goodFaithDirect (knows negligent loses indirectly holderLoss : Evidence) : PledgeCase :=
  { transferByOwner with context := relation (physicalFacts ++ [titleAt (day 3 7) .no] ++ bonaFideTitle (day 3 7) knows negligent ++
      lossHistory (day 3 7) loses indirectly holderLoss) }
private def fromWrongCustody : PledgeCase := goodFaithDirect .no .no .yes .no .no
private def fromIndirectOwnersLostCustody : PledgeCase := goodFaithDirect .no .no .no .yes .yes
private def goodFaithPossessed (origin : Evidence) : PledgeCase := { existingPossession with
  context := relation (consentOnlyDirect ++ [titleAt (day 3 5) .no,
    fact (day 3 5) .before (.possessionFrom creditor owner) origin] ++ bonaFideTitle (day 3 5) .no .no ++
    lossHistory (day 3 5) .no .no .no) }
private def goodFaithIndirect : PledgeCase := { indirectOwner with
  context := relation (indirectFacts ++ [titleAt (day 3 12) .no] ++ bonaFideTitle (day 3 12) .no .no ++
    lossHistory (day 3 12) .no .no .no) }
private def jointGoodFaith : PledgeCase := { jointOwner with
  context := relation ([titleAt (day 3 8) .no] ++ bonaFideTitle (day 3 8) .no .no ++ lossHistory (day 3 8) .no .no .no)
  jointPossessionQualifiesInThisAnalogue := .yes }
private def thirdEventually : AcquisitionFromThird :=
  ⟨third, act owner creditor (happened 3 7), act owner third (happened 3 8), act third creditor (happened 3 16), .yes⟩
private def fromThirdFacts : List Fact := [titleAt (day 3 16) .no,
  fact (day 3 7) .before (.indirectPossession owner) .no, fact (day 3 7) .before (.directPossession third) .yes,
  fact (day 3 16) .atTime (.directPossession creditor) .yes]
private def goodFaithThird (laterKnowledge : Evidence) : PledgeCase := { indirectOwner with
  context := relation (fromThirdFacts ++ bonaFideTitle (day 3 7) .no .no ++ bonaFideTitle (day 3 16) laterKnowledge .no ++
    lossHistory (day 3 16) .no .no .no)
  route := .laterDeliveryFromThird thirdEventually }
private def onlyAssignedFromNonPossessor : PledgeCase := { (goodFaithThird .no) with
  route := .laterDeliveryFromThird { thirdEventually with obtainedPossession := act third creditor .absent } }

private def earlierBurden : ExistingThirdRight :=
  ⟨"Vorhandenes Recht R5", "Dritte Miriam", object.key, .yes, .unknown, .specificallyAssessed .no⟩
private def thirdFacts (r : ExistingThirdRight) (time : Moment) (known negligent : Evidence) : List Fact :=
  [fact time .before (.rightBurden r.id r.holder) .yes, fact time .atTime (.rightKnown creditor r.id) known,
   fact time .atTime (.rightGrossNegligence creditor r.id) negligent]
private def priorityCase (knowledge neglected : Evidence) : PledgeCase := { transferByOwner with
  context := relation (transferByOwner.context.facts ++ thirdFacts earlierBurden (day 3 7) knowledge neglected) }
private def lostRight : ExistingThirdRight := { earlierBurden with lossForThisRight := .specificallyAssessed .yes }
private def priorOwnerDoesNotSupplyPossession : PledgeCase := { existingPossession with
  context := relation (existingPossession.context.facts ++ thirdFacts earlierBurden (day 3 5) .no .no ++
    [fact (day 3 5) .before (.possessionFrom creditor owner) .no]) }
private def rightOfThird : ExistingThirdRight := { earlierBurden with holder := third, protectionOfThirdPossessorLegallyApplies := .yes }
private def indirectWithProtectedRight : PledgeCase := { indirectOwner with
  context := relation (indirectOwner.context.facts ++ thirdFacts rightOfThird (day 3 12) .no .no) }
private def actualDifferentLossProof : PledgeCase := { (priorityCase .no .no) with
  exceptionsToLoss := ⟨.ordinary, .statutory979⟩ }

private def future : PledgeCase := { jointOwner with claim := { claim with kind := .future .yes } }
private def contingent : PledgeCase := { jointOwner with claim := { claim with kind := .contingent "Wirksamwerden der Hauptbeauftragung" .yes } }
private def realizedClaim : SecuredClaimActivation := ⟨pledgeId, claim.id, happened 6 1, .yes, .yes⟩
private def notYetRealizedClaim : SecuredClaimActivation := ⟨pledgeId, claim.id, .absent, .no, .no⟩
private def creditorTwo := "Pfandgläubiger Emir"
private def laterPledge (d : Std.Time.Day.Ordinal) : PledgeCase :=
  let otherClaim : SecuredClaim := ⟨"Forderung E2", "Eve", creditorTwo, .yes, .present .yes⟩
  { jointOwner with
    context := ⟨"Bestellung Z32", object, owner, creditorTwo, now, .yes, [titleAt (day 3 d) .yes]⟩
    claim := otherClaim
    agreement := ⟨act owner creditorTwo (happened 3 6), otherClaim.id, .yes, .yes⟩
    route := .jointPossession ⟨act owner creditorTwo (happened 3 d), .underJointLock .yes, .yes, .yes⟩ }
private def ranking : PledgeRankComparison := ⟨future, .byOwner, laterPledge 10, .byOwner, .yes⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3700000 in
theorem futureAndContingentClaimsSeparateTheOrderAndTheSecuredPosition :
    has (establishmentRules future) "1204-sufficiently-identified-future-claim-may-be-secured" pledgeId = true ∧
    has (establishmentRules contingent) "1204-sufficiently-identified-contingent-claim-may-be-secured" pledgeId = true ∧
    (creationRankRule future .byOwner).supported = true ∧
    (securedSatisfactionRule future .byOwner notYetRealizedClaim).guard.established false = true ∧
    (securedSatisfactionRule future .byOwner realizedClaim).supported = true ∧
    ((securedSatisfactionRule future .byOwner realizedClaim).eventAt == tick (happened 6 1)) = true ∧
    isOpen (establishmentRules { future with claim := { future.claim with sufficientLegalIdentificationOfClaim := .unknown } })
      "1204-sufficiently-identified-future-claim-may-be-secured" pledgeId = true ∧
    (securedSatisfactionRule contingent .byOwner realizedClaim).supported = true ∧
    (securedSatisfactionRule contingent .byOwner { realizedClaim with becameSecuredDebt := happened 3 2 }).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem ownerEstablishmentSeparatesDeliveryAgreementAndExistingPossession :
    has (establishmentRules transferByOwner) "1205-1206-owner-completes-pledge-by-delivery" pledgeId = true ∧
    has (establishmentRules viaPossessor) "1205-1206-owner-completes-pledge-by-delivery" pledgeId = true ∧
    (effect (establishmentRules lateAgreement) "1205-1206-owner-completes-pledge-by-delivery" pledgeId == tick (happened 3 12)) = true ∧
    has (establishmentRules existingPossession) "1205-1206-owner-completes-pledge-by-existing-possession" pledgeId = true ∧
    has (establishmentRules existingIndirect) "1205-1206-owner-completes-pledge-by-existing-possession" pledgeId = true ∧
    has (establishmentRules { existingPossession with agreement := { agreement with agreementContinuesAtCompletion := .unknown } })
      "1205-1206-owner-completes-pledge-by-existing-possession" pledgeId = true ∧
    refutes (establishmentRules { transferByOwner with route := .delivery { handover with pledgorGivesUpPossessionInThisProcess := .no } })
      "1205-1206-owner-completes-pledge-by-delivery" pledgeId = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem indirectPossessionNeedsTheActualHolderAndNotifiedPledge :
    has (establishmentRules indirectOwner) "1205-1206-owner-completes-pledge-by-indirect-possession-and-notice" pledgeId = true ∧
    (effect (establishmentRules indirectOwner) "1205-1206-owner-completes-pledge-by-indirect-possession-and-notice" pledgeId
      == tick (happened 3 12)) = true ∧
    refutes (establishmentRules missingNotice) "1205-1206-owner-completes-pledge-by-indirect-possession-and-notice" pledgeId = true ∧
    refutes (establishmentRules wrongNoticeRecipient)
      "1205-1206-owner-completes-pledge-by-indirect-possession-and-notice" pledgeId = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem jointPossessionRequiresOneOfTheTwoStatutoryAccessArrangements :
    has (establishmentRules jointOwner) "1205-1206-owner-completes-pledge-by-joint-lock" pledgeId = true ∧
    has (establishmentRules jointByThird) "1205-1206-owner-completes-pledge-by-joint-delivery-by-third" pledgeId = true ∧
    refutes (establishmentRules { jointOwner with route := .jointPossession { jointGrant with mode := .freelyRemovable } })
      "1205-1206-owner-completes-pledge-by-joint-possession" pledgeId = true ∧
    refutes (establishmentRules { jointOwner with route := .jointPossession { jointGrant with actualCoPossessionGivenToCreditor := .no } })
      "1205-1206-owner-completes-pledge-by-joint-lock" pledgeId = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem goodFaithAcquisitionDependsOnRouteTimeAndLoss :
    has (establishmentRules (goodFaithDirect .no .no .no .no .no)) "1207-good-faith-completes-pledge-by-delivery" pledgeId = true ∧
    refutes (establishmentRules (goodFaithDirect .no .yes .no .no .no)) "1207-good-faith-completes-pledge-by-delivery" pledgeId = true ∧
    refutes (establishmentRules fromWrongCustody) "1207-good-faith-completes-pledge-by-delivery" pledgeId = true ∧
    refutes (establishmentRules fromIndirectOwnersLostCustody) "1207-good-faith-completes-pledge-by-delivery" pledgeId = true ∧
    has (establishmentRules { fromWrongCustody with exceptionsToLoss := ⟨.money, .none⟩ })
      "1207-good-faith-completes-pledge-by-delivery" pledgeId = true ∧
    has (establishmentRules (goodFaithPossessed .yes)) "1207-good-faith-completes-pledge-by-existing-possession" pledgeId = true ∧
    refutes (establishmentRules (goodFaithPossessed .no)) "1207-good-faith-completes-pledge-by-existing-possession" pledgeId = true ∧
    has (establishmentRules goodFaithIndirect) "1207-good-faith-completes-pledge-by-indirect-possession-and-notice" pledgeId = true ∧
    has (establishmentRules jointGoodFaith) "1207-good-faith-completes-pledge-by-joint-lock" pledgeId = true ∧
    isOpen (establishmentRules { jointGoodFaith with jointPossessionQualifiesInThisAnalogue := .unknown })
      "1207-good-faith-completes-pledge-by-joint-lock" pledgeId = true ∧
    (effect (establishmentRules (goodFaithThird .no)) "1207-good-faith-completes-pledge-by-later-possession-from-third" pledgeId
      == tick (happened 3 16)) = true ∧
    refutes (establishmentRules (goodFaithThird .yes)) "1207-good-faith-completes-pledge-by-later-possession-from-third" pledgeId = true ∧
    refutes (establishmentRules onlyAssignedFromNonPossessor) "1207-good-faith-completes-pledge-by-later-possession-from-third" pledgeId = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
theorem thirdRightPrioritySeparatesKnowledgeOriginLossAndProtectedPossession :
    has (thirdRightPriorityRules (priorityCase .no .no) .byOwner earlierBurden) "1208-pledge-ranks-before-existing-third-right-in-this-scope" earlierBurden.id = true ∧
    has (thirdRightPriorityRules (priorityCase .no .yes) .byOwner earlierBurden) "1208-bad-faith-concerning-this-right-prevents-preference" earlierBurden.id = true ∧
    has (thirdRightPriorityRules priorOwnerDoesNotSupplyPossession .byOwner earlierBurden)
      "1208-existing-possession-from-another-source-prevents-preference" earlierBurden.id = true ∧
    has (thirdRightPriorityRules (priorityCase .no .no) .byOwner lostRight)
      "1208-loss-without-statutory-exception-prevents-preference" earlierBurden.id = true ∧
    has (thirdRightPriorityRules actualDifferentLossProof .byOwner lostRight)
      "1208-pledge-ranks-before-existing-third-right-in-this-scope" earlierBurden.id = true ∧
    has (thirdRightPriorityRules indirectWithProtectedRight .byOwner rightOfThird)
      "1208-right-of-protected-third-possessor-is-not-subordinated" rightOfThird.id = true ∧
    refutes (thirdRightPriorityRules indirectWithProtectedRight .byOwner rightOfThird)
      "1208-pledge-ranks-before-existing-third-right-in-this-scope" rightOfThird.id = true ∧
    isOpen (thirdRightPriorityRules (priorityCase .unknown .no) .byOwner earlierBurden)
      "1208-pledge-ranks-before-existing-third-right-in-this-scope" earlierBurden.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem earlierCreationDeterminesTemporalRankDespiteLaterClaimAndPreservesOpenTies :
    ((creationRankRule future .byOwner).eventAt == tick (happened 3 8)) = true ∧
    ((creationRankRule contingent .byOwner).eventAt == tick (happened 3 8)) = true ∧
    ((securedSatisfactionRule future .byOwner realizedClaim).eventAt == tick (happened 6 1)) = true ∧
    has (comparativeRankRules ranking) "1209-first-created-pledge-ranks-first-without-special-priority" pledgeId = true ∧
    refutes (comparativeRankRules { ranking with other := laterPledge 8 })
      "1209-first-created-pledge-ranks-first-without-special-priority" pledgeId = true ∧
    has (comparativeRankRules { ranking with other := laterPledge 8 })
      "1209-equal-time-does-not-establish-chronological-precedence" pledgeId = true ∧
    isOpen (comparativeRankRules { ranking with exceptionallyDifferentPriorityExcluded := .unknown })
      "1209-first-created-pledge-ranks-first-without-special-priority" pledgeId = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  { id := "HP-" ++ id, description, findings, asOf := now.tick?, issues }

def package : Package where
  id := "movable-pledges"
  title := "Bestellung und Rang des Mobiliarpfandrechts nach §§ 1204–1209 BGB"
  cases := [
    demo "1204-SATISFACTION-RIGHT-FOR-THE-IDENTIFIED-CLAIM" "Die Sache sichert die konkret bezeichnete bereits bestehende Forderung gegen einen anderen persönlichen Schuldner. Der Eigentümer hat das Pfandrecht durch Übergabe und Einigung bestellt."
      (establishmentRules transferByOwner ++ [securedSatisfactionRule transferByOwner .byOwner realizedClaim]),
    demo "1204-FUTURE-CLAIM-NOT-YET-IN-EXISTENCE" "Eine künftige Forderung ist rechtlich hinreichend bestimmt und durch die Bestellung vom 8. März gesichert. Der Eintritt der Forderung wird ausdrücklich verneint."
      (establishmentRules future ++ [securedSatisfactionRule future .byOwner notYetRealizedClaim, creationRankRule future .byOwner]),
    demo "1204-FUTURE-CLAIM-LATER-ARISES" "Die rechtlich bestimmte künftige Forderung entsteht erst am 1. Juni. Der körperlich wirksame Bestellvorgang lag bereits am 8. März vor."
      (establishmentRules future ++ [securedSatisfactionRule future .byOwner realizedClaim, creationRankRule future .byOwner]),
    demo "1204-CONDITIONAL-CLAIM" "Die näher bestimmte Anspruchsbedingung ist eingetreten. Die schon bestellte Sicherung trägt nun die belegte Forderung."
      (establishmentRules contingent ++ [securedSatisfactionRule contingent .byOwner realizedClaim, creationRankRule contingent .byOwner]),
    demo "1204-FUTURE-CLAIM-DETERMINABILITY-OPEN" "Die rechtliche Bestimmtheit der künftig zu sichernden Forderung bedarf weiterer Feststellungen."
      (establishmentRules { future with claim := { future.claim with sufficientLegalIdentificationOfClaim := .unknown } }),
    demo "1205-DIRECT-DELIVERY-BY-OWNER" "Die Eigentümerin gibt bei der aus der dinglichen Einigung folgenden Übergabe den Besitz auf. Die Pfandgläubigerin erlangt ihn."
      (establishmentRules transferByOwner),
    demo "1205-DIRECT-DELIVERY-BY-AUTHORIZED-HOLDER" "Der unmittelbare Besitzer vollzieht die Übergabe, die der Eigentümerin als Pfandgeberin rechtlich zugeordnet ist."
      (establishmentRules viaPossessor),
    demo "1205-AGREEMENT-AFTER-DELIVERY" "Der Besitzübergang ist am 7. März belegt. Zur dinglichen Einigung kommt es erst am 12. März."
      (establishmentRules lateAgreement),
    demo "1205-RETAINED-PLEDGOR-POSSESSION" "Bei der behaupteten unmittelbaren Übergabe ist der Besitzverlust des Pfandgebers ausdrücklich verneint."
      (establishmentRules { transferByOwner with route := .delivery { handover with pledgorGivesUpPossessionInThisProcess := .no } }),
    demo "1205-EXISTING-DIRECT-POSSESSION" "Die Pfandgläubigerin ist schon vor und bei der Einigung unmittelbare Besitzerin der konkret bezeichneten Sache."
      (establishmentRules existingPossession),
    demo "1205-EXISTING-INDIRECT-POSSESSION" "Der Pfandgläubigerin steht der rechtlich begründete mittelbare Besitz bereits vor der Einigung zu und besteht dabei fort."
      (establishmentRules existingIndirect),
    demo "1205-ASSIGNED-INDIRECT-POSSESSION-AND-MATCHING-NOTICE" "Die Eigentümerin überträgt den mittelbaren Besitz am 7. März. Ihre genau darauf bezogene Anzeige geht dem rechtlich festgestellten Verwahrer am 12. März zu."
      (establishmentRules indirectOwner),
    demo "1205-ASSIGNED-POSSESSION-BUT-NOTICE-ABSENT" "Der mittelbare Besitz wird übertragen. Die Anzeige an den unmittelbaren Besitzer ist ausdrücklich ausgeblieben."
      (establishmentRules missingNotice),
    demo "1205-WRONG-THIRD-PARTY-NOTIFIED" "Die angegebene Anzeige erfasst eine andere Empfängerperson als den unmittelbaren Besitzer."
      (establishmentRules wrongNoticeRecipient),
    demo "1206-COPOSSESSION-UNDER-CREDITORS-JOINT-LOCK" "Die Pfandgläubigerin erhält tatsächlich Mitbesitz. Der Sachzugriff steht unter ihrem rechtlich geprüften Mitverschluss."
      (establishmentRules jointOwner),
    demo "1206-THIRD-POSSESSOR-ONLY-DELIVERS-JOINTLY" "Der dritte Besitzer kann die Sache nach der rechtlich belegten Vereinbarung nur an Eigentümerin und Pfandgläubigerin gemeinschaftlich herausgeben."
      (establishmentRules jointByThird),
    demo "1206-UNRESTRICTED-ACCESS" "Unter der gewählten Mitbesitzbehauptung ist der Zugriff auf die Sache ausdrücklich unbeschränkt."
      (establishmentRules { jointOwner with route := .jointPossession { jointGrant with mode := .freelyRemovable } }),
    demo "1206-TECHNICAL-ARRANGEMENT-WITHOUT-CO-POSSESSION" "Die Vorrichtung gewährleistet Mitverschluss. Ein tatsächlicher Mitbesitz der Pfandgläubigerin ist erwiesenermaßen ausgeblieben."
      (establishmentRules { jointOwner with route := .jointPossession { jointGrant with actualCoPossessionGivenToCreditor := .no } }),
    demo "1207-GOOD-FAITH-DIRECT-DELIVERY" "Die Eigentümerstellung des Pfandgebers ist widerlegt. Tatsächlicher Besitzübergang, Gutglaube im Vollzugszeitpunkt und ausdrücklich ausgeschlossener Verlust öffnen den entsprechenden Erwerbsweg."
      (establishmentRules (goodFaithDirect .no .no .no .no .no)),
    demo "1207-GROSS-NEGLIGENCE-ABOUT-TITLE" "Das fehlende Eigentum der Pfandgeberin blieb der Pfandgläubigerin infolge grober Fahrlässigkeit unbekannt."
      (establishmentRules (goodFaithDirect .no .yes .no .no .no)),
    demo "1207-INVOLUNTARY-LOSS-BARS-ACQUISITION" "Die Sache ist dem Eigentümer abhandengekommen. Eine gesetzliche Ausnahme ist in der vollständig festgestellten Fallakte ausgeschlossen."
      (establishmentRules fromWrongCustody),
    demo "1207-INVOLUNTARY-LOSS-FROM-HOLDERS-CUSTODY" "Der Eigentümer war lediglich mittelbarer Besitzer. Die Sache ist dem ihm zugeordneten unmittelbaren Besitzer abhandengekommen."
      (establishmentRules fromIndirectOwnersLostCustody),
    demo "1207-MONEY-EXCEPTION-TO-LOSS-RULE" "Im künstlichen Fall besteht die wirksam übergebene bewegliche Pfandsache aus rechtlich als Geld eingeordnetem Bargeld. Die einschlägige Ausnahme nach § 935 Abs. 2 ist belegt."
      (establishmentRules { fromWrongCustody with exceptionsToLoss := ⟨.money, .none⟩ }),
    demo "1207-EXISTING-POSSESSION-FROM-PLEDGOR" "Die Pfandgläubigerin hat den schon zuvor bestehenden Besitz von genau diesem Pfandgeber erlangt."
      (establishmentRules (goodFaithPossessed .yes)),
    demo "1207-EXISTING-POSSESSION-OF-ANOTHER-ORIGIN" "Die Pfandgläubigerin hat den schon bestehenden Besitz nachweislich aus einer anderen Quelle erlangt."
      (establishmentRules (goodFaithPossessed .no)),
    demo "1207-INDIRECT-POSSESSION-TRANSFER-AND-NOTICE" "Der Nichteigentümer war mittelbarer Besitzer. Besitzübertragung, Anzeige und Gutglaube bei Vollendung sind belegt."
      (establishmentRules goodFaithIndirect),
    demo "1207-CO-POSSESSION-UNDER-JOINT-LOCK-AS-LEGAL-ASSUMPTION" "Die Pfandgläubigerin erlangt Mitbesitz unter ihrem Mitverschluss. Für den gewählten Auslegungsumfang ist die rechtlich einschlägige Gutglaubenswirkung dieser Besitzform ausdrücklich belegt."
      (establishmentRules jointGoodFaith),
    demo "1207-ANALOGUE-FOR-JOINT-POSSESSION-OPEN" "Mitbesitz und Mitverschluss sind festgestellt. Die entsprechende Gutglaubenswirkung dieser Rechtsgestaltung ist noch offen."
      (establishmentRules { jointGoodFaith with jointPossessionQualifiesInThisAnalogue := .unknown }),
    demo "1207-POSSESSION-FROM-THIRD-COMPLETES-TRANSACTION" "Die Pfandgeberin hatte keinen mittelbaren Besitz. Der durch die Abtretung vermittelte tatsächliche Besitzerwerb vom Dritten erfolgt erst am 16. März."
      (establishmentRules (goodFaithThird .no)),
    demo "1207-ASSIGNMENT-WITHOUT-ACQUISITION-OF-POSSESSION" "Die Abtretung nach der vermittelten Besitzlage ist belegt. Tatsächlicher Besitzerwerb vom Dritten ist ausdrücklich ausgeschlossen."
      (establishmentRules onlyAssignedFromNonPossessor),
    demo "1207-FIRST-GOOD-FAITH-THEN-KNOWLEDGE-BEFORE-DELIVERY" "Beim Zeitpunkt der Abtretung ist das fehlende Eigentum unbekannt. Beim späteren tatsächlichen Erwerb des Besitzes vom Dritten ist es bekannt."
      (establishmentRules (goodFaithThird .yes)),
    demo "1208-GOOD-FAITH-REGARDING-THE-CONCRETE-OTHER-RIGHT" "Das Pfandrecht ist durch den Eigentümer bestellt. Beim Erwerb war die konkret bezeichnete Drittbelastung weder bekannt noch grob fahrlässig unbekannt."
      (thirdRightPriorityRules (priorityCase .no .no) .byOwner earlierBurden),
    demo "1208-GROSS-NEGLIGENCE-REGARDING-RIGHT" "Eigentum und Bestellung sind belegt. Gesondert festgestellt ist grob fahrlässige Unkenntnis gerade des bestehenden anderen Rechts."
      (thirdRightPriorityRules (priorityCase .no .yes) .byOwner earlierBurden),
    demo "1208-KNOWLEDGE-REGARDING-RIGHT-OPEN" "Die Pfandbestellung ist belegt. Die Kenntnis vom konkret bestehenden anderen Recht bleibt im Erwerbszeitpunkt offen."
      (thirdRightPriorityRules (priorityCase .unknown .no) .byOwner earlierBurden),
    demo "1208-EXISTING-POSSESSION-ORIGIN-BLOCKS-PRIORITY" "Der Eigentümer bestellt durch Einigung mit der Pfandgläubigerin, die die Sache bereits besaß. Dieser Besitz wurde ihr aus einer anderen Quelle verschafft."
      (thirdRightPriorityRules priorOwnerDoesNotSupplyPossession .byOwner earlierBurden),
    demo "1208-LOSS-WITHOUT-EXCEPTION-PRESERVES-PRIORITY" "Das für die Rangfrage dieses anderen Rechts rechtlich relevante Abhandenkommen ist belegt. Eine Ausnahme nach § 935 Abs. 2 greift nach vollständiger Prüfung nicht."
      (thirdRightPriorityRules (priorityCase .no .no) .byOwner lostRight),
    demo "1208-QUALIFYING-STATUTORY-AUCTION" "Für die nachgewiesene Versteigerung ist die gesetzliche Ausnahme nach § 935 Absatz 2 rechtlich festgestellt. Das konkrete andere Recht und die Kenntnis davon werden separat geprüft."
      (thirdRightPriorityRules actualDifferentLossProof .byOwner lostRight),
    demo "1208-LEGAL-LOSS-ANALOGY-OPEN" "Die Befunde über Eigentümer und Sachherrschaft sind im konkret betroffenen Drittrechtsverhältnis noch rechtlich auszuwerten."
      (thirdRightPriorityRules (priorityCase .no .no) .byOwner { earlierBurden with lossForThisRight := .unknown }),
    demo "1208-THIRD-POSSESSOR-HOLDS-THE-PROTECTED-RIGHT" "Dem unmittelbaren Drittbesitzer steht das konkret festgestellte andere Recht zu. Die entsprechende Schutzwirkung des § 936 Abs. 3 ist für diesen Besitzweg belegt."
      (thirdRightPriorityRules indirectWithProtectedRight .byOwner rightOfThird),
    demo "1209-CREATION-BEFORE-FUTURE-CLAIM" "Das Pfand für die künftige Forderung wird am 8. März bestellt, das andere am 10. März. Die Juni-Forderung erhält nach ihrem belegten Eintritt den auf den März-Vollzug bezogenen Rang."
      ([creationRankRule future .byOwner, securedSatisfactionRule future .byOwner realizedClaim] ++ comparativeRankRules ranking),
    demo "1209-CONTINGENT-CLAIM-RANK-KEEPS-CREATION-TIME" "Schon mit der Bestellung am 8. März ist die Rangzeitmarke für die bedingte Forderung festgelegt. Ihr nachgewiesener Bedingungseintritt im Juni ist für den Befriedigungsbefund gesondert."
      [creationRankRule contingent .byOwner, securedSatisfactionRule contingent .byOwner realizedClaim],
    demo "1209-EQUAL-TIME-WITHOUT-CHRONOLOGICAL-ORDER" "Beide Bestellungen haben dieselbe rechtlich erfasste Zeitmarke. Die zeitliche Regel liefert keinen Vorrang einer der beiden Bestellungen."
      (comparativeRankRules { ranking with other := laterPledge 8 }),
    demo "1209-SPECIAL-PRIORITY-OPEN" "Die Vollzugszeitpunkte sind verschieden. Die Frage nach einer im konkreten Konkurrenzverhältnis wirksamen besonderen Vorrangbeziehung ist offen."
      (comparativeRankRules { ranking with exceptionallyDifferentPriorityExcluded := .unknown })]

end GermanLegalLean.BGB.MovablePledges
