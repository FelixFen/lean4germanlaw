import GermanLegalLean.Statutes.BGB.FindAndCustody

namespace GermanLegalLean.BGB.FindCompletion

open AvoidanceGrounds (Moment Observation)

def demandSource := "bgb.974.1.demand-to-claimant"
def silenceTitleSource := "bgb.974.2.acquisition-after-demand"
def silenceRightsSource := "bgb.974.2.other-rights-extinguished"
def preservedSource := "bgb.975.1.finder-rights-preserved"
def localProceedsSource := "bgb.975.2.authority-proceeds"
def consentSource := "bgb.975.3.finder-consent-to-delivery"
def waiverSource := "bgb.976.1.1.transfer-of-acquisition-right"
def townTitleSource := "bgb.976.2.1.municipal-acquisition"
def restitutionSource := "bgb.977.1.enrichment-after-loss"
def restitutionTimeSource := "bgb.977.2.expiry-of-enrichment-claim"

private def atTime (c : FindAndCustody.Context) (moment : Moment) : FindAndCustody.Context :=
  { c with possession := { c.possession with asOf := moment } }

private def ordinary (c : FindAndCustody.Context) : Guard := .all [c.base,
  .fact "Der konkrete Vorgang fällt in das allgemeine Fundrecht"
    (match c.regime with
      | .ordinary => .yes | .publicInstitution | .outside => .no | .unknown => .unknown | .disputed => .disputed)]

private def named (label name : String) : Guard :=
  .fact label (if name.isEmpty then .unknown else .yes)

private def recordComplete (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  let given := Guard.fact label evidence refs
  .any [given, .all [.deny given, .fact "Wegen festgestellter Unvollständigkeit sind weitere Belege erforderlich"
    .unknown refs]]

private def observedOrder (label : String) (earlier later : Observation) (strict : Bool)
    (refs : List String) : Guard :=
  match earlier, later with
  | .occurred first, .occurred second =>
    if strict && first.noLaterThan second && second.noLaterThan first then .fact label .unknown refs
    else .check label (first.noLaterThan second)
  | .disputed, _ | _, .disputed => .fact label .disputed refs
  | .absent, _ | _, .absent => .fact label .no refs
  | _, _ => .fact label .unknown refs

/-- Bereits rechtlich bestimmte erste nicht mehr fristgerechte Tagesgrenze. -/
inductive Deadline where
  | known (firstAfter : Deadlines.Date) | unknown | disputed
  deriving Repr

private def midnight (date : Deadlines.Date) : Moment := ⟨date, 0⟩

def Deadline.observation : Deadline → Observation
  | .known firstAfter => .occurred (midnight firstAfter)
  | .unknown => .unknown
  | .disputed => .disputed

def Deadline.elapsed (deadline : Deadline) (asOf : Moment) (refs : List String) : Guard :=
  deadline.observation.seen asOf "Rechtlich maßgebliche Fristgrenze ist erreicht" refs

def Deadline.before (deadline : Deadline) (event : Observation) (asOf : Moment)
    (label : String) (refs : List String) : Guard := .all [event.seen asOf label refs,
  match deadline, event with
  | .known date, .occurred time => .check "Vorgang liegt vor der exklusiven Tagesgrenze" (!(midnight date).noLaterThan time)
  | .disputed, _ | _, .disputed => .fact "Zeitliche Einordnung des Vorgangs" .disputed refs
  | _, .absent => .bottom
  | _, _ => .fact "Zeitliche Einordnung des Vorgangs" .unknown refs]

private def Deadline.afterYears (event : Observation) (basis : Deadlines.StartBasis) (years : Nat)
    (purpose : Deadlines.Purpose) (holidays : Deadlines.Holidays) : Deadline :=
  match event with
  | .disputed => .disputed
  | .absent | .unknown => .unknown
  | .occurred time =>
    match (Deadlines.evaluate .statute (.period time.day basis (.years years) purpose) holidays).firstAfter? with
    | some boundary => .known boundary
    | none => match purpose with | .disputed => .disputed | _ => .unknown

private def branch (id : String) (refs : List String) (subject : String) (outcome : α) (guard : Guard)
    (event : Observation := .unknown) : Branch α :=
  ⟨id, refs, subject, outcome, guard, event.when?.bind Moment.tick?⟩

private def foundAsset (c : FindAndCustody.Context) (item : FindAndCustody.FundObject) : String :=
  match item with | .original => c.findId | .proceeds id => id

structure DemandRound where
  toRecipient : String
  received : Observation := .unknown
  requestedAmountCent : Option Nat := none
  effectiveAndAdequate : Evidence := .unknown
  deadline : Deadline := .unknown
  willingness : Observation := .unknown
  readinessToSatisfy : Evidence := .unknown
  dispute : Observation := .unknown
  effectiveDispute : Evidence := .unknown
  deriving Repr

structure DemandFacts where
  ownershipHistory : FindAndCustody.OwnershipFacts
  claims : FindAndCustody.Claims
  claimId : String
  claimKind : FindAndCustody.ClaimKind
  priorBlockingEvent : Observation := .unknown
  eventConcernsThisClaimant : Evidence := .unknown
  claimStillQualifies : Evidence := .unknown
  first : DemandRound
  judgment : Observation := .unknown
  bindingAmountFound : Evidence := .unknown
  judicialAmountCent : Option Nat := none
  renewal : Option DemandRound := none
  coversEveryAffectedRecipient : Evidence := .unknown
  acquisitionRightStillHeld : Evidence := .unknown
  deriving Repr

private def DemandRound.base (c : FindAndCustody.Context) (r : DemandRound) : Guard := .all [
  named "Der konkrete Empfänger der Aufforderung ist bezeichnet" r.toRecipient,
  r.received.seen c.asOf "Zugang der Aufforderung mit beziffertem Betrag" [demandSource],
  .fact "Aufforderung gibt einen positiven bestimmten Betrag an" (match r.requestedAmountCent with
    | some amount => if 0 < amount then .yes else .no
    | none => .unknown) [demandSource],
  .fact "Aufforderung und bestimmte Frist sind entsprechend § 1003 rechtlich wirksam und angemessen"
    r.effectiveAndAdequate [demandSource]]

private def DemandRound.closed (c : FindAndCustody.Context) (r : DemandRound) : Guard := .all [
  r.deadline.elapsed c.asOf [silenceTitleSource],
  observedOrder "Ablauf der Erklärungsfrist liegt nach Zugang der Aufforderung"
    r.received r.deadline.observation true [silenceTitleSource]]

private def DemandRound.ready (c : FindAndCustody.Context) (r : DemandRound) : Guard := .all [
  r.deadline.before r.willingness c.asOf "Bereitschaft zur Befriedigung der Ansprüche wurde erklärt" [silenceTitleSource],
  observedOrder "Erklärung bezieht sich auf die vorherige Aufforderung"
    r.received r.willingness false [silenceTitleSource],
  .fact "Erklärung deckt rechtlich die Befriedigung des bezeichneten Anspruchs"
    r.readinessToSatisfy [silenceTitleSource]]

private def DemandRound.contested (c : FindAndCustody.Context) (r : DemandRound) : Guard := .all [
  r.deadline.before r.dispute c.asOf "Anspruch wurde bestritten" [demandSource],
  observedOrder "Bestreiten bezieht sich auf die Aufforderung" r.received r.dispute false [demandSource],
  .fact "Bestreiten ist für die erneute Aufforderung entsprechend § 1003 Abs. 2 erheblich"
    r.effectiveDispute [demandSource]]

private def DemandFacts.entitled (c : FindAndCustody.Context) (a : FindAndCustody.Auction) (f : DemandFacts) : Guard :=
  let action := atTime c (f.first.received.when?.getD c.asOf)
  let blocks := (FindAndCustody.acquisitionRules action a f.ownershipHistory).filter fun b =>
    b.id == "973-known-person-blocks-title" || b.id == "973-registration-blocks-title"
  let claims := (FindAndCustody.claimCandidates action f.claims).filter fun b =>
    b.outcome.id == f.claimId && b.outcome.kind == f.claimKind && b.outcome.debtor == f.first.toRecipient
  .all [ordinary c,
    .any (blocks.map Branch.guard), .any (claims.map Branch.guard),
    .fact "Der Anspruch besteht bei Aufforderung und kann entsprechend § 1003 für diese Aufforderung geltend gemacht werden"
      f.claimStillQualifies [demandSource],
    f.priorBlockingEvent.seen action.asOf "Vorheriges Bekanntwerden oder rechtzeitige Anmeldung" [demandSource],
    .fact "Vorherige Kenntnis oder Anmeldung betrifft diesen Empfangsberechtigten"
      f.eventConcernsThisClaimant [demandSource]]

inductive TitleSource where
  | originalFind | demand | municipality
  deriving BEq, Repr

structure Transfer where
  asset : String
  holder : String
  origin : TitleSource
  happened : Observation
  deriving Repr

def Transfer.text (t : Transfer) : String := s!"{t.holder} hat Eigentum an {t.asset} erworben."

def demandTitleCandidates (c : FindAndCustody.Context) (a : FindAndCustody.Auction) (f : DemandFacts) : List (Branch Transfer) :=
  let refs := [silenceTitleSource]
  let item := foundAsset c f.ownershipHistory.item
  let assetAt (date : Observation) := match f.ownershipHistory.item with
    | .original => Guard.all [.fact "Die Sache ist weiterhin Erwerbsgegenstand" f.ownershipHistory.originalRemains refs,
        .deny (FindAndCustody.proceedsReplacement (atTime c (date.when?.getD c.asOf)) a)]
    | .proceeds id => .all [.check "Der Erlös gehört genau zu diesem Fund" (id == a.proceeds),
        FindAndCustody.proceedsReplacement (atTime c (date.when?.getD c.asOf)) a]
  let core := Guard.all [f.entitled c a, f.first.base c,
    observedOrder "Der Auslöser des Aufforderungsrechts liegt vor der Aufforderung"
      f.priorBlockingEvent f.first.received true [demandSource],
    recordComplete "Aufforderungsakte erfasst alle hier rechtlich betroffenen Empfangsberechtigten"
      f.coversEveryAffectedRecipient refs,
    .fact "Recht des Finders zum Erwerb besteht weiterhin" f.acquisitionRightStillHeld refs]
  let effect (r : DemandRound) : Transfer := ⟨item, c.finder, .demand, r.deadline.observation⟩
  let forRound (r : DemandRound) (conditions : Guard) (id : String) :=
    branch id refs item (effect r) (.all [core, conditions, r.closed c, .deny (r.ready c),
      assetAt r.deadline.observation]) r.deadline.observation
  let first := forRound f.first (.deny (f.first.contested c)) "974-title-first-round"
  let next := match f.renewal with
    | none => []
    | some round =>
      let conditions := Guard.all [f.first.closed c, f.first.contested c, .deny (f.first.ready c),
        f.judgment.seen c.asOf "Rechtskräftige Betragsfeststellung" [demandSource],
        observedOrder "Die rechtskräftige Betragsfeststellung folgt auf das Bestreiten" f.first.dispute f.judgment true [demandSource],
        .fact "Rechtskräftige Feststellung erfasst den Betrag des konkret bestrittenen Anspruchs"
          f.bindingAmountFound [demandSource],
        .fact "Erneute Aufforderung nennt den rechtskräftig festgestellten Betrag" (match f.judicialAmountCent, round.requestedAmountCent with
          | some adjudicated, some requested => if adjudicated == requested then .yes else .no
          | _, _ => .unknown) [demandSource],
        round.base c,
        .check "Erneute Aufforderung gilt demselben Anspruchsgegner" (round.toRecipient == f.first.toRecipient),
        observedOrder "Erneute Aufforderung ging nach rechtskräftiger Feststellung zu" f.judgment round.received true [demandSource]]
      [forRound round conditions "974-title-after-renewal"]
  first :: next

def demandRules (c : FindAndCustody.Context) (a : FindAndCustody.Auction) (f : DemandFacts)
    (rights : List FindAndCustody.OtherRight := []) : List (Branch String) :=
  let titles := demandTitleCandidates c a f
  [branch "974-demand-authority" [demandSource] c.findId
      "Der Finder darf den bezeichneten Empfangsberechtigten zur Erklärung über die Befriedigung der Fundansprüche auffordern."
      (f.entitled c a) f.first.received,
   branch "974-timely-willingness" [silenceTitleSource] c.findId
      "Die rechtzeitige Befriedigungsbereitschaft sperrt diesen Erwerbspfad."
      (.all [f.entitled c a, f.first.base c, f.first.ready c]) f.first.willingness,
   branch "974-contested-claim" [demandSource] c.findId
      "Der rechtzeitig bestrittene Anspruch bedarf der Feststellung und erneuten Aufforderung entsprechend § 1003 Absatz 2."
      (.all [f.entitled c a, f.first.base c, f.first.contested c]) f.first.dispute] ++
  titles.map (·.map Transfer.text) ++
  titles.flatMap fun title => rights.map fun right =>
    ⟨"974-other-right-extinguished", [silenceRightsSource], title.outcome.asset,
      s!"Das Recht {right.id} von {right.holder} an {right.object} erlischt mit dem Eigentumserwerb.",
      .all [title.guard, named "Sonstiges Recht ist bezeichnet" right.id, named "Inhaber ist bezeichnet" right.holder,
        .check "Recht bezieht sich auf den erworbenen Gegenstand" (right.object == title.outcome.asset),
        .fact "Sonstiges Recht bestand noch im Erwerbszeitpunkt" right.existsAtAcquisition [silenceRightsSource]],
      title.eventAt⟩

structure Custody where
  authority : FindAndCustody.Authority
  item : FindAndCustody.FundObject := .original
  transferred : Observation := .unknown
  properDelivery : Evidence := .unknown
  deriving Repr

private def Custody.delivered (c : FindAndCustody.Context) (f : Custody) (refs : List String) : Guard := .all [
  ordinary c, named "Zuständige Behörde ist bezeichnet" f.authority.name,
  .fact "Diese Behörde ist für den Fundvorgang zuständig" f.authority.competent refs,
  named "Abgelieferte Sache oder zugeordneter Erlös ist bezeichnet" (foundAsset c f.item),
  f.transferred.seen c.asOf "Ablieferung des bezeichneten Gegenstands an die Behörde" refs,
  observedOrder "Ablieferung folgte der Besitzaufnahme" c.find f.transferred false refs,
  .fact "Ablieferung betraf die Fundsache oder den rechtlich an ihre Stelle getretenen Erlös" f.properDelivery refs]

structure AuthorityActions where
  auctioned : Observation := .unknown
  auctionQualifies : Evidence := .unknown
  proceeds : String := ""
  requestedItem : FindAndCustody.FundObject := .original
  entitledRecipient : String := ""
  recipientQualifies : Evidence := .unknown
  requestedFromAuthority : Observation := .unknown
  finderAgreed : Observation := .unknown
  consentQualifies : Evidence := .unknown
  deriving Repr

private def AuthorityActions.sale (c : FindAndCustody.Context) (f : Custody) (a : AuthorityActions) : Guard := .all [
  f.delivered c [preservedSource], .check "Behörde erhielt für ihre Versteigerung die ursprüngliche Sache" (f.item == .original),
  a.auctioned.seen c.asOf "Öffentliche Versteigerung durch oder für die zuständige Behörde" [localProceedsSource],
  observedOrder "Behördliche Versteigerung folgt der Ablieferung" f.transferred a.auctioned true [localProceedsSource],
  .fact "Die behördliche Versteigerung ist für den gesetzlichen Erlösersatz maßgeblich"
    a.auctionQualifies [localProceedsSource], named "Behördlicher Versteigerungserlös ist bezeichnet" a.proceeds,
  .check "Erlös und Sache sind unterscheidbar" (a.proceeds != c.findId)]

def authorityCustodyRules (c : FindAndCustody.Context) (f : Custody) (a : AuthorityActions) : List (Branch String) :=
  let closed := f.delivered c [preservedSource]
  let releaseTime := a.requestedFromAuthority.when?.getD c.asOf
  let soldAtRelease := a.sale (atTime c releaseTime) f
  let subject := foundAsset c a.requestedItem
  let requested := Guard.all [closed,
    .any [.all [.check "Herausgabeverlangen bezieht sich auf den abgelieferten Gegenstand" (a.requestedItem == f.item),
        .deny soldAtRelease],
      .all [.check "Herausgabeverlangen bezieht sich auf den rechtlich zugeordneten behördlichen Versteigerungserlös"
        (a.requestedItem == .proceeds a.proceeds), soldAtRelease]],
    a.requestedFromAuthority.seen c.asOf "Geprüfte Herausgabe aus behördlicher Obhut" [consentSource],
    observedOrder "Herausgabefrage entstand nach der Ablieferung" f.transferred a.requestedFromAuthority true [consentSource],
    named "Empfänger ist bezeichnet" a.entitledRecipient,
    .fact "Empfänger ist für diesen Gegenstand empfangsberechtigt" a.recipientQualifies [consentSource]]
  let agreed := Guard.all [a.finderAgreed.seen releaseTime "Zustimmung zur bezeichneten Herausgabe" [consentSource],
    .fact "Zustimmung des Finders ist für genau diese Herausgabe und diesen Empfänger wirksam"
      a.consentQualifies [consentSource]]
  [branch "975-rights-preserved" [preservedSource] (foundAsset c f.item)
      "Allein die Ablieferung an die zuständige Behörde berührt die Rechte des Finders nicht." closed f.transferred,
   branch "975-proceeds-replace-item" [localProceedsSource] a.proceeds
      "Der Erlös der rechtlich maßgeblichen behördlichen Versteigerung tritt an die Stelle der Sache." (a.sale c f) a.auctioned,
   branch "975-finder-consent-required" [consentSource] subject
      "Die Behörde braucht für diese Herausgabe an den Empfangsberechtigten die Zustimmung des Finders." requested,
   branch "975-finder-consent-recorded" [consentSource] subject
      "Die Zustimmungsvoraussetzung für die bezeichnete Herausgabe ist erfüllt." (.all [requested, agreed]) a.finderAgreed,
   branch "975-finder-consent-absent" [consentSource] subject
      "Die feststehend fehlende Zustimmung sperrt die Herausgabe durch die Behörde." (.all [requested, .deny agreed])]

structure Municipality where
  name : String
  ofPlaceOfFinding : Evidence := .unknown
  deriving Repr

private def Municipality.guard (m : Municipality) (refs : List String) : Guard := .all [
  named "Gemeinde ist bezeichnet" m.name,
  .fact "Bezeichnete Gemeinde ist die Gemeinde des Fundorts" m.ofPlaceOfFinding refs]

structure Waiver where
  authority : FindAndCustody.Authority
  waiver : Observation := .unknown
  effectiveWaiverOfAcquisitionRight : Evidence := .unknown
  existingAcquisitionRight : Evidence := .unknown
  deriving Repr

def municipalWaiverRule (c : FindAndCustody.Context) (town : Municipality) (f : Waiver) : Branch String :=
  let refs := [waiverSource]
  branch "976-municipality-receives-acquisition-right" refs c.findId
    s!"Das Recht des Finders zum Eigentumserwerb geht auf {town.name} über."
    (.all [ordinary c, town.guard refs, named "Behörde ist bezeichnet" f.authority.name,
      .fact "Die Behörde ist zuständig" f.authority.competent refs,
      f.waiver.seen c.asOf "Verzichtserklärung gegenüber der zuständigen Behörde" refs,
      observedOrder "Verzicht folgte der Besitzaufnahme" c.find f.waiver false refs,
      .fact "Finder hatte ein noch bestehendes Recht zum Eigentumserwerb" f.existingAcquisitionRight refs,
      .fact "Finder verzichtete wirksam gerade auf dieses Erwerbsrecht" f.effectiveWaiverOfAcquisitionRight refs]) f.waiver

inductive FinderAcquisition where
  | fromOriginalRule (facts : FindAndCustody.OwnershipFacts)
  | fromDemand (facts : DemandFacts)
  | externallyEstablished (title : Transfer) (established : Evidence)
  deriving Repr

private def FinderAcquisition.titles (c : FindAndCustody.Context) (a : FindAndCustody.Auction) (f : FinderAcquisition) :
    List (Branch Transfer) :=
  match f with
  | .fromDemand facts => demandTitleCandidates c a facts
  | .externallyEstablished title established =>
    let ref := if title.origin == .demand then silenceTitleSource else FindAndCustody.acquisitionSource
    [branch "976-established-finder-acquisition" [ref] title.asset title (.all [ordinary c,
      .check "Eigentumserwerb betrifft den Finder und die Grundlage § 973 oder § 974"
        (title.holder == c.finder && title.origin != .municipality),
      title.happened.seen c.asOf "Rechtlich anderweitig festgestellter Eigentumserwerb" [ref],
      .fact "Der konkrete Findererwerb ist nach der maßgeblichen Fundvorschrift festgestellt" established [ref]]) title.happened]
  | .fromOriginalRule facts =>
    (FindAndCustody.titleCandidates c a facts).map fun title =>
      let route := if title.id == "973-title-small-find" then FindAndCustody.TitleRoute.smallFromFinding
        else FindAndCustody.TitleRoute.afterAuthorityReport
      let event := ((FindAndCustody.titleBoundary c facts route).map fun d => Observation.occurred (midnight d)).getD .unknown
      title.map fun _ => ⟨title.subject, c.finder, .originalFind, event⟩

structure MunicipalClaim where
  custody : Custody
  finderAcquisition : FinderAcquisition
  authorityReplacement : Option AuthorityActions := none
  limitSet : Observation := .unknown
  validLimit : Evidence := .unknown
  limit : Deadline := .unknown
  reclaim : Observation := .unknown
  reclaimQualifies : Evidence := .unknown
  ownershipHeldUntilLimit : Evidence := .unknown
  itemInAuthorityCustodyUntilLimit : Evidence := .unknown
  deriving Repr

def municipalityTitleRules (c : FindAndCustody.Context) (a : FindAndCustody.Auction) (town : Municipality)
    (f : MunicipalClaim) : List (Branch Transfer) :=
  let refs := [townTitleSource]
  let delivered := foundAsset c f.custody.item
  let reclaimed := Guard.all [f.limit.before f.reclaim c.asOf "Finder verlangte Herausgabe vor dem Fristablauf" refs,
    .fact "Bezeichnetes Herausgabeverlangen des Finders ist rechtlich maßgeblich" f.reclaimQualifies refs]
  (f.finderAcquisition.titles c a).map fun title =>
    let substitute := f.authorityReplacement.map (·.proceeds)
    let subject := substitute.getD delivered
    let matching := match f.authorityReplacement with
      | none => .check "Abgelieferter und vom Finder erworbener Gegenstand stimmen überein" (title.subject == delivered)
      | some replacement => .all [replacement.sale (atTime c (f.limit.observation.when?.getD c.asOf)) f.custody,
          .check "Findererwerb betrifft die abgelieferte Sache oder ihren gesetzlich zugeordneten Erlös"
            (title.subject == delivered || title.subject == subject),
          if title.subject == subject then observedOrder "Erlös bestand bei dem Findererwerb bereits"
            replacement.auctioned title.outcome.happened false refs else .top]
    branch "976-municipal-acquisition" refs subject ⟨subject, town.name, .municipality, f.limit.observation⟩
      (.all [town.guard refs, f.custody.delivered c refs, title.guard,
        matching,
        observedOrder "Finder erwarb das Eigentum erst nach der Ablieferung"
          f.custody.transferred title.outcome.happened true refs,
        f.limitSet.seen c.asOf "Wirksame Fristsetzung der zuständigen Behörde gegenüber dem Finder" refs,
        .fact "Herausgabefrist ist dem Finder rechtlich wirksam gesetzt" f.validLimit refs,
        observedOrder "Fristsetzung folgte der Ablieferung" f.custody.transferred f.limitSet true refs,
        observedOrder "Fristablauf liegt nach dem Eigentumserwerb des Finders" title.outcome.happened f.limit.observation true refs,
        observedOrder "Herausgabefrist läuft erst nach Fristsetzung ab" f.limitSet f.limit.observation true refs,
        f.limit.elapsed c.asOf refs, .deny reclaimed,
        .fact "Das Eigentum des Finders bestand bis zur gesetzlichen Erwerbsgrenze" f.ownershipHeldUntilLimit refs,
        .fact "Der bezeichnete Gegenstand oder Erlös blieb bis dahin in Behördenobhut"
          f.itemInAuthorityCustodyUntilLimit refs]) f.limit.observation

structure Enrichment where
  title : Transfer
  legalTransferEstablished : Evidence := .unknown
  personWhoLostRight : String
  lossCausedByTransfer : Evidence := .unknown
  enrichmentSubject : String
  enrichmentElements : Evidence := .unknown
  judicialAssertion : Observation := .unknown
  assertionQualifies : Evidence := .unknown
  purpose : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

def enrichmentRules (asOf : Moment) (f : Enrichment) : List (Branch String) :=
  let refs := [restitutionSource, restitutionTimeSource]
  let titleSource := match f.title.origin with
    | .originalFind => FindAndCustody.acquisitionSource | .demand => silenceTitleSource | .municipality => townTitleSource
  let boundary := Deadline.afterYears f.title.happened .event 3 f.purpose f.holidays
  let base := Guard.all [named "Durch die Eigentumsänderung erlangter Gegenstand ist bezeichnet" f.enrichmentSubject,
    named "Rechtsverlust und Bereicherung betreffen benannte Beteiligte" f.personWhoLostRight,
    named "Erwerber des Eigentums ist bezeichnet" f.title.holder,
    f.title.happened.seen asOf "Übergang des Eigentums nach genau einer der bezeichneten Vorschriften" [titleSource],
    .fact "Genau dieser Eigentumsübergang ist rechtlich festgestellt" f.legalTransferEstablished [titleSource],
    .fact "Der Anspruchsteller erlitt infolge dieses gesetzlichen Erwerbs einen Rechtsverlust" f.lossCausedByTransfer refs,
    .fact "Das Erlangte und die eigenständigen Voraussetzungen des Bereicherungsanspruchs sind festgestellt"
      f.enrichmentElements refs]
  let timely := Guard.all [boundary.before f.judicialAssertion asOf "Rechtzeitige gerichtliche Geltendmachung" refs,
    .fact "Gerichtliche Geltendmachung bezieht sich auf genau diesen Anspruch" f.assertionQualifies refs]
  let expired := Guard.all [boundary.elapsed asOf refs, .deny timely]
  [branch "977-enrichment-claim" [restitutionSource] f.enrichmentSubject
      s!"{f.personWhoLostRight} kann von {f.title.holder} Herausgabe des Erlangten verlangen."
      (.all [base, .deny expired]),
   branch "977-enrichment-expired" [restitutionTimeSource] f.enrichmentSubject
      "Der Bereicherungsanspruch ist drei Jahre nach Eigentumsübergang ohne rechtzeitige gerichtliche Geltendmachung erloschen."
      (.all [base, expired]) boundary.observation]

def institutionalDeliverySource := "bgb.978.1.1.institutional-delivery"
def institutionalLimitsSource := "bgb.978.1.2.general-find-exclusions"
def institutionalRewardSource := "bgb.978.2.1.reward-threshold"
def institutionalRateSource := "bgb.978.2.2.half-reward"
def institutionalBarSource := "bgb.978.2.3.employee-or-delivery-breach"
def institutionalApprovalSource := "bgb.978.2.4.corresponding-approval"
def institutionalInformSource := "bgb.978.2.5.inform-finder-of-return"
def downstreamRewardSource := "bgb.978.3.1.reward-against-proceeds-recipient"
def downstreamExpirySource := "bgb.978.3.2.downstream-reward-expiry"
def publicAuctionSource := "bgb.979.1.1.public-auction-authority"
def auctionOfficialSource := "bgb.979.1.2.auction-by-official"
def onlineSource := "bgb.979.1a.1.online-platform"
def federalRegSource := "bgb.979.1b.1.federal-regulation-and-delegation"
def stateRegSource := "bgb.979.1b.2.state-regulation-and-delegation"
def sharedPlatformSource := "bgb.979.1b.3.interstate-platforms"
def transferTasksSource := "bgb.979.1b.4.interstate-transfer-of-tasks"
def publicProceedsSource := "bgb.979.2.1.proceeds-replace-item"
def announcementSource := "bgb.980.1.1.public-invitation-before-auction"
def auctionBarSource := "bgb.980.1.1.timely-registration-bars-auction"
def urgencySource := "bgb.980.2.1.urgency-excuses-prior-notice"
def allocationSource := "bgb.981.1.1.proceeds-after-three-years"
def laterNoticeSource := "bgb.981.2.1.later-public-invitation"
def foundMoneySource := "bgb.981.2.2.distribution-of-found-money"
def costDeductionSource := "bgb.981.3.1.deduct-costs"
def publicationRulesSource := "bgb.982.1.implementing-publication-rules"
def unclaimedSource := "bgb.983.1.unclaimed-object-in-public-custody"
def treasureSource := "bgb.984.1.treasure-ownership-shares"

inductive InstitutionKind where
  | centralPublic | state | municipal | privateTransport | unknown | disputed
  deriving BEq, Repr

inductive DistributionRecipientKind where
  | centralTreasury | stateTreasury | municipality | privateOperator | unknown | disputed
  deriving BEq, Repr

structure Institution where
  name : String
  kind : InstitutionKind
  legalClassification : Evidence := .unknown
  receiver : String := ""
  receiverLegallyAssigned : Evidence := .unknown
  receiverKind : DistributionRecipientKind := .unknown
  deriving Repr

private def Institution.base (i : Institution) (refs : List String) : Guard := .all [
  named "Behörde oder Verkehrsanstalt ist bezeichnet" i.name,
  .fact "Institution ist dieser gesetzlichen Kategorie rechtlich zugeordnet" i.legalClassification refs]

private def Institution.central (i : Institution) (refs : List String) : Guard :=
  .fact "Institution gehört zur zentralen Kategorie des gesetzlichen Wortlauts" (match i.kind with
    | .centralPublic => .yes | .state | .municipal | .privateTransport => .no
    | .unknown => .unknown | .disputed => .disputed) refs

structure InstitutionalFind where
  context : FindAndCustody.Context
  institution : Institution
  roomOrTransportOfInstitution : Evidence := .unknown
  publicAuthorityOrPublicTraffic : Evidence := .unknown
  deriving Repr

private def InstitutionalFind.base (f : InstitutionalFind) : Guard :=
  let refs := [institutionalDeliverySource]
  .all [f.context.base, f.institution.base refs,
    .fact "Fund gehört zum besonderen institutionellen Fundrecht" (match f.context.regime with
      | .publicInstitution => .yes | .ordinary | .outside => .no | .unknown => .unknown | .disputed => .disputed) refs,
    .fact "Fundort liegt in den Geschäftsräumen oder Beförderungsmitteln genau dieser Institution"
      f.roomOrTransportOfInstitution refs,
    .fact "Die Institution ist eine öffentliche Behörde oder dient als Verkehrsanstalt dem öffentlichen Verkehr"
      f.publicAuthorityOrPublicTraffic refs]

structure InstitutionalDelivery where
  receiver : String := ""
  item : String := ""
  happened : Observation := .unknown
  toInstitutionOrEmployee : Evidence := .unknown
  properlyDelivered : Evidence := .unknown
  withoutUndueDelay : Evidence := .unknown
  promptWindowEnded : Observation := .unknown
  deriving Repr

private def InstitutionalDelivery.delivered (f : InstitutionalFind) (d : InstitutionalDelivery) (asOf : Moment) : Guard :=
  let refs := [institutionalDeliverySource]
  let actual := match d.happened with
  | .occurred _ => Guard.all [named "Empfänger der Ablieferung ist bezeichnet" d.receiver,
      named "Abgelieferte Sache ist bezeichnet" d.item,
      .check "Ablieferung betrifft genau die Fundsache" (d.item.isEmpty || d.item == f.context.findId),
      observedOrder "Ablieferung folgte der Besitzaufnahme" f.context.find d.happened false refs,
      .fact "Ablieferung ging an die Institution oder einen ihrer Angestellten" d.toInstitutionOrEmployee refs,
      .fact "Der Finder hat die Fundsache rechtlich maßgeblich abgeliefert" d.properlyDelivered refs]
  | _ => .top
  .all [f.base, d.happened.seen asOf "Tatsächliche Ablieferung bei der Fundinstitution" refs, actual]

private def InstitutionalDelivery.breach (f : InstitutionalFind) (d : InstitutionalDelivery) : Guard :=
  let refs := [institutionalBarSource]
  let cutoff := d.promptWindowEnded.when?.getD f.context.asOf
  .all [f.base, d.promptWindowEnded.seen f.context.asOf "Rechtlich festgestellter Ablauf der Möglichkeit unverzüglicher Ablieferung" refs,
    observedOrder "Die Möglichkeit unverzüglicher Ablieferung endete nach der Besitzaufnahme"
      f.context.find d.promptWindowEnded true refs,
    .deny (.all [d.delivered f cutoff, .fact "Diese Ablieferung war unverzüglich" d.withoutUndueDelay refs])]

def institutionalDutyRules (f : InstitutionalFind) (d : InstitutionalDelivery) : List (Branch String) :=
  let subject := f.context.findId
  [branch "978-institutional-delivery-duty" [institutionalDeliverySource] subject
      "Der Finder muss die Fundsache der Institution oder einem ihrer Angestellten unverzüglich abliefern." f.base f.context.find,
   branch "978-general-rules-excluded" [institutionalLimitsSource] subject
      "§§ 965 bis 967 und 969 bis 977 sind in diesem Fall ausgeschlossen. § 968 ist weiterhin getrennt zu prüfen." f.base,
   branch "978-institutional-delivery-breach" [institutionalBarSource] subject
      "Die Pflicht zur unverzüglichen Ablieferung wurde im geprüften Fall verletzt." (d.breach f) d.promptWindowEnded]

structure InstitutionalReward where
  finderIsEmployee : Evidence := .unknown
  atLeastFiftyEuroInRecipientValueCase : Evidence := .unknown
  equitableFullRewardHundredthCent : Option Nat := none
  equityAssessmentEstablished : Evidence := .unknown
  claimantRecipient : String := ""
  claimantRecipientQualified : Evidence := .unknown
  releaseToRecipient : Observation := .unknown
  releaseLegallyRecognized : Evidence := .unknown
  approved : Observation := .unknown
  approvalQualifies : Evidence := .unknown
  acceptedUnderReservation : Observation := .unknown
  acceptanceQualifies : Evidence := .unknown
  returnedToFinder : Observation := .unknown
  returnQualifies : Evidence := .unknown
  deriving Repr

private def InstitutionalReward.threshold (f : InstitutionalFind) (r : InstitutionalReward) : Guard :=
  .fact "Die Fundsache ist mindestens fünfzig Euro wert" (match f.context.value with
    | .monetary cent => if 5000 ≤ cent then .yes else .no
    | .recipientOnly _ => r.atLeastFiftyEuroInRecipientValueCase
    | .unknown => .unknown | .disputed => .disputed) [institutionalRewardSource]

private def InstitutionalReward.base (f : InstitutionalFind) (d : InstitutionalDelivery) (r : InstitutionalReward) : Guard := .all [
  f.base, r.threshold f, .deny (.fact "Finder ist Bediensteter dieser Behörde oder Verkehrsanstalt"
    r.finderIsEmployee [institutionalBarSource]), .deny (d.breach f)]

private def InstitutionalReward.fullAmount (f : InstitutionalFind) (r : InstitutionalReward) : Option Nat :=
  match f.context.value with
  | .monetary cent => some (FindAndCustody.rewardRate cent (match f.context.kind with | .animal => true | _ => false))
  | .recipientOnly _ => if r.equityAssessmentEstablished == .yes then r.equitableFullRewardHundredthCent else none
  | .unknown | .disputed => none

private def InstitutionalReward.approvalAt (r : InstitutionalReward) (find : Observation) (asOf : Moment) : Guard :=
  let refs := [institutionalApprovalSource]
  .any [.all [r.approved.seen asOf "Genehmigung durch den Empfangsberechtigten" refs,
      observedOrder "Genehmigung erfolgt bei oder nach der Besitzaufnahme" find r.approved false refs,
      .fact "Genehmigung ist für diesen Finderlohn rechtlich maßgeblich" r.approvalQualifies refs],
    .all [r.acceptedUnderReservation.seen asOf "Annahme der unter Anspruchsvorbehalt angebotenen Sache" refs,
      observedOrder "Annahme erfolgt bei oder nach der Besitzaufnahme" find r.acceptedUnderReservation false refs,
      .fact "Vorbehalt und Annahme wirken als Genehmigung" r.acceptanceQualifies refs]]

def institutionalRewardRules (f : InstitutionalFind) (d : InstitutionalDelivery) (r : InstitutionalReward) : List (Branch String) :=
  let subject := f.context.findId
  let core := Guard.all [r.base f d, named "Empfangsberechtigter ist als möglicher Schuldner bezeichnet" r.claimantRecipient,
    .fact "Anspruchsgegner ist für diese Fundsache empfangsberechtigt" r.claimantRecipientQualified [institutionalRewardSource]]
  let given := Guard.all [r.releaseToRecipient.seen f.context.asOf "Herausgabe an den bezeichneten Empfangsberechtigten" [institutionalInformSource],
    d.delivered f (r.releaseToRecipient.when?.getD f.context.asOf),
    observedOrder "Herausgabe durch die Institution folgt auf die Ablieferung"
      d.happened r.releaseToRecipient true [institutionalInformSource],
    .fact "Herausgabe ist dieser Person und diesem Fund rechtlich zugeordnet" r.releaseLegallyRecognized [institutionalInformSource]]
  let returnDate := r.returnedToFinder.when?.getD f.context.asOf
  let liberated := Guard.all [given, r.returnedToFinder.seen f.context.asOf "Rückgabe an den Finder" [institutionalApprovalSource],
    observedOrder "Rückgabe folgte der Wiedererlangung" r.releaseToRecipient r.returnedToFinder true [institutionalApprovalSource],
    .fact "Der Empfangsberechtigte gab die Sache vor Genehmigung mit befreiender Wirkung zurück"
      r.returnQualifies [institutionalApprovalSource], .deny (r.approvalAt f.context.find returnDate)]
  let amount := r.fullAmount f
  let amountText := amount.map fun n => s!"Der halbe gesetzliche Finderlohn beträgt exakt {n}/200 Cent."
  [branch "978-reward-claim" [institutionalRewardSource] subject
      s!"Der Finder kann dem Grunde nach Finderlohn von {r.claimantRecipient} verlangen." core,
   branch "978-half-reward" [institutionalRateSource] subject
      (amountText.getD "Der Vergleichsbetrag nach § 971 Abs. 1 Satz 2 oder 3 muss noch festgestellt werden.")
      (.all [core, .fact "Vergleichsbetrag nach § 971 ist rechtlich festgestellt"
        (if amount.isSome then .yes else .unknown) [institutionalRateSource]]),
   branch "978-reward-excluded" [institutionalBarSource] subject
      "Die Beschäftigung bei der Institution oder die Verletzung der Ablieferungspflicht schließt Finderlohn aus."
      (.all [f.base, .any [.fact "Finder ist Bediensteter der Institution" r.finderIsEmployee [institutionalBarSource], d.breach f]]),
   branch "978-reward-enforceable" [institutionalApprovalSource] subject
      "Der Finderlohn ist entsprechend § 1001 nach Wiedererlangung oder Genehmigung geltend machbar."
      (.all [core, .any [given, r.approvalAt f.context.find f.context.asOf], .deny liberated]),
   branch "978-return-before-approval" [institutionalApprovalSource] subject
      "Die rechtlich wirksame Rückgabe vor Genehmigung befreit den Empfangsberechtigten vom Finderlohnanspruch."
      (.all [core, liberated]) r.returnedToFinder,
   branch "978-inform-finder" [institutionalInformSource] subject
      "Die Institution muss dem Finder die Herausgabe an den Empfangsberechtigten anzeigen." (.all [core, given]) r.releaseToRecipient]

structure UnclaimedGoods where
  institution : Institution
  item : String
  possessed : Observation := .unknown
  publicAuthorityPossesses : Evidence := .unknown
  returnObligation : Evidence := .unknown
  contractualReturn : Evidence := .unknown
  recipientIdentityUnknown : Evidence := .unknown
  whereaboutsUnknown : Evidence := .unknown
  deriving Repr

def unclaimedRule (asOf : Moment) (f : UnclaimedGoods) : Branch String :=
  let refs := [unclaimedSource]
  branch "983-corresponding-application" refs f.item "Die §§ 979 bis 982 sind auf diese Sache entsprechend anzuwenden."
    (.all [f.institution.base refs, named "Unanbringbare Sache ist bezeichnet" f.item,
      f.possessed.seen asOf "Bezeichnete Sache in Behördenbesitz" refs,
      .fact "Die öffentliche Behörde besitzt die bezeichnete Sache" f.publicAuthorityPossesses refs,
      .fact "Behörde ist zur Herausgabe verpflichtet" f.returnObligation refs,
      .deny (.fact "Herausgabepflicht beruht auf Vertrag" f.contractualReturn refs),
      .any [.fact "Empfangsberechtigter ist der Behörde unbekannt" f.recipientIdentityUnknown refs,
        .fact "Aufenthalt des Empfangsberechtigten ist der Behörde unbekannt" f.whereaboutsUnknown refs]]) f.possessed

inductive PublicCustody where
  | institutional (find : InstitutionalFind) (delivery : InstitutionalDelivery)
  | unclaimed (facts : UnclaimedGoods)
  deriving Repr

def PublicCustody.institution : PublicCustody → Institution
  | .institutional f _ => f.institution | .unclaimed f => f.institution

def PublicCustody.asset : PublicCustody → String
  | .institutional f _ => f.context.findId | .unclaimed f => f.item

private def PublicCustody.heldSince : PublicCustody → Observation
  | .institutional _ d => d.happened | .unclaimed f => f.possessed

private def PublicCustody.guard (c : PublicCustody) (asOf : Moment) : Guard :=
  match c with
  | .institutional f d => d.delivered f asOf
  | .unclaimed f => (unclaimedRule asOf f).guard

structure Announcement where
  advertisedItem : String := ""
  byInstitution : String := ""
  announced : Observation := .unknown
  publicInvitationToRegister : Evidence := .unknown
  conformsToImplementationRules : Evidence := .unknown
  deadline : Deadline := .unknown
  deadlineLegallySet : Evidence := .unknown
  deriving Repr

private def Announcement.valid (asOf : Moment) (c : PublicCustody) (p : Announcement) : Guard := .all [
  named "Bekanntmachung ist einer konkreten Sache und Institution zugeordnet" p.advertisedItem,
  .check "Bekanntmachung betrifft dieselbe Sache und Institution" (p.advertisedItem == c.asset && p.byInstitution == c.institution.name),
  p.announced.seen asOf "Öffentliche Bekanntmachung des Fundes" [announcementSource],
  observedOrder "Bekanntmachung folgt auf die Aufnahme in die öffentliche Obhut" c.heldSince p.announced false [announcementSource],
  .fact "Bekanntmachung ist eine rechtlich wirksame öffentliche Aufforderung zur Anmeldung von Rechten"
    p.publicInvitationToRegister [announcementSource],
  .fact "Bekanntmachung erfüllt die jeweils maßgeblichen Ausführungsvorschriften"
    p.conformsToImplementationRules [publicationRulesSource]]

private def Announcement.closed (asOf : Moment) (c : PublicCustody) (p : Announcement) : Guard := .all [
  p.valid asOf c,
  .fact "Bekanntmachung bestimmte eine rechtlich maßgebliche Frist zur Anmeldung" p.deadlineLegallySet [announcementSource],
  p.deadline.elapsed asOf [announcementSource],
  observedOrder "Anmeldefrist endet nach öffentlicher Bekanntmachung" p.announced p.deadline.observation true [announcementSource]]

structure RightRegistration where
  filed : Observation := .unknown
  concernsSameFundAndEntitledPerson : Evidence := .unknown
  receivedByResponsibleInstitution : Evidence := .unknown
  deriving Repr

private def RightRegistration.qualifies (c : PublicCustody) (r : RightRegistration) (source : String) : Guard := .all [
  observedOrder "Anmeldung bezieht sich auf den schon in Obhut befindlichen Gegenstand" c.heldSince r.filed false [source],
  .fact "Anmeldung betrifft ein Recht des Empfangsberechtigten an genau diesem Gegenstand"
    r.concernsSameFundAndEntitledPerson [source],
  .fact "Anmeldung erreichte die für diese Fundsache zuständige Stelle" r.receivedByResponsibleInstitution [source]]

private def RightRegistration.before (asOf : Moment) (c : PublicCustody) (r : RightRegistration) (deadline : Deadline)
    (source : String) : Guard := .all [deadline.before r.filed asOf "Empfangsberechtigter meldete sein Recht an" [source],
  r.qualifies c source]

structure Urgency where
  spoilageFeared : Evidence := .unknown
  disproportionateCost : Evidence := .unknown
  deriving Repr

private def Urgency.guard (f : Urgency) : Guard := .any [
  .fact "Verderb ist zu besorgen" f.spoilageFeared [urgencySource],
  .fact "Aufbewahrung führt zu unverhältnismäßigen Kosten" f.disproportionateCost [urgencySource]]

inductive AuctionMode where
  | publicAuction
  | online (platform : String) (openToPublic designatedInCompetentArea : Evidence)
  deriving Repr

structure PublicAuction where
  mode : AuctionMode := .publicAuction
  custodianAuthorized : Evidence := .unknown
  publicity : Announcement := {}
  registration : RightRegistration := {}
  urgency : Urgency := {}
  byOwnOfficial : Evidence := .unknown
  publicOfficial : String := ""
  auctioned : Observation := .unknown
  actualPublicAuction : Evidence := .unknown
  proceeds : String := ""
  deriving Repr

private def PublicAuction.modeGuard (f : PublicAuction) : Guard :=
  match f.mode with
  | .publicAuction => .top
  | .online platform openToPublic designated => .all [named "Versteigerungsplattform ist bezeichnet" platform,
      .fact "Internetversteigerung ist allgemein zugänglich" openToPublic [onlineSource],
      .fact "Plattform ist für diesen Zuständigkeitsbereich nach Maßgabe der Vorschriften bestimmt"
        designated [onlineSource, federalRegSource, stateRegSource]]

private def PublicAuction.allowed (asOf : Moment) (c : PublicCustody) (f : PublicAuction) : Guard := .all [
  c.guard asOf,
  .fact "Behörde oder Verkehrsanstalt ist für die Verwertung dieser Sache zuständig"
    f.custodianAuthorized [publicAuctionSource],
  .any [f.publicity.closed asOf c, f.urgency.guard],
  .deny (f.registration.before asOf c f.publicity.deadline auctionBarSource), f.modeGuard]

private def PublicAuction.sale (asOf : Moment) (c : PublicCustody) (f : PublicAuction) : Guard :=
  let saleTime := f.auctioned.when?.getD asOf
  .all [f.allowed saleTime c, f.auctioned.seen asOf "Öffentliche Versteigerung ist erfolgt" [publicProceedsSource],
    observedOrder "Versteigerung folgt der Aufnahme in öffentliche Obhut" c.heldSince f.auctioned true [publicProceedsSource],
    .fact "Erwerb im Versteigerungsverfahren und Zuordnung des Erlöses sind rechtlich festgestellt"
      f.actualPublicAuction [publicProceedsSource], named "Versteigerungserlös ist bezeichnet" f.proceeds,
    .check "Erlös und ursprüngliche Sache sind verschieden" (f.proceeds != c.asset)]

private def Institution.officialCategory (i : Institution) : Guard :=
  .fact "Institution gehört zur gesetzlichen Behörden- oder öffentlich getragenen Anstaltskategorie"
    (match i.kind with
      | .centralPublic | .state | .municipal => .yes
      | .privateTransport => .no | .unknown => .unknown | .disputed => .disputed) [auctionOfficialSource]

def publicAuctionRules (asOf : Moment) (c : PublicCustody) (f : PublicAuction) : List (Branch String) :=
  let modeIsOnline := match f.mode with | .online .. => Guard.top | _ => .bottom
  [branch "979-public-auction-authorized" [publicAuctionSource] c.asset
      "Die Institution darf die bezeichnete Sache öffentlich versteigern lassen." (f.allowed asOf c),
   branch "979-auction-by-own-official" [auctionOfficialSource] c.asset
      "Ein eigener Beamter der rechtlich erfassten Institution darf die zulässige Versteigerung vornehmen."
      (.all [f.allowed asOf c, c.institution.officialCategory, named "Eigener Beamter ist bezeichnet" f.publicOfficial,
        .fact "Bezeichneter Beamter gehört dieser Institution an und ist zuständig" f.byOwnOfficial [auctionOfficialSource]]),
   branch "979-online-auction" [onlineSource] c.asset
      "Die allgemein zugängliche Versteigerung auf der rechtlich bestimmten Plattform ist zulässig."
      (.all [modeIsOnline, f.allowed asOf c]),
   branch "980-announcement-and-period" [announcementSource] c.asset
      "Die öffentliche Einladung mit Ablauf der Anmeldefrist liegt vor."
      (.all [c.guard asOf, f.publicity.closed asOf c]) f.publicity.deadline.observation,
   branch "980-registration-bars-auction" [auctionBarSource] c.asset
      "Eine rechtzeitige Rechtsanmeldung sperrt diese Versteigerung."
      (.all [c.guard asOf, f.registration.before asOf c f.publicity.deadline auctionBarSource]) f.registration.filed,
   branch "980-urgency-excuses-announcement" [urgencySource] c.asset
      "Verderbsgefahr oder unverhältnismäßige Aufbewahrungskosten machen die vorherige Bekanntmachung entbehrlich."
      (.all [c.guard asOf, f.urgency.guard]),
   branch "979-public-proceeds-replace-item" [publicProceedsSource] f.proceeds
      "Der Versteigerungserlös tritt an die Stelle des verwerteten Gegenstands." (f.sale asOf c) f.auctioned]

inductive RegulationKind where
  | federalDesignation | federalDelegation | stateDesignation | stateDelegation | sharedStatePlatform | stateTaskTransfer
  deriving BEq, Repr

structure Regulation where
  actor : String
  kind : RegulationKind
  federalGovernment : Evidence := .unknown
  stateGovernment : Evidence := .unknown
  scopeAndLegalForm : Evidence := .unknown
  addressee : String := ""
  competentHighestAuthority : Evidence := .unknown
  states : List String := []
  participatingStatesQualified : Evidence := .unknown
  otherStateOfficeCompetent : Evidence := .unknown
  arrangementQualified : Evidence := .unknown
  deriving Repr

def regulationRules (f : Regulation) : List (Branch String) :=
  let branchFor (kind : RegulationKind) (id refs effect : String) (extra : Guard) :=
    branch id [refs] f.actor effect (.all [named "Normgeber oder beteiligtes Land ist bezeichnet" f.actor,
      .check "Genau die bezeichnete Ermächtigung wird geprüft" (f.kind == kind),
      .fact "Rechtsform und zuständiger Regelungsbereich sind für diese Ermächtigung belegt" f.scopeAndLegalForm [refs], extra])
  let federal := Guard.fact "Akteur ist die Bundesregierung" f.federalGovernment [federalRegSource]
  let state := Guard.fact "Akteur ist eine Landesregierung" f.stateGovernment [stateRegSource]
  let delegation := Guard.all [named "Delegationsempfänger ist bezeichnet" f.addressee,
    .fact "Empfänger ist die fachlich zuständige oberste Behörde der jeweiligen Ebene" f.competentHighestAuthority]
  let states := Guard.all [.check "Mindestens zwei bezeichnete Länder sind beteiligt"
      (f.states.all (fun s => !s.isEmpty) && 1 < f.states.eraseDups.length),
    .fact "Beteiligte Länder sind für die Vereinbarung rechtlich qualifiziert" f.participatingStatesQualified]
  [branchFor .federalDesignation "979-federal-platform-designation" federalRegSource
      "Die Bundesregierung darf für ihren Bereich die Plattform durch Rechtsverordnung ohne Zustimmung des Bundesrates bestimmen." federal,
   branchFor .federalDelegation "979-federal-delegation" federalRegSource
      "Die Bundesregierung darf die Ermächtigung durch Rechtsverordnung an die fachlich zuständige oberste Bundesbehörde übertragen."
      (.all [federal, delegation]),
   branchFor .stateDesignation "979-state-platform-designation" stateRegSource
      "Die Landesregierung darf für ihren Bereich die entsprechenden Vorschriften durch Rechtsverordnung erlassen." state,
   branchFor .stateDelegation "979-state-delegation" stateRegSource
      "Die Landesregierung darf die Ermächtigung auf die fachlich zuständige oberste Landesbehörde übertragen."
      (.all [state, delegation]),
   branchFor .sharedStatePlatform "979-shared-interstate-platform" sharedPlatformSource
      "Die bezeichneten Länder dürfen eine länderübergreifend genutzte Versteigerungsplattform bestimmen." states,
   branchFor .stateTaskTransfer "979-interstate-task-transfer" transferTasksSource
      "Die Länder dürfen die Übertragung von Abwicklungsaufgaben auf die zuständige Stelle eines anderen Landes vereinbaren."
      (.all [states, named "Übernehmende Stelle ist bezeichnet" f.addressee,
        .fact "Stelle eines anderen Landes ist für die Abwicklung zuständig" f.otherStateOfficeCompetent [transferTasksSource],
        .fact "Vereinbarung betrifft genau diese Abwicklungsaufgaben" f.arrangementQualified [transferTasksSource]])]

inductive DistributionKind where
  | afterAnnouncedAuction | afterUnannouncedAuction | receivedMoney
  deriving BEq, Repr

structure Distribution where
  kind : DistributionKind
  auction : PublicAuction := {}
  laterAnnouncement : Announcement := {}
  noAnnouncementBeforeAuction : Evidence := .unknown
  foundMoney : Evidence := .unknown
  registration : RightRegistration := {}
  calendarPurpose : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

private def Distribution.anchor (f : Distribution) : Observation :=
  match f.kind with
  | .afterAnnouncedAuction => f.auction.publicity.deadline.observation
  | .afterUnannouncedAuction | .receivedMoney => f.laterAnnouncement.announced

def distributionBoundary (f : Distribution) : Deadline :=
  let start := if f.kind == .afterAnnouncedAuction then Deadlines.StartBasis.dayStart else .event
  Deadline.afterYears f.anchor start 3 f.calendarPurpose f.holidays

private def Distribution.awardTime (c : PublicCustody) (f : Distribution) : Observation :=
  let existingAsset := if f.kind == .receivedMoney then c.heldSince else f.auction.auctioned
  match (distributionBoundary f).observation, existingAsset with
  | .occurred minimum, .occurred asset => .occurred (if minimum.noLaterThan asset then asset else minimum)
  | .disputed, _ | _, .disputed => .disputed
  | _, _ => .unknown

private def Distribution.registeredBeforeAward (f : Distribution) (asOf : Moment) (c : PublicCustody) : Guard := .all [
  f.registration.filed.seen asOf "Rechtsanmeldung vor der geprüften gesetzlichen Erlöszuordnung" [allocationSource],
  observedOrder "Rechtsanmeldung liegt vor Entstehung des Erlöses beziehungsweise vor dem späteren Fristablauf"
    f.registration.filed (f.awardTime c) true [allocationSource],
  f.registration.qualifies c allocationSource]

private def Distribution.clockBasis (asOf : Moment) (c : PublicCustody) (f : Distribution) : Guard :=
  match f.kind with
  | .afterAnnouncedAuction => .all [f.auction.sale asOf c,
      f.auction.publicity.closed (f.auction.auctioned.when?.getD asOf) c]
  | .afterUnannouncedAuction => .all [f.auction.sale asOf c,
      .fact "Versteigerung fand ohne vorherige öffentliche Bekanntmachung statt"
        f.noAnnouncementBeforeAuction [laterNoticeSource],
      f.laterAnnouncement.valid asOf c,
      observedOrder "Öffentliche Einladung zur Anmeldung erfolgte erst nach der Versteigerung"
        f.auction.auctioned f.laterAnnouncement.announced true [laterNoticeSource]]
  | .receivedMoney => .all [c.guard asOf,
      .fact "Gegenstand der Ablieferung ist gefundenes Geld" f.foundMoney [foundMoneySource],
      f.laterAnnouncement.valid asOf c,
      observedOrder "Öffentliche Einladung zur Anmeldung folgt der Ablieferung des gefundenen Geldes"
        c.heldSince f.laterAnnouncement.announced true [foundMoneySource]]

private def Institution.allocation (i : Institution) : Guard := .all [i.base [allocationSource],
  named "Nach § 981 zugeordneter Empfänger ist bezeichnet" i.receiver,
  .fact "Empfänger ist für die belegte Institution nach der maßgeblichen gesetzlichen Zuordnung berechtigt"
    i.receiverLegallyAssigned [allocationSource],
  .fact "Empfängerkategorie entspricht der Institution nach § 981 Absatz 1" (match i.kind, i.receiverKind with
    | .disputed, _ | _, .disputed => .disputed
    | .unknown, _ | _, .unknown => .unknown
    | .centralPublic, .centralTreasury | .state, .stateTreasury
    | .municipal, .municipality | .privateTransport, .privateOperator => .yes
    | _, _ => .no) [allocationSource]]

structure DistributionAward where
  receiver : String
  asset : String
  atTime : Observation
  deriving Repr

def distributionAward (asOf : Moment) (c : PublicCustody) (f : Distribution) : Branch DistributionAward :=
  let boundary := distributionBoundary f
  let asset := if f.kind == .receivedMoney then c.asset else f.auction.proceeds
  let awarded := f.awardTime c
  branch "981-distribution-award" [allocationSource] asset ⟨c.institution.receiver, asset, awarded⟩
    (.all [f.clockBasis asOf c, c.institution.allocation, boundary.elapsed asOf [allocationSource],
      awarded.seen asOf "Die Dreijahresfrist ist verstrichen und der zuzuordnende Gegenstand liegt vor" [allocationSource],
      .deny (f.registeredBeforeAward asOf c)]) awarded

structure Costs where
  payableGrossCent : Nat
  deductibleCent : Nat
  legallyPayableAmount : Evidence := .unknown
  legallyDeductibleCosts : Evidence := .unknown
  deriving Repr

def netPayment (costs : Costs) : Nat := costs.payableGrossCent - costs.deductibleCent

def distributionRules (asOf : Moment) (c : PublicCustody) (f : Distribution) (costs : Option Costs := none) : List (Branch String) :=
  let award := distributionAward asOf c f
  let startFacts := f.clockBasis asOf c
  let cost := costs.toList.map fun amount => branch "981-deduct-costs" [costDeductionSource] award.subject
    s!"Nach Abzug der belegten Kosten beträgt die Auszahlung {netPayment amount} Cent."
    (.all [award.guard, .fact "Bezeichneter Bruttobetrag ist rechtlich herauszugeben" amount.legallyPayableAmount [costDeductionSource],
      .fact "Kosten sind von genau diesem Bruttobetrag abzuziehen" amount.legallyDeductibleCosts [costDeductionSource],
      .fact "Belastung über den auszukehrenden Betrag hinaus ist nicht Teil dieses Betragsabzugs"
        (if amount.deductibleCent ≤ amount.payableGrossCent then .yes else .unknown) [costDeductionSource]]) award.outcome.atTime
  [award.map fun result => s!"{result.asset} fällt nach Ablauf der Dreijahresfrist an {result.receiver}.",
   branch "981-registered-right-bars-distribution" [allocationSource] c.asset
      "Die vor der gesetzlichen Erlöszuordnung erfolgte Rechtsanmeldung sperrt diese Zuordnung."
      (.all [startFacts, f.registeredBeforeAward asOf c]) f.registration.filed,
   branch "981-period-after-later-notice" [laterNoticeSource] c.asset
      "Nach der Versteigerung ohne Bekanntmachung läuft die Dreijahresfrist erst ab der späteren öffentlichen Aufforderung."
      (.all [.check "Verwertung ohne vorherige Bekanntmachung" (f.kind == .afterUnannouncedAuction), startFacts]) f.anchor,
   branch "981-period-after-money-notice" [foundMoneySource] c.asset
      "Für abgeliefertes gefundenes Geld läuft die Dreijahresfrist ab öffentlicher Aufforderung zur Anmeldung."
      (.all [.check "Gesonderter Geldfall" (f.kind == .receivedMoney), startFacts]) f.anchor] ++ cost

def announcementAuthorityRules (asOf : Moment) (c : PublicCustody) (a : Announcement) : List (Branch String) :=
  let refs := [publicationRulesSource]
  let basis := c.guard asOf
  [branch "982-central-implementing-rules" refs c.asset
      "Für die gesetzliche zentrale Kategorie sind die dem Bundesrat zugeordneten Ausführungsvorschriften maßgeblich."
      (.all [basis, c.institution.central refs]) a.announced,
   branch "982-other-implementing-rules" refs c.asset
      "Für die übrigen Fälle sind die Vorschriften der rechtlich zuständigen Zentralbehörde des Landes maßgeblich."
      (.all [basis, .deny (c.institution.central refs)]) a.announced]

def institutionalDownstreamRules (f : InstitutionalFind) (d : InstitutionalDelivery) (r : InstitutionalReward)
    (distribution : Distribution) (purpose : Deadlines.Purpose) (holidays : Deadlines.Holidays := []) : List (Branch String) :=
  let award := distributionAward f.context.asOf (.institutional f d) distribution
  let refs := [downstreamRewardSource, downstreamExpirySource]
  let claim := Guard.all [r.base f d, award.guard]
  let cutoff := Deadline.afterYears award.outcome.atTime .event 3 purpose holidays
  let expired := cutoff.elapsed f.context.asOf refs
  let amount := r.fullAmount f
  let amountText := amount.map fun n => s!"Der Finderlohn gegenüber {award.outcome.receiver} beträgt exakt {n}/200 Cent."
  [branch "978-downstream-reward" [downstreamRewardSource, institutionalRateSource] award.subject
      (amountText.getD s!"Der Finderlohn richtet sich dem Grunde nach gegen {award.outcome.receiver}.")
      (.all [claim, .deny expired]) award.outcome.atTime,
   branch "978-downstream-reward-expiry" [downstreamExpirySource] award.subject
      "Der Anspruch gegen den Empfänger nach § 981 Abs. 1 erlischt drei Jahre nach seiner Entstehung gegen diesen."
      (.all [claim, expired]) cutoff.observation]

structure Treasure where
  thing : Possession.Thing
  hiddenIn : Possession.Thing
  discoverer : String
  ownerOfContainingThing : String
  discovered : Observation := .unknown
  possession : Possession.ControlAcquisition
  hiddenLongEnough : Evidence := .unknown
  ownerCannotBeAscertainedBecauseOfConcealment : Evidence := .unknown
  possessionDueToDiscovery : Evidence := .unknown
  containingThingLegallyIdentified : Evidence := .unknown
  ownerOfContainingThingEstablished : Evidence := .unknown
  specialLegalRegimeDoesNotDisplace : Evidence := .unknown
  deriving Repr

structure TreasureShare where
  person : String
  halves : Nat
  deriving BEq, Repr

def TreasureShare.text (s : TreasureShare) : String := s!"{s.person} erwirbt {s.halves}/2 des Eigentums am Schatz."

def treasureShares (discoverer owner : String) : List TreasureShare :=
  if discoverer == owner then [⟨owner, 2⟩] else [⟨discoverer, 1⟩, ⟨owner, 1⟩]

def treasureRules (f : Treasure) : List (Branch TreasureShare) :=
  let refs := [treasureSource]
  let base := Guard.all [f.thing.identified, f.thing.isKind .movable treasureSource, f.hiddenIn.identified,
    .check "Schatz, Verbergungssache und Besitznahme sind gegenstandsgenau zugeordnet"
      (f.thing.id == f.possession.thing.id && f.thing.id != f.hiddenIn.id),
    named "Entdecker ist bezeichnet" f.discoverer,
    f.discovered.seen f.possession.asOf "Entdeckung des verborgenen Gegenstands" refs,
    (Possession.controlAcquisitionRule f.possession).guard,
    observedOrder "Besitznahme erfolgte bei oder nach der Entdeckung" f.discovered f.possession.acquisition false refs,
    .fact "Besitznahme erfolgte gerade infolge der Entdeckung" f.possessionDueToDiscovery refs,
    .fact "Fundsache hat lange genug verborgen gelegen" f.hiddenLongEnough refs,
    .fact "Der bisherige Eigentümer lässt sich infolge des langen Verborgenliegens objektiv nicht mehr ermitteln"
      f.ownerCannotBeAscertainedBecauseOfConcealment refs,
    .fact "Die Sache, in der der Schatz rechtlich verborgen war, ist mit der Eingabe zutreffend bezeichnet"
      f.containingThingLegallyIdentified refs,
    named "Eigentümer dieser Verbergungssache ist bezeichnet" f.ownerOfContainingThing,
    .fact "Bezeichneter Eigentümer hatte in diesem Zeitpunkt das Eigentum an der Verbergungssache"
      f.ownerOfContainingThingEstablished refs,
    .fact "Für diesen Ort, Gegenstand und Zeitpunkt ist die Anwendung des § 984 gegenüber Sonderrecht festgestellt"
      f.specialLegalRegimeDoesNotDisplace refs]
  (treasureShares f.discoverer f.ownerOfContainingThing).map fun share =>
    branch "984-treasure-ownership-share" refs f.thing.id share base f.possession.acquisition

private def has (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && b.supported

private def unresolved (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && !b.supported && !(Guard.deny b.guard).established

private def date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month day

private def d26 (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Deadlines.Date := date 2026 month day
private def occurred (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation :=
  .occurred (midnight (d26 month day))
private def prompt (second : Fin 86400) : Observation := .occurred ⟨d26 1 1, second⟩
private def review : Moment := midnight (d26 11 2)

private def ordinaryFind : FindAndCustody.Context :=
  { possession := {
      thing := ⟨"Verlorene Uhr U", .movable⟩
      acquirer := "F"
      asOf := review
      acquisition := prompt 10
      actualControlObtained := .yes
      solelyActingAsPossessionServant := .no }
    kind := .movableThing
    regime := .ordinary
    lostFoundAndTaken := .yes
    applicable := .yes
    value := .monetary 5000 }

private def smallFind : FindAndCustody.Context := { ordinaryFind with value := .monetary 1000 }
private def authority : FindAndCustody.Authority := ⟨"Fundbehörde B", .yes⟩

private def noFinderAuction : FindAndCustody.Auction :=
  { spoilageFeared := .no, disproportionateCustodyCost := .no, happened := .absent }

private def filings : FindAndCustody.Notifications :=
  { knowledge := .noEligibleRecipientKnown
    authority
    privateNotice := { atTime := .absent }
    authorityNotice := ⟨authority.name, ordinaryFind.findId, prompt 20, .yes, .yes, .yes⟩
    promptOpportunityEnded := prompt 40 }

private def noConcealment : FindAndCustody.Concealment := ⟨.absent, .absent, .no⟩
private def expense : FindAndCustody.Expense := ⟨"Verwahrung K", prompt 30, .custody, .yes, 800, .yes⟩
private def claimant : FindAndCustody.Recipient := ⟨"E", .owner, .yes⟩
private def claimRecord : FindAndCustody.Claims :=
  { recipient := claimant, notices := filings, concealment := noConcealment, expenses := [expense] }

private def ownershipHistory : FindAndCustody.OwnershipFacts :=
  { notifications := filings, finderLearnedEntitledPerson := .absent, rightRegistered := .absent,
    concealment := noConcealment, acquisitionRightStillHeld := .yes, calendarPurpose := .other, originalRemains := .yes }

private def first : DemandRound :=
  { toRecipient := "E", received := occurred 9 2, requestedAmountCent := some 800, effectiveAndAdequate := .yes,
    deadline := .known (d26 10 1), willingness := .absent, readinessToSatisfy := .no,
    dispute := .absent, effectiveDispute := .no }

private def demand : DemandFacts :=
  { ownershipHistory := { ownershipHistory with
      finderLearnedEntitledPerson := occurred 2 1
      knownPersonLegallyEntitled := .yes }
    claims := claimRecord
    claimId := expense.id
    claimKind := .expenses
    priorBlockingEvent := occurred 2 1
    eventConcernsThisClaimant := .yes
    claimStillQualifies := .yes
    first
    coversEveryAffectedRecipient := .yes
    acquisitionRightStillHeld := .yes }

private def registeredDemand : DemandFacts :=
  { demand with ownershipHistory := { ownershipHistory with rightRegistered := occurred 2 1, registeredRightQualifies := .yes } }

private def contestedDemand : DemandFacts :=
  { demand with first := { first with dispute := occurred 9 10, effectiveDispute := .yes } }

private def renewedDemand : DemandFacts :=
  { contestedDemand with
    judgment := occurred 10 5
    bindingAmountFound := .yes
    judicialAmountCent := some 800
    renewal := some { first with received := occurred 10 12, deadline := .known (d26 11 1) } }

private def pledge : FindAndCustody.OtherRight := ⟨"Pfandrecht P", "D", ordinaryFind.findId, .yes⟩
private def delivered : Custody := ⟨authority, .original, occurred 2 1, .yes⟩

private def requestedRelease : AuthorityActions :=
  { auctioned := .absent, auctionQualifies := .no, entitledRecipient := "E", recipientQualifies := .yes,
    requestedFromAuthority := occurred 8 1, finderAgreed := .absent, consentQualifies := .no }

private def authoritySale : AuthorityActions :=
  { requestedRelease with
    auctioned := occurred 6 1
    auctionQualifies := .yes
    proceeds := "Erlös E"
    requestedItem := .proceeds "Erlös E"
    finderAgreed := occurred 7 28
    consentQualifies := .yes }

private def municipality : Municipality := ⟨"Gemeinde G", .yes⟩
private def waiver : Waiver := ⟨authority, occurred 3 1, .yes, .yes⟩

private def municipalClaim : MunicipalClaim :=
  { custody := delivered, finderAcquisition := .fromOriginalRule ownershipHistory, limitSet := occurred 8 1,
    validLimit := .yes, limit := .known (d26 11 1), reclaim := .absent, reclaimQualifies := .no,
    ownershipHeldUntilLimit := .yes, itemInAuthorityCustodyUntilLimit := .yes }

private def municipalProceeds : MunicipalClaim :=
  { municipalClaim with
    finderAcquisition := .externallyEstablished ⟨authoritySale.proceeds, ordinaryFind.finder, .originalFind, occurred 7 2⟩ .yes
    authorityReplacement := some authoritySale }

private def enrichment : Enrichment :=
  { title := ⟨ordinaryFind.findId, "F", .originalFind, occurred 7 2⟩, legalTransferEstablished := .yes,
    personWhoLostRight := "D", lossCausedByTransfer := .yes, enrichmentSubject := ordinaryFind.findId,
    enrichmentElements := .yes, judicialAssertion := .absent, assertionQualifies := .no, purpose := .other }

private def localInstitution : Institution := ⟨"Gemeindeanstalt A", .municipal, .yes, "Gemeinde G", .yes, .municipality⟩

private def institutionFind : InstitutionalFind :=
  ⟨{ ordinaryFind with regime := .publicInstitution }, localInstitution, .yes, .yes⟩

private def institutionDelivery : InstitutionalDelivery :=
  ⟨localInstitution.name, institutionFind.context.findId, prompt 20, .yes, .yes, .yes, prompt 40⟩

private def reward : InstitutionalReward :=
  { finderIsEmployee := .no, claimantRecipient := "E", claimantRecipientQualified := .yes,
    releaseToRecipient := occurred 5 1, releaseLegallyRecognized := .yes,
    approved := .absent, acceptedUnderReservation := .absent, returnedToFinder := .absent }

private def publicCustody : PublicCustody := .institutional institutionFind institutionDelivery

private def announcement : Announcement :=
  ⟨publicCustody.asset, localInstitution.name, occurred 1 2, .yes, .yes, .known (d26 2 1), .yes⟩

private def noRegistration : RightRegistration := ⟨.absent, .no, .no⟩
private def timelyRegistration : RightRegistration := ⟨occurred 1 15, .yes, .yes⟩
private def lateRegistration : RightRegistration := ⟨occurred 2 3, .yes, .yes⟩

private def publicSale : PublicAuction :=
  { custodianAuthorized := .yes, publicity := announcement, registration := noRegistration,
    urgency := ⟨.no, .no⟩, byOwnOfficial := .yes, publicOfficial := "Beamter O",
    auctioned := occurred 2 2, actualPublicAuction := .yes, proceeds := "Öffentlicher Erlös P" }

private def urgentSale : PublicAuction :=
  { publicSale with publicity := { announced := .absent }, urgency := ⟨.yes, .no⟩, auctioned := occurred 1 3 }

private def onlineSale : PublicAuction := { publicSale with mode := .online "Plattform P" .yes .yes }

private def normalDistribution : Distribution :=
  { kind := .afterAnnouncedAuction, auction := publicSale, registration := noRegistration, calendarPurpose := .other }

private def lateAuctionDistribution : Distribution :=
  { normalDistribution with auction := { publicSale with auctioned := .occurred (midnight (date 2030 1 1)) } }

private def filedBeforeLateSale : RightRegistration := ⟨.occurred (midnight (date 2029 6 1)), .yes, .yes⟩

private def urgentDistribution : Distribution :=
  { normalDistribution with
    kind := .afterUnannouncedAuction
    auction := urgentSale
    noAnnouncementBeforeAuction := .yes
    laterAnnouncement := { announcement with announced := occurred 2 4, deadline := .unknown, deadlineLegallySet := .unknown } }

private def cashFind : InstitutionalFind :=
  { institutionFind with context := { institutionFind.context with
      possession := { institutionFind.context.possession with thing := ⟨"Bargeld C", .movable⟩ } } }

private def cashDelivery : InstitutionalDelivery := { institutionDelivery with item := cashFind.context.findId }
private def cashCustody : PublicCustody := .institutional cashFind cashDelivery

private def cashDistribution : Distribution :=
  { kind := .receivedMoney, foundMoney := .yes, registration := noRegistration, calendarPurpose := .other,
    laterAnnouncement := { announcement with advertisedItem := cashCustody.asset, deadline := .unknown, deadlineLegallySet := .unknown } }

private def costDeduction : Costs := ⟨60000, 3000, .yes, .yes⟩

private def regulation : Regulation :=
  { actor := "Bezeichneter zuständiger Normgeber", kind := .federalDesignation, federalGovernment := .yes,
    scopeAndLegalForm := .yes, addressee := "Zuständige oberste Behörde", competentHighestAuthority := .yes }

private def stateRegulation : Regulation := { regulation with kind := .stateDesignation, federalGovernment := .no, stateGovernment := .yes }

private def sharedRegulation : Regulation :=
  { stateRegulation with
    kind := .sharedStatePlatform
    states := ["Land A", "Land B"]
    participatingStatesQualified := .yes
    otherStateOfficeCompetent := .yes
    arrangementQualified := .yes }

private def centralInstitution : Institution := ⟨"Zentralanstalt Z", .centralPublic, .yes, "Zentralfiskus F", .yes, .centralTreasury⟩

private def centralCustody : PublicCustody :=
  .institutional { institutionFind with institution := centralInstitution }
    { institutionDelivery with receiver := centralInstitution.name }

private def unclaimed : UnclaimedGoods :=
  ⟨localInstitution, "Unanbringbare Sache U", prompt 30, .yes, .yes, .no, .yes, .unknown⟩

private def unclaimedSale : PublicAuction :=
  { publicSale with publicity := { announcement with advertisedItem := unclaimed.item } }

private def treasure : Treasure :=
  { thing := ⟨"Verborgener Gegenstand S", .movable⟩, hiddenIn := ⟨"Behältnis B", .movable⟩,
    discoverer := "D", ownerOfContainingThing := "E", discovered := prompt 15,
    possession := { ordinaryFind.possession with thing := ⟨"Verborgener Gegenstand S", .movable⟩, acquirer := "D", acquisition := prompt 20 },
    hiddenLongEnough := .yes, ownerCannotBeAscertainedBecauseOfConcealment := .yes, possessionDueToDiscovery := .yes,
    containingThingLegallyIdentified := .yes, ownerOfContainingThingEstablished := .yes,
    specialLegalRegimeDoesNotDisplace := .yes }

set_option maxRecDepth 8192 in
theorem demandNeedsRightAndApplicableRound :
    has (demandRules ordinaryFind noFinderAuction demand [pledge]) "974-demand-authority" = true ∧
    has (demandRules ordinaryFind noFinderAuction { demand with first := { first with received := .absent } })
      "974-demand-authority" = true ∧
    has (demandRules ordinaryFind noFinderAuction { demand with first := { first with received := .absent } })
      "974-title-first-round" = false ∧
    has (demandRules ordinaryFind noFinderAuction demand [pledge]) "974-title-first-round" = true ∧
    has (demandRules ordinaryFind noFinderAuction demand [pledge]) "974-other-right-extinguished" = true ∧
    has (demandRules smallFind noFinderAuction demand) "974-demand-authority" = true ∧
    has (demandRules smallFind noFinderAuction registeredDemand) "974-demand-authority" = false ∧
    has (demandRules ordinaryFind noFinderAuction registeredDemand) "974-demand-authority" = true ∧
    has (demandRules ordinaryFind noFinderAuction contestedDemand) "974-title-first-round" = false ∧
    has (demandRules ordinaryFind noFinderAuction renewedDemand) "974-title-after-renewal" = true ∧
    has (demandRules ordinaryFind noFinderAuction { demand with first := { first with
      willingness := occurred 9 20
      readinessToSatisfy := .yes } }) "974-title-first-round" = false := by decide

theorem custodyConsentAndProceedsChecked :
    has (authorityCustodyRules ordinaryFind delivered requestedRelease) "975-rights-preserved" = true ∧
    has (authorityCustodyRules ordinaryFind delivered requestedRelease) "975-finder-consent-absent" = true ∧
    has (authorityCustodyRules ordinaryFind delivered authoritySale) "975-proceeds-replace-item" = true ∧
    has (authorityCustodyRules ordinaryFind delivered authoritySale) "975-finder-consent-recorded" = true ∧
    has (authorityCustodyRules ordinaryFind delivered { authoritySale with finderAgreed := occurred 8 2 })
      "975-finder-consent-recorded" = false := by decide

set_option maxRecDepth 8192 in
theorem municipalRightsAndTitleChecked :
    (municipalWaiverRule ordinaryFind municipality waiver).supported = true ∧
    has (municipalityTitleRules ordinaryFind noFinderAuction municipality municipalClaim) "976-municipal-acquisition" = true ∧
    has (municipalityTitleRules ordinaryFind noFinderAuction municipality municipalProceeds) "976-municipal-acquisition" = true ∧
    has (municipalityTitleRules ordinaryFind noFinderAuction municipality { municipalClaim with
      reclaim := occurred 10 30
      reclaimQualifies := .yes }) "976-municipal-acquisition" = false ∧
    has (municipalityTitleRules ordinaryFind noFinderAuction municipality { municipalClaim with
      custody := { delivered with transferred := occurred 7 4 } }) "976-municipal-acquisition" = false := by decide

set_option maxRecDepth 8192 in
theorem enrichmentNeedsCausalLossAndTracksExpiry :
    has (enrichmentRules review enrichment) "977-enrichment-claim" = true ∧
    has (enrichmentRules review { enrichment with lossCausedByTransfer := .no }) "977-enrichment-claim" = false ∧
    has (enrichmentRules (midnight (date 2029 8 1)) enrichment) "977-enrichment-expired" = true ∧
    has (enrichmentRules (midnight (date 2029 8 1)) { enrichment with
      judicialAssertion := .occurred (midnight (date 2029 6 1))
      assertionQualifies := .yes }) "977-enrichment-expired" = false := by decide

theorem institutionalClaimThresholdAndExclusions :
    has (institutionalDutyRules institutionFind institutionDelivery) "978-institutional-delivery-duty" = true ∧
    has (institutionalRewardRules institutionFind institutionDelivery reward) "978-half-reward" = true ∧
    reward.fullAmount institutionFind = some 25000 ∧
    has (institutionalRewardRules { institutionFind with context := { institutionFind.context with
      value := .monetary 4999 } } institutionDelivery reward) "978-reward-claim" = false ∧
    has (institutionalRewardRules institutionFind institutionDelivery { reward with finderIsEmployee := .yes })
      "978-reward-excluded" = true ∧
    has (institutionalRewardRules institutionFind { institutionDelivery with happened := prompt 70, withoutUndueDelay := .no } reward)
      "978-reward-excluded" = true ∧
    has (institutionalRewardRules institutionFind institutionDelivery reward) "978-reward-enforceable" = true ∧
    has (institutionalRewardRules institutionFind institutionDelivery reward) "978-inform-finder" = true := by decide

theorem auctionPrerequisitesAndSeparateUrgencyChecked :
    has (publicAuctionRules review publicCustody publicSale) "979-public-auction-authorized" = true ∧
    has (publicAuctionRules review publicCustody publicSale) "979-auction-by-own-official" = true ∧
    has (publicAuctionRules review publicCustody onlineSale) "979-online-auction" = true ∧
    has (publicAuctionRules review publicCustody { onlineSale with mode := .online "Plattform P" .yes .no }) "979-online-auction" = false ∧
    has (publicAuctionRules review publicCustody { publicSale with registration := timelyRegistration }) "980-registration-bars-auction" = true ∧
    has (publicAuctionRules review publicCustody { publicSale with registration := timelyRegistration }) "979-public-auction-authorized" = false ∧
    has (publicAuctionRules review publicCustody urgentSale) "980-urgency-excuses-announcement" = true ∧
    has (publicAuctionRules review publicCustody urgentSale) "979-public-proceeds-replace-item" = true ∧
    has (publicAuctionRules review publicCustody urgentSale) "980-announcement-and-period" = false := by decide

theorem regulatoryPowersRequireTheProperActor :
    has (regulationRules regulation) "979-federal-platform-designation" = true ∧
    has (regulationRules { regulation with kind := .federalDelegation }) "979-federal-delegation" = true ∧
    has (regulationRules { stateRegulation with kind := .federalDelegation }) "979-federal-delegation" = false ∧
    has (regulationRules stateRegulation) "979-state-platform-designation" = true ∧
    has (regulationRules { stateRegulation with kind := .stateDelegation }) "979-state-delegation" = true ∧
    has (regulationRules sharedRegulation) "979-shared-interstate-platform" = true ∧
    has (regulationRules { sharedRegulation with kind := .stateTaskTransfer }) "979-interstate-task-transfer" = true := by decide

set_option maxRecDepth 8192 in
theorem distributionStartsAtTheCorrectEvent :
    (distributionBoundary normalDistribution).observation.when?.map Moment.display =
        (some (midnight (date 2029 2 1)).display) ∧
    (distributionBoundary urgentDistribution).observation.when?.map Moment.display =
        (some (midnight (date 2029 2 5)).display) ∧
    (distributionBoundary cashDistribution).observation.when?.map Moment.display =
        (some (midnight (date 2029 1 3)).display) := by decide

set_option maxRecDepth 8192 in
theorem laterRightAfterAuctionStillBarsAllocation :
    let c := midnight (date 2029 3 1)
    let obstructed := { normalDistribution with registration := lateRegistration }
    has (publicAuctionRules c publicCustody { publicSale with registration := lateRegistration }) "979-public-auction-authorized" = true ∧
    has (distributionRules c publicCustody obstructed) "981-registered-right-bars-distribution" = true ∧
    (distributionAward c publicCustody obstructed).supported = false ∧
    (distributionAward c publicCustody normalDistribution).supported = true ∧
    netPayment costDeduction = 57000 := by decide

set_option maxRecDepth 8192 in
theorem proceedsCannotBeAssignedBeforeTheyExist :
    let c := midnight (date 2030 2 1)
    let lateAuction := distributionAward c publicCustody lateAuctionDistribution
    let obstructed := { lateAuctionDistribution with registration := filedBeforeLateSale }
    lateAuction.supported = true ∧
    lateAuction.eventAt = (midnight (date 2030 1 1)).tick? ∧
    has (distributionRules c publicCustody obstructed) "981-registered-right-bars-distribution" = true ∧
    (distributionAward c publicCustody obstructed).supported = false := by decide

set_option maxRecDepth 8192 in
theorem publicationAndReceiverClassesAreDistinct :
    let c := midnight (date 2029 3 1)
    let mismatched : Institution := { localInstitution with receiverKind := .privateOperator }
    let custody : PublicCustody := .institutional { institutionFind with institution := mismatched } institutionDelivery
    has (announcementAuthorityRules review centralCustody announcement) "982-central-implementing-rules" = true ∧
    has (announcementAuthorityRules review publicCustody announcement) "982-other-implementing-rules" = true ∧
    (distributionAward c custody normalDistribution).supported = false := by decide

set_option maxRecDepth 8192 in
theorem downstreamRewardHasNewDebtorAndOwnExpiry :
    let reviewAt (year : Std.Time.Year.Offset) := { institutionFind with
      context := atTime institutionFind.context (midnight (date year 3 1)) }
    has (institutionalDownstreamRules (reviewAt 2029) institutionDelivery reward normalDistribution .other)
      "978-downstream-reward" = true ∧
    has (institutionalDownstreamRules (reviewAt 2032) institutionDelivery reward normalDistribution .other)
      "978-downstream-reward-expiry" = true := by decide

theorem analogyAndTreasureScopeChecked :
    (unclaimedRule review unclaimed).supported = true ∧
    (unclaimedRule review { unclaimed with contractualReturn := .yes }).supported = false ∧
    has (publicAuctionRules review (.unclaimed unclaimed) unclaimedSale) "979-public-auction-authorized" = true ∧
    has (treasureRules treasure) "984-treasure-ownership-share" = true ∧
    unresolved (treasureRules { treasure with ownerCannotBeAscertainedBecauseOfConcealment := .unknown })
      "984-treasure-ownership-share" = true ∧
    unresolved (treasureRules { treasure with specialLegalRegimeDoesNotDisplace := .unknown })
      "984-treasure-ownership-share" = true ∧
    has (treasureRules { treasure with possessionDueToDiscovery := .no }) "984-treasure-ownership-share" = false := by decide

theorem treasureSharesAlwaysSumToTwoHalves (discoverer owner : String) :
    ((treasureShares discoverer owner).map (·.halves)).sum = 2 := by
  unfold treasureShares
  split <;> rfl

private def exampleCase (id description : String) (asOf : Moment) (results : List (Branch String)) : PackageCase :=
  { id, description, findings := results, asOf := asOf.tick?,
    issues := ["Die Feststellung bleibt auf die untersuchte Rechtsfolge und die ausdrücklich belegten Vorgänge beschränkt."] }

def package : Package where
  id := "find-completion"
  title := "§§ 974–984 BGB: Anschlusserwerb, besonderer Fund, Verwertung und Schatz"
  cases := [
    exampleCase "V-974-TITLE" "Ein Empfangsberechtigter wurde vor Ende der Sechsmonatsfrist bekannt. Er schweigt nach wirksamer, bezifferter Aufforderung bis zum Ende der angemessenen Frist. Ein Drittrecht ist belegt." review
      (demandRules ordinaryFind noFinderAuction demand [pledge]),
    exampleCase "V-974-DEMAND-PERMITTED" "Der Empfangsberechtigte wurde rechtzeitig bekannt und ein Fundanspruch besteht. Eine Aufforderung ist noch nicht zugegangen." review
      (demandRules ordinaryFind noFinderAuction { demand with first := { first with received := .absent } }),
    exampleCase "V-974-READY" "Der Empfangsberechtigte erklärt noch innerhalb der wirksam gesetzten Frist, den Anspruch befriedigen zu wollen." review
      (demandRules ordinaryFind noFinderAuction { demand with first := { first with
        willingness := occurred 9 20
        readinessToSatisfy := .yes } }),
    exampleCase "V-974-REGISTERED" "Bei einem Wert über zehn Euro ist das Recht vorher bei der zuständigen Behörde angemeldet worden. Der Finder stellt anschließend die erforderliche Aufforderung." review
      (demandRules ordinaryFind noFinderAuction registeredDemand),
    exampleCase "V-974-SMALL-REGISTERED" "Beim Kleinwertfund ist allein die Anmeldung bei der Behörde belegt. Der Finder kennt keinen Empfangsberechtigten." review
      (demandRules smallFind noFinderAuction registeredDemand),
    exampleCase "V-974-CONTESTED" "Der Anspruch ist rechtzeitig bestritten. Rechtskräftige Betragsfeststellung und erneute Aufforderung stehen noch aus." review
      (demandRules ordinaryFind noFinderAuction contestedDemand),
    exampleCase "V-974-RENEWED" "Nach rechtzeitigem Bestreiten stehen der rechtskräftig festgestellte Betrag, die darauf bezogene erneute Aufforderung und der Ablauf ihrer angemessenen Frist fest." review
      (demandRules ordinaryFind noFinderAuction renewedDemand),
    exampleCase "V-975-CUSTODY" "Der Finder liefert die Sache an die zuständige Behörde ab. Seine Zustimmung zur später zu prüfenden Herausgabe an den Empfangsberechtigten fehlt." review
      (authorityCustodyRules ordinaryFind delivered requestedRelease),
    exampleCase "V-975-PROCEEDS" "Die zuständige Behörde versteigert die abgelieferte Sache rechtlich maßgeblich. Zur geprüften Herausgabe des Erlöses liegt die erforderliche Zustimmung des Finders vor." review
      (authorityCustodyRules ordinaryFind delivered authoritySale),
    exampleCase "V-976-WAIVER" "Der Finder verzichtet der zuständigen Behörde gegenüber wirksam auf sein noch bestehendes Erwerbsrecht. Die Gemeinde des Fundorts ist bestimmt." review
      [municipalWaiverRule ordinaryFind municipality waiver],
    exampleCase "V-976-MUNICIPAL-TITLE" "Nach Ablieferung erwirbt der Finder Eigentum. Die behördlich gesetzte Herausgabefrist läuft ab, ohne dass er Herausgabe verlangt." review
      ((municipalityTitleRules ordinaryFind noFinderAuction municipality municipalClaim).map (·.map Transfer.text)),
    exampleCase "V-976-MUNICIPAL-PROCEEDS" "Nach Ablieferung tritt der Erlös aus behördlicher Versteigerung an die Stelle der Sache. Findererwerb am Erlös und fruchtloser Ablauf der Herausgabefrist sind belegt." review
      ((municipalityTitleRules ordinaryFind noFinderAuction municipality municipalProceeds).map (·.map Transfer.text)),
    exampleCase "V-976-RECLAIMED" "Der Finder hat nach Ablieferung Eigentum erworben und verlangt innerhalb der von der Behörde gesetzten Frist die Herausgabe." review
      ((municipalityTitleRules ordinaryFind noFinderAuction municipality { municipalClaim with
        reclaim := occurred 10 30
        reclaimQualifies := .yes }).map (·.map Transfer.text)),
    exampleCase "V-977-ENRICHMENT" "Ein Berechtigter verliert sein Recht durch den nach § 973 eingetretenen Eigentumserwerb des Finders. Die weiteren Bereicherungsvoraussetzungen sind festgestellt." review
      (enrichmentRules review enrichment),
    exampleCase "V-977-EXPIRED" "Mehr als drei Jahre nach Eigentumsübergang ist der Bereicherungsanspruch ohne vorherige gerichtliche Geltendmachung erloschen." (midnight (date 2029 8 1))
      (enrichmentRules (midnight (date 2029 8 1)) enrichment),
    exampleCase "V-978-SPECIAL-REWARD" "Eine Sache im Wert von fünfzig Euro wird in den Geschäftsräumen der bezeichneten öffentlichen Anstalt gefunden und unverzüglich abgeliefert. Die Sache wird später dem Empfangsberechtigten herausgegeben." review
      (institutionalDutyRules institutionFind institutionDelivery ++ institutionalRewardRules institutionFind institutionDelivery reward),
    exampleCase "V-978-BELOW-THRESHOLD" "Die rechtlich eingeordnete Fundsache ist 49,99 Euro wert." review
      (institutionalRewardRules { institutionFind with context := { institutionFind.context with
        value := .monetary 4999 } } institutionDelivery reward),
    exampleCase "V-978-EMPLOYEE" "Der Finder ist Bediensteter genau der betroffenen Behörde oder Verkehrsanstalt." review
      (institutionalRewardRules institutionFind institutionDelivery { reward with finderIsEmployee := .yes }),
    exampleCase "V-978-DELIVERY-BREACH" "Der Finder liefert erst nach dem rechtlich festgestellten Ende der Möglichkeit unverzüglicher Ablieferung ab." review
      (institutionalRewardRules institutionFind { institutionDelivery with happened := prompt 70, withoutUndueDelay := .no } reward),
    exampleCase "V-978-DOWNSTREAM" "Nach Verwertung fällt der Erlös an den nach § 981 Berechtigten. Auch das besondere Finderlohnverhältnis zu diesem Empfänger wird bewertet." (midnight (date 2029 3 1))
      (institutionalDownstreamRules { institutionFind with context := atTime institutionFind.context (midnight (date 2029 3 1)) }
        institutionDelivery reward normalDistribution .other),
    exampleCase "V-978-DOWNSTREAM-EXPIRED" "Die eigene Dreijahresfrist des Finderlohnanspruchs gegen den Empfänger nach § 981 ist verstrichen." (midnight (date 2032 3 1))
      (institutionalDownstreamRules { institutionFind with context := atTime institutionFind.context (midnight (date 2032 3 1)) }
        institutionDelivery reward normalDistribution .other),
    exampleCase "V-979-PUBLIC-AUCTION" "Die zuständige öffentliche Anstalt verwertet die ordnungsgemäß abgelieferte Sache nach Bekanntmachung und Fristablauf rechtlich maßgeblich. Ein eigener zuständiger Beamter ist bezeichnet." review
      (publicAuctionRules review publicCustody publicSale),
    exampleCase "V-979-ONLINE" "Die allgemein zugängliche Versteigerung erfolgt auf der für die betroffene Zuständigkeit rechtswirksam bestimmten Plattform." review
      (publicAuctionRules review publicCustody onlineSale),
    exampleCase "V-979-ONLINE-UNQUALIFIED" "Die genannte Plattform ist allgemein zugänglich. Eine zuständige Bestimmung der Plattform liegt ausdrücklich nicht vor." review
      (publicAuctionRules review publicCustody { onlineSale with mode := .online "Plattform P" .yes .no }),
    exampleCase "V-979-FEDERAL-POWERS" "Bestimmung einer Plattform im eigenen Bundesbereich und Delegation an die fachlich zuständige oberste Bundesbehörde werden getrennt geprüft." review
      (regulationRules regulation ++ regulationRules { regulation with kind := .federalDelegation }),
    exampleCase "V-979-STATE-POWERS" "Entsprechende Regelung für den eigenen Landesbereich und Delegation an die fachlich zuständige oberste Landesbehörde werden getrennt geprüft." review
      (regulationRules stateRegulation ++ regulationRules { stateRegulation with kind := .stateDelegation }),
    exampleCase "V-979-INTERSTATE" "Zwei beteiligte Länder bestimmen eine gemeinsame Plattform und vereinbaren gesondert die Übertragung von Abwicklungsaufgaben auf die zuständige Stelle eines anderen Landes." review
      (regulationRules sharedRegulation ++ regulationRules { sharedRegulation with kind := .stateTaskTransfer }),
    exampleCase "V-980-TIMELY-BAR" "Ein Empfangsberechtigter hat sein Recht vor dem Ende der rechtlich bestimmten Anmeldefrist angemeldet." review
      (publicAuctionRules review publicCustody { publicSale with registration := timelyRegistration }),
    exampleCase "V-980-URGENT" "Für die abgelieferte Sache droht Verderb. Vor der Verwertung hat keine Bekanntmachung stattgefunden; eine Rechtsanmeldung liegt nicht vor." review
      (publicAuctionRules review publicCustody urgentSale),
    exampleCase "V-981-NORMAL-ALLOCATION" "Die öffentliche Anmeldefrist ist vor dem maßgeblichen Dreijahreszeitraum abgelaufen. Kein Recht wurde angemeldet. Der Nettobetrag wird aus Bruttoerlös und abziehbaren Kosten ermittelt." (midnight (date 2029 3 1))
      (distributionRules (midnight (date 2029 3 1)) publicCustody normalDistribution (some costDeduction)),
    exampleCase "V-981-LATE-REGISTRATION" "Die Anmeldung ist nach Ende des Auktions-Anmeldezeitraums eingegangen, aber noch vor dem Ende des dreijährigen Zuordnungszeitraums." (midnight (date 2029 3 1))
      (publicAuctionRules (midnight (date 2029 3 1)) publicCustody { publicSale with registration := lateRegistration } ++
        distributionRules (midnight (date 2029 3 1)) publicCustody { normalDistribution with registration := lateRegistration }),
    exampleCase "V-981-VERY-LATE-AUCTION" "Die Dreijahresfrist ist bei Versteigerung bereits verstrichen. Der Erlös entsteht erst mit der späteren Versteigerung." (midnight (date 2030 2 1))
      (distributionRules (midnight (date 2030 2 1)) publicCustody lateAuctionDistribution),
    exampleCase "V-981-FILING-BEFORE-LATE-AUCTION" "Ein Recht wird nach der Dreijahresgrenze, aber vor der erst danach erfolgenden Versteigerung und gesetzlichen Erlöszuordnung angemeldet." (midnight (date 2030 2 1))
      (distributionRules (midnight (date 2030 2 1)) publicCustody { lateAuctionDistribution with registration := filedBeforeLateSale }),
    exampleCase "V-981-LATER-ANNOUNCEMENT" "Die Sache wurde wegen Verderbsgefahr ohne vorherige Bekanntmachung versteigert. Erst die spätere öffentliche Aufforderung bildet den Anfangspunkt." (midnight (date 2029 3 1))
      (distributionRules (midnight (date 2029 3 1)) publicCustody urgentDistribution),
    exampleCase "V-981-CASH" "Gefundenes Geld wurde abgeliefert. Eine spätere öffentliche Aufforderung ist belegt. Eine Versteigerung ist für den Geldfall nicht erforderlich." (midnight (date 2029 3 1))
      (distributionRules (midnight (date 2029 3 1)) cashCustody cashDistribution),
    exampleCase "V-982-PUBLICATION-BASIS" "Für die Bekanntmachung der Gemeindeanstalt ist der Anschluss an die einschlägigen landesbezogenen Ausführungsvorschriften festgestellt." review
      (announcementAuthorityRules review publicCustody announcement),
    exampleCase "V-982-CENTRAL-BASIS" "Die Anstalt ist im Beispielsfall rechtlich der zentralen Kategorie des gesetzlichen Wortlauts zugeordnet. Damit gilt die dort genannte Regelungszuständigkeit." review
      (announcementAuthorityRules review centralCustody { announcement with byInstitution := centralInstitution.name }),
    exampleCase "V-983-UNCLAIMED" "Die öffentliche Behörde besitzt die herauszugebende Sache aufgrund einer nichtvertraglichen Pflicht. Der Empfangsberechtigte ist ihr unbekannt. Die entsprechende Verwertung wird geprüft." review
      (unclaimedRule review unclaimed :: publicAuctionRules review (.unclaimed unclaimed) unclaimedSale),
    exampleCase "V-983-CONTRACT" "Der Behörde ist der Empfangsberechtigte unbekannt. Ihre Herausgabepflicht beruht aber auf Vertrag." review
      [unclaimedRule review { unclaimed with contractualReturn := .yes }],
    exampleCase "V-984-TWO-HALVES" "Der Gegenstand lag so lange in einem beweglichen Behältnis verborgen, dass sein Eigentümer nicht zu ermitteln ist. Fund durch D und Besitzaufnahme infolge der Entdeckung sowie Eigentum von E am Behältnis sind belegt." review
      ((treasureRules treasure).map (·.map TreasureShare.text)),
    exampleCase "V-984-ONE-HOLDER" "Die Eigentümerin der Verbergungssache ist zugleich die Entdeckerin. Beide hälftigen Zuordnungen gehen an dieselbe Person." review
      ((treasureRules { treasure with ownerOfContainingThing := treasure.discoverer }).map (·.map TreasureShare.text)),
    exampleCase "V-984-OWNER-SEARCH-OPEN" "Entdeckung und Aufnahme eines lange verborgenen Gegenstands sind belegt. Ob sein früherer Eigentümer objektiv nicht zu ermitteln ist, bleibt offen." review
      ((treasureRules { treasure with ownerCannotBeAscertainedBecauseOfConcealment := .unknown }).map (·.map TreasureShare.text)),
    exampleCase "V-984-PLACE-ONLY" "Ein Fundort ist angegeben. Ob das bezeichnete Behältnis die gesetzliche Verbergungssache ist und wer daran Eigentum hat, ist nicht festgestellt." review
      ((treasureRules { treasure with containingThingLegallyIdentified := .unknown, ownerOfContainingThingEstablished := .unknown }).map
        (·.map TreasureShare.text))]

end GermanLegalLean.BGB.FindCompletion
