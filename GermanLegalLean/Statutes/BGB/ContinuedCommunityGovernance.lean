import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets
import GermanLegalLean.Statutes.BGB.CommunityConsentProcedure
import GermanLegalLean.Statutes.BGB.CommunityLiquidationBalances
import GermanLegalLean.Statutes.BGB.CommunitySoleDuties
import GermanLegalLean.Statutes.BGB.CommunityPropertyOffsets

namespace GermanLegalLean.BGB.ContinuedCommunityGovernance

open FamilySupport CommunityAssetHoldings ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets
open CommunityLiquidationBalances (awaitedAmount amountMeasured)
open KinshipAndParentage (Event)
open MaritalPropertyAdministration (ProtectedTransaction)
open MaritalPropertyApproval (DemandHistory)
open CommunityConsentProcedure (Process)
open CommunitySoleApproval (Change ThirdKnowledge SubstituteOrder)

abbrev provisionsSource := "bgb.1487.1.1.corresponding-rights-and-obligations-in-enumerated-scope"
abbrev managerSource := "bgb.1487.1.1.surviving-spouse-has-sole-manager-role"
abbrev otherSource := "bgb.1487.1.1.entitled-descendants-have-other-spouse-role"
abbrev waitSource := "bgb.1487.2.1.survivors-internal-receivables-and-debts-performed-only-after-end"

def ActiveContinuation.manager (c : ActiveContinuation) (person : String) : Guard := .all [
  c.active managerSource,.check "Die konkret handelnde Person ist der überlebende Ehegatte" (c.review.death.survivor == person)]

def ActiveContinuation.otherRole (c : ActiveContinuation) (person : String) : Guard := .all [
  c.active otherSource,
  .check "Person ist von den Ehegatten verschieden"
    (person != c.review.death.survivor && person != c.review.death.whoDied),
  c.participant person otherSource]

def roleRules (c : ActiveContinuation) (manager other : String) : List (Branch String) :=
  let time := some c.review.death.assessedAt
  [emit "ueberlebender-ehegatte-hat-stellung-des-alleinverwalters" (c.continuedPool ++ " / " ++ manager)
    "Der konkret bezeichnete Überlebende hat die rechtliche Stellung des Ehegatten, der das Gesamtgut allein verwaltet."
    [managerSource] (ActiveContinuation.manager c manager) time,
   emit "anteilsberechtigter-abkoemmling-hat-stellung-des-anderen-ehegatten" (c.continuedPool ++ " / " ++ other)
    "Der anteilsberechtigte Abkömmling hat die im Verweis für die andere Seite bestimmte rechtliche Stellung."
    [otherSource] (ActiveContinuation.otherRole c other) time]

structure ScopeObject where
  pool : ActiveContinuation
  subject : String
  relevantAssetOrDebt : String
  propertyOrRightLegallyWithinThisContinuedPool : Evidence := .unknown
  isThingCapableOfPossession : Evidence := .unknown
  deriving Repr

def ScopeObject.bound (r : ScopeObject) (source : String) : Guard := .all [
  r.pool.active source,
  .check "Geschäft, Rechtsfrage und gesetzlich betroffene Position sind konkret bezeichnet"
    (!r.subject.isEmpty && !r.relevantAssetOrDebt.isEmpty),
  fact source "Das betroffene Vermögen oder Recht ist genau der konkret fortgesetzten Masse zugeordnet"
    r.propertyOrRightLegallyWithinThisContinuedPool]

inductive IndividualAct where
  | disposeShare | disposeParticularAssetShare | demandDivision
  deriving Repr

inductive AdministrativePower where
  | possession | disposition | litigationOwnName
  deriving Repr

def ScopeObject.individualRestriction (r : ScopeObject) (person : String) (act : IndividualAct) : Branch String :=
  let (text,source) := match act with
    | .disposeShare => ("Der Beteiligte kann über seinen Anteil am Gesamtgut nicht einzeln verfügen.",
      CommunityAssetAdministration.indivisiblePoolShareSource)
    | .disposeParticularAssetShare => ("Der Beteiligte kann über seinen Anteil an diesem konkreten Einzelgegenstand nicht einzeln verfügen.",
      CommunityAssetAdministration.indivisibleAssetShareSource)
    | .demandDivision => ("Der Beteiligte kann die Teilung des noch fortgesetzten Gesamtguts aus diesem Sachverhalt nicht verlangen.",
      CommunityAssetAdministration.noPartitionSource)
  let role := if person == r.pool.review.death.survivor then managerSource else otherSource
  emit "individuelle-verfuegung-oder-teilung-im-gesamtgut-ausgeschlossen" (r.subject ++ " / " ++ person) text
    [provisionsSource,source,role] (.all [r.bound provisionsSource,r.pool.participant person provisionsSource])
    (some r.pool.review.death.assessedAt)

def ScopeObject.setOffRestriction (r : ScopeObject) (canDemandSatisfactionFromPool : Evidence) : Branch String :=
  emit "aufrechnung-gegen-gesamtgutsforderung-bei-fehlender-gesamtgutshaftung-ausgeschlossen" r.subject
    "Die konkret bezeichnete Gegenforderung kann bei fehlender Befriedigungsmöglichkeit aus dem Gesamtgut nicht gegen diese Gesamtgutsforderung aufgerechnet werden."
    [provisionsSource,CommunityAssetAdministration.jointSetOffSource] (.all [r.bound provisionsSource,
      .deny (fact provisionsSource "Die Berichtigung der konkret zugeordneten Gegenforderung kann aus dem Gesamtgut verlangt werden"
        canDemandSatisfactionFromPool)]) (some r.pool.review.death.assessedAt)

def ScopeObject.ordinaryAdministration (r : ScopeObject) (actor : String) (power : AdministrativePower)
    (actualManagerAction : Evidence) : List (Branch String) :=
  let c := r.pool
  let base := Guard.all [r.bound provisionsSource,ActiveContinuation.manager c actor,
    match power with
    | .possession => fact provisionsSource "Der konkret bezeichnete Gegenstand ist eine Sache, an der Besitz ergriffen werden kann"
        r.isThingCapableOfPossession
    | _ => .top]
  let time := some c.review.death.assessedAt
  let (text,source) := match power with
    | .possession => ("Der Überlebende ist in seinem Verwaltungsbereich zur Besitzergreifung an der bezeichneten Sache befugt.",
      CommunitySoleManagement.possessionSource)
    | .disposition => ("Der Überlebende ist in seinem Verwaltungsbereich zur Verfügung über den bezeichneten Gegenstand befugt. Einschlägige Zustimmungserfordernisse sind gesondert zu prüfen.",
      CommunitySoleManagement.dispositionSource)
    | .litigationOwnName => ("Der Überlebende führt die konkret auf die Masse bezogenen Rechtsstreitigkeiten im eigenen Namen.",
      CommunitySoleManagement.ownLitigationSource)
  [emit "ueberlebender-hat-verwaltungsmacht-im-bezeichneten-sachbereich" (r.subject ++ " / " ++ actor) text
    [provisionsSource,managerSource,source] base time,
   emit "verwaltungshandlung-verpflichtet-abkoemmlinge-nicht-persoenlich" (r.subject ++ " / " ++ actor)
    "Aus der konkret vorgenommenen Verwaltungshandlung folgt keine persönliche Schuld der anteilsberechtigten Abkömmlinge."
    [provisionsSource,CommunitySoleManagement.noPersonalDebtSource]
    (.all [base,fact provisionsSource "Die konkret bezeichnete Verwaltungshandlung ist tatsächlich ausgeführt" actualManagerAction]) time]

inductive PropertyCategory where
  | land | registeredVessel | registeredConstruction
  deriving Repr

inductive LegalActForm where
  | commitment | disposition | promisedPerformance
  deriving BEq, Repr

structure EarlierPromise where
  id : String
  pool : String
  subject : String
  manager : String
  undertaken : Event
  earlierGestureWithoutRequiredConsent : Evidence := .unknown
  promisedConcerningPool : Evidence := .unknown
  deriving Repr

inductive ConsentIssue where
  | wholePoolObligation
  | fulfilWholePoolObligation (promise : EarlierPromise)
  | landOrVessel (kind : PropertyCategory) (form : LegalActForm) (kindActuallyApplies : Evidence)
  | giftFromPool (respondsToMoralDutyOrDecorum : Evidence)
  | fulfilGiftPromise (prior : EarlierPromise) (respondsToMoralDutyOrDecorum : Evidence)
  | ordinary (reviewedOutsideListedCases : Evidence)
  | unknown | disputed
  deriving Repr

def ConsentIssue.references : ConsentIssue → List String
  | .wholePoolObligation => [CommunitySoleManagement.wholeCommitmentSource]
  | .fulfilWholePoolObligation _ => [CommunitySoleManagement.wholeFulfillmentSource]
  | .landOrVessel .land .commitment _ => [CommunitySoleManagement.plotCommitmentSource]
  | .landOrVessel .land .disposition _ => [CommunitySoleManagement.plotDispositionSource]
  | .landOrVessel .land .promisedPerformance _ => []
  | .landOrVessel .. => [CommunitySoleManagement.shipSource]
  | .giftFromPool _ => [CommunitySoleManagement.giftDispositionSource,CommunitySoleManagement.giftExceptionSource]
  | .fulfilGiftPromise prior _ =>
    (match prior.promisedConcerningPool with
     | .yes => [CommunitySoleManagement.giftPromiseSource]
     | .no => [CommunitySoleManagement.otherPromiseSource]
     | _ => [CommunitySoleManagement.giftPromiseSource,CommunitySoleManagement.otherPromiseSource]) ++
      [CommunitySoleManagement.giftExceptionSource]
  | _ => []

structure ActReview where
  scope : ScopeObject
  manager : String
  when : Event
  legallyActuallyUndertaken : Evidence := .unknown
  issue : ConsentIssue
  deriving Repr

def ActReview.timedManagementAffair (r : ActReview) : Guard :=
  let c := r.scope.pool
  .all [r.scope.bound provisionsSource,ActiveContinuation.manager c r.manager,
    r.when.byCutoff provisionsSource "Der maßgebliche konkrete Verwaltungsvorgang ist zeitlich belegt" c.review.death.assessedAt,
    match c.review.death.died.time,r.when.time with
    | some began,some event => .check "Der konkret bezeichnete Vorgang fällt in die Zeit der fortgesetzten Gütergemeinschaft" (began ≤ event)
    | _,_ => gap provisionsSource "Vorgang und Eintritt der konkreten Gütergemeinschaft sind zeitlich zugeordnet"]

def ActReview.performed (r : ActReview) : Guard := .all [
  r.timedManagementAffair,
  fact provisionsSource "Das konkret bezeichnete Geschäft ist tatsächlich in dieser Rolle vorgenommen"
    r.legallyActuallyUndertaken]

def EarlierPromise.bound (p : EarlierPromise) (r : ActReview) : Guard :=
  let c := r.scope.pool
  .all [
    .check "Frühere Verpflichtung, Verwalter, betroffene Masse und genau das nunmehr zuzuordnende Geschäft sind bezeichnet"
      (!p.id.isEmpty && p.pool == c.continuedPool && p.subject == r.scope.relevantAssetOrDebt && p.manager == r.manager),
    c.acquisition p.undertaken .unknown false provisionsSource,
    match p.undertaken.time,r.when.time with
    | some earlier,some current => .check "Die frühere Verpflichtung liegt vor der konkret geprüften Erfüllung" (earlier < current)
    | _,_ => gap provisionsSource "Frühere Verpflichtung und Bezugsgeschäft sind zeitlich zugeordnet"]

def ActReview.requiresConsent (r : ActReview) : Guard := .all [
  r.scope.bound provisionsSource,ActiveContinuation.manager r.scope.pool r.manager,
  match r.issue with
  | .wholePoolObligation => .top
  | .fulfilWholePoolObligation p =>
    .all [p.bound r,fact provisionsSource "Verpflichtung über das ganze Gesamtgut wurde ohne erforderliche Zustimmung übernommen"
      p.earlierGestureWithoutRequiredConsent]
  | .landOrVessel _ form actual =>
    .all [.check "Der konkret bezeichnete Vorgang ist eine Verpflichtung oder Verfügung"
        (form == .commitment || form == .disposition),
      fact provisionsSource "Das konkret bezeichnete Objekt gehört zu einer der gesetzlichen Grundstücks- und Registerkategorien" actual]
  | .giftFromPool exception =>
    .deny (fact provisionsSource "Die konkrete Schenkung entspricht einer sittlichen Pflicht oder der auf den Anstand zu nehmenden Rücksicht" exception)
  | .fulfilGiftPromise p exception =>
    .all [p.bound r,
      .any [.deny (fact provisionsSource "Das frühere Versprechen bezog sich auf das Gesamtgut" p.promisedConcerningPool),
        fact provisionsSource "Das auf das Gesamtgut bezogene Versprechen wurde ohne erforderliche Zustimmung abgegeben"
          p.earlierGestureWithoutRequiredConsent],
      .deny (fact provisionsSource "Die Schenkung entspricht einer sittlichen Pflicht oder der auf den Anstand zu nehmenden Rücksicht" exception)]
  | .ordinary .yes => .bottom
  | .disputed | .ordinary .disputed => fact provisionsSource "Der gesetzlich einschlägige Geschäftstyp ist streitig" .disputed
  | _ => gap provisionsSource "Die konkrete rechtliche Kategorie des Gesamtgutsgeschäfts ist eingeordnet"]

structure ConsentAtAct where
  pool : String
  act : String
  atTime : Tick
  allLegallyRequiredConsentsPresent : Evidence := .unknown
  deriving Repr

def ActReview.permission (r : ActReview) (p : ConsentAtAct) : Guard :=
  if p.pool != r.scope.pool.continuedPool || p.act != r.scope.subject || r.when.time != some p.atTime then
    gap provisionsSource "Der Beleg der Einwilligung gehört zur konkret fortgesetzten Gütergemeinschaft und demselben Geschäft bei Vornahme"
  else fact provisionsSource "Die tatsächlich für dieses Geschäft erforderlichen Einwilligungen aller insoweit Berechtigten lagen vor"
    p.allLegallyRequiredConsentsPresent

def ActReview.consentRule (r : ActReview) : Branch String :=
  emit "einwilligung-der-entsprechend-berechtigten-beim-gesamtgutsgeschaeft-erforderlich" r.scope.subject
    "Das bezeichnete Geschäft des Überlebenden setzt nach den entsprechend anwendbaren Voraussetzungen die konkret benötigte Einwilligung voraus."
    (provisionsSource :: r.issue.references) r.requiresConsent r.when.time

structure CourtRequest where
  application : String
  court : String
  docket : String
  filedBy : String
  replacedPerson : String
  made : Event
  competentFamilyCourtForThisMotion : Evidence := .unknown
  necessaryForProperAdministration : Evidence := .unknown
  withheldWithoutSufficientReason : Evidence := .unknown
  preventedBySickness : Evidence := .unknown
  preventedByAbsence : Evidence := .unknown
  dangerInDelay : Evidence := .unknown
  coversPreciselyThisConsent : Evidence := .unknown
  deriving Repr

def CourtRequest.eligible (e : CourtRequest) (r : ActReview) : Guard :=
  let c := r.scope.pool
  .all [r.requiresConsent,ActiveContinuation.otherRole c e.replacedPerson,
    (match r.issue with
    | .wholePoolObligation | .fulfilWholePoolObligation _ | .landOrVessel .. => .top
    | _ => .bottom),
    .check "Der konkrete Antrag an das entsprechend zuständige Familiengericht ist bezeichnet"
      (!e.application.isEmpty && !e.court.isEmpty && !e.docket.isEmpty && e.filedBy == r.manager),
    c.acquisition e.made .unknown false provisionsSource,
    fact provisionsSource "Das konkret angerufene Familiengericht ist für den Ersetzungsantrag zuständig" e.competentFamilyCourtForThisMotion,
    fact provisionsSource "Das Geschäft ist im konkreten Fall zur ordnungsgemäßen Verwaltung erforderlich" e.necessaryForProperAdministration,
    fact provisionsSource "Der Antrag betrifft genau die fehlende Einwilligung der bezeichneten Person"
      e.coversPreciselyThisConsent,
    .any [fact provisionsSource "Die erforderliche Einwilligung wurde von dieser Person ohne ausreichenden Grund verweigert"
        e.withheldWithoutSufficientReason,
      .all [
        .any [fact provisionsSource "Diese Person ist aufgrund Krankheit an ihrer Erklärung gehindert" e.preventedBySickness,
          fact provisionsSource "Diese Person ist aufgrund Abwesenheit an ihrer Erklärung gehindert" e.preventedByAbsence],
        fact provisionsSource "Mit dem konkreten Aufschub ist Gefahr verbunden" e.dangerInDelay]]]

def CourtRequest.rule (e : CourtRequest) (r : ActReview) : Branch String :=
  emit "familiengericht-kann-einwilligung-zum-konkreten-gesamtgutsgeschaeft-ersetzen" (r.scope.subject ++ " / " ++ e.replacedPerson)
    "Das Familiengericht kann auf den konkret bezeichneten Antrag die Einwilligung dieser Person im geprüften Umfang ersetzen."
    [provisionsSource,CommunitySoleManagement.courtSubstitutionSource] (e.eligible r) e.made.time

structure OrderConnection where
  petition : String
  originalDocket : String
  order : String
  orderDocket : String
  decisionReallyConcernsThisApplication : Evidence := .unknown
  connectedViaProvenTransfer : Evidence := .unknown
  applicationPrecededOrderWithinSameTick : Evidence := .unknown
  deriving Repr

def OrderConnection.bound (link : OrderConnection) (petition : CourtRequest) (order : SubstituteOrder) : Guard :=
  if link.petition != petition.application || link.originalDocket != petition.docket || link.order != order.order ||
      link.orderDocket.isEmpty then
    gap provisionsSource "Antrag, Az. und gerichtlicher Beschluss sind genau einander zugeordnet"
  else .all [
    fact provisionsSource "Der konkret zugeordnete gerichtliche Beschluss ist in demselben Antragsverfahren ergangen"
      link.decisionReallyConcernsThisApplication,
    (if petition.court == order.court && link.originalDocket == link.orderDocket then .top
     else fact provisionsSource "Die Beschlussakte eines anderen Gerichts oder Verfahrens ist rechtlich mit dem ursprünglichen Antrag verbunden"
       link.connectedViaProvenTransfer),
    match petition.made.time,order.granted.time with
    | some filed,some granted =>
      if filed == granted then fact provisionsSource "Der Antrag ging innerhalb derselben Zeitmarke vor dem Beschluss ein"
        link.applicationPrecededOrderWithinSameTick
      else .check "Der konkret bezeichnete Antrag ging vor Erlass des gerichtlichen Beschlusses ein" (filed < granted)
    | _,_ => gap provisionsSource "Antragstellung und Erlass des zugeordneten Beschlusses sind zeitlich festgestellt"]

structure LaterApproval where
  act : ActReview
  initial : ConsentAtAct
  otherParty : String
  authorizedOtherRole : String
  procedurallyRepresentsNecessaryPositions : Evidence := .unknown
  outsidePartyHasThisProtectedPosition : Evidence := .unknown
  contractEstablished : Evidence := .unknown
  demand : DemandHistory
  knowledge : Option ThirdKnowledge := none
  notices : List Change := []
  allLegallyRelevantEventsKnown : Evidence := .unknown
  courtRequest : Option CourtRequest := none
  courtLink : Option OrderConnection := none
  deriving Repr

def LaterApproval.process (r : LaterApproval) (concludedAt : Tick) : Process :=
  let c := r.act.scope.pool
  let d := c.review.death
  let p : ProtectedTransaction := ⟨d.former.marriage,r.act.scope.subject,r.act.manager,r.authorizedOtherRole,r.otherParty,
    r.act.scope.relevantAssetOrDebt,concludedAt,.undertake,.outside,.unknown⟩
  let scope := Guard.all [r.act.performed,r.act.requiresConsent,.deny (r.act.permission r.initial),
    ActiveContinuation.otherRole c r.authorizedOtherRole,
    .check "Der Vertragspartner nimmt in diesem Verfahren eine von der Vertretung der anderen Beteiligten getrennte Stellung ein"
      (r.otherParty != r.authorizedOtherRole),
    fact provisionsSource "Der konkrete Vertragspartner hat hier die entsprechend geschützte Stellung des Dritten"
      r.outsidePartyHasThisProtectedPosition,
    fact provisionsSource "Diese Person vertritt die im konkreten Genehmigungsverfahren rechtlich erforderlichen anderen Beteiligten"
      r.procedurallyRepresentsNecessaryPositions]
  let atCourt := fun (o : SubstituteOrder) =>
    match r.courtRequest,r.courtLink with
    | some petition,some link =>
      if petition.replacedPerson == r.authorizedOtherRole then .all [petition.eligible r.act,link.bound petition o]
      else gap provisionsSource "Ersetzungsbeschluss und konkret berechtigte Personen sind demselben zuständigen Verfahren zugeordnet"
    | _,_ => gap provisionsSource "Die konkrete gesetzliche Grundlage und die Aktenzuordnung des Ersetzungsbeschlusses sind geprüft"
  ⟨p,scope,atCourt,d.assessedAt,d.former.agreement.contract.asOf,r.contractEstablished,r.demand,r.knowledge,r.notices,
    r.allLegallyRelevantEventsKnown,{actor := "Der überlebende Ehegatte"}⟩

def LaterApproval.rules (r : LaterApproval) : List (Branch String) :=
  match r.act.when.time with
  | some time => ((r.process time).rules.map fun finding =>
    {finding with sources := provisionsSource :: finding.sources})
  | none =>
    [emit "gesamtgutsvertrag-haengt-von-genehmigung-ab" r.act.scope.subject
      "Der Zeitbezug des konkret genehmigungsbedürftigen Geschäfts ist noch zu bestimmen."
      [provisionsSource] (gap provisionsSource "Der Zeitpunkt des konkret bezeichneten Vertragsschlusses ist festgestellt") none]

def ActReview.unilateral (r : ActReview) (permission : ConsentAtAct) (legallyUnilateral : Evidence) : Branch String :=
  emit "einseitiges-fortsetzungsgeschaeft-ohne-erforderliche-einwilligung-unwirksam" r.scope.subject
    "Das konkret vorgenommene einseitige Geschäft ist wegen der fehlenden erforderlichen Einwilligung unwirksam."
    [provisionsSource,CommunitySoleApproval.unilateralSource] (.all [r.performed,r.requiresConsent,.deny (r.permission permission),
      fact provisionsSource "Das konkret vorgenommene Geschäft ist rechtlich einseitig" legallyUnilateral]) r.when.time

def ActReview.rightAssertion (r : ActReview) (permission : ConsentAtAct) (claimant : String)
    (dispositionOfThisRight partyMayAssert : Evidence) : Branch String :=
  emit "abkoemmling-kann-recht-gegen-dritte-gerichtlich-geltend-machen" (r.scope.subject ++ " / " ++ claimant)
    "Der konkret dazu befugte anteilsberechtigte Abkömmling kann das Recht gegen Dritte gerichtlich ohne Mitwirkung des Überlebenden geltend machen."
    [provisionsSource,otherSource,CommunitySoleApproval.assertSource,CommunitySoleApproval.independentAssertionSource]
    (.all [r.performed,r.requiresConsent,.deny (r.permission permission),
      ActiveContinuation.otherRole r.scope.pool claimant,
      fact provisionsSource "Der Überlebende verfügte tatsächlich über genau das bezeichnete Recht" dispositionOfThisRight,
      fact provisionsSource "Der bezeichnete Abkömmling ist in dieser konkreten Konstellation selbstständig zur gerichtlichen Geltendmachung befugt"
        partyMayAssert]) r.when.time

def ActReview.restitutionOfEnrichment (r : ActReview) (permission : ConsentAtAct) (enriched actualRestitutionClaim : Evidence) : Branch String :=
  emit "bereicherung-durch-gesamtgutsgeschaeft-ist-herauszugeben" r.scope.subject
    "Die konkret erlangte Bereicherung ist nach den einschlägigen Vorschriften aus dem Gesamtgut herauszugeben."
    [provisionsSource,CommunitySoleDuties.enrichmentSource] (.all [r.performed,r.requiresConsent,.deny (r.permission permission),
      fact provisionsSource "Gerade dieses Geschäft bereicherte das fortgesetzte Gesamtgut" enriched,
      fact provisionsSource "Die entsprechenden weiteren Voraussetzungen der konkreten Herausgabe nach Bereicherungsrecht sind belegt"
        actualRestitutionClaim]) r.when.time

def properAdministration (c : ActiveContinuation) (survivor : String) : Branch String :=
  emit "ueberlebender-muss-fortgesetztes-gesamtgut-ordnungsgemaess-verwalten" (c.continuedPool ++ " / " ++ survivor)
    "Der Überlebende ist zur ordnungsgemäßen Verwaltung des fortgesetzten Gesamtguts verpflichtet."
    [provisionsSource,CommunitySoleDuties.properSource] (ActiveContinuation.manager c survivor) (some c.review.death.assessedAt)

structure LossReview where
  act : ActReview
  consent : ConsentAtAct
  netBeforeCents : Nat
  netAfterCents : Nat
  calibratedNetAssetsAndLinkedLoss : Evidence := .unknown
  causedAndAtFault : Evidence := .unknown
  causedByThisUnauthorizedAct : Evidence := .unknown
  laterConsentRemovesThisInternalObligation : Evidence := .unknown
  deriving Repr

def LossReview.amount (r : LossReview) : Nat := r.netBeforeCents - r.netAfterCents

def LossReview.fault (r : LossReview) : Guard :=
  fact CommunitySoleDuties.culpableLossSource "Der Überlebende hat den konkreten Verlust verschuldet" r.causedAndAtFault

def LossReview.unauthorized (r : LossReview) : Guard := .all [
  r.act.performed,r.act.requiresConsent,.deny (r.act.permission r.consent),
  fact CommunitySoleDuties.unauthorizedLossSource
    "Die Minderung wurde gerade durch das ohne die erforderliche Einwilligung vorgenommene Geschäft herbeigeführt"
    r.causedByThisUnauthorizedAct,
  .deny (fact CommunitySoleDuties.unauthorizedLossSource
    "Eine spätere Erklärung beseitigt rechtlich gerade die konkret geprüfte Innenersatzpflicht"
    r.laterConsentRemovesThisInternalObligation)]

def LossReview.obligation (r : LossReview) : Guard := .all [
  r.act.timedManagementAffair,
  awaitedAmount (amountMeasured provisionsSource "Der kausal zugeordnete Nettogesamtgutsverlust ist unter Einbeziehung aller Gegenwerte festgestellt"
      r.calibratedNetAssetsAndLinkedLoss) "Der bestätigte Verlust vermindert das fortgesetzte Gesamtgut" (0 < r.amount),
  .any [r.fault,r.unauthorized]]

def LossReview.rule (r : LossReview) : Branch String :=
  let alternatives := [(r.fault,CommunitySoleDuties.culpableLossSource),(r.unauthorized,CommunitySoleDuties.unauthorizedLossSource)]
  let supported := (alternatives.filter fun p => p.1.established).map (·.2)
  emit "ersatzpflicht-fuer-verminderung-des-fortgesetzten-gesamtguts" r.act.scope.subject
    (if (amountMeasured provisionsSource "Berechnungsgrundlage" r.calibratedNetAssetsAndLinkedLoss).established then
       s!"Der konkret festgestellte und rechtlich zugeordnete Nettogesamtgutsverlust von {r.amount} Cent ist zu ersetzen."
     else "Ein nach den gesetzlichen Voraussetzungen zugeordneter Verlust ist zum fortgesetzten Gesamtgut zu ersetzen.")
    (provisionsSource :: (if supported.isEmpty then alternatives.map (·.2) else supported)) r.obligation r.act.when.time

structure CareOfManagement where
  pool : ActiveContinuation
  supervisor : String
  supportedManager : String
  officialAppointmentAndAssignedScope : Evidence := .unknown
  statutoryRightOrDutyInScope : Evidence := .unknown
  deriving Repr

def CareOfManagement.rule (r : CareOfManagement) : Branch String :=
  emit "betreuer-vertritt-ueberlebenden-im-aufgabenkreis-gesamtgutsverwaltung" (r.pool.continuedPool ++ " / " ++ r.supervisor)
    "Der bezeichnete Betreuer vertritt den Überlebenden bei den konkret erfassten Rechten und Pflichten der Gesamtgutsverwaltung."
    ([provisionsSource,CommunitySoleDuties.guardianshipSource] ++
      if (ActiveContinuation.otherRole r.pool r.supervisor).established then [CommunitySoleDuties.spouseCarerSource] else [])
    (.all [ActiveContinuation.manager r.pool r.supportedManager,
      .check "Betreuer und der vertretene Überlebende sind voneinander verschieden" (!r.supervisor.isEmpty && r.supervisor != r.supportedManager),
      fact provisionsSource "Zuständige Betreuerbestellung erfasst die konkrete Verwaltung des fortgesetzten Gesamtguts" r.officialAppointmentAndAssignedScope,
      fact provisionsSource "Das konkret geprüfte Verwaltungsrecht oder die Pflicht gehört zum Aufgabenkreis"
        r.statutoryRightOrDutyInScope]) (some r.pool.review.death.assessedAt)

inductive ValueDirection where
  | outToReserved | outToSpecial | fromReserved | fromSpecial
  deriving Repr

structure ValueUse where
  act : ActReview
  direction : ValueDirection
  usedValueInCents : Nat
  legallyUsedFromThisSourceForThisDestination : Evidence := .unknown
  concreteValueEstablished : Evidence := .unknown
  deriving Repr

def ValueUse.applies (r : ValueUse) : Guard := .all [
  r.act.timedManagementAffair,
  fact provisionsSource "Herkunft, Ziel und tatsächlicher Gebrauch sind im konkret bezeichneten Umfang nachgewiesen"
    r.legallyUsedFromThisSourceForThisDestination]

def ValueUse.quantified (r : ValueUse) : Guard := .all [
  r.applies,
  amountMeasured provisionsSource "Der objektiv für diese konkrete Verwendung zu ersetzende Wert ist bestimmt" r.concreteValueEstablished]

def ValueUse.source (r : ValueUse) : String :=
  match r.direction with
  | .outToReserved | .outToSpecial => CommunityPropertyOffsets.usePrivateSource
  | .fromReserved | .fromSpecial => CommunityPropertyOffsets.usePoolSource

def ValueUse.rule (r : ValueUse) : Branch String :=
  let (id,text) := match r.direction with
    | .outToReserved | .outToSpecial => ("wertersatz-zum-fortgesetzten-gesamtgut",
      "Der Überlebende muss dem fortgesetzten Gesamtgut den Wert des konkret für sein eigenes Vorbehaltsgut oder Sondergut Verwendeten ersetzen.")
    | .fromReserved | .fromSpecial => ("wertersatz-aus-dem-fortgesetzten-gesamtgut",
      "Der Überlebende kann Ersatz des konkret für das fortgesetzte Gesamtgut verwendeten eigenen Vorbehaltsguts oder Sonderguts verlangen.")
  emit id r.act.scope.subject
    (text ++ if r.quantified.established then s!" Der konkret bestimmte Wert beträgt {r.usedValueInCents} Cent." else "")
    [provisionsSource,r.source] r.applies r.act.when.time

def ValueUse.valueRule (r : ValueUse) : Branch String :=
  emit "bezifferter-wertersatz-fuer-konkrete-verwendung" r.act.scope.subject
    (if r.quantified.established then s!"Der konkret bestimmte Wertersatz beträgt {r.usedValueInCents} Cent."
     else "Der Wertersatz ist anhand der konkret festgestellten Verwendung zu bestimmen.")
    [provisionsSource,r.source] r.quantified r.act.when.time

inductive EndFile where
  | ended (happened : Event) (legallyEndsExactlyThisContinuation : Evidence)
  | stillExists (fullReviewOfEnd : Evidence)
  | unknown | disputed
  deriving Repr

inductive ClaimDirection where
  | survivorOwesPool | survivorClaimsFromPool
  deriving Repr

structure InteriorMaturity where
  c : ActiveContinuation
  item : String
  survivor : String
  direction : ClaimDirection
  ground : String
  confirmedAsInteriorDebtOrClaim : Evidence := .unknown
  ended : EndFile := .unknown
  deriving Repr

def InteriorMaturity.existsInterior (r : InteriorMaturity) : Guard := .all [
  r.c.opened,
  .check "Innenforderung, ihr Rechtsgrund und der überlebende Ehegatte derselben Fortsetzung sind konkret bezeichnet"
    (!r.item.isEmpty && !r.ground.isEmpty && r.survivor == r.c.review.death.survivor),
  fact waitSource "Die konkret bezeichnete Forderung betrifft nur die Leistung zwischen dem Überlebenden und dem fortgesetzten Gesamtgut"
    r.confirmedAsInteriorDebtOrClaim]

def InteriorMaturity.termination (r : InteriorMaturity) : Guard :=
  match r.ended with
  | .ended event valid =>
    let termination := Guard.all [r.c.acquisition event .unknown false waitSource,
      fact waitSource "Das konkret bezeichnete Ereignis beendet gerade diese Fortsetzung rechtswirksam" valid]
    if termination.established && (r.c.continuedPoolStillExistsAtAssessment == .yes ||
        r.c.continuedPoolStillExistsAtAssessment == .disputed) then
      fact waitSource "Für dieselbe Bewertung sind Ende und gleichzeitiger Fortbestand der fortgesetzten Gütergemeinschaft belegt"
        .disputed
    else termination
  | .stillExists .yes =>
    if r.c.continuedPoolStillExistsAtAssessment == .no || r.c.continuedPoolStillExistsAtAssessment == .disputed then
      fact waitSource "Für dieselbe Bewertung sind Fortbestand und das Ende dieser konkreten Fortsetzung gegensätzlich belegt"
        .disputed
    else .bottom
  | .disputed | .stillExists .disputed => fact waitSource "Die Beendigung genau dieser Fortsetzung ist streitig" .disputed
  | _ =>
    if r.c.continuedPoolStillExistsAtAssessment == .yes then .bottom
    else gap waitSource "Ob diese Fortsetzung im Zeitpunkt der Prüfung bereits beendet war, ist festgestellt"

def InteriorMaturity.rules (r : InteriorMaturity) : List (Branch String) :=
  let time := some r.c.review.death.assessedAt
  let what := match r.direction with
    | .survivorOwesPool => "Die bezeichnete Leistung des Überlebenden zum fortgesetzten Gesamtgut"
    | .survivorClaimsFromPool => "Die bezeichnete Leistung aus dem fortgesetzten Gesamtgut an den Überlebenden"
  [emit "interne-leistung-erst-nach-beendigung-der-fortsetzung" r.item
    (what ++ " ist nach dieser Vorschrift erst nach Beendigung zu leisten.")
    [waitSource] r.existsInterior time,
   emit "interne-leistung-vor-beendigung-aufgeschoben" r.item
    (what ++ " bleibt vor Beendigung der Fortsetzung aufgeschoben.")
    [waitSource] (.all [r.existsInterior,.deny r.termination]) time,
   emit "gesetzlicher-aufschub-nach-beendigung-entfallen" r.item
    "Für die konkret bezeichnete interne Leistung ist der gesetzliche Aufschub nach der Beendigung entfallen."
    [waitSource] (.all [r.existsInterior,r.termination])
    (match r.ended with | .ended event _ => event.time | _ => none)]

end GermanLegalLean.BGB.ContinuedCommunityGovernance
