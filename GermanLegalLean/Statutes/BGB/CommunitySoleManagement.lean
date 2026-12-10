import GermanLegalLean.Statutes.BGB.CommunityAssetAdministration
import GermanLegalLean.Statutes.BGB.MaritalPropertyAdministration

namespace GermanLegalLean.BGB.CommunitySoleManagement

open FamilySupport CommunityAssetHoldings CommunityAssetAdministration
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open MaritalPropertyAdministration (Prevention)

abbrev possessionSource := "bgb.1422.1.possession-of-assets-by-managing-spouse"
abbrev dispositionSource := "bgb.1422.1.disposition-of-assets-by-managing-spouse"
abbrev ownLitigationSource := "bgb.1422.1.manager-conducts-pool-litigation-in-own-name"
abbrev noPersonalDebtSource := "bgb.1422.2.management-does-not-personally-bind-other-spouse"
abbrev wholeCommitmentSource := "bgb.1423.1.consent-to-obligation-to-dispose-of-the-entire-pool"
abbrev wholeFulfillmentSource := "bgb.1423.2.consent-to-performance-of-unauthorized-obligation"
abbrev plotDispositionSource := "bgb.1424.1.consent-to-disposal-of-land"
abbrev plotCommitmentSource := "bgb.1424.1.consent-to-undertaking-the-disposal-of-land"
abbrev shipSource := "bgb.1424.2.same-consent-for-registered-ships-or-ships-under-construction"
abbrev giftDispositionSource := "bgb.1425.1.1.consent-to-gift-from-community-pool"
abbrev giftPromiseSource := "bgb.1425.1.1.consent-to-fulfill-gift-promise-made-without-consent"
abbrev otherPromiseSource := "bgb.1425.1.2.consent-to-fulfill-unrelated-gift-promise-from-pool"
abbrev giftExceptionSource := "bgb.1425.2.1.exception-for-moral-duty-or-decency"
abbrev courtSubstitutionSource := "bgb.1426.1.court-may-replace-consent-for-necessary-proper-management"

structure SoleManagement where
  community : Community
  arrangement : ManagementChoice
  manager : String
  other : String
  deriving Repr

def SoleManagement.authority (g : SoleManagement) (source : String) : Guard := .all [
  g.community.active source,
  .check "Verwalter und anderer Ehegatte sind genau die Beteiligten dieser Gütergemeinschaft"
    (g.community.marriage.contains g.manager && g.community.marriage.contains g.other && g.manager != g.other),
  match g.arrangement.mode g.community with
  | some (.sole authorized) => .check "Die zugeordnete Regelung weist gerade diesem Ehegatten die alleinige Verwaltung zu" (authorized == g.manager)
  | some .joint => .bottom
  | none => .all [g.arrangement.explicit g.community,
    gap source "Die Verwaltung ist gerade diesem Ehegatten ausschließlich übertragen"]]

inductive ManagementAction where
  | possession (subject : Classification)
  | disposition (subject : Classification)
  | litigation (docket : String)
  | otherAdministration (description : String)
  deriving Repr

structure ManagementReview where
  management : SoleManagement
  handle : String
  act : ManagementAction
  performed : Event
  performedByManagerForThisPool : Evidence := .unknown
  administrationConcernsThisPool : Evidence := .unknown
  deriving Repr

def Classification.inSamePool (f : Classification) (g : Community) : Guard := .all [
  .check "Vermögensgegenstand gehört zu derselben Gütergemeinschaft und Beurteilung"
    (f.community.marriage == g.marriage && f.community.agreement.contract.id == g.agreement.contract.id &&
      f.community.reviewedAt == g.reviewedAt),
  f.currentCommunityAsset]

def ManagementReview.power (a : ManagementReview) (source : String) : Guard :=
  .all [a.management.authority source,.check "Verwaltungsvorgang ist konkret bezeichnet" !a.handle.isEmpty,
    match a.act with
    | .possession item | .disposition item => Classification.inSamePool item a.management.community
    | .litigation docket | .otherAdministration docket => .all [
      .check "Rechtsstreit oder Verwaltungsvorgang ist eindeutig bezeichnet" !docket.isEmpty,
      fact source "Rechtsstreit oder Verwaltungsvorgang bezieht sich auf dieses Gesamtgut" a.administrationConcernsThisPool]]

def ManagementReview.relates (a : ManagementReview) (source : String) : Guard :=
  let time := a.management.community.reviewedAt
  .all [a.power source,
    a.performed.byCutoff source "Die bezeichnete Verwaltungshandlung ist erfolgt" time,
    (match a.performed.time with
    | some atTime => .check "Verwaltungsmacht und Handlung sind auf denselben Zeitpunkt bezogen" (atTime == time)
    | none => gap source "Der Zeitpunkt der tatsächlich vorgenommenen Verwaltungshandlung ist festgestellt"),
    fact source "Gerade der zuständige Verwalter handelt in Bezug auf das Gesamtgut" a.performedByManagerForThisPool]

def ManagementReview.rules (a : ManagementReview) : List (Branch String) :=
  let title := a.management.community.marriage.marriage ++ " / " ++ a.handle
  let time := some a.management.community.reviewedAt
  let (id,source,message) := match a.act with
    | .possession _ => ("verwalter-kann-gesamtgut-in-besitz-nehmen",possessionSource,
        "Der allein verwaltende Ehegatte ist zur Besitzergreifung an dieser Sache des Gesamtguts befugt.")
    | .disposition _ => ("grundbefugnis-des-verwalters-zur-verfuegung",dispositionSource,
        "Die Verfügung über den Gegenstand gehört zur Verwaltungsmacht. Einschlägige Zustimmungserfordernisse werden eigenständig geprüft.")
    | .litigation _ => ("gesamtgutsprozess-durch-verwalter-im-eigenen-namen",ownLitigationSource,
        "Der zuständige Verwalter kann den bezeichneten Rechtsstreit über das Gesamtgut im eigenen Namen führen.")
    | .otherAdministration _ => ("verwaltungshandlung-fuer-gesamtgut-zugeordnet",noPersonalDebtSource,
        "Der bezeichnete Vorgang betrifft die Verwaltung gerade dieses Gesamtguts.")
  let onProposedAct := match a.act with
    | .otherAdministration _ => a.relates source
    | _ => a.power source
  [emit id title message [source] onProposedAct time,
   emit "anderer-ehegatte-durch-verwaltungshandlung-persoenlich-unverpflichtet"
    (title ++ " / " ++ a.management.other)
    "Aus der bezeichneten Verwaltungshandlung entsteht für den anderen Ehegatten keine persönliche Verpflichtung."
    [noPersonalDebtSource] (a.relates noPersonalDebtSource) a.performed.time]

inductive PromiseSubject where
  | entirePool | giftOfPoolAsset | giftNotAboutPool | other
  deriving Repr, BEq

inductive PromiseOrigin where
  | inThisCommunity (whoManagedAtPromise : SoleManagement)
  | outsideThisCommunity (earlierPersonalGiftPromiseIsLegallyRelevant : Evidence)
  | unknown | disputed
  deriving Repr

structure OriginalPromise where
  marriage : Key
  series : String
  id : String
  manager : String
  promised : Event
  content : PromiseSubject
  origin : PromiseOrigin
  enteredWithoutOtherSpousesConsent : Evidence := .unknown
  deriving Repr

inductive Stage where
  | undertaking
  | disposition
  | performance (original : OriginalPromise) (alsoDisposesOfTarget : Evidence)
  deriving Repr

inductive ProtectedAsset where
  | land (item : Classification) (isLegallyLand : Evidence)
  | ship (item : Classification) (enteredInShipRegister : Evidence)
  | shipUnderConstruction (item : Classification) (enteredInConstructionRegister : Evidence)
  | outside (fullyReviewed : Evidence)
  | unknown | disputed
  deriving Repr

def ProtectedAsset.covered (p : ProtectedAsset) (g : Community) (target source : String)
    (land : Bool) : Guard :=
  let assigned (item : Classification) :=
    if item.asset.id == target then Classification.inSamePool item g
    else gap source "Der beurteilte Gegenstand ist genau der Gegenstand des Geschäfts"
  match p with
  | .land item evidence =>
    if land then .all [assigned item,fact source "Gerade dieser Gesamtgutsgegenstand ist ein Grundstück" evidence]
    else .bottom
  | .ship item entered =>
    if land then .bottom else .all [assigned item,fact source "Das konkret betroffene Schiff ist im Schiffsregister eingetragen" entered]
  | .shipUnderConstruction item entered =>
    if land then .bottom else .all [assigned item,fact source "Das konkret betroffene Schiffsbauwerk ist im Schiffsbauregister eingetragen" entered]
  | .outside .yes => .bottom
  | .outside .disputed | .disputed => fact source "Die Einordnung des konkret betroffenen besonderen Vermögensgegenstands ist streitig" .disputed
  | _ => gap source "Die Prüfung auf Grundstück, eingetragenes Schiff oder eingetragenes Schiffsbauwerk ist abgeschlossen"

structure GratuitousDisposition where
  asset : Classification
  qualifiesAsGiftFromPoolForThisStage : Evidence := .unknown
  fulfillsMoralDuty : Evidence := .unknown
  fulfillsConsiderationOfDecency : Evidence := .unknown
  deriving Repr

inductive GiftSituation where
  | described (gift : GratuitousDisposition)
  | excludesGiftFromPool (reviewed : Evidence)
  | unknown | disputed
  deriving Repr

structure Transaction where
  management : SoleManagement
  id : String
  series : String
  target : String
  stage : Stage
  wholePoolAffected : Evidence := .unknown
  protectedAsset : ProtectedAsset := .unknown
  gift : GiftSituation := .unknown
  identifiedTransactionConcernsPool : Evidence := .unknown
  deriving Repr

def Transaction.scope (t : Transaction) (source : String) : Guard := .all [
  t.management.authority source,
  .check "Geschäft, Bezugsvorgang und konkret betroffenes Gesamtgut sind bezeichnet"
    (!t.id.isEmpty && !t.series.isEmpty && !t.target.isEmpty),
  fact source "Das konkret geprüfte Geschäft betrifft die verwaltete Vermögensmasse" t.identifiedTransactionConcernsPool]

def OriginalPromise.withinScope (p : OriginalPromise) (g : SoleManagement)
    (expected : PromiseSubject) (source : String) : Guard :=
  match p.origin with
  | .inThisCommunity past =>
    if past.community.marriage == g.community.marriage &&
        past.community.agreement.contract.id == g.community.agreement.contract.id &&
        past.community.agreement.begins.time == g.community.agreement.begins.time &&
        past.manager == g.manager && p.promised.time == some past.community.reviewedAt then
      past.authority source
    else gap source "Frühere Verpflichtung ist der für ihren Zeitpunkt festgestellten Verwaltung dieser Gütergemeinschaft zugeordnet"
  | .outsideThisCommunity relevance =>
    if expected == .giftNotAboutPool then
      fact source "Die rechtliche Maßgeblichkeit des früheren persönlichen Schenkungsversprechens für die Erfüllung aus dem heutigen Gesamtgut wurde geprüft"
        relevance
    else gap source "Wirkung des früheren Vorgangs auf eine Verpflichtung über gerade dieses Gesamtgut ist rechtlich beurteilt"
  | .unknown => gap source "Güterstand und Verwaltungsmacht zum Zeitpunkt des früheren Versprechens sind geklärt"
  | .disputed => fact source "Güterstand oder Verwaltungsmacht zum Zeitpunkt des früheren Versprechens sind streitig" .disputed

def Transaction.priorWithoutConsent (t : Transaction) (p : OriginalPromise) (expected : PromiseSubject) (source : String) :
    Guard := .all [
  .check "Frühere Verpflichtung, heutige Erfüllung und der dafür zuständige Ehegatte sind demselben Vorgang zugeordnet"
    (p.marriage == t.management.community.marriage && p.manager == t.management.manager &&
      p.series == t.series && !p.id.isEmpty && p.id != t.id && p.content == expected),
  p.promised.byCutoff source "Die konkret zugeordnete frühere Verpflichtung ist eingegangen" t.management.community.reviewedAt,
  p.withinScope t.management expected source,
  (match p.promised.time with
  | some earlier =>
    if earlier == t.management.community.reviewedAt then
      gap source "Bei gleicher Zeitmarke ist die Reihenfolge von Verpflichtung und Erfüllung gesondert geklärt"
    else .check "Die Verpflichtung geht der zugeordneten Erfüllung zeitlich voraus"
      (earlier < t.management.community.reviewedAt)
  | none => gap source "Die frühere Verpflichtung ist zeitlich zugeordnet"),
  fact source "Der andere Ehegatte hat der bezeichneten früheren Verpflichtung ausdrücklich nicht zugestimmt"
    p.enteredWithoutOtherSpousesConsent]

def Transaction.wholeCommitment (t : Transaction) : Guard := .all [
  t.scope wholeCommitmentSource,
  .check "Geprüft wird die Verpflichtung zu einer Verfügung" (match t.stage with | .undertaking => true | _ => false),
  fact wholeCommitmentSource "Gegenstand der Verpflichtung ist rechtlich das Gesamtgut im Ganzen" t.wholePoolAffected]

def Transaction.wholePerformance (t : Transaction) : Guard :=
  match t.stage with
  | .performance p _ => .all [t.scope wholeFulfillmentSource,
    t.priorWithoutConsent p .entirePool wholeFulfillmentSource,
    fact wholeFulfillmentSource "Die konkrete Erfüllung betrifft dieses Verpflichtungsgeschäft über das Gesamtgut im Ganzen"
      t.wholePoolAffected]
  | _ => .bottom

def Transaction.assetCommitment (t : Transaction) (source : String) (land : Bool) : Guard := .all [
  t.scope source,
  .check "Geprüft wird die Verpflichtung zur Verfügung über den besonders geschützten Gegenstand"
    (match t.stage with | .undertaking => true | _ => false),
  t.protectedAsset.covered t.management.community t.target source land]

def Transaction.assetDisposition (t : Transaction) (source : String) (land : Bool) : Guard := .all [
  t.scope source,
  (match t.stage with
   | .disposition => .top
   | .performance _ evidence => fact source "Die konkrete Erfüllung umfasst die Verfügung über den bezeichneten Gegenstand" evidence
   | _ => .bottom),
  t.protectedAsset.covered t.management.community t.target source land]

def Transaction.giftInThisStage (t : Transaction) (source : String) : Guard :=
  match t.gift with
  | .described gift =>
    if gift.asset.asset.id != t.target then gap source "Die beurteilte Schenkung betrifft den Gegenstand dieses Geschäfts"
    else .all [t.scope source,Classification.inSamePool gift.asset t.management.community,
      fact source "Der Vorgang ist in dieser Phase rechtlich als Schenkung aus dem Gesamtgut erfasst"
        gift.qualifiesAsGiftFromPoolForThisStage]
  | .excludesGiftFromPool .yes => .bottom
  | .excludesGiftFromPool .disputed | .disputed => fact source "Einordnung als Schenkung aus dem Gesamtgut ist streitig" .disputed
  | _ => gap source "Schenkung aus dem Gesamtgut ist für den konkreten Vorgang geprüft"

def Transaction.giftException (t : Transaction) : Guard :=
  match t.gift with
  | .described gift => .all [t.giftInThisStage giftExceptionSource,.any [
      fact giftExceptionSource "Die Schenkung entspricht einer sittlichen Pflicht" gift.fulfillsMoralDuty,
      fact giftExceptionSource "Die Schenkung entspricht einer auf den Anstand zu nehmenden Rücksicht" gift.fulfillsConsiderationOfDecency]]
  | .excludesGiftFromPool .yes => .bottom
  | .disputed | .excludesGiftFromPool .disputed => fact giftExceptionSource "Voraussetzungen der Ausnahme sind streitig" .disputed
  | _ => gap giftExceptionSource "Sittliche Pflicht oder auf den Anstand zu nehmende Rücksicht sind für diese Schenkung geprüft"

def Transaction.giftConsent (t : Transaction) : Guard :=
  .all [t.giftInThisStage giftDispositionSource,.deny t.giftException]

def Transaction.giftPerformance (t : Transaction) (wantsPool : Bool) : Guard :=
  let source := if wantsPool then giftPromiseSource else otherPromiseSource
  match t.stage with
  | .performance p _ => .all [
    t.giftInThisStage source,.deny t.giftException,
    t.priorWithoutConsent p (if wantsPool then .giftOfPoolAsset else .giftNotAboutPool) source]
  | _ => .bottom

def Transaction.forCourt (t : Transaction) : Guard :=
  .any [t.wholeCommitment,t.wholePerformance,
    t.assetCommitment plotCommitmentSource true,t.assetDisposition plotDispositionSource true,
    t.assetCommitment shipSource false,t.assetDisposition shipSource false]

def Transaction.requiresConsent (t : Transaction) : Guard :=
  .any [t.forCourt,t.giftConsent,t.giftPerformance true,t.giftPerformance false]

structure PriorAssent where
  marriage : Key
  transaction : String
  author : String
  received : Event
  effectiveBeforeActionInThisScope : Evidence := .unknown
  deriving Repr

def PriorAssent.covers (a : PriorAssent) (t : Transaction) (source : String) : Guard := .all [
  .check "Einwilligung betrifft genau dieses Geschäft und stammt vom anderen Ehegatten"
    (a.marriage == t.management.community.marriage && a.transaction == t.id && a.author == t.management.other),
  a.received.byCutoff source "Der rechtliche Zugang der konkret bezeichneten Einwilligung ist festgestellt"
    t.management.community.reviewedAt,
  fact source "Diese Einwilligung lag im maßgeblichen Umfang vor der Vornahme des Geschäfts wirksam vor"
    a.effectiveBeforeActionInThisScope]

def Transaction.clearOfConsentLimits (t : Transaction) (assent : Option PriorAssent) : Guard := .all [
  t.scope wholeCommitmentSource,
  .any [.deny t.requiresConsent,
    match assent with
    | some p => p.covers t wholeCommitmentSource
    | none => gap wholeCommitmentSource "Erforderliche vorherige Einwilligung oder sonstige rechtliche Rechtfertigung ist festgestellt"]]

def Transaction.rules (t : Transaction) : List (Branch String) :=
  let label := t.management.community.marriage.marriage ++ " / " ++ t.id ++ " / " ++ t.target
  let onlyIf (id source text : String) (g : Guard) :=
    emit id label text [source] g (some t.management.community.reviewedAt)
  [onlyIf "verpflichtung-ueber-gesamtgut-im-ganzen-bedarf-einwilligung" wholeCommitmentSource
    "Die Verpflichtung zur Verfügung über das Gesamtgut im Ganzen erfordert Einwilligung." t.wholeCommitment,
   onlyIf "erfuellung-der-verpflichtung-ueber-gesamtgut-bedarf-einwilligung" wholeFulfillmentSource
    "Die Erfüllung der ohne Zustimmung eingegangenen Verpflichtung über das Gesamtgut im Ganzen erfordert Einwilligung." t.wholePerformance,
   onlyIf "gesamtgutsgrundstueck-verfuegung-nur-mit-einwilligung" plotDispositionSource
    "Die Verfügung über das zugeordnete Grundstück des Gesamtguts erfordert Einwilligung." (t.assetDisposition plotDispositionSource true),
   onlyIf "gesamtgutsgrundstueck-verpflichtung-nur-mit-einwilligung" plotCommitmentSource
    "Die Verpflichtung zur Verfügung über dieses Grundstück erfordert Einwilligung." (t.assetCommitment plotCommitmentSource true),
   onlyIf "gesamtgut-eingetragenes-schiff-oder-bauwerk-nur-mit-einwilligung" shipSource
    "Verfügung und darauf bezogene Verpflichtung über das bezeichnete eingetragene Schiff oder Schiffsbauwerk erfordern entsprechend Einwilligung."
    (.any [t.assetCommitment shipSource false,t.assetDisposition shipSource false]),
   onlyIf "schenkung-aus-gesamtgut-bedarf-einwilligung" giftDispositionSource
    "Die Schenkung aus dem Gesamtgut erfordert im konkret erfassten Umfang Einwilligung." t.giftConsent,
   onlyIf "erfuellung-des-gesamtgutsversprechens-bedarf-einwilligung" giftPromiseSource
    "Die Erfüllung des ohne Zustimmung abgegebenen Versprechens durch Schenkung aus dem Gesamtgut erfordert Einwilligung." (t.giftPerformance true),
   onlyIf "erfuellung-fremdbezogenen-schenkungsversprechens-aus-gesamtgut" otherPromiseSource
    "Die Erfüllung des anderen Schenkungsversprechens aus dem Gesamtgut erfordert entsprechend Einwilligung." (t.giftPerformance false),
   onlyIf "sittlich-oder-nach-anstand-gebotene-schenkung-ausgenommen" giftExceptionSource
    "Die Pflicht- oder Anstandsschenkung ist von dem bezeichneten gesetzlichen Schenkungserfordernis ausgenommen." t.giftException]

structure CourtMotion where
  marriage : Key
  transaction : String
  applicant : String
  protectedSpouse : String
  court : String
  motion : String
  filed : Event
  familyCourtCompetentForMotion : Evidence := .unknown
  procedurallyAssignedToExactTransaction : Evidence := .unknown
  necessaryForProperManagement : Evidence := .unknown
  refusedWithoutGoodReason : Evidence := .unknown
  prevented : Prevention := .unknown
  dangerFromDelay : Evidence := .unknown
  deriving Repr

def CourtMotion.available (m : CourtMotion) (t : Transaction) : Guard := .all [
  t.forCourt,
  .check "Antrag, Gericht, Ehegatten und Gesuch sind genau dem zustimmungsbedürftigen Geschäft zugeordnet"
    (m.marriage == t.management.community.marriage && m.transaction == t.id &&
      m.applicant == t.management.manager && m.protectedSpouse == t.management.other &&
      !m.court.isEmpty && !m.motion.isEmpty),
  m.filed.byCutoff courtSubstitutionSource "Das Familiengericht ist durch den bezeichneten Antrag befasst"
    t.management.community.reviewedAt,
  fact courtSubstitutionSource "Dieses Gericht ist für den konkreten Ersetzungsantrag zuständiges Familiengericht"
    m.familyCourtCompetentForMotion,
  fact courtSubstitutionSource "Der Familiengerichtsantrag erfasst gerade dieses Geschäft" m.procedurallyAssignedToExactTransaction,
  fact courtSubstitutionSource "Dieses Geschäft ist zur ordnungsmäßigen Verwaltung dieses Gesamtguts erforderlich" m.necessaryForProperManagement,
  .any [fact courtSubstitutionSource "Die konkrete Zustimmung ist ohne ausreichenden Grund verweigert"
      m.refusedWithoutGoodReason,
    .all [fact courtSubstitutionSource "Krankheit oder Abwesenheit hindert den anderen Ehegatten an der Erklärung"
        m.prevented.qualifies,
      fact courtSubstitutionSource "Der Aufschub dieses Geschäfts ist gefährlich" m.dangerFromDelay]]]

def CourtMotion.rule (m : CourtMotion) (t : Transaction) : Branch String :=
  emit "familiengericht-kann-einwilligung-fuer-gesamtgut-ersetzen" (m.motion ++ " / " ++ t.id)
    "Das Familiengericht kann die konkret erforderliche Zustimmung im Anwendungsbereich der §§ 1423 und 1424 auf Antrag ersetzen."
    [courtSubstitutionSource] (m.available t) m.filed.time

end GermanLegalLean.BGB.CommunitySoleManagement
