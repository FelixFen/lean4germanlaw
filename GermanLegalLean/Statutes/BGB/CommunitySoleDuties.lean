import GermanLegalLean.Statutes.BGB.CommunitySoleApproval
import GermanLegalLean.Statutes.BGB.AdultCareDutiesAndWishes

namespace GermanLegalLean.BGB.CommunitySoleDuties

open FamilySupport CommunityAssetHoldings CommunitySoleManagement CommunitySoleApproval
open KinshipAndParentage (Event)
open AdultCareDutiesAndWishes (Matter)

abbrev enrichmentSource := "bgb.1434.1.restitution-from-the-enriched-community-pool"
abbrev properSource := "bgb.1435.1.proper-management-of-community-pool"
abbrev reportSource := "bgb.1435.2.inform-other-spouse-about-administration"
abbrev informationSource := "bgb.1435.2.provide-management-information-on-request"
abbrev culpableLossSource := "bgb.1435.3.restore-pool-for-culpably-caused-loss"
abbrev unauthorizedLossSource := "bgb.1435.3.restore-pool-for-loss-caused-by-unauthorized-transaction"
abbrev guardianshipSource := "bgb.1436.1.carer-represents-manager-within-assigned-scope"
abbrev spouseCarerSource := "bgb.1436.2.same-duty-when-other-spouse-is-appointed"

inductive ConsentBasis where
  | managerTransaction (transaction : Transaction) (prior : PriorConsent) (noLaterApprovalEffective : Evidence)
  | otherSpousesTransaction (requiresManagersConsent : Evidence) (priorManagerConsent : Evidence)
      (noLaterApprovalEffective : Evidence)
  | unknown | disputed
  deriving Repr

structure UnapprovedTransaction where
  management : SoleManagement
  id : String
  actor : String
  occurred : Event
  caseReview : Tick
  basis : ConsentBasis
  actuallyUndertaken : Evidence := .unknown
  deriving Repr

def UnapprovedTransaction.atUndertaking (t : UnapprovedTransaction) (source : String) : Guard :=
  let c := t.management.community
  .all [t.management.authority source,
    .check "Rechtsgeschäft, Ehegatte und Bewertungszeit sind bestimmt"
      (!t.id.isEmpty && c.marriage.contains t.actor && c.reviewedAt ≤ t.caseReview &&
        t.caseReview ≤ c.agreement.contract.asOf),
    t.occurred.byCutoff source "Das konkret bezeichnete Rechtsgeschäft wurde vorgenommen" c.reviewedAt,
    (match t.occurred.time with
    | some atTime => .check "Die Verwaltungslage wurde zum Zeitpunkt der Vornahme geprüft" (atTime == c.reviewedAt)
    | none => gap source "Die Vornahme des konkret bezeichneten Geschäfts ist zeitlich eingeordnet"),
    fact source "Gerade der bezeichnete Ehegatte hat dieses Rechtsgeschäft vorgenommen" t.actuallyUndertaken,
    match t.basis with
    | .managerTransaction transaction prior _ =>
      if t.actor != t.management.manager || transaction.id != t.id ||
          transaction.management.manager != t.actor ||
          transaction.management.community.marriage != c.marriage ||
          transaction.management.community.agreement.contract.id != c.agreement.contract.id ||
          transaction.management.community.reviewedAt != c.reviewedAt then
        gap source "Prüfung der Zustimmungspflicht und tatsächliches Geschäft sind demselben zuständigen Ehegatten zugeordnet"
      else .all [transaction.requiresConsent,.deny (prior.present transaction source)]
    | .otherSpousesTransaction required prior _ =>
      if t.actor != t.management.other then
        gap source "Die Prüfung der Zustimmung des Verwalters gehört zum Geschäft des anderen Ehegatten"
      else .all [
        fact source "Dieses Geschäft des anderen Ehegatten erfordert die Zustimmung des Verwalters" required,
        .deny (fact source "Die erforderliche Einwilligung des Verwalters in genau dieses Geschäft lag bei Vornahme vor" prior)]
    | .unknown => gap source "Erforderlichkeit und Vorliegen der Zustimmung zum konkreten Rechtsgeschäft sind geprüft"
    | .disputed => fact source "Die Zustimmungslage zum exakt bezeichneten Geschäft ist streitig" .disputed]

def UnapprovedTransaction.withoutLaterApproval (t : UnapprovedTransaction) (source : String) : Guard :=
  let evidence := match t.basis with
    | .managerTransaction _ _ later | .otherSpousesTransaction _ _ later => later
    | .unknown => .unknown
    | .disputed => .disputed
  fact source "Bis zur Bewertung liegt keine rechtlich wirksame spätere Genehmigung für dieses Geschäft vor" evidence

def UnapprovedTransaction.qualified (t : UnapprovedTransaction) (source : String) : Guard :=
  .all [t.atUndertaking source,t.withoutLaterApproval source]

inductive EnrichmentReview where
  | returnAsset (asset : String) (ordinaryRulesRequireReturn : Evidence)
  | compensateValue (cents : Nat) (amountDueUnderOrdinaryRules : Evidence)
  | noRestitution (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure PoolGain where
  transaction : UnapprovedTransaction
  recipient : String
  asset : String
  received : Event
  gainedPreciselyThisThroughTransaction : Evidence := .unknown
  receivedForSamePool : Evidence := .unknown
  restitution : EnrichmentReview := .unknown
  deriving Repr

def PoolGain.basis (r : PoolGain) : Guard :=
  let source := enrichmentSource
  .all [r.transaction.qualified source,
    .check "Bereicherungsgegenstand und an der Rückgabe interessierte Person sind bestimmt"
      (!r.asset.isEmpty && !r.recipient.isEmpty),
    r.received.byCutoff source "Der bezeichnete Vermögensvorteil gelangte in den zugeordneten Vermögensbereich"
      r.transaction.caseReview,
    (match r.transaction.occurred.time,r.received.time with
    | some action,some receipt => .check "Der durch das Geschäft veranlasste Vorteil trat beim oder nach dem Geschäft ein" (action ≤ receipt)
    | _,_ => gap source "Vornahme und dadurch erlangter Vermögensvorteil sind zeitlich zugeordnet"),
    fact source "Gerade das bezeichnete Rechtsgeschäft führte zu diesem erlangten Vorteil"
      r.gainedPreciselyThisThroughTransaction,
    fact source "Die Bereicherung trat in genau diesem Gesamtgut ein" r.receivedForSamePool]

def EnrichmentReview.assessed (review : EnrichmentReview) (subject source : String) : Guard :=
  match review with
  | .returnAsset asset assessed =>
    if asset == subject then fact source "Die rechtlich zugeordnete Herausgabe in Natur ist nach den §§ 812 ff. geschuldet" assessed
    else gap source "Die bereicherungsrechtliche Prüfung betrifft den hier erlangten Gegenstand"
  | .compensateValue cents assessed => .all [.check "Ein positiver Bereicherungswertersatz ist beziffert" (0 < cents),
    fact source "Der bezifferte Wertersatz ist nach den §§ 812 ff. für diesen Vorgang geschuldet" assessed]
  | .noRestitution .yes => .bottom
  | .noRestitution .disputed | .disputed => fact source "Rechtsgrund oder Umfang der bereicherungsrechtlichen Rückgabe ist streitig" .disputed
  | _ => gap source "Ob und in welchem Umfang nach den §§ 812 ff. Herausgabe oder Wertersatz geschuldet ist, wurde geprüft"

def EnrichmentReview.outcome (review : EnrichmentReview) : String :=
  match review with
  | .returnAsset asset _ => "Der nach Bereicherungsrecht herauszugebende Gegenstand „" ++ asset ++ "“ ist aus dem Gesamtgut herauszugeben."
  | .compensateValue cents _ => s!"Der nach Bereicherungsrecht geschuldete Wertersatz von {cents} Cent ist aus dem Gesamtgut zu leisten."
  | _ => "Eine geschuldete Herausgabe nach den Regeln der ungerechtfertigten Bereicherung erfolgt aus diesem Gesamtgut."

def PoolGain.restoration (r : PoolGain) : Guard := .all [r.basis,r.restitution.assessed r.asset enrichmentSource]

def PoolGain.rules (r : PoolGain) : List (Branch String) :=
  let label := r.transaction.id ++ " / " ++ r.asset ++ " / " ++ r.recipient
  let outcome := r.restitution.outcome
  [emit "zustimmungsbeduerftiges-geschaeft-bereichert-gesamtgut" label
    "Die auf dieses Geschäft zurückgehende Gesamtgutsbereicherung ist am Maßstab der ungerechtfertigten Bereicherung zu prüfen."
    [enrichmentSource] r.basis r.received.time,
   emit "bereicherung-aus-gesamtgut-herauszugeben" label outcome
    [enrichmentSource] r.restoration (some r.transaction.caseReview)]

inductive AddresseeAtDemand where
  | manager (managementAtReceipt : SoleManagement)
  | priorArrangement (demandHasLegalEffectAfterChangeOfManagement : Evidence)
  | unknown | disputed
  deriving Repr

structure InformationDemand where
  id : String
  marriageContract : String
  requester : String
  addressedTo : String
  received : Event
  addresseeAtReceipt : AddresseeAtDemand
  seeksStatusOfThisAdministration : Evidence := .unknown
  stillOperativeInThisReview : Evidence := .unknown
  deriving Repr

def InformationDemand.authorityAtReceipt (d : InformationDemand) (m : SoleManagement) : Guard :=
  let source := informationSource
  match d.addresseeAtReceipt with
  | .manager past =>
    if past.community.marriage == m.community.marriage &&
        past.community.agreement.contract.id == m.community.agreement.contract.id &&
        past.community.agreement.begins.time == m.community.agreement.begins.time &&
        d.received.time == some past.community.reviewedAt && past.manager == d.addressedTo then
      past.authority source
    else gap source "Verwalterstellung des Adressaten ist zum Zeitpunkt dieses Auskunftsverlangens zugeordnet"
  | .priorArrangement effect =>
    fact source "Das frühere Verlangen ist nach der für diesen Verwaltungswechsel maßgeblichen Prüfung weiterhin rechtlich einschlägig" effect
  | .unknown => gap source "Verwaltungsrolle des Adressaten bei Zugang des Auskunftsverlangens ist geklärt"
  | .disputed => fact source "Verwaltungsrolle des Adressaten bei Zugang des Auskunftsverlangens ist streitig" .disputed

def InformationDemand.makesDuty (d : InformationDemand) (m : SoleManagement) : Guard := .all [
  .check "Bezeichnetes Verlangen betrifft diesen Verwalter, den anderen Ehegatten und die konkrete Gütergemeinschaft"
    (!d.id.isEmpty && d.marriageContract == m.community.agreement.contract.id &&
      d.requester == m.other && d.addressedTo == m.manager),
  d.received.byCutoff informationSource "Das Verlangen nach Auskunft ist im konkreten Prüfzeitraum wirksam zugegangen"
    m.community.reviewedAt,
  (match d.received.time,m.community.agreement.begins.time with
  | some receipt,some began => .check "Das Verlangen wurde während dieser Gütergemeinschaft empfangen" (began ≤ receipt)
  | _,_ => gap informationSource "Zugang des Verlangens und Beginn der zugeordneten Verwaltung sind zeitlich eingeordnet"),
  d.authorityAtReceipt m,
  fact informationSource "Das Verlangen betrifft den Stand gerade dieser Verwaltung" d.seeksStatusOfThisAdministration,
  fact informationSource "Das Verlangen wirkt für die bezeichnete Verwaltungsfrage bis zur Prüfung fort" d.stillOperativeInThisReview]

inductive DemandFile where
  | request (demand : InformationDemand)
  | noRequest (reviewed : Evidence)
  | unknown | disputed
  deriving Repr

structure DutiesReview where
  management : SoleManagement
  informationRequest : DemandFile
  deriving Repr

def DutiesReview.mustAnswer (r : DutiesReview) : Guard := .all [
  r.management.authority informationSource,
  match r.informationRequest with
  | .request request => request.makesDuty r.management
  | .noRequest .yes => .bottom
  | .noRequest .disputed | .disputed => fact informationSource "Das maßgebliche Auskunftsverlangen ist streitig" .disputed
  | _ => gap informationSource "Das Vorliegen eines Auskunftsverlangens zum Stand der Verwaltung ist geprüft"]

def DutiesReview.rules (r : DutiesReview) : List (Branch String) :=
  let c := r.management.community
  let label := c.marriage.marriage ++ " / " ++ r.management.manager
  let time := some c.reviewedAt
  [emit "gesamtgut-ist-ordnungsgemaess-zu-verwalten" label
    "Der zuständige Ehegatte ist verpflichtet, das bezeichnete Gesamtgut ordnungsmäßig zu verwalten."
    [properSource] (r.management.authority properSource) time,
   emit "verwalter-hat-anderen-ehegatten-zu-unterrichten" label
    "Der Verwalter ist verpflichtet, den anderen Ehegatten über die Verwaltung des Gesamtguts zu unterrichten."
    [reportSource] (r.management.authority reportSource) time,
   emit "verwalter-muss-auf-verlangen-ueber-stand-auskunft-erteilen" label
    "Der Verwalter muss dem anderen Ehegatten auf das festgestellte Verlangen über den Stand dieser Verwaltung Auskunft erteilen."
    [informationSource] r.mustAnswer time]

structure PoolValue where
  agreement : String
  valuationSubject : String
  atTime : Tick
  netCents : Int
  statedAndVerified : Evidence := .unknown
  deriving Repr

inductive LossMeasure where
  | entirePool (completeNetValuation : Evidence)
  | localized (additionalConsiderationCents : Nat) (allOtherEffectsAccountedFor : Evidence)
  | isolatedGrossValuation | unknown | disputed
  deriving Repr

def LossMeasure.determined (m : LossMeasure) (source : String) : Guard :=
  match m with
  | .entirePool complete =>
    fact source "Der Vergleich erfasst jeweils den vollständigen Nettovermögensbestand des Gesamtguts" complete
  | .localized credits complete =>
    fact source s!"Neben dem Teilbestand sind alle dem Gesamtgut aus dem Vorgang zuzurechnenden Auswirkungen berücksichtigt, darunter zusätzliche Gegenwerte in Höhe von {credits} Cent"
      complete
  | .isolatedGrossValuation => gap source "Vom isolierten Sachwert wurde der Verlust des Gesamtguts unter Berücksichtigung der Gegenwerte ermittelt"
  | .unknown => gap source "Grundlage und Umfang der Nettoverlustermittlung sind bestimmt"
  | .disputed => fact source "Grundlage oder Umfang der Nettoverlustermittlung sind streitig" .disputed

def LossMeasure.offset (m : LossMeasure) : Nat :=
  match m with | .localized credits _ => credits | _ => 0

inductive LossTransaction where
  | causedByAct (transaction : UnapprovedTransaction)
  | notCausedByAnyTransaction (established : Evidence)
  | unknown | disputed
  deriving Repr

structure LossReview where
  management : SoleManagement
  action : String
  appraisalSubject : String
  before : PoolValue
  after : PoolValue
  caseReview : Tick
  measure : LossMeasure
  valuationsComparable : Evidence := .unknown
  decreaseActuallyCausedByAction : Evidence := .unknown
  managerCulpableForLoss : Evidence := .unknown
  legalTransaction : LossTransaction := .unknown
  anyLaterApprovalLeavesSpecialRedressIntact : Evidence := .unknown
  deriving Repr

def LossReview.decrease (r : LossReview) : Nat :=
  (r.before.netCents - r.after.netCents - (r.measure.offset : Int)).toNat

def LossReview.loss (r : LossReview) (source : String) : Guard :=
  let c := r.management.community
  .all [r.management.authority source,
    .check "Beide Vermögenswerte betreffen denselben Gegenstand in demselben Gesamtgut"
      (!r.action.isEmpty && !r.appraisalSubject.isEmpty &&
        r.before.agreement == c.agreement.contract.id && r.after.agreement == c.agreement.contract.id &&
        r.before.valuationSubject == r.appraisalSubject && r.after.valuationSubject == r.appraisalSubject),
    .check "Vorherige Bewertung, Verhalten des Verwalters, nachfolgende Bewertung und Prüfzeit sind in dieser Reihenfolge"
      (r.before.atTime < c.reviewedAt && c.reviewedAt ≤ r.after.atTime &&
        r.after.atTime ≤ r.caseReview && r.caseReview ≤ c.agreement.contract.asOf),
    fact source "Die beiden maßgeblichen Nettovermögenswerte sind nachgewiesen" r.before.statedAndVerified,
    fact source "Die nachfolgende Bewertung ist nachgewiesen" r.after.statedAndVerified,
    fact source "Die Nettovermögenswerte wurden nach einem für diesen Vergleich geeigneten Maßstab bestimmt" r.valuationsComparable,
    r.measure.determined source,
    .check "Die gepaarte Bewertung ergibt eine positive Vermögensminderung" (0 < r.decrease),
    fact source "Gerade das bezeichnete Tun oder Unterlassen des Verwalters verursachte diese Vermögensminderung"
      r.decreaseActuallyCausedByAction]

def LossReview.culpable (r : LossReview) : Guard := .all [r.loss culpableLossSource,
  fact culpableLossSource "Der Verwalter verschuldet den konkret verursachten Verlust" r.managerCulpableForLoss]

def LossReview.redressPersists (r : LossReview) (t : UnapprovedTransaction) : Guard :=
  let source := unauthorizedLossSource
  .any [t.withoutLaterApproval source,
    fact source "Die rechtliche Wirkung einer etwaigen späteren Genehmigung lässt diese konkrete Innenersatzpflicht bestehen"
      r.anyLaterApprovalLeavesSpecialRedressIntact]

def LossReview.unauthorized (r : LossReview) : Guard :=
  let source := unauthorizedLossSource
  let c := r.management.community
  .all [r.loss source,
    match r.legalTransaction with
    | .causedByAct t =>
      if t.id == r.action && t.actor == r.management.manager &&
          t.management.community.agreement.contract.id == c.agreement.contract.id &&
          t.management.community.marriage == c.marriage && t.management.community.reviewedAt == c.reviewedAt &&
          t.caseReview == r.caseReview then .all [t.atUndertaking source,r.redressPersists t]
      else gap source "Das ohne erforderliche Zustimmung vorgenommene Geschäft ist genau der festgestellte Verlustvorgang"
    | .notCausedByAnyTransaction .yes => .bottom
    | .notCausedByAnyTransaction .disputed | .disputed => fact source "Der Verlustgrund durch ein zustimmungsbedürftiges Geschäft ist streitig" .disputed
    | _ => gap source "Es ist geprüft, ob der Verlust auf einem Rechtsgeschäft ohne die erforderliche Zustimmung beruht"]

def LossReview.rule (r : LossReview) : Branch String :=
  let supported := Guard.any [r.culpable,r.unauthorized]
  emit "verwalter-muss-verlust-zum-gesamtgut-ersetzen"
    (r.action ++ " / " ++ r.appraisalSubject ++ " / " ++ r.management.manager)
    (if supported.established then s!"Der Verwalter muss den festgestellten Verlust von {r.decrease} Cent zum Gesamtgut ersetzen."
      else "Die Pflicht zum Ersatz eines festgestellten Nettoverlusts zum Gesamtgut hängt von den bezeichneten Voraussetzungen ab.")
    [culpableLossSource,unauthorizedLossSource] supported (some r.caseReview)

structure CarerRepresentation where
  management : SoleManagement
  matter : Matter
  agreement : String
  isRightOrDutyFromThisManagement : Evidence := .unknown
  deriving Repr

def CarerRepresentation.applies (a : CarerRepresentation) : Guard :=
  let source := guardianshipSource
  let c := a.management.community
  .all [a.management.authority source,
    .check "Die Bestellung betrifft den verwaltenden Ehegatten, diese Gütergemeinschaft und den Prüfzeitpunkt"
      (a.matter.context.person == a.management.manager && a.agreement == c.agreement.contract.id &&
        a.matter.context.asOf == c.reviewedAt && a.matter.office.order.holder != a.matter.context.person),
    a.matter.covered source,
    fact source "Die bezeichneten Rechte oder Pflichten ergeben sich aus der Verwaltung gerade dieses Gesamtguts"
      a.isRightOrDutyFromThisManagement]

def CarerRepresentation.rules (a : CarerRepresentation) : List (Branch String) :=
  let appointed := a.matter.office.order.holder
  let label := a.matter.context.docket ++ " / " ++ a.matter.question ++ " / " ++ appointed
  let time := some a.management.community.reviewedAt
  [emit "betreuer-hat-gesamtgutsverwalter-im-aufgabenkreis-zu-vertreten" label
    "Der wirksam bestellte Betreuer hat den Ehegatten in den zugewiesenen Rechten und Pflichten aus der Gesamtgutsverwaltung zu vertreten."
    [guardianshipSource] a.applies time,
   emit "vertretungspflicht-gilt-auch-fuer-den-anderen-ehegatten-als-betreuer" label
    "Die Pflicht zur Vertretung in der Gesamtgutsverwaltung gilt auch, wenn der andere Ehegatte zum Betreuer bestellt ist."
    [spouseCarerSource] (.all [a.applies,.check "Der andere Ehegatte ist genau der bestellte Betreuer" (appointed == a.management.other)]) time]

end GermanLegalLean.BGB.CommunitySoleDuties
