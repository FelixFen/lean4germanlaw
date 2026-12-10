import GermanLegalLean.Statutes.BGB.CommunityJointBusiness
import GermanLegalLean.Statutes.BGB.CommunityDebtLiability

namespace GermanLegalLean.BGB.CommunityJointLiability

open FamilySupport CommunityAssetHoldings CommunityJointManagement
open CommunityJointBusiness (BusinessReview)
open CommunitySoleExceptionalPowers (BusinessAction)
open CommunityDebtLiability (SuccessionKind AssetConnection)
open KinshipAndParentage (Event)

abbrev poolSource := "bgb.1459.1.1.creditor-may-recover-from-communally-administered-pool"
abbrev personalSource := "bgb.1459.2.1.both-spouses-personally-liable-as-joint-debtors"
abbrev dischargeSource := "bgb.1459.2.2.personal-liability-of-other-spouse-ends-with-community"
abbrev transactionSource := "bgb.1460.1.1.pool-liability-for-transaction-requires-consent-or-independent-effect"
abbrev consentSource := "bgb.1460.1.1.other-spouses-consent-to-transaction"
abbrev independentSource := "bgb.1460.1.1.transaction-effective-for-pool-without-other-spouses-consent"
abbrev costsSource := "bgb.1460.2.1.pool-liable-for-costs-despite-nonbinding-judgment"
abbrev estateSource := "bgb.1461.1.no-pool-liability-for-estate-acquired-as-reserved-or-separate-property"
abbrev legacySource := "bgb.1461.1.no-pool-liability-for-legacy-acquired-as-reserved-or-separate-property"
abbrev assetSource := "bgb.1462.1.no-pool-liability-for-private-right-or-possession"
abbrev enterpriseSource := "bgb.1462.2.exception-for-authorized-independently-operated-business"
abbrev chargesSource := "bgb.1462.2.exception-for-special-property-charges-usually-paid-from-income"

structure Debt where
  management : JointManagement
  id : String
  debtor : String
  creditor : String
  claimAgainstThisSpouse : Evidence := .unknown
  deriving Repr

def Debt.baseline (d : Debt) (source : String) : Guard := .all [
  d.management.authority source,
  .check "Bezeichnete Verbindlichkeit, Gläubiger und schuldender Ehegatte sind bestimmt"
    (!d.id.isEmpty && !d.creditor.isEmpty && d.creditor != d.debtor &&
      d.management.community.marriage.contains d.debtor),
  fact source "Genau dieser Ehegatte schuldet dem bezeichneten Gläubiger die konkrete Verbindlichkeit" d.claimAgainstThisSpouse]

def Debt.occurred (d : Debt) (origin : Event) (source : String) : Guard :=
  origin.byCutoff source "Der konkrete Entstehungsgrund der Verbindlichkeit ist zeitlich festgestellt" d.management.community.reviewedAt

def Debt.during (d : Debt) (origin : Event) (source : String) : Guard := .all [
  d.occurred origin source,
  match d.management.community.agreement.begins.time,origin.time with
  | some began,some happened => .check "Entstehungsgrund liegt in der bezeichneten Gütergemeinschaft" (began ≤ happened)
  | _,_ => gap source "Beginn der konkret bezeichneten Gütergemeinschaft und Entstehungsgrund sind zugeordnet"]

inductive HistoricalManagement where
  | jointlyAdministered (atOrigin : JointManagement)
  | followedAChange (continuingEffectOfThisRuleAfterChange : Evidence)
  | unknown | disputed
  deriving Repr

def HistoricalManagement.applies (h : HistoricalManagement) (d : Debt) (origin : Event) (source : String) : Guard :=
  match h with
  | .jointlyAdministered atOrigin =>
    let authority := d.management.authorityAt origin atOrigin source
    if authority.established false then
      gap source "Die Verbindlichkeit ist für den Übergang zwischen den Verwaltungsarten rechtlich eingeordnet"
    else authority
  | .followedAChange .yes =>
    fact source "Die Vorschrift erfasst die konkrete Verbindlichkeit auch nach dem festgestellten Wechsel der Verwaltung" .yes
  | .followedAChange .disputed | .disputed => fact source "Die maßgebliche historische Verwaltungslage ist streitig" .disputed
  | .followedAChange _ => gap source "Die für diese Schuld anwendbaren Vorschriften nach einem Wechsel der Verwaltungsart sind bestimmt"
  | .unknown => gap source "Die Verwaltungslage beim Entstehungsgrund der Verbindlichkeit ist geprüft"

def Debt.privateClassification (d : Debt) (asset : String) (origin : Event) (f : Classification)
    (source : String) (assessment : Guard) : Guard :=
  let c := d.management.community
  if f.asset.id != asset || f.asset.spouse != d.debtor || f.community.marriage != c.marriage ||
      f.community.agreement.contract.id != c.agreement.contract.id ||
      f.community.agreement.begins.time != c.agreement.begins.time || origin.time != some f.community.reviewedAt then
    gap source "Gegenstand, Ehegatte, Gesamtgut und maßgeblicher Zeitpunkt der Vermögenszuordnung stimmen überein"
  else assessment

structure TransactionDebt where
  act : String
  actor : String
  other : String
  undertaken : Event
  historical : HistoricalManagement
  preciselyCausedThisDebt : Evidence := .unknown
  otherSpouseApprovedThisTransaction : Evidence := .unknown
  legallyEffectiveForPoolWithoutApproval : Evidence := .unknown
  deriving Repr

def TransactionDebt.fits (t : TransactionDebt) (d : Debt) : Guard := .all [
  .check "Rechtsgeschäft und die beiden getrennten Ehegattenrollen sind bestimmt"
    (!t.act.isEmpty && t.actor == d.debtor && d.management.community.marriage.contains t.other && t.actor != t.other),
  d.occurred t.undertaken transactionSource,
  fact transactionSource "Genau das Rechtsgeschäft dieses Ehegatten begründet die bezeichnete Verbindlichkeit"
    t.preciselyCausedThisDebt]

def TransactionDebt.scope (t : TransactionDebt) (d : Debt) (source : String) : Guard :=
  .all [t.fits d,d.during t.undertaken source,t.historical.applies d t.undertaken source]

def TransactionDebt.consent (t : TransactionDebt) (d : Debt) : Guard := .all [
  t.scope d consentSource,
  fact consentSource ("Für dieses Rechtsgeschäft liegt die wirksame Zustimmung des anderen Ehegatten " ++ t.other ++ " vor")
    t.otherSpouseApprovedThisTransaction]

def TransactionDebt.independentEffect (t : TransactionDebt) (d : Debt) : Guard := .all [
  t.scope d independentSource,
  fact independentSource "Das die Schuld begründende Rechtsgeschäft ist auch ohne Zustimmung des anderen Ehegatten für dieses Gesamtgut wirksam"
    t.legallyEffectiveForPoolWithoutApproval]

def TransactionDebt.predatesCommunity (t : TransactionDebt) (d : Debt) : Guard := .all [
  t.fits d,
  match d.management.community.agreement.begins.time,t.undertaken.time with
  | some began,some concluded => .check "Das schuldbegründende Rechtsgeschäft wurde vor Eintritt in genau diese Gütergemeinschaft vorgenommen"
      (concluded < began)
  | _,_ => gap poolSource "Rechtsgeschäft und Beginn der konkret bezeichneten Gütergemeinschaft sind zeitlich zugeordnet"]

def TransactionDebt.meetsLiabilityRequirement (t : TransactionDebt) (d : Debt) : Guard :=
  .any [t.consent d,t.independentEffect d]

def TransactionDebt.admitted (t : TransactionDebt) (d : Debt) : Guard :=
  .any [t.predatesCommunity d,t.meetsLiabilityRequirement d]

structure LitigationCost where
  docket : String
  arose : Event
  owedCostsFromThisSuit : Evidence := .unknown
  judgmentEffectiveForPool : Evidence := .unknown
  deriving Repr

def LitigationCost.fits (c : LitigationCost) (d : Debt) : Guard := .all [
  .check "Der zugeordnete Rechtsstreit ist bezeichnet" !c.docket.isEmpty,
  d.occurred c.arose costsSource,
  fact costsSource "Der geltend gemachte Betrag ist eine Kostenverbindlichkeit aus genau diesem Rechtsstreit" c.owedCostsFromThisSuit]

def LitigationCost.despiteJudgment (c : LitigationCost) (d : Debt) : Guard := .all [
  c.fits d,.deny (fact costsSource "Das Urteil wirkt dem Gesamtgut gegenüber" c.judgmentEffectiveForPool)]

structure SuccessionDebt where
  kind : SuccessionKind
  acquired : Event
  acquiredAsset : String
  historical : HistoricalManagement
  classification : Classification
  owedAsAConsequenceOfThisAcquisition : Evidence := .unknown
  qualificationConcernsExactSuccession : Evidence := .unknown
  deriving Repr

def SuccessionDebt.source (s : SuccessionDebt) : String :=
  match s.kind with | .estate => estateSource | .legacy => legacySource

def SuccessionDebt.fits (s : SuccessionDebt) (d : Debt) : Guard := .all [
  .check "Erworbene Erbschaft oder erworbenes Vermächtnis ist bestimmt" !s.acquiredAsset.isEmpty,
  d.occurred s.acquired s.source,
  fact s.source "Die konkrete Schuld entstand durch den Erwerb gerade dieser Erbschaft oder dieses Vermächtnisses"
    s.owedAsAConsequenceOfThisAcquisition]

def SuccessionDebt.excluded (s : SuccessionDebt) (d : Debt) : Guard :=
  let f := s.classification
  .all [s.fits d,d.during s.acquired s.source,s.historical.applies d s.acquired s.source,
    d.privateClassification s.acquiredAsset s.acquired f s.source
      (if f.asset.originAt f.community != s.acquired.time then
        gap s.source "Die Vermögenszuordnung betrifft den konkreten Erwerbszeitpunkt der erlangten Erbschaft oder des Vermächtnisses"
      else .all [
        fact s.source "Die Zuordnung ist gerade für diesen Erwerb aus der Erbschaft oder dem Vermächtnis geprüft"
          s.qualificationConcernsExactSuccession,
        .any [f.initiallyReserved,f.special]])]

inductive BusinessContext where
  | byCreditorAction (review : BusinessReview) (act : BusinessAction) (asset : String)
      (pertainsToThisBusiness relevantForThisDebt : Evidence)
  | separatelyReviewed (review : BusinessReview) (asset : String)
      (pertainsToThisBusiness permissionForThisCreditor : Evidence)
  | ruledOut (verified : Evidence)
  | unknown | disputed
  deriving Repr

structure AssetDebt where
  arose : Event
  asset : String
  historical : HistoricalManagement
  classification : Classification
  connection : AssetConnection
  business : BusinessContext
  usuallyPaidOutOfSpecialPropertyIncome : Evidence := .unknown
  deriving Repr

def AssetDebt.fits (a : AssetDebt) (d : Debt) : Guard := .all [
  .check "Das Recht beziehungsweise die in Besitz genommene Sache sind bezeichnet" !a.asset.isEmpty,
  d.occurred a.arose assetSource,
  match a.connection with
  | .right causal => fact assetSource "Die konkrete Verbindlichkeit entstand infolge des konkret bezeichneten Rechts" causal
  | .possessionOfThing causal => fact assetSource "Die konkrete Verbindlichkeit entstand infolge des Besitzes gerade dieser Sache" causal
  | .unknown => gap assetSource "Der gesetzliche Ursachenzusammenhang mit Recht oder Besitz an der Sache ist geprüft"
  | .disputed => fact assetSource "Der ursächliche Zusammenhang mit Recht oder Besitz ist streitig" .disputed]

def AssetDebt.privateGround (a : AssetDebt) (d : Debt) : Guard :=
  let f := a.classification
  .all [a.fits d,d.during a.arose assetSource,a.historical.applies d a.arose assetSource,
    d.privateClassification a.asset a.arose f assetSource
      (.all [f.asset.current f.community assetSource,.any [f.special,f.reserved]])]

def AssetDebt.businessFits (a : AssetDebt) (d : Debt) (r : BusinessReview) (asset : String)
    (pertains : Evidence) : Guard :=
  let e := r.enterprise
  let c := d.management.community
  let b := e.management.community
  if asset != a.asset || b.marriage != c.marriage ||
      b.agreement.contract.id != c.agreement.contract.id || b.agreement.begins.time != c.agreement.begins.time ||
      a.arose.time != some b.reviewedAt then
    gap enterpriseSource "Erwerbsgeschäft und konkret zugeordnetes Recht oder Sache sind für die Entstehung der Schuld in derselben Gütergemeinschaft zugeordnet"
  else .all [e.bound enterpriseSource,
    fact enterpriseSource "Recht oder Sache gehört zu diesem selbständig betriebenen Erwerbsgeschäft" pertains]

def AssetDebt.businessException (a : AssetDebt) (d : Debt) : Guard := .all [
  a.privateGround d,
  match a.business with
  | .byCreditorAction review act subject pertains relevant =>
    .all [a.businessFits d review subject pertains,
      if act.third == d.creditor then .all [
        fact enterpriseSource "Der nach §§ 1456 und 1412 geprüfte Vorgang ist genau dieser Verbindlichkeit gegenüber dem Gläubiger zugeordnet"
          relevant,
        review.dispenses act]
      else gap enterpriseSource "Die Beurteilung nach §§ 1456 und 1412 betrifft genau diesen Gläubiger"]
  | .separatelyReviewed review subject pertains consent => .all [a.businessFits d review subject pertains,
    .any [review.direct,review.knows],
    fact enterpriseSource "Für diese Verbindlichkeit ist der Betrieb mit rechtlich maßgeblicher Einwilligung des anderen Ehegatten belegt" consent]
  | .ruledOut .yes => .bottom
  | .ruledOut .disputed | .disputed => fact enterpriseSource "Die Zugehörigkeit zu einem berechtigten Erwerbsgeschäft ist streitig" .disputed
  | _ => gap enterpriseSource "Zugehörigkeit zu einem mit Einwilligung selbständig betriebenen Erwerbsgeschäft ist geprüft"]

def AssetDebt.chargesException (a : AssetDebt) (d : Debt) : Guard := .all [
  a.privateGround d,a.classification.examinedAs chargesSource false,
  fact chargesSource "Gerade diese Last des Sonderguts wird üblicherweise aus dessen Einkünften beglichen"
    a.usuallyPaidOutOfSpecialPropertyIncome]

def AssetDebt.excluded (a : AssetDebt) (d : Debt) : Guard := .all [
  a.privateGround d,.deny (.any [a.businessException d,a.chargesException d])]

inductive OriginComponent where
  | transaction (act : TransactionDebt)
  | litigation (cost : LitigationCost)
  | succession (acquisition : SuccessionDebt)
  | privateAsset (asset : AssetDebt)
  | other (identified : String) (outsideSpecificRules : Evidence)
  deriving Repr

def OriginComponent.recoverable (origin : OriginComponent) (d : Debt) : Guard :=
  match origin with
  | .transaction act => act.admitted d
  | .litigation cost => cost.fits d
  | .succession acquisition => .all [acquisition.fits d,.deny (acquisition.excluded d)]
  | .privateAsset asset => .all [asset.fits d,.deny (asset.excluded d)]
  | .other ground reviewed => .all [
    .check "Der andere Rechtsgrund der konkreten Schuld ist bezeichnet" !ground.isEmpty,
    fact poolSource "Die Haftungsbeschränkungen der §§ 1460 bis 1462 sind für diesen Rechtsgrund geprüft und ausgeschlossen" reviewed]

inductive Origin where
  | single (route : OriginComponent)
  | combined (first second : OriginComponent) (remaining : List OriginComponent)
      (allEvaluatedLimitsApplyTogether : Evidence)
  | unknown | disputed
  deriving Repr

def Origin.components : Origin → List OriginComponent
  | .single route => [route]
  | .combined first second remaining _ => first :: second :: remaining
  | _ => []

structure PoolReview where
  debt : Debt
  origin : Origin
  deriving Repr

def PoolReview.recoverable (r : PoolReview) : Guard :=
  let d := r.debt
  .all [d.baseline poolSource,
    match r.origin with
    | .single route => route.recoverable d
    | .combined _ _ _ .yes => .all (r.origin.components.map (·.recoverable d))
    | .combined _ _ _ .disputed => fact poolSource "Das Zusammenwirken der konkreten Haftungsgründe ist streitig" .disputed
    | .combined _ _ _ _ => gap poolSource "Das Zusammenwirken der konkret zugeordneten Gründe nach §§ 1460 bis 1462 ist rechtlich bestimmt"
    | .unknown => gap poolSource "Der für die Haftungsgrenzen maßgebliche Entstehungsgrund ist bestimmt"
    | .disputed => fact poolSource "Der für den Zugriff maßgebliche Entstehungsgrund ist streitig" .disputed]

def PoolReview.rules (r : PoolReview) : List (Branch String) :=
  let d := r.debt
  let subject := d.id ++ " / " ++ d.creditor ++ " / " ++ d.debtor
  let time := some d.management.community.reviewedAt
  let finding (id source output : String) (test : Guard) :=
    emit id subject output [source] (.all [d.baseline source,test]) time
  let contractRows (act : TransactionDebt) := [
    finding "rechtsgeschaeft-fuer-gesamtgut-mit-zustimmung-des-anderen" consentSource
      "Für das konkrete Rechtsgeschäft ist die Zustimmung des anderen Ehegatten belegt." (act.consent d),
    finding "rechtsgeschaeft-wirkt-ohne-zustimmung-fuer-gemeinsam-verwaltetes-gesamtgut" independentSource
      "Das konkrete Rechtsgeschäft wirkt auch ohne Zustimmung des anderen Ehegatten für das Gesamtgut." (act.independentEffect d),
    finding "haftungsweg-bei-rechtsgeschaeft-gemeinschaftlicher-verwaltung-geprueft" transactionSource
      "Für das während der Gütergemeinschaft vorgenommene Rechtsgeschäft ist eine der Haftungsvoraussetzungen nach § 1460 Absatz 1 erfüllt."
      (act.meetsLiabilityRequirement d),
    finding "vertrag-vor-guetergemeinschaft-als-altverbindlichkeit-beruecksichtigt" poolSource
      "Die vor der Gütergemeinschaft begründete Verbindlichkeit wird nach § 1459 Absatz 1 berücksichtigt."
      (act.predatesCommunity d)]
  let assetRows (asset : AssetDebt) := [
    finding "gesamtgut-haftet-nicht-fuer-diese-schuld-aus-vorbehalts-oder-sondergut" assetSource
      "Die bezeichnete Verbindlichkeit infolge eines Rechts oder Besitzes aus Vorbehalts- oder Sondergut trifft das Gesamtgut nicht."
      (asset.excluded d),
    finding "gesamtgut-haftet-wegen-berechtigten-selbstaendigen-erwerbsgeschaefts" enterpriseSource
      "Die gesetzliche Ausnahme für das mit Einwilligung selbständig betriebene Erwerbsgeschäft erfasst die konkrete Verbindlichkeit."
      (asset.businessException d),
    finding "gesamtgut-haftet-fuer-einkunftsfinanzierte-lasten-des-sonderguts" chargesSource
      "Die gesetzliche Ausnahme für üblicherweise aus den Einkünften beglichene Lasten des Sonderguts erfasst diese Schuld."
      (asset.chargesException d)]
  let extra := r.origin.components.flatMap fun origin => match origin with
    | .transaction act => contractRows act
    | .litigation cost => [finding "externe-haftung-fuer-rechtsstreitskosten-trotz-nichtbindenden-urteils" costsSource
        "Die fehlende Wirkung des Urteils gegenüber dem Gesamtgut hindert den Haftungsweg für die konkreten Prozesskosten nach § 1460 Absatz 2 nicht."
        (cost.despiteJudgment d)]
    | .succession acquisition => [finding "keine-gesamtgutshaftung-fuer-zugeordneten-erwerb-von-todes-wegen" acquisition.source
        "Das Gesamtgut haftet für die konkret durch Erwerb als Vorbehalts- oder Sondergut entstandene Verbindlichkeit nicht."
        (acquisition.excluded d)]
    | .privateAsset asset => assetRows asset
    | _ => []
  emit "glaeubiger-kann-auf-gemeinsam-verwaltetes-gesamtgut-zugreifen" subject
    "Im geprüften Umfang kann der Gläubiger die für diese Verbindlichkeit geschuldete Befriedigung aus dem Gesamtgut verlangen."
    [poolSource] r.recoverable time :: extra

inductive EndReview where
  | continuesAt (assessedAt : Tick) (verified : Evidence)
  | ended (contract : String) (ending : Event) (legallyEnded : Evidence) (effectiveAgainstThisCreditor : Evidence)
  | unknown | disputed
  deriving Repr

def EndReview.endAt : EndReview → Option Tick
  | .ended _ ending _ _ => ending.time
  | _ => none

inductive InternalBurden where
  | individually (spouse : String) (debt : String) (atEnd : Tick) (legallyBearsThisDebt : Evidence)
  | noIndividualBurden (atEnd : Tick) (verified : Evidence)
  | unknown | disputed
  deriving Repr

structure PersonalReview where
  pool : PoolReview
  spouseAssessed : String
  assessment : Tick
  endHistory : EndReview
  decisiveBurden : InternalBurden
  deriving Repr

def PersonalReview.initiallyJointlyLiable (r : PersonalReview) : Guard :=
  let d := r.pool.debt
  let c := d.management.community
  .all [r.pool.recoverable,
    .check "Die persönlich in Anspruch genommene Person ist einer der Ehegatten und die Bewertungszeit ist eingeordnet"
      (c.marriage.contains r.spouseAssessed && r.spouseAssessed != d.creditor &&
        c.reviewedAt ≤ r.assessment && r.assessment ≤ c.agreement.contract.asOf)]

def PersonalReview.endedBy (r : PersonalReview) : Guard :=
  let c := r.pool.debt.management.community
  match r.endHistory with
  | .continuesAt atTime .yes =>
    if atTime == r.assessment then .bottom
    else gap dischargeSource "Der Fortbestand ist gerade zum Bewertungszeitpunkt geklärt"
  | .ended agreement ending legally publicEffect =>
    if agreement != c.agreement.contract.id then
      gap dischargeSource "Das beurteilte Ende ist genau dieser Gütergemeinschaft zugeordnet"
    else if ending.occurred == .no && legally == .yes then
      fact dischargeSource "Bescheinigte Beendigung widerspricht dem belegten Ausbleiben des bezeichneten Ereignisses" .disputed
    else .all [
      ending.byCutoff dischargeSource "Die Gütergemeinschaft ist bis zur Bewertung beendet" r.assessment,
      (match ending.time with
      | some t =>
        if t < c.reviewedAt then fact dischargeSource "Das behauptete Ende liegt vor dem belegten Fortbestand" .disputed
        else if t == c.reviewedAt then gap dischargeSource "Fortbestand bei der Haftungsbegründung und Beendigung sind zeitlich geordnet"
        else .top
      | none => gap dischargeSource "Zeitpunkt der konkreten Beendigung ist festgestellt"),
      fact dischargeSource "Das festgestellte Ereignis beendet genau diese Gütergemeinschaft rechtlich" legally,
      fact dischargeSource "Die konkret bezeichnete Beendigung kann auch diesem Gläubiger rechtlich entgegengehalten werden" publicEffect]
  | .disputed | .continuesAt _ .disputed => fact dischargeSource "Die Beendigung der Gütergemeinschaft ist streitig" .disputed
  | _ => gap dischargeSource "Die zugeordnete Gütergemeinschaft besteht nach Fallprüfung fort oder ist beendet"

def PersonalReview.bearsOtherIndividually (r : PersonalReview) : Guard :=
  let d := r.pool.debt
  match r.decisiveBurden with
  | .individually bearing debt atEnd verified =>
    if debt != d.id || !(d.management.community.marriage.contains bearing) || r.endHistory.endAt != some atEnd then
      gap dischargeSource "Die interne Zuordnung betrifft diese Verbindlichkeit und einen Ehegatten beim konkret festgestellten Ende"
    else .all [
      .check "Nach der konkreten Zuordnung fällt die Schuld dem anderen Ehegatten zur Last" (bearing != r.spouseAssessed),
      fact dischargeSource "Die konkret bezeichnete Verbindlichkeit fällt intern diesem anderen Ehegatten allein zur Last" verified]
  | .noIndividualBurden atEnd .yes =>
    if r.endHistory.endAt == some atEnd then .bottom
    else gap dischargeSource "Das Fehlen einer einzelnen Innenlast ist beim konkret bezeichneten Ende bestätigt"
  | .noIndividualBurden _ .disputed | .disputed => fact dischargeSource "Die Einzelzuordnung im Innenverhältnis ist streitig" .disputed
  | _ => gap dischargeSource "Die individuelle Last im Innenverhältnis ist nach den einschlägigen Vorschriften geprüft"

def PersonalReview.discharged (r : PersonalReview) : Guard :=
  .all [r.initiallyJointlyLiable,r.endedBy,r.bearsOtherIndividually]

def PersonalReview.stillPersonallyLiable (r : PersonalReview) : Guard :=
  .all [r.initiallyJointlyLiable,.deny r.discharged]

def PersonalReview.rules (r : PersonalReview) : List (Branch String) :=
  let d := r.pool.debt
  let subject := d.id ++ " / " ++ d.creditor ++ " / " ++ r.spouseAssessed
  let endTime := r.endHistory.endAt
  [emit "ehegatte-haftet-zunaechst-persoenlich-als-gesamtschuldner" subject
    "Für die konkret bezeichnete Gesamtgutsverbindlichkeit haftet der Ehegatte zunächst auch persönlich als Gesamtschuldner."
    [personalSource] r.initiallyJointlyLiable (some d.management.community.reviewedAt),
   emit "persoenliche-haftung-endet-bei-interner-last-des-anderen-mit-dem-gueterstand" subject
    "Mit der Beendigung ist diese persönliche Verbindlichkeit erloschen. Die konkret bezeichnete Schuld fällt intern allein dem anderen Ehegatten zur Last."
    [dischargeSource] r.discharged endTime,
   emit "persoenliche-haftung-besteht-zur-bewertung" subject
    "Die persönliche Haftung besteht im geprüften Umfang auch zur ausgewählten Bewertung fort."
    [personalSource,dischargeSource] r.stillPersonallyLiable (some r.assessment)]

end GermanLegalLean.BGB.CommunityJointLiability
