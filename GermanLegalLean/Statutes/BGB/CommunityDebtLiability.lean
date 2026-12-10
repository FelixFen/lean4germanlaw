import GermanLegalLean.Statutes.BGB.CommunitySoleExceptionalPowers

namespace GermanLegalLean.BGB.CommunityDebtLiability

open FamilySupport CommunityAssetHoldings CommunitySoleManagement CommunitySoleExceptionalPowers
open KinshipAndParentage (Event)

abbrev creditorsOfManagerSource := "bgb.1437.1.1.managing-spouses-creditors-may-recover-from-pool"
abbrev creditorsOfOtherSource := "bgb.1437.1.1.other-spouses-creditors-with-statutory-limits"
abbrev jointDebtSource := "bgb.1437.2.1.manager-personally-liable-as-joint-debtor"
abbrev dischargeSource := "bgb.1437.2.2.personal-liability-ceases-at-end-when-other-spouse-bears-debt"
abbrev transactionLiabilitySource := "bgb.1438.1.1.contract-debt-requires-one-of-enumerated-grounds"
abbrev managerActionSource := "bgb.1438.1.1.manager-undertook-the-transaction"
abbrev managerConsentSource := "bgb.1438.1.1.manager-consented-to-the-transaction"
abbrev independentEffectSource := "bgb.1438.1.1.transaction-effective-for-pool-without-manager-consent"
abbrev litigationCostSource := "bgb.1438.2.1.pool-liable-for-litigation-costs-despite-judgments-ineffectiveness"
abbrev inheritanceDebtSource := "bgb.1439.1.exclude-debts-from-acquiring-inheritance-as-separate-or-reserved-property"
abbrev legacyDebtSource := "bgb.1439.1.corresponding-exclusion-for-acquisition-of-legacy"
abbrev privateAssetSource := "bgb.1440.1.exclude-non-managers-debts-from-private-right-or-possession"
abbrev authorizedBusinessSource := "bgb.1440.2.exception-for-authorized-independently-operated-business"
abbrev usualChargesSource := "bgb.1440.2.exception-for-charges-usually-paid-from-separate-property-income"

structure Debt where
  management : SoleManagement
  debt : String
  debtor : String
  creditor : String
  independentlyEstablishedDebtAgainstExactlyThisSpouse : Evidence := .unknown
  deriving Repr

def Debt.baseline (d : Debt) (source : String) : Guard := .all [
  d.management.authority source,
  .check "Verbindlichkeit, Gläubiger und in Anspruch genommener Ehegatte sind eindeutig bezeichnet"
    (!d.debt.isEmpty && !d.creditor.isEmpty && d.creditor != d.debtor &&
      d.management.community.marriage.contains d.debtor),
  fact source "Die konkret bezeichnete Verbindlichkeit dieses Ehegatten gegenüber diesem Gläubiger ist nachgewiesen"
    d.independentlyEstablishedDebtAgainstExactlyThisSpouse]

def Debt.originTime (d : Debt) (arose : Event) (source : String) : Guard :=
  arose.byCutoff source "Die Ursache der konkreten Verbindlichkeit ist zeitlich eingeordnet" d.management.community.reviewedAt

def Debt.duringThisCommunity (d : Debt) (arose : Event) (source : String) : Guard :=
  .all [d.originTime arose source,
    match d.management.community.agreement.begins.time,arose.time with
    | some began,some action => .check "Die zugeordnete Ursache liegt während genau dieser Gütergemeinschaft" (began ≤ action)
    | _,_ => gap source "Beginn der Gütergemeinschaft und die Ursache der Verbindlichkeit sind zeitlich zugeordnet"]

inductive ManagementAtEvent where
  | sole (management : SoleManagement)
  | joint (establishedForThisEvent : Evidence)
  | unknown | disputed
  deriving Repr

def ManagementAtEvent.applyFor (r : ManagementAtEvent) (d : Debt) (event : Event) (source : String)
    (f : SoleManagement → Guard) : Guard :=
  let c := d.management.community
  match r with
  | .sole past =>
    if past.community.marriage == c.marriage && past.community.agreement.contract.id == c.agreement.contract.id &&
        past.community.agreement.begins.time == c.agreement.begins.time && event.time == some past.community.reviewedAt then
      let authority := past.authority source
      let current := d.management.authority source
      if authority.established then
        if past.community.reviewedAt == c.reviewedAt && past.manager != d.management.manager && current.established then
          .all [authority,current,
            fact source "Für dieselbe Zeitmarke sind verschiedene Alleinverwalter belegt. Die Reihenfolge eines Verwaltungswechsels ist nicht aufgelöst." .disputed]
        else .all [authority,f past]
      else if authority.established false then
        gap source "Die Wirkung eines früheren andersartigen Verwaltungsregimes ist für die Verbindlichkeit beurteilt"
      else authority
    else gap source "Verwaltungsrolle ist genau dem historischen Ereignis in dieser Gütergemeinschaft zugeordnet"
  | .joint .disputed | .disputed => fact source "Historische Verwaltungsrolle in diesem Vorgang ist streitig" .disputed
  | .joint _ => gap source "Die Zuordnung der Verbindlichkeit beim Wechsel aus gemeinschaftlicher Verwaltung wird gesondert geprüft"
  | .unknown => gap source "Verwalter und anderer Ehegatte sind zum maßgeblichen Ereignis festgestellt"

structure TransactionDebt where
  actId : String
  party : String
  undertaken : Event
  roleAtAct : ManagementAtEvent
  debtArisesFromThisTransaction : Evidence := .unknown
  managerConsentedToThisTransaction : Evidence := .unknown
  effectiveForPoolWithoutManagerConsent : Evidence := .unknown
  deriving Repr

def TransactionDebt.fits (t : TransactionDebt) (d : Debt) : Guard := .all [
  .check "Das konkret zugeordnete Rechtsgeschäft wurde im Rechtssinn von einem dieser Ehegatten vorgenommen"
    (!t.actId.isEmpty && d.management.community.marriage.contains t.party),
  d.originTime t.undertaken managerActionSource,
  fact managerActionSource "Gerade dieses Rechtsgeschäft ist Rechtsgrund der bezeichneten Verbindlichkeit" t.debtArisesFromThisTransaction]

def TransactionDebt.managerAction (t : TransactionDebt) (d : Debt) : Guard := .all [
  t.fits d,d.duringThisCommunity t.undertaken managerActionSource,
  t.roleAtAct.applyFor d t.undertaken managerActionSource (fun atAct =>
    .check "Der damalige Verwalter hat das konkret zugeordnete Rechtsgeschäft vorgenommen" (t.party == atAct.manager))]

def TransactionDebt.managerConsent (t : TransactionDebt) (d : Debt) : Guard := .all [
  t.fits d,d.duringThisCommunity t.undertaken managerConsentSource,
  t.roleAtAct.applyFor d t.undertaken managerConsentSource (fun atAct =>
    fact managerConsentSource ("Wirksame Zustimmung zum Rechtsgeschäft durch den damaligen Verwalter " ++ atAct.manager)
      t.managerConsentedToThisTransaction)]

def TransactionDebt.independentEffect (t : TransactionDebt) (d : Debt) : Guard := .all [
  t.fits d,d.duringThisCommunity t.undertaken independentEffectSource,
  t.roleAtAct.applyFor d t.undertaken independentEffectSource (fun atAct =>
    fact independentEffectSource ("Wirksamkeit des Rechtsgeschäfts für das Gesamtgut ohne Zustimmung von " ++ atAct.manager)
      t.effectiveForPoolWithoutManagerConsent)]

def TransactionDebt.admitted (t : TransactionDebt) (d : Debt) : Guard :=
  .all [t.fits d,.any [.deny (d.duringThisCommunity t.undertaken transactionLiabilitySource),
    t.managerAction d,t.managerConsent d,t.independentEffect d]]

structure LitigationCost where
  docket : String
  costEvent : Event
  owedCostsFromExactlyThisSuit : Evidence := .unknown
  judgmentOperativeAgainstPool : Evidence := .unknown
  deriving Repr

def LitigationCost.fits (c : LitigationCost) (d : Debt) : Guard := .all [
  .check "Rechtsstreit und ihm zugeordnete Kostenverbindlichkeit sind bezeichnet" !c.docket.isEmpty,
  d.originTime c.costEvent litigationCostSource,
  fact litigationCostSource "Die konkret geprüfte Verbindlichkeit betrifft Kosten dieses Rechtsstreits" c.owedCostsFromExactlyThisSuit]

def LitigationCost.spansNonbindingJudgment (c : LitigationCost) (d : Debt) : Guard := .all [
  c.fits d,.deny (fact litigationCostSource "Das Urteil ist gegenüber dem Gesamtgut wirksam" c.judgmentOperativeAgainstPool)]

inductive SuccessionKind where
  | estate | legacy
  deriving Repr

def SuccessionKind.source : SuccessionKind → String
  | .estate => inheritanceDebtSource
  | .legacy => legacyDebtSource

def Classification.forDebtorAt (f : Classification) (d : Debt) (onset : Event) (source : String) (tested : Guard) : Guard :=
  if f.community.marriage == d.management.community.marriage &&
      f.community.agreement.contract.id == d.management.community.agreement.contract.id &&
      f.asset.spouse == d.debtor && onset.time == some f.community.reviewedAt then tested
  else gap source "Die Vermögenszuordnung betrifft genau diesen Schuldner, diese Gütergemeinschaft und die Entstehungszeit dieser Schuld"

structure SuccessorDebt where
  kind : SuccessionKind
  succession : String
  acquisition : Event
  roleAtAcquisition : ManagementAtEvent
  classification : Classification
  debtArisesFromThisAcquisition : Evidence := .unknown
  assessmentCoversThisSuccession : Evidence := .unknown
  deriving Repr

def SuccessorDebt.fits (s : SuccessorDebt) (d : Debt) : Guard :=
  let source := s.kind.source
  .all [d.originTime s.acquisition source,
    .check "Der konkret bezeichnete Erwerb ist von der zugehörigen Verbindlichkeit unterscheidbar" !s.succession.isEmpty,
    fact source "Die Verbindlichkeit ist gerade durch den Erwerb dieser Erbschaft oder dieses Vermächtnisses entstanden"
      s.debtArisesFromThisAcquisition]

def SuccessorDebt.excluded (s : SuccessorDebt) (d : Debt) : Guard :=
  let source := s.kind.source
  .all [s.fits d,
    d.duringThisCommunity s.acquisition source,
    s.roleAtAcquisition.applyFor d s.acquisition source (fun atAcquisition =>
      .check "Der erwerbende Ehegatte verwaltete das Gesamtgut zum Erwerbszeitpunkt nicht" (d.debtor == atAcquisition.other)),
    Classification.forDebtorAt s.classification d s.acquisition source
      (if s.classification.asset.originAt s.classification.community != s.acquisition.time then
        gap source "Die zugeordnete Vermögensposition wurde durch gerade dieses Erwerbsereignis erlangt"
      else match s.assessmentCoversThisSuccession with
      | .yes => .any [s.classification.initiallyReserved,s.classification.special]
      | .disputed => fact source "Die Zuordnung der Erbschaft oder des Vermächtnisses ist streitig" .disputed
      | _ => gap source "Die Vermögenszuordnung erfasst den Erwerb genau dieser Erbschaft oder dieses Vermächtnisses")]

inductive AssetConnection where
  | right (obtained : Evidence)
  | possessionOfThing (possessed : Evidence)
  | unknown | disputed
  deriving Repr

def AssetConnection.established : AssetConnection → Guard
  | .right aroseFromRight => fact privateAssetSource "Die Verbindlichkeit entstand infolge des bezeichneten Rechts" aroseFromRight
  | .possessionOfThing possessed =>
    fact privateAssetSource "Die Verbindlichkeit entstand infolge des Besitzes gerade dieser Sache" possessed
  | .unknown => gap privateAssetSource "Der gesetzliche Zusammenhang mit Recht oder Besitz am Vermögensgegenstand ist geprüft"
  | .disputed => fact privateAssetSource "Der Zusammenhang mit Recht oder Besitz ist streitig" .disputed

inductive CreditorContext where
  | governedBy1412 (action : BusinessAction) (isRelevantCreditorTransactionOrProceeding : Evidence)
  | separateAssessment (consentEffectiveForThisCreditor : Evidence)
  | unknown | disputed
  deriving Repr

inductive BusinessConnection where
  | assigned (business : BusinessReview) (asset : String) (pertainsToBusiness : Evidence) (permission : CreditorContext)
  | ruledOut (established : Evidence)
  | unknown | disputed
  deriving Repr

structure AssetDebt where
  arose : Event
  roleAtAccrual : ManagementAtEvent
  subject : String
  classification : Classification
  causation : AssetConnection
  business : BusinessConnection
  belongsToUsuallyIncomeFundedSpecialCharges : Evidence := .unknown
  deriving Repr

def AssetDebt.fits (a : AssetDebt) (d : Debt) : Guard := .all [
  d.originTime a.arose privateAssetSource,
  .check "Das maßgebliche Recht oder die Sache sind als Vermögensgegenstand bezeichnet" !a.subject.isEmpty,
  a.causation.established]

def AssetDebt.privateGround (a : AssetDebt) (d : Debt) : Guard := .all [
  a.fits d,
  d.duringThisCommunity a.arose privateAssetSource,
  a.roleAtAccrual.applyFor d a.arose privateAssetSource (fun atAccrual =>
    .check "Verbindlichkeit entstand in der Person des damals nicht verwaltenden Ehegatten" (d.debtor == atAccrual.other)),
  if a.classification.asset.id == a.subject then
    Classification.forDebtorAt a.classification d a.arose privateAssetSource
      (.all [a.classification.asset.current a.classification.community privateAssetSource,
        .any [a.classification.special,a.classification.reserved]])
  else gap privateAssetSource "Die Vermögenszuordnung erfasst genau das Recht oder die Sache, aus der diese Verbindlichkeit entstand"]

def CreditorContext.permissionForClaim (c : CreditorContext) (b : BusinessReview) (d : Debt) : Guard :=
  let source := authorizedBusinessSource
  match c with
  | .governedBy1412 action applicable =>
    if action.third == d.creditor then .all [
      fact source "Das bezeichnete Geschäft oder Urteil ist für diese Gläubigerforderung der maßgebliche Vorgang nach §§ 1431, 1412"
        applicable,
      b.dispenses action]
    else gap source "Die Drittwirkung von Einspruch oder Widerruf wird für genau diesen Gläubiger beurteilt"
  | .separateAssessment effective => .all [.any [b.direct,b.knows],
      fact source "Die betriebliche Einwilligung ist einschließlich möglicher Beschränkungen für genau dieses Schuldverhältnis rechtlich maßgeblich"
        effective]
  | .unknown => gap source "Entscheidung über mögliche Wirkung der Beschränkung gegenüber diesem Gläubiger ist zugeordnet"
  | .disputed => fact source "Wirkung der betriebsbezogenen Einwilligung im Verhältnis zu diesem Gläubiger ist streitig" .disputed

def AssetDebt.businessException (a : AssetDebt) (d : Debt) : Guard :=
  let source := authorizedBusinessSource
  .all [a.privateGround d,
    match a.business with
    | .assigned b subject pertains permission =>
      let e := b.enterprise
      if e.operator == d.debtor && subject == a.subject &&
          e.management.community.marriage == d.management.community.marriage &&
          e.management.community.agreement.contract.id == d.management.community.agreement.contract.id &&
          a.arose.time == some e.management.community.reviewedAt then
        .all [e.bound source,
          fact source "Das Recht oder die Sache gehören zu genau diesem selbständig geführten Erwerbsgeschäft" pertains,
          permission.permissionForClaim b d]
      else gap source "Der betriebliche Bezug betrifft dasselbe Recht oder dieselbe Sache und denselben selbständig tätigen Ehegatten bei Schuldentstehung"
    | .ruledOut .yes => .bottom
    | .ruledOut .disputed | .disputed => fact source "Erwerbsgeschäft oder Beziehung zum Vermögensgegenstand sind streitig" .disputed
    | _ => gap source "Ein einschlägiges, mit Einwilligung betriebenes selbständiges Erwerbsgeschäft ist geprüft"]

def AssetDebt.chargesException (a : AssetDebt) (d : Debt) : Guard := .all [
  a.privateGround d,a.classification.examinedAs usualChargesSource false,
  fact usualChargesSource "Die konkrete Verbindlichkeit zählt zu den Lasten des Sonderguts, die üblicherweise aus seinen Einkünften beglichen werden"
    a.belongsToUsuallyIncomeFundedSpecialCharges]

def AssetDebt.excluded (a : AssetDebt) (d : Debt) : Guard :=
  .all [a.privateGround d,.deny (.any [a.businessException d,a.chargesException d])]

inductive DebtOrigin where
  | transaction (origin : TransactionDebt)
  | costs (origin : LitigationCost)
  | succession (origin : SuccessorDebt)
  | asset (origin : AssetDebt)
  | concurrentTransactionAndAsset (transaction : TransactionDebt) (asset : AssetDebt)
  | other (identifiedLegalGround : String) (outsideExaminedRestrictions : Evidence)
  | unknown | disputed
  deriving Repr

structure PoolDebtReview where
  debt : Debt
  origin : DebtOrigin
  deriving Repr

def PoolDebtReview.creditorSource (r : PoolDebtReview) : String :=
  if r.debt.debtor == r.debt.management.manager then creditorsOfManagerSource else creditorsOfOtherSource

def PoolDebtReview.supportedFromPool (r : PoolDebtReview) : Guard :=
  let source := r.creditorSource
  .all [r.debt.baseline source,
    match r.origin with
    | .transaction t => t.admitted r.debt
    | .costs c => c.fits r.debt
    | .succession s => .all [s.fits r.debt,.deny (s.excluded r.debt)]
    | .asset a => .all [a.fits r.debt,.deny (a.excluded r.debt)]
    | .concurrentTransactionAndAsset t a =>
      .all [t.fits r.debt,a.fits r.debt,
        gap transactionLiabilitySource "Das normbezogene Verhältnis der beiden Zugänge zu §§ 1438 und 1440 ist für diese Schuld geklärt"]
    | .other ground reviewed => .all [.check "Der andere Rechtsgrund der Verbindlichkeit ist bezeichnet" !ground.isEmpty,
      fact source "Der bezeichnete andere Rechtsgrund wurde auf die Einschränkungen der §§ 1438 bis 1440 geprüft" reviewed]
    | .unknown => gap source "Die Verbindlichkeit ist den Haftungszweigen der §§ 1438 bis 1440 BGB zugeordnet"
    | .disputed => fact source "Der Rechtsgrund der konkret bezeichneten Verbindlichkeit ist streitig" .disputed]

def PoolDebtReview.rules (r : PoolDebtReview) : List (Branch String) :=
  let d := r.debt
  let effect := some d.management.community.reviewedAt
  let subject := d.debt ++ " / " ++ d.debtor ++ " / " ++ d.creditor
  let base := emit "glaeubiger-der-gesamtgutshaftung-grundsaetzlich-zugeordnet" subject
    "Die bezeichnete Gläubigerstellung ist der Gesamtgutshaftung grundsätzlich zugeordnet. Die Tatbestände der §§ 1438 bis 1440 bestimmen die Reichweite."
    [r.creditorSource] (d.baseline r.creditorSource) effect
  let sources := match r.origin with
    | .transaction _ | .concurrentTransactionAndAsset .. => [r.creditorSource,transactionLiabilitySource]
    | _ => [r.creditorSource]
  let result := emit "glaeubiger-kann-befriedigung-aus-gesamtgut-verlangen" subject
    "Der bezeichnete Gläubiger kann für die zugeordnete Verbindlichkeit die Befriedigung aus dem Gesamtgut verlangen."
    sources r.supportedFromPool effect
  let finding (id source text : String) (guard : Guard) : Branch String :=
    emit id subject text [source] (.all [d.baseline source,guard]) effect
  let contractFindings (t : TransactionDebt) := [
    finding "rechtsgeschaeft-vom-verwalter-begruendet" managerActionSource
      "Der damalige Verwalter hat das die Schuld begründende Rechtsgeschäft während der Gütergemeinschaft vorgenommen." (t.managerAction d),
    finding "rechtsgeschaeft-mit-zustimmung-des-verwalters" managerConsentSource
      "Die Zustimmung des damaligen Verwalters zum konkret zugeordneten Rechtsgeschäft ist belegt." (t.managerConsent d),
    finding "rechtsgeschaeft-wirkt-auch-ohne-zustimmung-fuer-gesamtgut" independentEffectSource
      "Das konkret zugeordnete Rechtsgeschäft wirkt unabhängig von einer Zustimmung des damaligen Verwalters für das Gesamtgut." (t.independentEffect d)]
  let assetFindings (a : AssetDebt) := [
    finding "keine-gesamtgutshaftung-fuer-schuld-aus-vorbehalts-oder-sondergut" privateAssetSource
      "Für diese Verbindlichkeit aus Vorbehalts- oder Sondergut greift die Haftungsbeschränkung nach § 1440."
      (a.excluded d),
    finding "ausnahme-selbststaendiges-erwerbsgeschaeft" authorizedBusinessSource
      "Die betriebliche Zuordnung beim selbständig und mit Einwilligung geführten Erwerbsgeschäft begründet die gesetzliche Ausnahme."
      (a.businessException d),
    finding "ausnahme-einkunftsfinanzierte-lasten-des-sonderguts" usualChargesSource
      "Die üblicherweise aus den Einkünften beglichenen Lasten des Sonderguts begründen die gesetzliche Ausnahme."
      (a.chargesException d)]
  let grounds := match r.origin with
    | .transaction t => contractFindings t
    | .costs c =>
      [finding "rechtsstreitskosten-auch-bei-gegen-gesamtgut-unwirksamem-urteil" litigationCostSource
        "Das Gesamtgut haftet für die konkret bezeichneten Prozesskosten trotz fehlender Wirkung des Urteils gegenüber dem Gesamtgut."
        (c.spansNonbindingJudgment d)]
    | .succession s =>
      [finding "keine-gesamtgutshaftung-fuer-diesen-erwerb-von-todes-wegen" s.kind.source
        "Das Gesamtgut haftet nicht für diese durch den Erwerb als Vorbehalts- oder Sondergut entstandene Verbindlichkeit."
        (s.excluded d)]
    | .asset a => assetFindings a
    | .concurrentTransactionAndAsset t a =>
      contractFindings t ++ assetFindings a ++
      [finding "ueberschneidung-von-rechtsgeschaeft-und-vermoegensbezug" transactionLiabilitySource
        "Die Schuld hat einen rechtsgeschäftlichen und einen vermögensbezogenen Entstehungsgrund. Ihr Verhältnis erfordert eine gesonderte Beurteilung."
        (.all [t.fits d,a.fits d])]
    | _ => []
  base :: result :: grounds

inductive EndHistory where
  | stillContinues (verified : Evidence)
  | ended (agreement : String) (atEnd : Event) (legallyEndedThisCommunity : Evidence)
  | unknown | disputed
  deriving Repr

def EndHistory.endedBy (h : EndHistory) (r : PoolDebtReview) (time : Tick) : Guard :=
  let c := r.debt.management.community
  match h with
  | .stillContinues .yes => .bottom
  | .ended agreement e legally =>
    if agreement != c.agreement.contract.id then gap dischargeSource "Das Ende betrifft genau diese Gütergemeinschaft"
    else .all [
      e.byCutoff dischargeSource "Beendigung der genau bezeichneten Gütergemeinschaft ist für die Prüfzeit festgestellt" time,
      (match e.time with
      | some endTime =>
        if c.reviewedAt < endTime then .top
        else if endTime == c.reviewedAt then gap dischargeSource "Die Reihenfolge von Haftungsprüfung und Ende innerhalb derselben Zeitmarke ist festgestellt"
        else fact dischargeSource "Ende und vorausgesetzter Fortbestand derselben Gütergemeinschaft widersprechen einander zeitlich" .disputed
      | none => gap dischargeSource "Beendigung ist zeitlich eingeordnet"),
      fact dischargeSource "Der erfasste Vorgang führte rechtlich zur Beendigung gerade dieser Gütergemeinschaft" legally]
  | .stillContinues .disputed | .disputed => fact dischargeSource "Fortbestand oder Beendigung der Gütergemeinschaft ist streitig" .disputed
  | _ => gap dischargeSource "Ob die Gütergemeinschaft bei Bewertung bereits beendet ist, wurde geprüft"

structure PersonalPoolDebt where
  pool : PoolDebtReview
  assessment : Tick
  endHistory : EndHistory
  chargedToOtherAmongSpouses : Evidence := .unknown
  deriving Repr

def PersonalPoolDebt.initialPersonalDebt (r : PersonalPoolDebt) : Guard :=
  let d := r.pool.debt
  let c := d.management.community
  .all [r.pool.supportedFromPool,
    .check "Die Gesamtgutsverbindlichkeit trifft den anderen Ehegatten. Bewertet wird bis zur eingeordneten Prüfzeit"
      (d.debtor == d.management.other && c.reviewedAt ≤ r.assessment && r.assessment ≤ c.agreement.contract.asOf)]

def PersonalPoolDebt.discharged (r : PersonalPoolDebt) : Guard := .all [
  r.initialPersonalDebt,r.endHistory.endedBy r.pool r.assessment,
  fact dischargeSource "Nach der Zuordnung im Innenverhältnis trägt der andere Ehegatte die bezeichnete Verbindlichkeit"
    r.chargedToOtherAmongSpouses]

def PersonalPoolDebt.personallyLiable (r : PersonalPoolDebt) : Guard :=
  .all [r.initialPersonalDebt,.deny r.discharged]

def PersonalPoolDebt.rules (r : PersonalPoolDebt) : List (Branch String) :=
  let d := r.pool.debt
  let subject := d.debt ++ " / " ++ d.management.manager ++ " / " ++ d.creditor
  let termination := match r.endHistory with | .ended _ e _ => e.time | _ => none
  [emit "verwalter-haftet-persoenlich-als-gesamtschuldner" subject
    "Der verwaltende Ehegatte haftet dem Gläubiger nach § 1437 für die Gesamtgutsverbindlichkeit des anderen persönlich als Gesamtschuldner."
    [jointDebtSource] r.personallyLiable (some r.assessment),
   emit "persoenliche-haftung-bei-beendigung-erloschen" subject
    "Diese persönliche Haftung des Verwalters erlischt bei Beendigung der Gütergemeinschaft, weil die Verbindlichkeit im Innenverhältnis dem anderen Ehegatten zur Last fällt."
    [dischargeSource] r.discharged termination]

end GermanLegalLean.BGB.CommunityDebtLiability
