import GermanLegalLean.Statutes.BGB.CommunityLiquidationBalances

namespace GermanLegalLean.BGB.CommunityPostDivision

open FamilySupport CommunityAssetHoldings CommunityLiquidation CommunityLiquidationAssets CommunityLiquidationBalances
open KinshipAndParentage (Event)

abbrev newDebtorSource := "bgb.1480.1.added-spouse-personally-liable-as-joint-debtor-at-division"
abbrev allottedSource := "bgb.1480.2.liability-limited-to-allocated-objects"
abbrev analogySource := "bgb.1480.2.corresponding-application-of-1990-and-1991"
abbrev soleHalfSource := "bgb.1481.1.1.sole-manager-indemnifies-above-half-of-pool-debt"
abbrev soleAllocationSource := "bgb.1481.1.1.sole-manager-indemnifies-above-what-other-spouse-received"
abbrev jointHalfSource := "bgb.1481.2.1.joint-managers-indemnify-each-other-above-half"
abbrev onlyDebtSource := "bgb.1481.3.1.sole-internal-debtor-fully-protects-other-spouse"

structure PartitionDebt where
  settlement : SettlementContext
  debt : PoolDebt
  partitionId : String
  partition : Event
  assessedAt : Tick
  completedDivisionOfThisCommunity : Evidence := .unknown
  balanceStillAppliesAtDivision : Evidence := .unknown
  beforeDivisionWithinSameTick : Evidence := .unknown
  unpaidPositiveAtDivision : Evidence := .unknown
  deriving Repr

def PartitionDebt.measuredAtDivision (r : PartitionDebt) (source : String) : Guard := .all [
  if r.debt.balanceAt == r.settlement.review.reviewedAt then .top
  else gap source "Betrag und Prüfzeitpunkt des Saldos vor der Teilung sind konkret zugeordnet",
  amountMeasured source "Der ermittelte Saldo der konkret bezeichneten Verbindlichkeit ist im Zeitpunkt der Teilung maßgeblich"
    r.balanceStillAppliesAtDivision,
  amountMeasured source "Die Höhe des offenen Betrags dieser Verbindlichkeit ist für die Teilung festgestellt"
    r.debt.balanceEstablished]

def PartitionDebt.unpaid (r : PartitionDebt) (source : String) : Guard :=
  let measured := r.measuredAtDivision source
  let direct := r.unpaidPositiveAtDivision
  if direct == .disputed ||
      (measured.established &&
        ((direct == .yes && r.debt.outstandingCents == 0) || (direct == .no && 0 < r.debt.outstandingCents))) then
    fact source "Nachweise über einen offenen beziehungsweise vollständig berichtigten Stand derselben Schuld bei Teilung widersprechen sich" .disputed
  else if direct == .unknown then
    awaitedAmount measured "Die geprüfte Verbindlichkeit ist bei der Teilung noch nicht vollständig berichtigt"
      (0 < r.debt.outstandingCents)
  else fact source "Für diese Verbindlichkeit ist unabhängig von der Betragsbewertung ein offener Rest zur Teilung festgestellt" direct

def PartitionDebt.scope (r : PartitionDebt) (source : String) : Guard :=
  let c := r.settlement
  .all [
    .check "Die konkrete Teilung ist identifiziert und gehört zum dokumentierten Bewertungszeitraum"
      (!r.partitionId.isEmpty && r.assessedAt ≤ c.review.agreement.contract.asOf),
    r.partition.byCutoff source "Das Gesamtgut wurde im bezeichneten Teilungsvorgang tatsächlich geteilt" r.assessedAt,
    fact source "Der Teilungsvorgang betrifft rechtlich genau diese ehemalige Gütergemeinschaft" r.completedDivisionOfThisCommunity,
    c.phase source,
    .check "Schuld, Schuldner und Gläubiger sind der konkret geteilten Masse zugeordnet"
      (!r.debt.key.id.isEmpty && !r.debt.key.creditor.isEmpty && r.debt.key.debtor != r.debt.key.creditor &&
       c.review.marriage.contains r.debt.key.debtor && r.debt.agreement == c.review.agreement.contract.id),
    r.debt.classified c source,
    (match r.partition.time with
    | some divided =>
      if c.review.reviewedAt == divided then
        fact source "Der ungeteilte Bestand und der Saldo sind innerhalb derselben Zeitmarke unmittelbar vor der Teilung festgestellt"
          r.beforeDivisionWithinSameTick
      else .check "Die Bewertung des noch ungeteilten Gesamtguts liegt vor der tatsächlichen Teilung"
        (c.review.reviewedAt < divided)
    | none => gap source "Schuldstand und Teilung sind zeitlich einander zugeordnet"),
    r.unpaid source]

structure PersonalLiabilityAtDivision where
  debt : DebtKey
  spouse : String
  occurredAt : Tick
  wasPersonallyLiable : Evidence := .unknown
  deriving Repr

structure ExternalReview where
  survivingDebt : PartitionDebt
  spouse : String
  priorPersonal : Option PersonalLiabilityAtDivision := none
  deriving Repr

def ExternalReview.noPersonalLiability (r : ExternalReview) : Guard :=
  match r.priorPersonal with
  | some entry =>
    if entry.debt == r.survivingDebt.debt.key && entry.spouse == r.spouse &&
        r.survivingDebt.partition.time == some entry.occurredAt then
      .deny (fact newDebtorSource "Dieser Ehegatte haftete für genau diese Forderung im Teilungszeitpunkt bereits persönlich"
        entry.wasPersonallyLiable)
    else gap newDebtorSource "Die Bewertung der bisherigen persönlichen Haftung gehört zu diesem Ehegatten, Gläubiger und Teilungszeitpunkt"
  | none => gap newDebtorSource "Bisherige persönliche Haftung dieses Ehegatten für genau diese noch offene Gesamtgutsverbindlichkeit ist geprüft"

def ExternalReview.additionalDebtor (r : ExternalReview) : Guard := .all [
  r.survivingDebt.scope newDebtorSource,
  .check "Der neu in Anspruch genommene Beteiligte ist einer der bezeichneten Ehegatten"
    (r.survivingDebt.settlement.review.marriage.contains r.spouse),
  r.noPersonalLiability]

structure AllocatedObject where
  partitionId : String
  item : String
  spouse : String
  allocatedAt : Tick
  legallyAllocatedInThisPartition : Evidence := .unknown
  currentEnforcementAgainstThisObjectLawful : Evidence := .unknown
  deriving Repr

def AllocatedObject.within (r : AllocatedObject) (p : ExternalReview) : Guard := .all [
  p.additionalDebtor,
  .check "Der konkrete zugeteilte Gegenstand und sein Empfänger sind genau dieser Teilung zugeordnet"
    (!r.item.isEmpty && r.partitionId == p.survivingDebt.partitionId && r.spouse == p.spouse &&
      p.survivingDebt.partition.time == some r.allocatedAt),
  fact allottedSource "Dieser Gegenstand ist gerade dem neu haftenden Ehegatten in der bezeichneten Teilung rechtlich zugeteilt"
    r.legallyAllocatedInThisPartition]

def ExternalReview.rules (r : ExternalReview) (asset : AllocatedObject) : List (Branch String) :=
  let p := r.survivingDebt
  let subject := p.debt.key.id ++ " / " ++ p.debt.key.creditor ++ " / " ++ r.spouse
  [emit "zusaetzliche-persoenliche-gesamtschuld-mit-der-teilung" subject
    "Mit der Teilung haftet dem bezeichneten Gläubiger auch der bis dahin insoweit nicht persönlich haftende Ehegatte als Gesamtschuldner."
    [newDebtorSource] r.additionalDebtor p.partition.time,
   emit "zusaetzliche-gesamtschuld-auf-zugeteilte-gegenstaende-beschraenkt" subject
    "Die durch die Teilung neu entstandene Haftung ist sachlich auf die diesem Ehegatten zugeteilten Gegenstände beschränkt."
    [allottedSource] r.additionalDebtor p.partition.time,
   emit "gegenstand-faellt-in-beschraenkten-haftungsumfang" (subject ++ " / " ++ asset.item)
    "Dieser konkret zugeteilte Gegenstand fällt in den Haftungsumfang des neu haftenden Ehegatten."
    [allottedSource] (asset.within r) p.partition.time,
   emit "konkreter-gegenstand-unterliegt-zum-pruefzeitpunkt-der-vollstreckung" (subject ++ " / " ++ asset.item)
    "Die Vollstreckung in den konkret zugeteilten Gegenstand ist nach gesonderter Prüfung auch zum späteren Bewertungszeitpunkt möglich."
    [allottedSource] (.all [asset.within r,
      fact allottedSource "Der heutige Rechtszustand und die Vollstreckungsvoraussetzungen für genau diesen Gegenstand sind geprüft"
        asset.currentEnforcementAgainstThisObjectLawful]) (some p.assessedAt)]

inductive InsufficientAssetsGround where
  | administrationNotAppropriate | insolvencyNotAppropriate
  | administrationEnded | insolvencyEnded
  deriving Repr

def InsufficientAssetsGround.label : InsufficientAssetsGround → String
  | .administrationNotAppropriate => "Nichttunlichkeit der Anordnung einer Verwaltung"
  | .insolvencyNotAppropriate => "Nichttunlichkeit der Verfahrenseröffnung"
  | .administrationEnded => "Aufhebung der Verwaltung"
  | .insolvencyEnded => "Einstellung des Verfahrens"

structure ShortageFile where
  partition : String
  spouse : String
  debt : DebtKey
  assessedAt : Tick
  ground : InsufficientAssetsGround
  correspondsToStatutoryGroundAndCostShortage : Evidence := .unknown
  remainingCoveredClaimCents : Nat
  legallyAvailableAllocatedAssetsCents : Nat
  outstandingClaimAndAllocatedAssetsCompletelyMeasured : Evidence := .unknown
  deriving Repr

inductive SecurityRoute where
  | pledgeByEnforcement | pledgeByArrest
  | mortgageByEnforcement | mortgageByArrest
  | priorityNoticeByInjunction
  deriving Repr

structure SubsequentSecurity where
  debt : DebtKey
  item : String
  acquired : Event
  route : SecurityRoute
  obtainedThroughThisRoute : Evidence := .unknown
  tookPlaceAfterPartitionWithinSameTick : Evidence := .unknown
  deriving Repr

structure DefenseUse where
  debt : DebtKey
  spouse : String
  invoked : Event
  rightActuallyExercised : Evidence := .unknown
  enabledAtInvocationAndStillRelevant : Evidence := .unknown
  deriving Repr

inductive SpecialObligation where
  | compulsoryShare | legacy | testamentaryCharge
  deriving Repr

structure SubsequentJudgment where
  partition : String
  priorCreditor : String
  spouse : String
  relevantDebt : String
  order : String
  becameFinal : Event
  specificallyObligesSatisfactionFromSameAssets : Evidence := .unknown
  deriving Repr

structure AnalogyReview where
  personal : ExternalReview
  shortage : ShortageFile
  security : Option SubsequentSecurity := none
  invocation : Option DefenseUse := none
  mergersOnlyDueToAnalogousUnification : Evidence := .unknown
  otherJudgment : Option SubsequentJudgment := none
  specialOrder : Option (SpecialObligation × Evidence) := none
  deriving Repr

def AnalogyReview.shortfall (r : AnalogyReview) : Nat :=
  r.shortage.remainingCoveredClaimCents - r.shortage.legallyAvailableAllocatedAssetsCents

def AnalogyReview.shortageEstablished (r : AnalogyReview) : Guard :=
  let d := r.personal.survivingDebt
  let short := r.shortage
  .all [r.personal.additionalDebtor,
    if short.partition == d.partitionId && short.spouse == r.personal.spouse && short.debt == d.debt.key &&
        short.assessedAt == d.assessedAt then
      .all [
        fact analogySource (short.ground.label ++ " wegen konkret zu geringer Masse ist für diesen Haftungsumfang rechtlich entsprechend geprüft")
          short.correspondsToStatutoryGroundAndCostShortage,
        amountMeasured analogySource "Der offene Forderungsbetrag und die dafür rechtlich verfügbaren zugeteilten Gegenstände sind für diese begrenzte Haftung bewertet"
          short.outstandingClaimAndAllocatedAssetsCompletelyMeasured]
    else gap analogySource "Der Dürftigkeitsbefund ist dieser Teilung, diesem Ehegatten, Gläubiger und späteren Prüfzeitpunkt zugeordnet"]

def AnalogyReview.mayRefuse (r : AnalogyReview) : Guard :=
  awaitedAmount r.shortageEstablished "Ein nachgewiesener positiver Teil der Forderung übersteigt die verfügbare beschränkte Haftungsmasse"
    (0 < r.shortfall)

def AnalogyReview.invoked (r : AnalogyReview) : Guard :=
  let d := r.personal.survivingDebt
  match r.invocation with
  | some use =>
    if use.debt == d.debt.key && use.spouse == r.personal.spouse then
      .all [r.personal.additionalDebtor,
        use.invoked.byCutoff analogySource "Die Einrede ist im bezeichneten Fall tatsächlich geltend gemacht" d.assessedAt,
        (match d.partition.time,use.invoked.time with
        | some divided,some invoked => .check "Die Einrede bezieht sich auf die bereits entstandene zusätzliche Haftung" (divided ≤ invoked)
        | _,_ => gap analogySource "Beginn der Haftung und Geltendmachung der Einrede sind zeitlich zugeordnet"),
        fact analogySource "Der bezeichnete Ehegatte macht tatsächlich genau diese Einrede für die konkret zugeordnete Forderung geltend"
          use.rightActuallyExercised,
        fact analogySource "Voraussetzungen der Einrede im Zeitpunkt der Ausübung einschließlich ihrer Relevanz bei dieser Bewertung sind geprüft"
          use.enabledAtInvocationAndStillRelevant]
    else gap analogySource "Geltendmachung der Einrede für genau diese Forderung, diesen Ehegatten und Gläubiger ist zugeordnet"
  | none => gap analogySource "Tatsächliche Geltendmachung der Einrede ist für die nachfolgenden Rechtswirkungen festgestellt"

def AnalogyReview.laterSecurity (r : AnalogyReview) (object : AllocatedObject) : Guard :=
  let d := r.personal.survivingDebt
  .all [r.mayRefuse,object.within r.personal,
    match r.security with
    | some s =>
      if s.debt != d.debt.key || s.item != object.item then
        gap analogySource "Die Sicherung steht für genau diese Forderung am konkret zugeteilten Gegenstand fest"
      else .all [
        s.acquired.byCutoff analogySource "Die konkrete Sicherheit ist im maßgeblichen Zeitraum tatsächlich erlangt" d.assessedAt,
        (match d.partition.time,s.acquired.time with
        | some divided,some acquired =>
          if divided == acquired then
            fact analogySource "Die bezeichnete Sicherheit wurde innerhalb derselben Zeitmarke erst nach der Teilung erlangt"
              s.tookPlaceAfterPartitionWithinSameTick
          else .check "Die konkret bezeichnete Sicherheit wurde nach der Teilung erlangt" (divided < acquired)
        | _,_ => gap analogySource "Zeitpunkte der Teilung und des konkret bezeichneten Sicherheitserwerbs sind zugeordnet"),
        fact analogySource "Die Sicherheit wurde durch die konkret bezeichnete gesetzliche Maßnahme erlangt" s.obtainedThroughThisRoute]
    | none => gap analogySource "Eine bezeichnete Sicherung in der beschränkten Haftungsmasse ist geprüft"]

def AnalogyReview.finalJudgmentEffect (r : AnalogyReview) : Guard :=
  let d := r.personal.survivingDebt
  .all [r.invoked,
    match r.otherJudgment with
    | some j =>
      if j.partition != d.partitionId || j.spouse != r.personal.spouse then
        gap analogySource "Die Verurteilung ist demselben beschränkt haftenden Ehegatten und denselben zugeteilten Gegenständen zugeordnet"
      else .all [
        .check "Entscheidung, Verbindlichkeit und ein anderer Gläubiger sind konkret bezeichnet"
          (!j.order.isEmpty && !j.relevantDebt.isEmpty && !j.priorCreditor.isEmpty && j.priorCreditor != d.debt.key.creditor),
        j.becameFinal.byCutoff analogySource "Die Verurteilung zugunsten des anderen Gläubigers ist rechtskräftig" d.assessedAt,
        (match d.partition.time,j.becameFinal.time with
        | some partitioned,some final =>
          .check "Die Rechtskraft liegt im Zeitraum der konkret beschränkten Haftung" (partitioned ≤ final)
        | _,_ => gap analogySource "Rechtskraft und Teilung sind zeitlich zugeordnet"),
        fact analogySource "Die Verurteilung veranlasst die Befriedigung aus den aufgrund genau dieser Teilung haftenden Gegenständen"
          j.specificallyObligesSatisfactionFromSameAssets]
    | none => gap analogySource "Eine einschlägige rechtskräftige Verurteilung zugunsten eines anderen Gläubigers ist geprüft"]

def AnalogyReview.rules (r : AnalogyReview) (object : AllocatedObject) : List (Branch String) :=
  let d := r.personal.survivingDebt
  let subject := d.debt.key.id ++ " / " ++ d.debt.key.creditor ++ " / " ++ r.personal.spouse
  let time := some d.assessedAt
  [emit "duerftigkeitseinrede-nur-soweit-zugeteilte-gegenstaende-nicht-ausreichen" subject
    (if r.shortageEstablished.established then s!"Die Befriedigung kann entsprechend § 1990 Absatz 1 im Umfang von {r.shortfall} Cent verweigert werden."
      else "Die entsprechend geprüfte Dürftigkeitseinrede begrenzt die Befriedigung auf die verfügbare beschränkte Haftungsmasse.")
    [analogySource] r.mayRefuse time,
   emit "herausgabe-zugeteilter-gegenstaende-zur-zwangsvollstreckung" (subject ++ " / " ++ object.item)
    "Bei berechtigt geltend gemachter Einrede ist der zugeteilte Gegenstand zum Zweck der Befriedigung des Gläubigers durch Zwangsvollstreckung herauszugeben."
    [analogySource,allottedSource] (.all [r.invoked,object.within r.personal]) (r.invocation.bind (·.invoked.time)),
   emit "erfasste-spaetere-sicherheit-laesst-duerftigkeitseinrede-bestehen" (subject ++ " / " ++ object.item)
    "Die konkret nach Teilung erlangte Sicherheit schließt die hier nachgewiesene Dürftigkeitseinrede entsprechend § 1990 Absatz 2 nicht aus."
    [analogySource] (r.laterSecurity object) time,
   emit "entsprechende-verantwortlichkeit-und-aufwendungsersatz-bei-einrede" subject
    "Für die Verantwortlichkeit und den Aufwendungsersatz gelten nach Ausübung der Einrede die §§ 1978 und 1979 entsprechend."
    [analogySource] r.invoked (r.invocation.bind (·.invoked.time)),
   emit "durch-vereinigung-erloschenes-verhaeltnis-gilt-gegenueber-glaeubiger-als-fortbestehend" subject
    "Das konkret durch eine entsprechend einschlägige Vereinigung erloschene Rechtsverhältnis gilt zwischen diesen Parteien als nicht erloschen."
    [analogySource] (.all [r.invoked,fact analogySource
      "Das konkret bezeichnete Verhältnis erlosch nur durch die entsprechend anwendbare Vereinigung von Rechtspositionen"
      r.mergersOnlyDueToAnalogousUnification]) time,
   emit "anderes-rechtskraeftiges-urteil-wirkt-wie-befriedigung" subject
    "Die bezeichnete rechtskräftige Verurteilung zugunsten des anderen Gläubigers wirkt gegenüber diesem Gläubiger entsprechend wie Befriedigung."
    [analogySource] r.finalJudgmentEffect (r.otherJudgment.bind (·.becameFinal.time)),
   emit "bestimmte-sonderverbindlichkeit-nach-insolvenzrechtlicher-reihenfolge" subject
    "Für die konkret entsprechend berücksichtigte Pflichtteils-, Vermächtnis- oder Auflagenschuld richtet sich die Berichtigung nach ihrer insolvenzrechtlichen Einordnung."
    [analogySource] (.all [r.invoked,
      match r.specialOrder with
      | some (_,established) => fact analogySource "Die genau bezeichnete Schuld ist dieser besonderen gesetzlichen Rangfolge entsprechend zugeordnet" established
      | none => gap analogySource "Der genau bezeichnete Anspruch ist gegebenenfalls nach seinem konkreten besonderen Rechtsgrund eingeordnet"]) time]

inductive HistoricalManagement where
  | sole (management : CommunitySoleManagement.SoleManagement) (thisIsLegallyDecisiveForDebt : Evidence)
  | joint (management : CommunityJointManagement.JointManagement) (thisIsLegallyDecisiveForDebt : Evidence)
  | unknown | disputed
  deriving Repr

inductive InternalAllocation where
  | pool (legallyChargedToPool : Evidence)
  | spouseAlone (spouse : String) (legallyChargedToExactlyThisSpouse : Evidence)
  | unknown | disputed
  deriving Repr

structure ReceiptsAtDivision where
  partition : String
  recipient : String
  receivedAt : Tick
  valueCents : Nat
  entireRelevantNetValueReceived : Evidence := .unknown
  deriving Repr

structure InteriorReview where
  debt : PartitionDebt
  plan : SettlementPlan
  respondent : String
  beneficiary : String
  historical : HistoricalManagement
  allocation : InternalAllocation
  receipts : Option ReceiptsAtDivision := none
  deriving Repr

def InteriorReview.scope (r : InteriorReview) (source : String) : Guard :=
  let c := r.debt.settlement
  let married := c.review.marriage
  .all [
    .check "Die gesetzliche Innenhaftung betrifft beide namentlich verschiedenen Ehegatten derselben Teilung"
      (married.contains r.respondent && married.contains r.beneficiary && r.respondent != r.beneficiary &&
        r.plan.issue == .liabilityBetweenSpouses),
    SettlementContext.sameMassAt c r.plan.context source,
    r.plan.statutoryFor (some r.debt.debt.settlementSubject),
    r.debt.scope source]

def InteriorReview.forPreviousCommunity (r : InteriorReview) (old : Community) (source : String) : Guard :=
  let c := r.debt.settlement
  if old.marriage != c.review.marriage || old.agreement.contract.id != c.review.agreement.contract.id ||
      old.agreement.begins.time != c.review.agreement.begins.time then
    gap source "Die frühere Verwaltungsart ist derjenigen Gütergemeinschaft zugeordnet, aus der diese konkret geteilte Masse stammt"
  else match c.undivided.ended.time with
    | some ended => .check "Die bezeichnete frühere Verwaltung liegt vor Beendigung derselben Gütergemeinschaft" (old.reviewedAt < ended)
    | none => gap source "Die frühere Verwaltung und das Ende derselben Gütergemeinschaft sind zeitlich zugeordnet"

def InteriorReview.poolBurden (r : InteriorReview) (source : String) : Guard :=
  match r.allocation with
  | .pool proven => fact source "Diese Verbindlichkeit fällt im Innenverhältnis konkret der Masse zur Last" proven
  | .spouseAlone party proven =>
    if r.debt.settlement.review.marriage.contains party then
      .deny (fact source "Diese Verbindlichkeit fällt im Innenverhältnis genau diesem Ehegatten allein zur Last" proven)
    else gap source "Die behauptete Einzelzuordnung muss sich auf einen der konkret beteiligten Ehegatten beziehen"
  | .unknown => gap source "Interne Zuordnung dieser bei der Teilung offenen Verbindlichkeit ist geprüft"
  | .disputed => fact source "Innenzuordnung der konkret bezeichneten Verbindlichkeit ist streitig" .disputed

def InteriorReview.soleHalf (r : InteriorReview) : Guard :=
  .all [r.scope soleHalfSource,r.poolBurden soleHalfSource,
    match r.historical with
    | .sole role adequate => .all [r.forPreviousCommunity role.community soleHalfSource,role.authority soleHalfSource,
      .check "Der in Anspruch genommene Ehegatte hatte die frühere Alleinverwaltung" (r.respondent == role.manager),
      fact soleHalfSource "Die konkret festgestellte Alleinverwaltung ist für die gesetzliche Innenhaftung für diese Schuld maßgeblich" adequate]
    | .joint role .yes =>
      if (.all [r.forPreviousCommunity role.community soleHalfSource,role.authority soleHalfSource] : Guard).established then
        .bottom
      else gap soleHalfSource "Die vorgelegte gemeinschaftliche Verwaltung ist dieser konkreten früheren Gütergemeinschaft zugeordnet"
    | .disputed | .joint _ .disputed => fact soleHalfSource "Die rechtlich maßgebliche frühere Verwaltungsart ist streitig" .disputed
    | _ => gap soleHalfSource "Eine für diese Verbindlichkeit maßgebliche frühere Alleinverwaltung ist festgestellt"]

def InteriorReview.receiptsMeasured (r : InteriorReview) : Guard :=
  match r.receipts with
  | some a =>
    if a.partition == r.debt.partitionId && a.recipient == r.beneficiary && r.debt.partition.time == some a.receivedAt then
      amountMeasured soleAllocationSource "Der relevante Gesamtwert des aus der Teilung Erlangten ist für diesen Ehegatten rechtlich bestimmt"
        a.entireRelevantNetValueReceived
    else gap soleAllocationSource "Die Bewertung des konkret Erlangten ist diesem Ehegatten und seiner Teilung zugeordnet"
  | none => gap soleAllocationSource "Umfang des konkret durch Teilung aus dem Gesamtgut Erlangten ist festgestellt"

def InteriorReview.soleByWhatReceived (r : InteriorReview) : Guard :=
  .all [r.soleHalf,r.receiptsMeasured]

def InteriorReview.jointHalf (r : InteriorReview) : Guard :=
  .all [r.scope jointHalfSource,r.poolBurden jointHalfSource,
    match r.historical with
    | .joint role adequate => .all [r.forPreviousCommunity role.community jointHalfSource,role.authority jointHalfSource,
      fact jointHalfSource "Die konkret festgestellte gemeinsame Verwaltung ist für die gesetzliche Innenhaftung für diese Schuld maßgeblich"
        adequate]
    | .sole role .yes =>
      if (.all [r.forPreviousCommunity role.community jointHalfSource,role.authority jointHalfSource] : Guard).established then
        .bottom
      else gap jointHalfSource "Die vorgelegte Alleinverwaltung ist dieser konkreten früheren Gütergemeinschaft zugeordnet"
    | .disputed | .sole _ .disputed => fact jointHalfSource "Rechtlich maßgebliche frühere Verwaltungsart ist streitig" .disputed
    | _ => gap jointHalfSource "Die rechtlich maßgebliche frühere gemeinschaftliche Verwaltung ist festgestellt"]

def InteriorReview.fullIndemnity (r : InteriorReview) : Guard :=
  .all [r.scope onlyDebtSource,
    match r.allocation with
    | .spouseAlone person proven => .all [
      .check "Der in Anspruch genommene Ehegatte ist rechtlich der alleinige Träger der konkreten internen Schuld"
        (r.respondent == person),
      fact onlyDebtSource "Die im Teilungszeitpunkt offene Verbindlichkeit fällt im Innenverhältnis genau diesem Ehegatten allein zur Last"
        proven]
    | .pool proven => .deny (fact onlyDebtSource "Diese Verbindlichkeit fällt im Innenverhältnis konkret der Masse zur Last" proven)
    | .unknown => gap onlyDebtSource "Die alleinige interne Last gerade dieses Ehegatten für diese Schuld ist festgestellt"
    | .disputed => fact onlyDebtSource "Die Zuordnung der konkreten Innenlast ist streitig" .disputed]

def InteriorReview.confirmedLimitsHalfCents (r : InteriorReview) : List Nat :=
  let halfDebt := r.debt.debt.outstandingCents
  (if (r.soleHalf.established || r.jointHalf.established) && (r.debt.measuredAtDivision soleHalfSource).established
    then [halfDebt] else []) ++
    (if r.soleByWhatReceived.established then [(r.receipts.map (fun a => 2 * a.valueCents)).getD 0] else []) ++
    (if r.fullIndemnity.established then [0] else [])

def InteriorReview.confirmedMaximumHalfCents (r : InteriorReview) : Option Nat :=
  match r.confirmedLimitsHalfCents with
  | first :: more => some (more.foldl min first)
  | [] => none

structure CreditorDemand where
  debt : DebtKey
  addressedTo : String
  dated : Event
  amountCents : Nat
  confirmedDemandForThisDebt : Evidence := .unknown
  deriving Repr

def InteriorReview.protectedExcess (r : InteriorReview) (demand : CreditorDemand) : Option Nat :=
  r.confirmedMaximumHalfCents.map (fun limit => 2 * demand.amountCents - limit)

def InteriorReview.excessEstablished (r : InteriorReview) (demand : CreditorDemand) : Guard :=
  let amountFor := fun source => amountMeasured source
    "Der konkret von diesem Gläubiger geforderte Betrag ist festgestellt" demand.confirmedDemandForThisDebt
  let overHalf := fun applicable source => awaitedAmount
    (.all [applicable,amountFor source,r.debt.measuredAtDivision source])
    "Die Forderung übersteigt die Hälfte des im Teilungszeitpunkt maßgeblichen Schuldbetrags"
    (r.debt.debt.outstandingCents < 2 * demand.amountCents)
  .all [
    .check "Der Gläubiger fordert konkret die beim Teilungsvorgang offene Schuld vom geschützten Ehegatten"
      (demand.debt == r.debt.debt.key && demand.addressedTo == r.beneficiary),
    demand.dated.byCutoff jointHalfSource "Die Forderung des Gläubigers ist bis zum Prüfzeitpunkt nachgewiesen" r.debt.assessedAt,
    (match r.debt.partition.time,demand.dated.time with
    | some partitioned,some dated =>
      .check "Die Gläubigerforderung betrifft die fortbestehende Schuld im Zeitraum nach der Teilung" (partitioned ≤ dated)
    | _,_ => gap jointHalfSource "Teilung und konkret geprüfte Gläubigerforderung sind zeitlich zugeordnet"),
    .any [
      overHalf r.soleHalf soleHalfSource,
      awaitedAmount (.all [r.soleByWhatReceived,amountFor soleAllocationSource])
        "Die Forderung übersteigt den konkret aus dem Gesamtgut erlangten Wert"
        ((r.receipts.map (·.valueCents)).getD 0 < demand.amountCents),
      overHalf r.jointHalf jointHalfSource,
      awaitedAmount (.all [r.fullIndemnity,amountFor onlyDebtSource])
        "Der Gläubiger verlangt einen positiven Betrag vom intern vollständig zu schützenden Ehegatten" (0 < demand.amountCents)]]

def InteriorReview.excessRule (r : InteriorReview) (demand : CreditorDemand) : Branch String :=
  let alternatives := [(soleHalfSource,r.soleHalf),(soleAllocationSource,r.soleByWhatReceived),
    (jointHalfSource,r.jointHalf),(onlyDebtSource,r.fullIndemnity)]
  let supportedSources := (alternatives.filter fun pair => pair.2.established).map (·.1)
  emit "betrag-der-inanspruchnahme-oberhalb-nachgewiesener-innenhaftungsgrenze"
    (r.debt.debt.key.id ++ " / " ++ r.respondent ++ " / " ++ r.beneficiary)
    (if (r.excessEstablished demand).established then
      s!"Die Inanspruchnahme überschreitet eine belegte Schutzgrenze um mindestens {(r.protectedExcess demand).getD 0} halbe Cent."
     else "Ob und in welcher Höhe die konkrete Forderung eine nachgewiesene Schutzgrenze im Innenverhältnis überschreitet, richtet sich nach der belegten Verwalterrolle und den konkreten Beträgen.")
    (if supportedSources.isEmpty then alternatives.map (·.1) else supportedSources)
    (r.excessEstablished demand) demand.dated.time

def InteriorReview.rules (r : InteriorReview) : List (Branch String) :=
  let subject := r.debt.debt.key.id ++ " / " ++ r.respondent ++ " / " ++ r.beneficiary
  let time := r.debt.partition.time
  let debtText := if (r.debt.measuredAtDivision soleHalfSource).established then
    s!" Der hälftige Betrag entspricht exakt {r.debt.debt.outstandingCents} halben Cent."
    else " Der genaue hälftige Betrag bleibt bis zur Bewertung offen."
  [emit "alleinverwalter-steht-oberhalb-der-halben-gesamtgutsschuld-ein" subject
    ("Der frühere Alleinverwalter muss den anderen Ehegatten im Innenverhältnis vor einer Inanspruchnahme über die halbe Verbindlichkeit hinaus schützen." ++ debtText)
    [soleHalfSource] r.soleHalf time,
   emit "alleinverwalter-steht-oberhalb-des-aus-der-masse-erlangten-ein" subject
    (if r.soleByWhatReceived.established then
      s!"Der frühere Alleinverwalter muss über den Wert des Erlangten von {(r.receipts.map (·.valueCents)).getD 0} Cent hinaus einstehen."
     else "Der frühere Alleinverwalter muss außerdem vor einer Belastung über den rechtlich maßgeblichen Wert des konkret Erlangten hinaus schützen.")
    [soleAllocationSource] r.soleByWhatReceived time,
   emit "bei-gemeinschaftlicher-verwaltung-jeweils-einstehen-oberhalb-halber-gesamtgutsschuld" subject
    ("Bei früherer gemeinschaftlicher Verwaltung hat der bezeichnete Ehegatte dem anderen gegenüber für den Schutz über die Hälfte hinaus einzustehen." ++ debtText)
    [jointHalfSource] r.jointHalf time,
   emit "alleiniger-interner-schuldtraeger-muss-anderen-vollstaendig-freistellen" subject
    "Der im Innenverhältnis allein verpflichtete Ehegatte hat dafür einzustehen, dass der andere wegen dieser Verbindlichkeit vom Gläubiger nicht in Anspruch genommen wird."
    [onlyDebtSource] r.fullIndemnity time]

end GermanLegalLean.BGB.CommunityPostDivision
