import GermanLegalLean.Statutes.BGB.CommunityLiquidationAssets
import GermanLegalLean.Statutes.BGB.CommunityJointInternalDebts
import GermanLegalLean.Statutes.BGB.CommunityJointSettlement

namespace GermanLegalLean.BGB.CommunityLiquidationBalances

open FamilySupport CommunityLiquidation CommunityLiquidationAssets
open CommunityAssetHoldings (Community)
open KinshipAndParentage (Event)

abbrev settleDebtsSource := "bgb.1475.1.1.settle-pool-debts-first"
abbrev reserveSource := "bgb.1475.1.2.retain-required-reserve-for-unmatured-or-disputed-debt"
abbrev ownBurdenSource := "bgb.1475.2.1.internally-sole-debtor-cannot-demand-pool-payment"
abbrev realizationSource := "bgb.1475.3.1.realize-assets-only-as-needed-for-pool-debts"
abbrev equalShareSource := "bgb.1476.1.1.remaining-surplus-divided-equally"
abbrev creditSource := "bgb.1476.2.1.reimbursement-to-pool-credited-against-owing-spouses-share"
abbrev residueSource := "bgb.1476.2.2.unpaid-reimbursement-remains-owed-to-other-spouse"

structure DebtKey where
  id : String
  debtor : String
  creditor : String
  deriving BEq, DecidableEq, Repr

inductive LiabilityBasis where
  | provedDuringJointManagement (review : CommunityJointLiability.PoolReview)
  | provedDuringSoleManagement (review : CommunityDebtLiability.PoolDebtReview)
  | other (ground : String) (reviewedForThisCommunity : Evidence)
  | unknown | disputed
  deriving Repr

inductive InternalBurden where
  | jointAssessment (review : CommunityJointInternalDebts.InternalDebtReview) (stillApplies : Evidence)
  | soleAssessment (review : CommunityInternalDebts.InternalDebtReview) (stillApplies : Evidence)
  | current (debt : DebtKey) (atTime : Tick) (spouse : String) (solelyBearsDebt : Evidence)
  | unknown | disputed
  deriving Repr

structure Reserve where
  debt : DebtKey
  atTime : Tick
  neededCents : Nat
  retainedCents : Nat
  requirementEstablished : Evidence := .unknown
  actualRetentionEstablished : Evidence := .unknown
  deriving Repr

structure AlternativeDebtHandling where
  agreement : String
  debt : DebtKey
  balanceAt : Tick
  excludedFromSurplusCents : Nat
  treatmentConformsToOperativeAgreement : Evidence := .unknown
  deriving Repr

structure PoolDebt where
  key : DebtKey
  agreement : String
  balanceAt : Tick
  outstandingCents : Nat
  basis : LiabilityBasis
  balanceEstablished : Evidence := .unknown
  isDue : Evidence := .unknown
  disputedDebt : Evidence := .unknown
  reserve : Option Reserve := none
  burden : InternalBurden := .unknown
  necessaryPoolPayment : Evidence := .unknown
  alternativeHandling : Option AlternativeDebtHandling := none
  deriving Repr

def awaitedAmount (dependencies : Guard) (label : String) (comparison : Bool) : Guard :=
  if dependencies.established then .all [dependencies,.check label comparison] else dependencies

def amountMeasured (source label : String) : Evidence → Guard
  | .yes => fact source label .yes
  | .disputed => fact source label .disputed
  | _ => gap source label

def PoolDebt.settlementSubject (r : PoolDebt) : SettlementSubject :=
  .poolDebt r.key.id r.key.debtor r.key.creditor

def PoolDebt.bound (r : PoolDebt) (c : SettlementContext) (source : String) : Guard :=
  .all [c.phase source,
    .check "Verbindlichkeit, Schuldner, Gläubiger und Bewertungszeitpunkt gehören zu dieser Auseinandersetzungsmasse"
      (!r.key.id.isEmpty && !r.key.creditor.isEmpty && r.key.debtor != r.key.creditor &&
        c.review.marriage.contains r.key.debtor && r.agreement == c.review.agreement.contract.id),
    if r.balanceAt == c.review.reviewedAt then .top
    else gap source "Offener Betrag und rechtlicher Stand der Verbindlichkeit sind zum gewählten Bewertungszeitpunkt bestimmt"]

def PoolDebt.matchesEarlier (r : PoolDebt) (c : SettlementContext) (key : DebtKey) (formerly : Community) : Bool :=
  key == r.key && formerly.marriage == c.undivided.prior.marriage &&
    formerly.agreement.contract.id == r.agreement &&
    formerly.agreement.begins.time == c.undivided.prior.agreement.begins.time &&
    c.undivided.ended.time.any (formerly.reviewedAt < ·)

def PoolDebt.classified (r : PoolDebt) (c : SettlementContext) (source : String) (contingent : Bool := false) : Guard :=
  let qualifiesForReview := fun (observed : Evidence) =>
    if contingent && r.disputedDebt == .yes && (observed == .disputed || observed == .unknown) then .yes else observed
  match r.basis with
  | .provedDuringJointManagement review =>
    let d := review.debt
    if r.matchesEarlier c ⟨d.id,d.debtor,d.creditor⟩ d.management.community then
      ({review with debt.claimAgainstThisSpouse := qualifiesForReview d.claimAgainstThisSpouse}).recoverable
    else gap source "Die frühere Prüfung der Gesamtgutsverbindlichkeit betrifft denselben Schuldgrund und dieselbe Masse"
  | .provedDuringSoleManagement review =>
    let d := review.debt
    if r.matchesEarlier c ⟨d.debt,d.debtor,d.creditor⟩ d.management.community then
      ({review with debt.independentlyEstablishedDebtAgainstExactlyThisSpouse :=
        qualifiesForReview d.independentlyEstablishedDebtAgainstExactlyThisSpouse}).supportedFromPool
    else gap source "Die frühere Prüfung bei Alleinverwaltung betrifft dieselbe Verbindlichkeit und dieselbe Masse"
  | .other ground verified => .all [
    .check "Der andere rechtliche Grund der konkret zugeordneten Gesamtgutsverbindlichkeit ist bezeichnet" !ground.isEmpty,
    fact source "Nach der gesonderten Beurteilung ist die Verbindlichkeit im maßgeblichen Umfang dieser Masse zugeordnet" verified]
  | .unknown => gap source "Zugehörigkeit der konkret bezeichneten Verbindlichkeit zum Gesamtgut ist geprüft"
  | .disputed => fact source "Die Zuordnung der konkret bezeichneten Verbindlichkeit zum Gesamtgut ist streitig" .disputed

def PoolDebt.reserveNeed (r : PoolDebt) (c : SettlementContext) : Guard := .all [
  r.bound c reserveSource,r.classified c reserveSource true,
  .any [
    .all [awaitedAmount
      (amountMeasured reserveSource "Der konkret bezifferte offene Betrag dieser Verbindlichkeit ist geprüft" r.balanceEstablished)
      "Ein positiver Betrag ist noch offen" (0 < r.outstandingCents),
      .deny (fact reserveSource "Die konkret bezeichnete Verbindlichkeit ist bereits fällig" r.isDue)],
    fact reserveSource "Die konkret bezeichnete Verbindlichkeit ist streitig" r.disputedDebt]]

def PoolDebt.measuredReserve (r : PoolDebt) (c : SettlementContext) : Guard :=
  match r.reserve with
  | some assessed =>
    if assessed.debt != r.key || assessed.atTime != c.review.reviewedAt then
      gap reserveSource "Bewerteter Sicherungsbedarf gehört genau dieser Forderung und diesem Prüfzeitpunkt"
    else amountMeasured reserveSource "Der konkret bezifferte Umfang der erforderlichen Zurückbehaltung ist rechtlich bestimmt"
      assessed.requirementEstablished
  | none => gap reserveSource "Der Umfang der erforderlichen Zurückbehaltung ist für diese Forderung bestimmt"

def PoolDebt.reserveHeld (r : PoolDebt) (c : SettlementContext) : Guard :=
  .all [r.reserveNeed c,r.measuredReserve c,
    match r.reserve with
    | some secured =>
      let measured := r.measuredReserve c
      if measured.established && secured.neededCents == 0 then measured else
        awaitedAmount (.all [measured,
          fact reserveSource "Die konkret zugeordneten Mittel sind für diese Verbindlichkeit tatsächlich wirksam zurückbehalten"
            secured.actualRetentionEstablished])
          "Die tatsächlich zurückbehaltenen Mittel decken den konkreten Sicherungsbedarf" (secured.neededCents ≤ secured.retainedCents)
    | none => gap reserveSource "Die für diese Verbindlichkeit tatsächlich zurückbehaltenen Mittel sind bestimmt"]

def PoolDebt.toPay (r : PoolDebt) (c : SettlementContext) : Guard := .all [
  r.bound c settleDebtsSource,r.classified c settleDebtsSource,
  awaitedAmount
    (amountMeasured settleDebtsSource "Der offene Betrag der konkret zugeordneten Forderung zum Bewertungszeitpunkt ist beziffert"
      r.balanceEstablished)
    "Die fällige Forderung hat einen positiven noch offenen Betrag" (0 < r.outstandingCents),
  fact settleDebtsSource "Die konkret bezeichnete Verbindlichkeit ist fällig" r.isDue,
  .deny (fact settleDebtsSource "Die konkret bezeichnete Verbindlichkeit ist streitig" r.disputedDebt)]

def PoolDebt.onlyChargedTo (r : PoolDebt) (c : SettlementContext) (person : String) : Guard :=
  let source := ownBurdenSource
  match r.burden with
  | .jointAssessment review still =>
    let d := review.pool.debt
    if r.matchesEarlier c ⟨d.id,d.debtor,d.creditor⟩ d.management.community then
      .all [.check "Der verlangende Ehegatte ist der insoweit allein belastete Schuldner" (person == d.debtor),
        review.individuallyAssigned,
        fact source "Diese konkrete Einzelzuordnung besteht bei der Auseinandersetzung fort" still]
    else gap source "Die beurteilte Innenlast gehört genau zur Forderung dieses Gläubigers und dieser Masse"
  | .soleAssessment review still =>
    let d := review.pool.debt
    if r.matchesEarlier c ⟨d.debt,d.debtor,d.creditor⟩ d.management.community then
      .all [.check "Der verlangende Ehegatte ist der insoweit allein belastete Schuldner" (person == d.debtor),
        review.individuallyAssigned,
        fact source "Diese konkrete Einzelzuordnung aus der Zeit der Alleinverwaltung besteht in der Auseinandersetzung fort" still]
    else gap source "Die frühere Innenzuordnung betrifft genau die konkrete Forderung und Bewertungsmasse"
  | .current key atTime party only =>
    if key == r.key && atTime == c.review.reviewedAt && c.review.marriage.contains party then
      .all [.check "Der verlangende Ehegatte ist die Person, der diese Verbindlichkeit allein zur Last fällt" (person == party),
        fact source "Dieser Ehegatte trägt die konkret bezeichnete Verbindlichkeit im Innenverhältnis allein" only]
    else gap source "Der Beleg zur internen Einzelzuordnung betrifft die konkrete Verbindlichkeit zum maßgeblichen Zeitpunkt"
  | .unknown => gap source "Eine alleinige interne Belastung eines Ehegatten ist für diese Verbindlichkeit geprüft"
  | .disputed => fact source "Die interne Einzelzuordnung ist streitig" .disputed

structure DebtReview where
  plan : SettlementPlan
  debt : PoolDebt
  deriving Repr

def DebtReview.statutoryScope (r : DebtReview) : Guard := .all [
  .check "Für diesen Schritt ist die gesetzliche Berichtigung der Gesamtgutsverbindlichkeiten maßgeblich"
    (r.plan.issue == .paymentOfPoolLiabilities),r.plan.statutoryFor (some r.debt.settlementSubject)]

def DebtReview.priority (r : DebtReview) : Guard := .all [
  r.statutoryScope,r.debt.bound r.plan.context settleDebtsSource,r.debt.classified r.plan.context settleDebtsSource,
  awaitedAmount
    (amountMeasured settleDebtsSource "Die konkrete noch offene Gesamtgutsverbindlichkeit hat ihren zugeordneten verbleibenden Betrag"
      r.debt.balanceEstablished)
    "Für diese Verbindlichkeit besteht noch ein positiver Rest" (0 < r.debt.outstandingCents)]

def DebtReview.mustReserve (r : DebtReview) : Guard := .all [
  r.statutoryScope,r.debt.reserveNeed r.plan.context,
  awaitedAmount (r.debt.measuredReserve r.plan.context) "Für diese Verbindlichkeit besteht ein positiver Sicherungsbedarf"
    ((r.debt.reserve.map (·.neededCents)).getD 0 > 0)]

def DebtReview.internalDemandExcluded (r : DebtReview) (requester : String) : Guard :=
  .all [r.priority,r.debt.onlyChargedTo r.plan.context requester]

def DebtReview.rules (r : DebtReview) (requester : String) : List (Branch String) :=
  let key := r.debt.key
  let subject := key.id ++ " / " ++ key.creditor
  let time := some r.plan.context.review.reviewedAt
  let reserveCents := r.debt.reserve.map (·.neededCents)
  [emit "zuerst-ist-diese-gesamtgutsverbindlichkeit-zu-berichtigen" subject
    "Die noch offene Gesamtgutsverbindlichkeit ist vor der Verteilung des Überschusses im gesetzlichen Verfahren zu berücksichtigen."
    [settleDebtsSource] r.priority time,
   emit "faellige-unstreitige-gesamtgutsverbindlichkeit-ist-zu-berichtigen" subject
    s!"Die offene fällige und unstreitige Gesamtgutsverbindlichkeit in Höhe von {r.debt.outstandingCents} Cent ist zu berichtigen."
    [settleDebtsSource] (.all [r.statutoryScope,r.debt.toPay r.plan.context]) time,
   emit "zurueckbehaltung-fuer-nicht-faellige-oder-streitige-gesamtgutsverbindlichkeit" subject
    (match reserveCents with
     | some cents => s!"Zur Berichtigung der konkret bezeichneten Verbindlichkeit sind {cents} Cent zurückzubehalten."
     | none => "Der konkret für diese nicht fällige oder streitige Verbindlichkeit erforderliche Betrag ist zurückzubehalten.")
    [reserveSource] r.mustReserve time,
   emit "intern-allein-belasteter-ehegatte-kann-zahlung-aus-masse-nicht-verlangen" (subject ++ " / " ++ requester)
    "Der bezeichnete Ehegatte kann die Berichtigung aus dem Gesamtgut wegen seiner nachgewiesenen alleinigen Innenlast nicht verlangen."
    [ownBurdenSource] (r.internalDemandExcluded requester) time]

structure LiabilityAccount where
  plan : SettlementPlan
  debts : List PoolDebt
  exhaustiveForThisPool : Evidence := .unknown
  distinctDebtAndReservePositions : Evidence := .unknown
  deriving Repr

def LiabilityAccount.verifiedLedger (r : LiabilityAccount) (source : String) : Guard :=
  let c := r.plan.context
  .all [c.phase source,
    .check "Das Verzeichnis erfasst jede bezeichnete Verbindlichkeit nur einmal"
      (decide (r.debts.map (·.key)).Nodup),
    .all (r.debts.map (fun d => d.bound c source)),
    amountMeasured source "Sämtliche für diesen Schritt maßgeblichen Gesamtgutsverbindlichkeiten sind erfasst" r.exhaustiveForThisPool,
    amountMeasured source "Verbindlichkeiten und hierfür gesondert zurückbehaltene Beträge sind ohne Doppelzählung erfasst"
      r.distinctDebtAndReservePositions]

def LiabilityAccount.bound (r : LiabilityAccount) (source : String) : Guard := .all [
  .check "Das Verzeichnis dient der Berichtigung genau der zugeordneten Gesamtgutsverbindlichkeiten"
    (r.plan.issue == .paymentOfPoolLiabilities),r.verifiedLedger source]

def LiabilityAccount.requiresPoolPayment (r : LiabilityAccount) (d : PoolDebt) : Guard := .all [
  r.plan.statutoryFor (some d.settlementSubject),d.toPay r.plan.context,
  fact realizationSource "Die zu berichtigende Schuld ist im konkret geprüften Umfang aus der Masse zu bedienen" d.necessaryPoolPayment]

def LiabilityAccount.amountForPayment (r : LiabilityAccount) : Nat :=
  (r.debts.map (fun d => if (r.requiresPoolPayment d).established then d.outstandingCents else 0)).sum

def LiabilityAccount.paymentCoverage (r : LiabilityAccount) : Guard := .all [
  r.bound realizationSource,
  .all (r.debts.map (fun d =>
    let payment := r.requiresPoolPayment d
    .any [payment,.deny payment]))]

structure CashReview where
  account : LiabilityAccount
  availableCents : Nat
  cashLegallyAvailableForThisLedger : Evidence := .unknown
  deriving Repr

def CashReview.gapToCover (r : CashReview) : Nat := r.account.amountForPayment - r.availableCents

def CashReview.measured (r : CashReview) : Guard := .all [
  r.account.paymentCoverage,
  amountMeasured realizationSource
    "Die einsetzbaren Geldmittel sind nach Zuordnung vereinbarter Zahlungen für die gesetzlich zu berichtigenden Schulden geprüft"
    r.cashLegallyAvailableForThisLedger]

def CashReview.mustRealize (r : CashReview) : Guard :=
  if r.account.paymentCoverage.established && r.account.amountForPayment == 0 then
    .all [r.account.paymentCoverage,.check "Aus dem Gesamtgut sind gesetzlich keine offenen Zahlungen zu leisten" false]
  else awaitedAmount r.measured "Zur Berichtigung dieser Gesamtgutsverbindlichkeiten fehlen einsetzbare Geldmittel"
    (0 < r.gapToCover)

def CashReview.rule (r : CashReview) : Branch String :=
  let c := r.account.plan.context
  emit "gesamtgut-insoweit-in-geld-umsetzen-wie-zur-schuldenberichtigung-erforderlich"
    c.review.agreement.contract.id
    (if r.measured.established then
      s!"Die geprüfte Berichtigung erfordert die Umsetzung von Gesamtgutsvermögen bis zur berechneten Deckungslücke von {r.gapToCover} Cent."
     else "Umfang einer erforderlichen Umsetzung von Gesamtgutsvermögen für die konkret noch zu berichtigenden Schulden.")
    [realizationSource] r.mustRealize (some c.review.reviewedAt)

def PoolDebt.paid (r : PoolDebt) (c : SettlementContext) : Guard := .all [
  r.bound c equalShareSource,
  awaitedAmount
    (amountMeasured equalShareSource "Die bezifferte Restschuld ist nach der Berichtigung oder einem rechtlich gleichwertigen Erlöschen festgestellt"
      r.balanceEstablished)
    "Der geprüfte offene Betrag ist null" (r.outstandingCents == 0),
  .deny (fact equalShareSource "Eine fortbestehende Einwendung erfordert noch eine Sicherung" r.disputedDebt)]

def PoolDebt.handledAsAgreed (r : PoolDebt) (plan : SettlementPlan) : Guard :=
  let c := plan.context
  .all [plan.departureFor (some r.settlementSubject),
    match plan.alternatives,r.alternativeHandling with
    | .identified agreement _,some assessment | .limitedTo agreement _ _,some assessment =>
      if assessment.agreement == agreement.id && assessment.debt == r.key && assessment.balanceAt == c.review.reviewedAt then
        amountMeasured equalShareSource "Die konkrete Verbindlichkeit ist nach der wirksamen Abrede behandelt. Der auszusondernde Betrag ist geprüft"
          assessment.treatmentConformsToOperativeAgreement
      else gap equalShareSource "Die beurteilte abweichende Behandlung gehört zur selben Abrede, konkreten Verbindlichkeit und Bewertungszeit"
    | _,_ => gap equalShareSource "Vollzug der konkreten Abrede über diese Verbindlichkeit und berücksichtigter Betrag sind geprüft"]

def LiabilityAccount.statutoryReserve (r : LiabilityAccount) (d : PoolDebt) : Guard :=
  .all [r.plan.statutoryFor (some d.settlementSubject),d.reserveHeld r.plan.context]

def LiabilityAccount.verifiedReserve (r : LiabilityAccount) (d : PoolDebt) : Nat :=
  if (d.handledAsAgreed r.plan).established then
    (d.alternativeHandling.map (·.excludedFromSurplusCents)).getD 0
  else if (r.statutoryReserve d).established then (d.reserve.map (·.neededCents)).getD 0 else 0

def LiabilityAccount.securedRequiredCents (r : LiabilityAccount) : Nat :=
  (r.debts.map (r.verifiedReserve ·)).sum

def LiabilityAccount.readyForSurplus (r : LiabilityAccount) : Guard :=
  .all [r.bound equalShareSource,.all (r.debts.map fun d =>
    .any [d.paid r.plan.context,r.statutoryReserve d,d.handledAsAgreed r.plan])]

inductive ReplacementBalance where
  | replacement (id : String) (payer : String) (amountCents : Nat) (asOf : Tick) (outstandingProven : Evidence)
  | noneOwed (checked : Evidence)
  | unknown | disputed
  deriving Repr

def ReplacementBalance.amount : ReplacementBalance → Nat
  | .replacement _ _ cents _ _ => cents
  | _ => 0

def ReplacementBalance.id : ReplacementBalance → Option String
  | .replacement claim .. => some claim
  | _ => none

def ReplacementBalance.confirmed (r : ReplacementBalance) (c : SettlementContext) (spouse : String) : Guard :=
  let source := creditSource
  match r with
  | .replacement id payer cents atTime verified =>
    if payer != spouse || atTime != c.review.reviewedAt || id.isEmpty then
      gap source "Der Ersatzbetrag ist dem konkreten Ehegatten und Bewertungszeitpunkt der Auseinandersetzung zugeordnet"
    else awaitedAmount
      (amountMeasured source "Der konkret bezifferte ausstehende Ersatz ist dem Gesamtgut rechtlich geschuldet und dem geprüften Ehegatten zugeordnet"
        verified)
      "Der offene Ersatzbetrag ist positiv" (0 < cents)
  | .noneOwed .yes => fact source "Für diesen Ehegatten ist überprüft, dass kein Ersatz mehr zum Gesamtgut geschuldet wird" .yes
  | .noneOwed .disputed | .disputed => fact source "Ersatzposition für das konkret bezeichnete Gesamtgut ist streitig" .disputed
  | _ => gap source "Ob ein ausstehender Ersatz zum Gesamtgut besteht, ist für diesen Ehegatten geprüft"

structure SurplusReview where
  plan : SettlementPlan
  liabilityAccount : LiabilityAccount
  remainingGrossCents : Nat
  firstSpouseReplacement : ReplacementBalance
  secondSpouseReplacement : ReplacementBalance
  grossAfterActualPaymentsIncludingReserveButExcludesReplacements : Evidence := .unknown
  deriving Repr

def SurplusReview.distributableBeforeCredit (r : SurplusReview) : Nat :=
  r.remainingGrossCents - r.liabilityAccount.securedRequiredCents

def SurplusReview.allocatedHalfCents (r : SurplusReview) : Nat :=
  r.distributableBeforeCredit + r.firstSpouseReplacement.amount + r.secondSpouseReplacement.amount

def SurplusReview.scope (r : SurplusReview) : Guard :=
  let c := r.plan.context
  let d := r.liabilityAccount.plan.context
  let married := c.review.marriage
  let ready := r.liabilityAccount.readyForSurplus
  let measuredRemainder := amountMeasured equalShareSource
    "Das verbliebene Vermögen ist nach geleisteten Zahlungen mit den zurückbehaltenen Beträgen und ohne die offenen Ersatzforderungen erfasst"
    r.grossAfterActualPaymentsIncludingReserveButExcludesReplacements
  .all [
    .check "Der konkrete Schritt dient der Ermittlung des für die gesetzliche Überschussverteilung verfügbaren Werts"
      (r.plan.issue == .divisionOfSurplus),
    SettlementContext.sameMassAt c d equalShareSource,
    r.plan.statutoryProcedure,
    awaitedAmount (.all [ready,measuredRemainder])
      "Zurückbehaltene Beträge sind im erfassten Restbestandswert enthalten"
      (r.liabilityAccount.securedRequiredCents ≤ r.remainingGrossCents),
    r.firstSpouseReplacement.confirmed c married.first,r.secondSpouseReplacement.confirmed c married.second,
    if r.firstSpouseReplacement.id.isSome && r.firstSpouseReplacement.id == r.secondSpouseReplacement.id then
      fact creditSource "Dieselbe Ersatzforderung ist widersprüchlich beiden Ehegatten zugerechnet" .disputed
    else .top]

def SurplusReview.shareDetermined (r : SurplusReview) : Guard :=
  awaitedAmount r.scope "Der wirtschaftlich zu teilende Überschuss einschließlich offener Ersatzpositionen ist positiv"
    (0 < r.allocatedHalfCents)

def SurplusReview.rule (r : SurplusReview) : Branch String :=
  let c := r.plan.context
  emit "positiver-ueberschuss-bei-auseinandersetzung-wird-haelftig-verteilt"
    c.review.agreement.contract.id
    (if r.scope.established then
      s!"Jeder Ehegatte hat vor der Anrechnung einen Anteil von {r.allocatedHalfCents} halben Cent (½ Cent je Einheit)."
     else "Ein nach der Berichtigung verbleibender Überschuss ist vor einer etwaigen Anrechnung hälftig zu teilen.")
    [equalShareSource] r.shareDetermined (some c.review.reviewedAt)

structure CreditReview where
  surplus : SurplusReview
  payer : String
  other : String
  asOf : Tick
  offsetAppliedOnCompletedDivision : Option (Tick × Nat × Evidence) := none
  residualOutstandingAtAssessment : Evidence := .unknown
  deriving Repr

def CreditReview.owedCents (r : CreditReview) : Nat :=
  let marriage := r.surplus.plan.context.review.marriage
  if r.payer == marriage.first then r.surplus.firstSpouseReplacement.amount
  else if r.payer == marriage.second then r.surplus.secondSpouseReplacement.amount else 0

def CreditReview.applies (r : CreditReview) : Guard :=
  let c := r.surplus.plan.context.review
  .all [
    .check "Ersatzpflichtiger und anderer Ehegatte sind für den bezeichneten Anteil bestimmt"
      (c.marriage.contains r.payer && c.marriage.contains r.other && r.payer != r.other &&
        c.reviewedAt ≤ r.asOf && r.asOf ≤ c.agreement.contract.asOf),
    awaitedAmount r.surplus.shareDetermined "Die konkret zugeordnete Ersatzschuld zum Gesamtgut ist positiv" (0 < r.owedCents)]

def CreditReview.creditHalfCents (r : CreditReview) : Nat :=
  min (2 * r.owedCents) r.surplus.allocatedHalfCents

def CreditReview.remainingHalfCents (r : CreditReview) : Nat := 2 * r.owedCents - r.creditHalfCents

def CreditReview.residualOwed (r : CreditReview) : Guard :=
  let c := r.surplus.plan.context.review
  .all [
    awaitedAmount r.applies "Nach vollständiger Anrechnung verbleibt ein ungedeckter Ersatzbetrag" (0 < r.remainingHalfCents),
    fact residueSource "Der verbleibende Ersatzanspruch ist unter Berücksichtigung späterer Leistungen zum Bewertungszeitpunkt noch offen"
      r.residualOutstandingAtAssessment,
    match r.offsetAppliedOnCompletedDivision with
    | some (atTime,credited,verified) => .all [
      .check "Die tatsächlich vollendete Teilung und Anrechnung sind zeitlich zugeordnet"
        (c.reviewedAt ≤ atTime && atTime ≤ r.asOf),
      awaitedAmount r.applies "Die vollzogene Anrechnung entspricht dem konkret geprüften Betrag" (credited == r.creditHalfCents),
      fact residueSource "Der vorgesehene Betrag wurde bei der konkret abgeschlossenen Teilung tatsächlich auf den Anteil angerechnet"
        verified]
    | none => gap residueSource "Vollzug der Teilung und Höhe der tatsächlich vollzogenen Anrechnung sind geprüft"]

def CreditReview.rules (r : CreditReview) : List (Branch String) :=
  let subject := r.surplus.plan.context.review.agreement.contract.id ++ " / " ++ r.payer
  [emit "ersatz-zum-gesamtgut-auf-eigenen-anteil-anrechnen" subject
    (if r.applies.established then s!"Auf den Anteil des ersatzpflichtigen Ehegatten sind {r.creditHalfCents} halbe Cent anzurechnen."
      else "Eine konkret festgestellte Ersatzschuld ist im gesetzlichen Umfang auf den Anteil des verpflichteten Ehegatten anzurechnen.")
    [creditSource] r.applies (some r.surplus.plan.context.review.reviewedAt),
   emit "nach-anrechnung-ungedeckter-ersatz-bleibt-anderem-ehegatten-geschuldet" subject
    (if r.applies.established then
      s!"Der ungedeckte Ersatzbetrag von {r.remainingHalfCents} halben Cent bleibt der konkret bezeichneten anderen Person geschuldet."
     else "Eine nach der tatsächlich vollzogenen Anrechnung offene Ersatzschuld bleibt der konkret bezeichneten anderen Person geschuldet.")
    [residueSource] r.residualOwed (some r.asOf)]

end GermanLegalLean.BGB.CommunityLiquidationBalances
