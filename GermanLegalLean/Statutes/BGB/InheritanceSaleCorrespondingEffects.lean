import GermanLegalLean.Statutes.BGB.InheritanceSaleCreditorProtection

namespace GermanLegalLean.BGB.InheritanceSaleCorrespondingEffects

open CompulsoryShareBasics (fact gap)
open PerformanceBreach (Occurrence)
open InheritanceSaleAgreement (Key)
open InheritanceSaleAnalogies (Assessment earlierSaleSource otherAgreementSource)
open InheritanceSaleDelivery (Money)
open InheritanceSaleInternalAccounts
open InheritanceSaleCreditorProtection

inductive Question where
  | internalDebt | useAndBurden | lossRisk | expenses
  | externalDebt | liabilityExtent | inventory | notice | inspection
  deriving BEq, Repr

structure EffectKey where
  agreement : Key
  eventId : String
  effectiveAt : Tick
  deriving BEq, Repr

structure EffectAssessment where
  target : EffectKey
  question : Question
  statutoryReferenceOrReason : String
  legalConnectionForThisEffect : Evidence := .unknown
  deriving Repr

/-- Beim vertraglichen Weiterverkauf ergibt sich der zeitliche Bezug unmittelbar
    aus der geprüften wirksamen Kaufabrede. Bei anderen Veräußerungsverträgen
    bleibt die Anknüpfung der jeweils ausgewerteten Folge eine eigene Feststellung. -/
structure Basis where
  assessment : Assessment
  correspondingTiming : List EffectAssessment := []

def Basis.context (b : Basis) : Transfer := .corresponding b.assessment

def Basis.key (b : Basis) : EffectKey :=
  ⟨b.context.review.contract.key, b.context.event.name, b.context.event.atTime⟩

def Basis.source (b : Basis) : String :=
  if b.context.review.contract.kind == .sale then earlierSaleSource else otherAgreementSource

def Basis.timing (b : Basis) (q : Question) : Guard :=
  let s := b.source
  if b.context.review.contract.kind == .sale then .top
  else match b.correspondingTiming.filter (fun v => v.target == b.key && v.question == q) with
  | [] => gap s "Zeitliche Anknüpfung dieser entsprechend angewandten Rechtsfolge für die konkrete andere Veräußerung ist rechtlich beurteilt"
  | [entry] => .all [
    .check "Rechtlicher Grund der zeitlichen Anknüpfung ist in der Fallakte bezeichnet"
      !entry.statutoryReferenceOrReason.isEmpty,
    fact s "Für diese konkrete Rechtsfolge ist das bezeichnete Wirksamkeitsereignis der anderen Veräußerung maßgeblich"
      entry.legalConnectionForThisEffect]
  | _ => fact s "Für dieselbe Rechtsfolge der anderen Veräußerung liegen mehrfache zeitliche Beurteilungen vor" .disputed

def Basis.applies (b : Basis) (q : Question) : Guard := .all [b.context.valid, b.timing q]

def Basis.subject (b : Basis) : String :=
  let a := b.context.review.contract
  a.deed ++ " · " ++ a.estate.estate ++ " · " ++ a.seller ++ " · " ++ a.buyer

private def corresponding (b : Basis) (id source subject outcome : String) (guard : Guard)
    (time : Option Tick) : Branch String :=
  ⟨id, [b.source,source], b.subject ++ " · " ++ subject, outcome, guard,
    if guard.established then time else none⟩

private def amountText (q : Option Money) (message noAmount : String) : String :=
  q.elim noAmount (fun m => message ++ m.text ++ ".")

inductive PeriodAssignment where
  | sellerUse | sellerBurden
  deriving BEq, Repr

structure IndependentPriorPeriod where
  agreement : EffectKey
  position : String
  first : Tick
  firstExcluded : Tick
  referenceDebt : Option DebtKey
  party : String
  assignment : PeriodAssignment
  independentGround : String
  legallyCoversTheEntireEarlierPeriod : Evidence := .unknown
  deriving Repr

def IndependentPriorPeriod.bound (w : IndependentPriorPeriod) (b : Basis) (f : Flow)
    (assignment : PeriodAssignment) (source : String) : Guard :=
  if w.agreement != b.key || w.position != f.position || w.first != f.startAt ||
      w.firstExcluded != f.firstExcluded || w.party != b.key.agreement.seller ||
      w.referenceDebt != f.debtLink || w.assignment != assignment || w.independentGround.isEmpty then
    gap source "Eigenständige frühere Zuordnung betrifft gerade den Veräußerer, die Position und den ganzen beurteilten Zeitraum"
  else fact source "Die rechtlich beurteilte Nutzungs- oder Lastzuordnung vor dem eigenen Nachlasserwerb beruht auf dem konkret belegten eigenständigen Rechtsgrund"
    w.legallyCoversTheEntireEarlierPeriod

def Basis.priorPeriodAssigned (b : Basis) (f : Flow) (assignment : PeriodAssignment)
    (prior : Option IndependentPriorPeriod) (source : String) : Guard :=
  match b.context.review.contract.title with
  | .acquiredUnderEarlierAgreement acquired _ _ =>
    if acquired.atTime ≤ f.startAt then .top
    else prior.elim (gap source "Nutzung oder gewöhnliche Last vor dem nachgewiesenen eigenen Erwerb ist dem Veräußerer aufgrund eines eigenen Rechtsgrundes zugeordnet")
      (·.bound b f assignment source)
  | _ => .top

def Basis.internalPeriodGround (b : Basis) (d : InteriorDebt)
    (prior : Option IndependentPriorPeriod) : Guard :=
  match d.agreed,d.affectedPosition with
  | .statutoryAfterReview _,.periodicCharge f =>
    if (f.sellerBurdenWithin b.context).established then
      b.priorPeriodAssigned f .sellerBurden prior priorBurdensSource
    else .top
  | _,_ => .top

def Basis.internalPerformance (b : Basis) (d : InteriorDebt)
    (prior : Option IndependentPriorPeriod := none) : Guard :=
  let ground := b.internalPeriodGround d prior
  .all [b.applies .internalDebt, if ground.established then d.performanceWithin b.context else ground]

def Basis.sellerReimbursement (b : Basis) (d : InteriorDebt) (p : AppliedPayment)
    (prior : Option IndependentPriorPeriod := none) : Guard :=
  let ground := b.internalPeriodGround d prior
  .all [b.applies .internalDebt, if ground.established then d.priorPaymentWithin b.context p else ground]

def Basis.internalFindings (b : Basis) (d : InteriorDebt) (payment : Option AppliedPayment := none)
    (prior : Option IndependentPriorPeriod := none) : List (Branch String) :=
  let a := b.context.review.contract
  let subject := d.ledger.key.claimId ++ " · " ++ d.ledger.key.extent
  let debt := b.internalPerformance d prior
  let money := if debt.established then d.outstandingWithin b.context else none
  [corresponding b "2385-corresponding-internal-performance-of-outstanding-estate-debt" debtSource subject
    (amountText money "Der Erwerber schuldet dem Veräußerer die Erfüllung der bezeichneten Nachlassschuld in Höhe von "
      "Die innere Erfüllungspflicht für diese Nachlassschuld wird für den entsprechend erfassten Veräußerungsvertrag geprüft.")
    debt (some a.estate.asOf),
   corresponding b "2385-corresponding-reimbursement-for-the-transferors-own-prior-payment" paymentSource subject
    "Der Veräußerer kann für die vor maßgeblicher Wirksamkeit belegte Erfüllung dieser bestimmten Nachlassschuld Ersatz verlangen."
    (payment.elim (gap paymentSource "Zu ersetzende frühere Zahlung auf diese Nachlassschuld ist konkret festgestellt")
      (fun p => b.sellerReimbursement d p prior)) (some b.key.effectiveAt)]

def Basis.periodicFindings (b : Basis) (f : Flow) (prior : Option IndependentPriorPeriod := none) :
    List (Branch String) :=
  let t := b.context
  let scope := b.applies .useAndBurden
  let timing := some b.key.effectiveAt
  let subject := f.position ++ s!" · von {f.startAt} bis vor {f.firstExcluded}"
  [corresponding b "2385-transferor-keeps-pre-effect-use" priorBenefitsSource subject
    "Diese konkret zugeordnete Nutzung aus der Zeit vor der maßgeblichen Wirksamkeit verbleibt beim Veräußerer."
    (.all [scope, f.sellerBenefitWithin t,b.priorPeriodAssigned f .sellerUse prior priorBenefitsSource]) timing,
   corresponding b "2385-transferor-bears-pre-effect-ordinary-burden" priorBurdensSource subject
    "Den Veräußerer trifft die erfasste gewöhnliche Last einschließlich zugeordneter Zinsen aus der früheren Zeit."
    (.all [scope, f.sellerBurdenWithin t,b.priorPeriodAssigned f .sellerBurden prior priorBurdensSource]) timing,
   corresponding b "2385-recipient-bears-the-specific-estate-levy-or-extraordinary-burden" exceptionalBurdensSource subject
    "Der Erwerber trägt die erfasste Erbschaftsabgabe oder die auf den Stammwert gelegte außerordentliche Last."
    (.all [scope, f.buyerExceptionalWithin t]) timing,
   corresponding b "2385-recipient-gets-the-specific-later-use" laterBenefitsSource subject
    "Die ab dem maßgeblichen Ereignis entfallende konkret zugeordnete Nutzung gebührt dem Erwerber."
    (.all [scope, f.buyerBenefitWithin t]) (some f.startAt),
   corresponding b "2385-recipient-bears-the-specific-later-burden" laterBurdensSource subject
    "Die ab dem maßgeblichen Ereignis entfallende konkret zugeordnete Last trägt der Erwerber."
    (.all [scope, f.buyerBurdenWithin t]) (some f.startAt)]

def Basis.accidentalLoss (b : Basis) (loss : RiskEvent) : Guard := .all [
  b.applies .lossRisk, loss.buyerBearsWithin b.context]

def Basis.riskFinding (b : Basis) (loss : RiskEvent) : Branch String :=
  corresponding b "2385-recipient-bears-the-proved-accidental-estate-loss" riskSource
    (loss.parcel.asset ++ " · " ++ loss.parcel.extent)
    "Der Erwerber trägt die Gefahr des konkret zugeordneten zufälligen Untergangs oder der Verschlechterung seit dem maßgeblichen Ereignis."
    (b.accidentalLoss loss) (some loss.happened.atTime)

def Basis.expenseOwed (b : Basis) (e : Outlay) : Guard := .all [
  b.applies .expenses, e.owedWithin b.context]

def Basis.expenseAmount (b : Basis) (e : Outlay) : Option Money :=
  if (b.expenseOwed e).established then e.reimbursementWithin b.context else none

def Basis.expenseFinding (b : Basis) (e : Outlay) : Branch String :=
  corresponding b "2385-corresponding-reimbursement-for-the-exact-outlay" e.kind.source e.position
    (amountText (b.expenseAmount e) "Der Erwerber erstattet für die genau erfasste vorherige Aufwendung "
      "Die entsprechende Erstattung für diese konkrete vorherige Aufwendung wird geprüft.")
    (b.expenseOwed e) (some b.key.effectiveAt)

def Basis.creditorLiability (b : Basis) (p : CreditorProtection) : Guard := .all [
  b.applies .externalDebt, p.recipientLiableWithin b.context]

def Basis.creditorAmount (b : Basis) (p : CreditorProtection) : Option Money :=
  if (b.creditorLiability p).established then p.claim.outstandingWithin b.context buyersDebtSource
  else none

def Basis.creditorFindings (b : Basis) (p : CreditorProtection)
    (prior : Option IndependentPriorPeriod := none) : List (Branch String) :=
  let c := p.claim
  let subject := c.claimant ++ " · " ++ c.account.key.claimId ++ " · " ++ c.account.key.extent
  let t := b.context
  let applies := b.applies .externalDebt
  let when := some c.measuredAt
  [corresponding b "2385-corresponding-external-liability-for-the-exact-estate-debt" buyersDebtSource subject
    (amountText (b.creditorAmount p) "Der Erwerber haftet dem bezeichneten Nachlassgläubiger für den festgestellten Restbetrag von "
      "Die entsprechende Außenhaftung des Erwerbers für den konkreten Nachlassanspruch wird geprüft.")
    (b.creditorLiability p) when,
   corresponding b "2385-transferors-existing-external-liability-survives" survivingSellerSource subject
    "Die eigenständig festgestellte Außenhaftung des Veräußerers für dieselbe Nachlassschuld besteht im bezeichneten Umfang fort."
    (.all [applies,p.transferorAlsoLiableWithin t]) when,
   corresponding b "2385-external-liability-despite-proved-nonassumption-internally" internalDisparitySource subject
    "Zum genau bezeichneten Anspruch besteht die entsprechende Außenhaftung trotz fehlender interner Erfüllungspflicht."
    (.all [applies,b.timing .internalDebt,
      p.internalDebt.elim .top (fun d => b.internalPeriodGround d prior),p.externalDespiteInternalWithin t]) when,
   corresponding b "2385-private-limitation-cannot-bind-this-estate-creditor" exclusionUnenforceableSource
    (subject ++ p.attemptedClause.elim "" (fun c => " · " ++ c.clause))
    "Die genau bezeichnete vertragliche Ausschluss- oder Beschränkungsklausel wirkt gegenüber diesem Nachlassgläubiger nicht."
    (.all [applies,p.privateExclusionIneffectiveWithin t]) when]

structure ExtentEvidence where
  effect : EffectKey
  account : DebtKey
  atEvaluation : Tick
  legalScopeOfTransferorsLiabilityEvaluatedAtEffect : Evidence := .unknown
  deriving Repr

def ExtentEvidence.bound (e : ExtentEvidence) (b : Basis) (l : ExtentReview) : Guard :=
  let s := unrestrictedSource
  if e.effect != b.key || e.account != l.creditor.account.key || e.atEvaluation != l.creditor.measuredAt then
    gap s "Die Beurteilung der früheren Haftungsreichweite ist diesem Gläubiger und genauen Wirksamkeitsereignis zugeordnet"
  else fact s "Die Fortwirkung der Haftungsreichweite des Veräußerers wurde im maßgeblichen Zeitpunkt der konkreten Veräußerung geprüft"
    e.legalScopeOfTransferorsLiabilityEvaluatedAtEffect

def Basis.extentFindings (b : Basis) (l : ExtentReview) (anchored : Option ExtentEvidence := none) :
    List (Branch String) :=
  let t := b.context
  let c := l.creditor
  let subject := c.claimant ++ " · " ++ c.account.key.claimId ++ " · " ++ c.account.key.extent
  let applies : Guard := .all [b.applies .liabilityExtent,b.timing .externalDebt]
  let legalExtent :=
    if t.review.contract.kind == .sale then .top
    else anchored.elim (gap unrestrictedSource "Die Haftungsreichweite des Veräußerers ist für das maßgebliche Ereignis eigens geprüft")
      (·.bound b l)
  let when := some c.measuredAt
  [corresponding b "2385-estate-liability-limitation-rules-apply-to-this-recipient" limitedSource subject
    "Für diese entsprechend begründete konkrete Erwerberhaftung gelten die Vorschriften über die Beschränkung der Erbenhaftung."
    (.all [applies,c.payableByRecipientWithin t limitedSource]) when,
   corresponding b "2385-recipient-unrestricted-in-the-proved-transferor-extent" unrestrictedSource subject
    "Der Erwerber haftet dem Gläubiger im belegten Ausschnitt unbeschränkt, in dem der Veräußerer bereits beim maßgeblichen Ereignis unbeschränkt haftete."
    (.all [applies,legalExtent,l.unrestrictedWithin t]) when,
   corresponding b "2385-recipients-purchase-derived-right-counts-in-the-limited-estate" claimMembershipSource
    (subject ++ l.purchaseClaim.elim "" (fun p => " · " ++ p.rightId ++ " · " ++ p.extent))
    "Bei der festgestellten Beschränkung gilt der erfasste Anspruch aus genau dieser Veräußerung gegenüber den betroffenen Gläubigern als Bestandteil des Nachlasses."
    (.all [applies,legalExtent,l.acquisitionClaimWithin t]) when]

structure EarlierInventoryCapacity where
  agreement : EffectKey
  account : DebtKey
  inventoryId : String
  preparer : String
  preparedAt : Tick
  basis : String
  ownSpecificCapacityAtInventory : Evidence := .unknown
  deriving Repr

def EarlierInventoryCapacity.bound (e : EarlierInventoryCapacity) (b : Basis) (i : InventoryEffect) : Guard :=
  if e.agreement != b.key || e.account != i.account || e.inventoryId != i.book.id ||
      e.preparer != i.identifiedPreparer || e.preparedAt != i.completed.atTime || e.basis.isEmpty then
    gap sharedInventorySource "Eigenständige frühere Inventarisierungsbefugnis gilt für dieselbe Person, Inventarakte, Forderung und Zeit"
  else fact sharedInventorySource "Der Veräußerer durfte dieses konkrete Inventar bereits vor seinem eigenen Nachlasserwerb aufgrund des eigens festgestellten Rechtsgrundes wirksam errichten"
    e.ownSpecificCapacityAtInventory

def Basis.inventoryCapacity (b : Basis) (i : InventoryEffect) (earlier : Option EarlierInventoryCapacity) : Guard :=
  match i.madeBy,b.context.review.contract.title with
  | .seller,.acquiredUnderEarlierAgreement acquired _ _ =>
    if acquired.name == i.completed.name && acquired.established == .yes && i.completed.established == .yes then
      fact sharedInventorySource "Der frühere Vertragserwerb und die selbständige Inventarerrichtung teilen dieselbe bestätigte Ereigniskennung" .disputed
    else if acquired.atTime < i.completed.atTime then .top
    else earlier.elim (gap sharedInventorySource "Eigenständige frühere Inventarisierungsbefugnis am Tag des Inventars ist festgestellt")
      (·.bound b i)
  | _,_ => .top

def Basis.inventoryEffect (b : Basis) (i : InventoryEffect) (c : CreditorClaim)
    (earlier : Option EarlierInventoryCapacity := none) : Guard := .all [
  b.applies .inventory,b.timing .externalDebt,i.benefitsOtherSideWithin b.context c,
  b.inventoryCapacity i earlier]

def Basis.inventoryFinding (b : Basis) (i : InventoryEffect) (c : CreditorClaim)
    (earlier : Option EarlierInventoryCapacity := none) : Branch String :=
  corresponding b "2385-effect-of-a-proper-inventory-on-the-other-party" sharedInventorySource
    (i.book.id ++ " · " ++ i.identifiedPreparer ++ " · " ++ i.madeBy.other.party b.key.agreement ++ " · " ++ c.account.key.claimId)
    "Das konkret wirksam errichtete Inventar kommt der anderen Partei für diesen Haftungsausschnitt zugute, soweit sie nicht unbeschränkt haftet."
    (b.inventoryEffect i c earlier) (some (max i.completed.atTime b.key.effectiveAt))

def Basis.owesNotice (b : Basis) (n : NotificationReview) : Guard := .all [
  b.applies .notice,b.timing .externalDebt,n.owesWithin b.context]

def Basis.noticeSubstitution (b : Basis) (n : NotificationReview) : Guard := .all [
  b.owesNotice n,n.substitutedWithin b.context]

structure PromptReceipt where
  effect : EffectKey
  receivingCourt : String
  receiptId : String
  receivedAt : Tick
  withoutCulpableDelayForThisEffect : Evidence := .unknown
  deriving Repr

def PromptReceipt.bound (e : PromptReceipt) (b : Basis) (n : Notice) : Guard :=
  if e.effect != b.key || e.receivingCourt != n.court ||
      e.receiptId != n.delivery.name || e.receivedAt != n.delivery.atTime then
    gap mustNotifySource "Unverzüglichkeitsprüfung ist mit dieser Anzeige, ihrem Zugang und dem maßgeblichen Veräußerungsereignis verknüpft"
  else fact mustNotifySource "Der zugeordnete Zugang wurde für diese Anzeigepflicht als unverzüglich beurteilt"
    e.withoutCulpableDelayForThisEffect

def Basis.promptNotice (b : Basis) (n : NotificationReview) (p : Notice) (e : PromptReceipt) : Guard :=
  let listed := match p.role with
    | .seller => n.sellerNotice
    | .buyer => n.buyerNotice
  .all [b.owesNotice n,n.distinctNotices,
    listed.elim (gap mustNotifySource "Die als unverzüglich beurteilte Anzeige ist in der Akte dieses Gerichts erfasst") fun agent =>
      let actorMatches := agent.sale == p.sale && agent.role == p.role && agent.notifier == p.notifier
      let namesMatch := agent.court == p.court && agent.identifiedBuyer == p.identifiedBuyer &&
        agent.identifiedSale == p.identifiedSale
      let sameReceipt := actorMatches && agent.delivery.name == p.delivery.name &&
        agent.delivery.established == .yes && p.delivery.established == .yes
      if sameReceipt && agent.receivedAsAnEffectiveNotification == .yes && p.receivedAsAnEffectiveNotification == .yes &&
          (!namesMatch || agent.delivery.atTime != p.delivery.atTime) then
        fact mustNotifySource "Zwei bestätigte Fassungen desselben Anzeigeeingangs widersprechen sich beim Inhalt oder dem Zeitpunkt" .disputed
      else .all [
        .check "Der geprüfte Zugang, Empfänger und Inhalt gehören zu genau der im Verfahren geführten Anzeige"
          (actorMatches && namesMatch && agent.delivery.name == p.delivery.name && agent.delivery.atTime == p.delivery.atTime),
        agent.effectiveWithin n.scope b.context mustNotifySource,e.bound b agent]]

def Basis.noticeFindings (b : Basis) (n : NotificationReview)
    (checked : Option (Notice × PromptReceipt) := none) : List (Branch String) :=
  let subject := n.scope.probateCourt ++ " · " ++ n.creditor.claimant
  [corresponding b "2385-transferor-must-notify-court-of-agreement-and-recipient" mustNotifySource subject
    "Der Veräußerer schuldet dem konkret geschützten Nachlassgläubiger unverzügliche Anzeige der Veräußerung und der Erwerberperson beim Nachlassgericht."
    (b.owesNotice n) (some b.key.effectiveAt),
   corresponding b "2385-recipients-effective-notice-substitutes-for-transferors" buyerSubstitutesSource subject
    "Der konkret beim zuständigen Nachlassgericht belegte Zugang der Erwerberanzeige ersetzt die Anzeige des Veräußerers."
    (b.noticeSubstitution n) (n.buyerNotice.map (·.delivery.atTime)),
   corresponding b "2385-the-exact-notice-was-delivered-without-culpable-delay" mustNotifySource subject
    "Die bezeichnete Anzeige ist bei der konkret beurteilten Veräußerung unverzüglich zugegangen."
    (checked.elim (gap mustNotifySource "Unverzüglichkeit der konkret eingegangenen Anzeige ist für diese Veräußerung geprüft")
      (fun (p,e) => b.promptNotice n p e)) (checked.map (fun (p,_) => p.delivery.atTime))]

def Basis.inspectionAllowed (b : Basis) (i : Inspection) : Guard := .all [
  b.applies .inspection,b.timing .notice,i.permitsWithin b.context]

def Basis.inspectionFinding (b : Basis) (i : Inspection) : Branch String :=
  corresponding b "2385-court-allows-inspection-of-the-exact-registered-notice" inspectionSource
    (i.scope.probateCourt ++ " · " ++ i.applicant ++ " · " ++ i.lodged.delivery.name)
    "Das Nachlassgericht gestattet der Person die Einsicht in die konkret eingegangene Anzeige aufgrund des glaubhaft gemachten rechtlichen Interesses."
    (b.inspectionAllowed i) (some i.request.atTime)

abbrev unconnectedSource := "bgb.2385.1.1.further-corresponding-effects-await-specific-implementation"

inductive OpenConnection where
  | laterAdvantage | presumptivelyRetained | replacement | warranty | mergedRelationship
  deriving Repr

def OpenConnection.question : OpenConnection → String
  | .laterAdvantage => "Konkret bezogener späterer Vorteil nach § 2372"
  | .presumptivelyRetained => "Verbleib eines bestimmten Gegenstands oder Vorteils nach § 2373"
  | .replacement => "Weitere konkrete Ersatz- und Ausschlussfolgen nach § 2375"
  | .warranty => "Weitere konkrete Haftungs- und Ausnahmezweige nach § 2376"
  | .mergedRelationship => "Wiederherstellung eines durch den Erbfall erloschenen Rechts nach § 2377"

def Basis.unconnected (b : Basis) (q : OpenConnection) : Branch String :=
  corresponding b "2385-further-corresponding-effect-needs-its-own-rule-connection" unconnectedSource
    q.question "Die entsprechende Einzelfolge ist in diesem Zweig noch nicht operativ angebunden."
    (.all [b.context.valid,gap unconnectedSource q.question]) none

theorem Basis.creditor_requires_corresponding_agreement (b : Basis) (p : CreditorProtection)
    (supported : (b.creditorLiability p).established = true) :
    (b.assessment.resale).established = true ∨ (b.assessment.otherAlienation).established = true := by
  have checked : (b.applies .externalDebt).Holds true ∧ (p.recipientLiableWithin b.context).Holds true :=
    (Guard.established_iff _ _).mp supported
  have context : b.context.valid.Holds true ∧ (b.timing .externalDebt).Holds true := checked.1
  have alternatives : b.assessment.resale.Holds true ∨ b.assessment.otherAlienation.Holds true := context.1
  exact alternatives.imp ((Guard.established_iff _ _).mpr) ((Guard.established_iff _ _).mpr)

end GermanLegalLean.BGB.InheritanceSaleCorrespondingEffects
