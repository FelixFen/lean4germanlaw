import GermanLegalLean.Statutes.BGB.InheritanceSaleAnalogies
import GermanLegalLean.Statutes.BGB.EstateLiabilities

namespace GermanLegalLean.BGB.InheritanceSaleInternalAccounts

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open InheritanceSaleAgreement (Key Review)
open InheritanceSaleDelivery (Money LegalDefect)

abbrev debtSource := "bgb.2378.1.1.buyer-owes-performance-of-estate-debts-to-seller-subject-to-sellers-liability"
abbrev paymentSource := "bgb.2378.2.1.seller-may-recover-an-estate-debt-paid-before-sale"
abbrev priorBenefitsSource := "bgb.2379.1.pre-sale-benefits-belong-to-seller"
abbrev priorBurdensSource := "bgb.2379.2.seller-bears-ordinary-pre-sale-burdens-including-debt-interest"
abbrev exceptionalBurdensSource := "bgb.2379.3.buyer-bears-estate-levies-and-extraordinary-capital-value-burdens"
abbrev riskSource := "bgb.2380.1.buyer-bears-risk-of-accidental-destruction-or-deterioration-from-conclusion"
abbrev laterBenefitsSource := "bgb.2380.2.buyer-receives-benefits-from-conclusion"
abbrev laterBurdensSource := "bgb.2380.2.buyer-bears-burdens-from-conclusion"
abbrev neededExpenseSource := "bgb.2381.1.1.buyer-reimburses-sellers-necessary-pre-sale-expenditures"
abbrev otherExpenseSource := "bgb.2381.2.1.buyer-reimburses-other-pre-sale-outlays-up-to-proved-value-increase-at-sale"

/-- Gesetzliche Regeln für verschiedene Erwerbsgründe teilen die Prüfung
    derselben einzelnen Folgen. Ihren Geltungsgrund und ihren jeweiligen
    Wirkungszeitpunkt beziehen sie aus der passenden Vertragsprüfung. -/
inductive Transfer where
  | purchase (review : Review)
  | corresponding (assessment : InheritanceSaleAnalogies.Assessment)

def Transfer.review : Transfer → Review
  | .purchase r => r
  | .corresponding a => a.transfer

def Transfer.event : Transfer → Occurrence
  | .purchase r => r.contract.agreedAt
  | .corresponding a => a.effectEvent

def Transfer.valid : Transfer → Guard
  | .purchase r => r.valid
  | .corresponding a => .any [a.resale, a.otherAlienation]

def Transfer.beforeEffect (t : Transfer) (e : Occurrence) (source label : String) : Guard :=
  strictlyBefore e t.event source label

def Transfer.agreementAlias (t : Transfer) (e : Occurrence) (source label : String) : Guard :=
  let a := t.review.contract
  let aliasesCurrent := (a.agreedAt.established == .yes && e.name == a.agreedAt.name) ||
    (t.event.established == .yes && e.name == t.event.name)
  let aliasesPrior := match t,a.title with
    | .corresponding _,.acquiredUnderEarlierAgreement prior _ _ =>
      e.name == prior.name && (a.previouslyAcquired source).established
    | _,_ => false
  if e.established == .yes && (aliasesCurrent || aliasesPrior) then
    fact source (if aliasesPrior then label ++ ". Die Kennung ist beim nachgewiesenen Ersterwerb erfasst." else label) .disputed
  else .top

structure DebtKey where
  sale : Key
  claimId : String
  creditor : String
  extent : String
  currency : String
  deriving BEq, Repr

structure AppliedPayment where
  account : DebtKey
  payer : String
  recipient : String
  payment : Occurrence
  faceAmountAppliedToTheDebt : Money
  legallySatisfiedTheExactlyAllocatedAmount : Evidence := .unknown
  deriving Repr

def AppliedPayment.withinTransfer (p : AppliedPayment) (key : DebtKey) (t : Transfer) (s : String) : Guard :=
  let r := t.review
  .all [
  .check "Zahlung, erfasste Schuld, Zahler und rechtlicher Leistungsempfänger sind konkret identifiziert und einheitlich bewertet"
    (p.account == key && !p.payer.isEmpty && !p.recipient.isEmpty && p.payer != p.recipient && !p.payment.name.isEmpty &&
      p.faceAmountAppliedToTheDebt.currency == key.currency && p.faceAmountAppliedToTheDebt.units > 0),
  p.payment.observed r.contract.estate.asOf "Tatsächlich bewirkte Teil- oder Vollerfüllung der bezeichneten Nachlassverbindlichkeit" [s],
  strictlyBefore r.contract.opening p.payment s "Diese Leistung auf eine Nachlassverbindlichkeit erfolgt nach dem Erbfall",
  t.agreementAlias p.payment s "Die eigenständig bewirkte Schuldzahlung und die Vereinbarung oder ihr Vollzug tragen dieselbe Ereigniskennung",
  fact s "Die zugeordnete Zahlung hat die konkret bezeichnete Schuld im ausgewiesenen Umfang tatsächlich rechtlich erfüllt"
    p.legallySatisfiedTheExactlyAllocatedAmount]

def AppliedPayment.qualified (p : AppliedPayment) (key : DebtKey) (r : Review) (s : String) : Guard :=
  p.withinTransfer key (.purchase r) s

structure DebtLedger where
  key : DebtKey
  debt : EstateLiabilities.Debt
  establishedAt : Tick
  originalAmount : Money
  legallyAndFinanciallyEstablishedForThisExtent : Evidence := .unknown
  payments : List AppliedPayment := []
  completeThrough : Tick
  ledgerCompleteInThisTimeSpan : Evidence := .unknown
  deriving Repr

def DebtLedger.qualified (d : DebtLedger) (r : Review) (s : String) : Guard := .all [
  .check "Forderung, Anspruchsgegner und Gläubiger gehören zu derselben wirtschaftlichen und rechtlichen Position im Nachlass"
    (d.key.sale == r.contract.key && d.debt.estate == r.contract.estate.estate &&
      d.key.claimId == d.debt.id && !d.key.claimId.isEmpty && !d.key.creditor.isEmpty &&
      d.key.creditor == d.debt.claimant && d.debt.obligor == r.contract.seller && !d.key.extent.isEmpty &&
      !d.key.currency.isEmpty && d.key.currency == d.originalAmount.currency),
  d.debt.origin.isEstateLiability,
  fact s "Bestand der konkret bezeichneten Nachlassverbindlichkeit ist festgestellt" d.debt.established,
  fact s "Der ursprüngliche Betrag dieser konkreten Nachlassverbindlichkeit ist für den bezeichneten Zeitpunkt ermittelt"
    d.legallyAndFinanciallyEstablishedForThisExtent]

def DebtLedger.paymentsRelevantBy (d : DebtLedger) (when : Tick) : List AppliedPayment :=
  let initial := d.payments.filter fun p => p.payment.atTime ≤ when || p.payment.established != .yes
  d.payments.filter fun p => p.payment.atTime ≤ when || p.payment.established != .yes ||
    (p.account == d.key && initial.any (fun e => e.account == d.key && e.payment.name == p.payment.name))

def DebtLedger.eligibleWithin (d : DebtLedger) (t : Transfer) (when : Tick) (s : String) : Guard :=
  let r := t.review
  let relevant := d.paymentsRelevantBy when
  .all [
  t.valid,d.qualified r s,
  .check "Die konkret bestehende Verbindlichkeit und ihr vollständiges Zahlungskonto sind zeitlich zugeordnet"
    (r.contract.estate.fallAt ≤ d.establishedAt && d.establishedAt ≤ when &&
      when ≤ d.completeThrough && d.completeThrough ≤ r.contract.estate.asOf),
  fact s "Die Zahlungsakte ist für diese Schuld bis zum angegebenen Rechtszeitzeichen vollständig geprüft" d.ledgerCompleteInThisTimeSpan,
  (if (relevant.map (·.payment.name)).eraseDups.length != relevant.length then
    fact s "Dieselbe Zahlungskennung ist mehrfach im genau bezeichneten Forderungskonto erfasst" .disputed else .top),
  .all (relevant.map fun p => .all [p.withinTransfer d.key t s,
    .check "Das Zahlungskonto umfasst nur die für diese Grundforderung zeitlich erfassten Zahlungspositionen"
      (d.establishedAt ≤ p.payment.atTime && p.payment.atTime ≤ d.completeThrough)]),
  .check "Die Summe der einzelnen Erfüllungsbeträge überschreitet den tatsächlich belegten Ausgangsbetrag nicht"
    ((relevant.foldl (fun total p => total + p.faceAmountAppliedToTheDebt.units) 0) ≤ d.originalAmount.units)]

def DebtLedger.eligibleAt (d : DebtLedger) (r : Review) (when : Tick) (s : String) : Guard :=
  d.eligibleWithin (.purchase r) when s

def DebtLedger.remainingWithin (d : DebtLedger) (t : Transfer) (when : Tick) (s : String) : Option Money :=
  if (d.eligibleWithin t when s).established then
    let satisfied := (d.payments.filter (fun p => p.payment.atTime ≤ when)).foldl (fun total p => total + p.faceAmountAppliedToTheDebt.units) 0
    some ⟨d.originalAmount.units - satisfied,d.key.currency⟩
  else none

def DebtLedger.remaining (d : DebtLedger) (r : Review) (when : Tick) (s : String) : Option Money :=
  d.remainingWithin (.purchase r) when s

inductive SellerCoverage where
  | forTheSpecificLiability (defect : LegalDefect) (debt : DebtKey)
      (thisIsAnEstateLiabilityWhoseNonexistenceTheSellerAnswersFor : Evidence)
  | absenceEstablished (debt : DebtKey) (sellerNotLiableForNonexistenceOfThisDebt : Evidence)
  | unknown | disputed
  deriving Repr

private def concernsExistenceOfThisDebt (defect : InheritanceSaleDelivery.LegalDefectKind) (origin : EstateLiabilities.Origin) : Bool :=
  match defect,origin with
  | .coveredBurden .legacy ..,.heirAsSuch .legacy
  | .coveredBurden .charge ..,.heirAsSuch .testamentaryCharge
  | .coveredBurden .compulsoryShareBurden ..,.heirAsSuch .mandatoryShare
  | .coveredBurden .equalizationDuty ..,.heirAsSuch .another => true
  | _,_ => false

private def SellerCoverage.assessedWarranty (a : SellerCoverage) (d : DebtLedger) (t : Transfer) : Guard :=
  let r := t.review
  match a with
  | .forTheSpecificLiability defect key fits =>
    if key != d.key || defect.contract != r.contract.key || !concernsExistenceOfThisDebt defect.kind d.debt.origin then
      gap debtSource "Der behauptete Rechtsmangel betrifft das Nichtbestehen genau dieser Schuld"
    else
      let formed := match t with
        | .purchase q => defect.ground q
        | .corresponding v =>
          .all [t.valid,
            .check "Beurteilter Rechtsmangel gehört zu genau dieser Nachlassverfügung und ihrem Wirksamkeitszeitpunkt"
              (!defect.scope.isEmpty && defect.measuredAt == v.effectAt),
            match defect.kind with
            | .coveredBurden _ basis applies =>
              .all [.check "Die betreffende Nachlassbelastung ist bestimmt" !basis.isEmpty,
                fact InheritanceSaleDelivery.legalSource "Die bezeichnete Belastung betrifft den konkret übertragenen Umfang" applies]
            | _ => .bottom]
      if formed.established false && fits == .yes then fact debtSource
        "Behauptete Haftung für das Nichtbestehen genau dieser Schuld widerspricht dem Befund zum zugeordneten Rechtsmangel" .disputed
      else .all [formed,fact debtSource "Der Verkäufer haftet nach § 2376 gerade dafür, dass diese konkret erfasste Nachlassschuld nicht besteht" fits]
  | .absenceEstablished key absent =>
    if key == d.key then .deny (fact debtSource "Eigenständige Prüfung ergibt keine hier maßgebliche Verkäuferhaftung für das Nichtbestehen dieser Schuld" absent)
    else gap debtSource "Ausschluss einer Verkäuferhaftung für das Nichtbestehen bezieht sich auf genau diese Forderung"
  | .unknown => gap debtSource "Haftung des Verkäufers nach § 2376 für das Nichtbestehen dieser konkreten Schuld ist geklärt"
  | .disputed => fact debtSource "Verkäuferhaftung gegenüber dem Käufer für diese bestimmte Verbindlichkeit ist streitig" .disputed

def SellerCoverage.liesWithinTransfer (a : SellerCoverage) (d : DebtLedger) (t : Transfer) : Guard :=
  match t with
  | .corresponding v =>
    if v.transfer.contract.kind == .gift then
      if v.gift.established then
        .deny (.all [v.gift, Guard.assumed "Der konkret beurteilte Schenker ist von der gesetzlichen Rechtsmängelgewährleistung befreit"
          true [InheritanceSaleAnalogies.giftDefectSource]])
      else gap InheritanceSaleAnalogies.giftDefectSource "Wirksame Schenkung als Grundlage des gesetzlichen Rechtsmängelausschlusses ist festgestellt"
    else a.assessedWarranty d t
  | .purchase _ => a.assessedWarranty d t

def SellerCoverage.liesWithTheSeller (a : SellerCoverage) (d : DebtLedger) (r : Review) : Guard :=
  a.liesWithinTransfer d (.purchase r)

inductive AgreedAllocation where
  | statutoryAfterReview (noRelevantDeviatingTerm : Evidence)
  | expresslyBuyer (exactTerm : String) (scopeAppliesToThisDebt : Evidence)
  | expresslySeller (exactTerm : String) (scopeAppliesToThisDebt : Evidence)
  | unknown | disputed
  deriving Repr

inductive FlowKind where
  | benefit | ordinaryBurden | interestOnEstateDebt (id : String)
  | estateLevy (publicCharge : String) | extraordinaryCapitalBurden (basis : String)
  | unrelated | unknown | disputed
  deriving Repr

structure Flow where
  sale : Key
  position : String
  startAt : Tick
  firstExcluded : Tick
  kind : FlowKind
  economicallyAndLegallyAttributableToThePurchasedEstateInThisPeriod : Evidence := .unknown
  debtLink : Option DebtKey := none
  deriving Repr

def Flow.withinTransfer (x : Flow) (t : Transfer) (s : String) : Guard :=
  let r := t.review
  .all [t.valid,
  .check "Konkrete Nutzung oder Last gehört zu dem vertraglich geprüften Nachlass und einem vollständig bezeichneten Zeitraum"
    (x.sale == r.contract.key && !x.position.isEmpty && x.startAt < x.firstExcluded && x.firstExcluded ≤ r.contract.estate.asOf),
  fact s "Die genau bezeichnete wirtschaftliche Position entfällt rechtlich auf genau diesen Zeitraum für den veräußerten Nachlass"
    x.economicallyAndLegallyAttributableToThePurchasedEstateInThisPeriod]

def Flow.bound (x : Flow) (r : Review) (s : String) : Guard := x.withinTransfer (.purchase r) s

def Flow.beforeEffect (x : Flow) (effective : Tick) (s : String) : Guard :=
  if x.startAt < effective && effective < x.firstExcluded then
    gap s "Der einheitlich eingereichte Zeitraum ist am maßgeblichen Wirksamkeitszeitpunkt in seine Abschnitte aufgeteilt"
  else .check "Der eingereichte Zeitraum liegt vollständig vor der maßgeblichen Wirksamkeit" (x.firstExcluded ≤ effective)

def Flow.before (x : Flow) (r : Review) (s : String) : Guard :=
  x.beforeEffect r.contract.agreedAt.atTime s

def Flow.afterEffect (x : Flow) (effective : Tick) (s : String) : Guard :=
  if x.startAt < effective && effective < x.firstExcluded then
    gap s "Der den Wirksamkeitszeitpunkt übergreifende Zeitraum ist für diese Aufteilung in einzelne Abschnitte getrennt"
  else .check "Diese wirtschaftliche Position entfällt auf einen Zeitraum ab maßgeblicher Wirksamkeit" (effective ≤ x.startAt)

def Flow.after (x : Flow) (r : Review) (s : String) : Guard :=
  x.afterEffect r.contract.agreedAt.atTime s

def Flow.qualifiesAsBenefit (x : Flow) (s : String) : Guard := match x.kind with
  | .benefit => .top
  | .unknown => gap s "Die wirtschaftliche Position ist in diesem Ausschnitt als Nutzung eingeordnet"
  | .disputed => fact s "Die Zuordnung der konkreten wirtschaftlichen Position zu Nutzungen ist streitig" .disputed
  | _ => .bottom

def Flow.ordinary (x : Flow) (s : String) : Guard := match x.kind with
  | .ordinaryBurden => .top
  | .interestOnEstateDebt d => .check "Die konkrete verzinste Nachlassverbindlichkeit ist bezeichnet" !d.isEmpty
  | .unknown => gap s "Gewöhnliche Last oder Zinslast der konkret zugeordneten Nachlassschuld ist rechtlich eingeordnet"
  | .disputed => fact s "Rechtliche Einordnung der konkret geprüften Last ist streitig" .disputed
  | _ => .bottom

def Flow.exceptional (x : Flow) (s : String) : Guard := match x.kind with
  | .estateLevy d => .check "Die durch die Erbschaft zu entrichtende konkrete Abgabe ist bezeichnet" !d.isEmpty
  | .extraordinaryCapitalBurden d => .check "Die rechtlich auf den Stammwert gelegte außerordentliche Last ist bezeichnet" !d.isEmpty
  | .unknown => gap s "Der exakt zugeordnete Abgaben- oder Stammwertcharakter dieser besonderen Last ist bestimmt"
  | .disputed => fact s "Die gesetzlich anders zugeordnete Art dieser konkreten Last ist streitig" .disputed
  | _ => .bottom

def Flow.sellerBenefitWithin (x : Flow) (t : Transfer) : Guard := .all [x.withinTransfer t priorBenefitsSource,
  x.beforeEffect t.event.atTime priorBenefitsSource,x.qualifiesAsBenefit priorBenefitsSource]

def Flow.sellerBenefit (x : Flow) (r : Review) : Guard := x.sellerBenefitWithin (.purchase r)

def Flow.sellerBurdenWithin (x : Flow) (t : Transfer) : Guard := .all [x.withinTransfer t priorBurdensSource,
  x.beforeEffect t.event.atTime priorBurdensSource,x.ordinary priorBurdensSource]

def Flow.sellerBurden (x : Flow) (r : Review) : Guard := x.sellerBurdenWithin (.purchase r)

def Flow.buyerExceptionalWithin (x : Flow) (t : Transfer) : Guard := .all [x.withinTransfer t exceptionalBurdensSource,
  .check "Diese durchgehende besondere Last erfasst jedenfalls einen Zeitraum vor der maßgeblichen Wirksamkeit"
    (x.startAt < t.event.atTime),x.exceptional exceptionalBurdensSource]

def Flow.buyerExceptional (x : Flow) (r : Review) : Guard := x.buyerExceptionalWithin (.purchase r)

def Flow.buyerBenefitWithin (x : Flow) (t : Transfer) : Guard := .all [x.withinTransfer t laterBenefitsSource,
  x.afterEffect t.event.atTime laterBenefitsSource,x.qualifiesAsBenefit laterBenefitsSource]

def Flow.buyerBenefit (x : Flow) (r : Review) : Guard := x.buyerBenefitWithin (.purchase r)

def Flow.buyerBurdenWithin (x : Flow) (t : Transfer) : Guard := .all [x.withinTransfer t laterBurdensSource,
  x.afterEffect t.event.atTime laterBurdensSource,.any [x.ordinary laterBurdensSource,x.exceptional laterBurdensSource]]

def Flow.buyerBurden (x : Flow) (r : Review) : Guard := x.buyerBurdenWithin (.purchase r)

def Flow.findings (x : Flow) (r : Review) : List (Branch String) :=
  let a := r.contract
  let subject := a.deed ++ " · " ++ x.position ++ s!" · Zeitraum ab {x.startAt} bis vor {x.firstExcluded}"
  let time := some a.agreedAt.atTime
  [emit "2379-seller-receives-the-specific-pre-sale-benefit" (subject ++ " · " ++ a.seller)
    "Die auf den ausgewerteten Zeitraum vor dem Kauf entfallende Nutzung verbleibt beim Verkäufer." priorBenefitsSource (x.sellerBenefit r) time,
   emit "2379-seller-bears-the-specific-ordinary-pre-sale-burden" (subject ++ " · " ++ a.seller)
    "Die konkret erfasste gewöhnliche Last vor dem Kauf einschließlich der zugeordneten Zinsen trägt der Verkäufer." priorBurdensSource (x.sellerBurden r) time,
   emit "2379-buyers-specific-levy-or-capital-burden-despite-pre-sale-period" (subject ++ " · " ++ a.buyer)
    "Die als Abgabe der Erbschaft oder auf den Stammwert gelegte außerordentliche Last geprüfte Position trägt der Käufer."
    exceptionalBurdensSource (x.buyerExceptional r) time,
   emit "2380-buyer-receives-this-post-sale-benefit" (subject ++ " · " ++ a.buyer)
    "Die konkrete ab Kaufabschluss entfallende Nutzung gebührt dem Käufer." laterBenefitsSource (x.buyerBenefit r) (some x.startAt),
   emit "2380-buyer-bears-this-post-sale-burden" (subject ++ " · " ++ a.buyer)
    "Der Käufer trägt diese auf den Zeitraum seit dem Abschluss entfallende Last." laterBurdensSource (x.buyerBurden r) (some x.startAt)]

inductive DebtAllocationBasis where
  | generalDebt (fallingOutsideTheSpecialPeriodicAllocation : Evidence)
  | periodicCharge (flow : Flow)
  | unknown | disputed
  deriving Repr

structure InteriorDebt where
  ledger : DebtLedger
  sellerAnswers : SellerCoverage
  agreed : AgreedAllocation
  allocationAppliesTo : DebtKey
  affectedPosition : DebtAllocationBasis := .unknown
  deriving Repr

def InteriorDebt.statutorilyWithin (d : InteriorDebt) (t : Transfer) : Guard := match d.affectedPosition with
  | .generalDebt e => fact debtSource "Die konkrete Schuld gehört nicht zu einer gesondert nach § 2379 oder § 2380 zugeordneten wirtschaftlichen Position" e
  | .periodicCharge f =>
    if f.debtLink != some d.ledger.key || f.sale != t.review.contract.key then
      gap debtSource "Periodische Last und Nachlassverbindlichkeit sind mit demselben konkreten Anspruchsausschnitt verbunden"
    else if (f.sellerBurdenWithin t).established then .deny (f.sellerBurdenWithin t)
    else .any [f.buyerBurdenWithin t,f.buyerExceptionalWithin t]
  | .unknown => gap debtSource "Die geprüfte Schuld unterliegt entweder der allgemeinen Zuweisung oder einer konkret zugeordneten periodischen Lastverteilung"
  | .disputed => fact debtSource "Grundlage der internen Lastverteilung in der konkret bezeichneten Forderung ist streitig" .disputed

def InteriorDebt.naturallyChargeBuyer (d : InteriorDebt) (r : Review) : Guard := d.statutorilyWithin (.purchase r)

def InteriorDebt.chargeWithin (d : InteriorDebt) (t : Transfer) : Guard :=
  if d.allocationAppliesTo != d.ledger.key then gap debtSource "Vereinbarung zur internen Last ist genau der geprüften Nachlassverbindlichkeit zugeordnet"
  else match d.agreed with
  | .statutoryAfterReview clauses => .all [
    fact debtSource "Die Regel des § 2378 gilt im bezeichneten Innenverhältnis mangels wirksamer Abweichung" clauses,
    .deny (d.sellerAnswers.liesWithinTransfer d.ledger t),d.statutorilyWithin t]
  | .expresslyBuyer term e => .all [.check "Konkrete interne Übernahme ist bezeichnet" !term.isEmpty,
      fact debtSource "Diese vertragliche Übernahme erfasst die konkret bezeichnete Nachlassschuld" e]
  | .expresslySeller term e => .all [.check "Konkrete interne Übernahme ist bezeichnet" !term.isEmpty,
      .deny (fact debtSource "Wirksame Vereinbarung legt diese Verbindlichkeit im Innenverhältnis dem Verkäufer auf" e)]
  | .unknown => gap debtSource "Gesetzliche oder konkret wirksame interne Zuweisung der Schuld ist für diesen Ausschnitt bestimmt"
  | .disputed => fact debtSource "Interne Lastzuweisung zu dieser konkreten Forderung ist streitig" .disputed

def InteriorDebt.chargeBuyer (d : InteriorDebt) (r : Review) : Guard := d.chargeWithin (.purchase r)

def InteriorDebt.outstandingWithin (d : InteriorDebt) (t : Transfer) : Option Money :=
  d.ledger.remainingWithin t t.review.contract.estate.asOf debtSource

def InteriorDebt.outstanding (d : InteriorDebt) (r : Review) : Option Money :=
  d.outstandingWithin (.purchase r)

def InteriorDebt.performanceWithin (d : InteriorDebt) (t : Transfer) : Guard := .all [
  d.ledger.eligibleWithin t t.review.contract.estate.asOf debtSource,d.chargeWithin t,
  d.outstandingWithin t |>.elim (gap debtSource "Positiver offener Teil der konkreten Verbindlichkeit ist ermittelt")
    (fun amount => .check "Ein positiver Teil der konkreten Nachlassverbindlichkeit ist noch zu erfüllen" (amount.units > 0))]

def InteriorDebt.performanceOwed (d : InteriorDebt) (r : Review) : Guard := d.performanceWithin (.purchase r)

def InteriorDebt.priorPaymentWithin (d : InteriorDebt) (t : Transfer) (p : AppliedPayment) : Guard := .all [
  d.ledger.eligibleWithin t t.event.atTime paymentSource,d.chargeWithin t,
  .check "Frühere Leistung ist vom Veräußerer und genau in dem Konto der bezeichneten Schuld angewiesen"
    (p.payer == t.review.contract.seller && p.account == d.ledger.key &&
      d.ledger.payments.any (fun present => present.account == p.account && present.payer == p.payer &&
        present.recipient == p.recipient && present.payment.name == p.payment.name &&
        present.payment.atTime == p.payment.atTime && present.faceAmountAppliedToTheDebt == p.faceAmountAppliedToTheDebt)),
  p.withinTransfer d.ledger.key t paymentSource,
  t.beforeEffect p.payment paymentSource "Diese Erfüllung durch den Veräußerer liegt vor der maßgeblichen Wirksamkeit"]

def InteriorDebt.priorSellerPayment (d : InteriorDebt) (r : Review) (p : AppliedPayment) : Guard :=
  d.priorPaymentWithin (.purchase r) p

def InteriorDebt.findings (d : InteriorDebt) (r : Review) (p : Option AppliedPayment := none) : List (Branch String) :=
  let a := r.contract
  let subject := a.deed ++ " · " ++ a.buyer ++ " · " ++ a.seller ++ " · " ++ d.ledger.key.claimId ++ " · " ++ d.ledger.key.extent
  let time := some a.estate.asOf
  [emit "2378-buyer-owes-the-remaining-estate-debt-internally" subject
    ((d.outstanding r).elim "Die Pflicht zur Erfüllung der beurteilten Nachlassverbindlichkeit gegenüber dem Verkäufer wird geprüft."
       (fun q => "Dem Verkäufer gegenüber hat der Käufer den offenen Nachlassbetrag von " ++ q.text ++ " zu erfüllen."))
    debtSource (d.performanceOwed r) time,
   emit "2378-buyer-reimburses-the-sellers-specific-pre-sale-payment" subject
    (p.elim "Der Verkäufer kann Ersatz seiner zugeordneten vor dem Kauf bewirkten Erfüllung verlangen."
      (fun x => "Der Verkäufer kann für die genau bezeichnete frühere Erfüllung " ++ x.faceAmountAppliedToTheDebt.text ++ " verlangen."))
    paymentSource (p.elim (gap paymentSource "Konkrete bewirkte Verkäuferleistung im identischen Nachlasskonto ist bestimmt")
      (d.priorSellerPayment r)) (some a.agreedAt.atTime)]

inductive RiskEffect where
  | deterioration | destruction | other | unknown | disputed
  deriving Repr

structure RiskEvent where
  parcel : InheritanceSaleDelivery.AssetKey
  happened : Occurrence
  effect : RiskEffect
  objectivelyAccidentalLossForThisScope : Evidence := .unknown
  thisAssetWasPartOfTheSoldEstate : Evidence := .unknown
  occurredNoEarlierThanConclusionOnSharedTimeMark : Evidence := .unknown
  deriving Repr

def RiskEvent.buyerBearsWithin (d : RiskEvent) (t : Transfer) : Guard :=
  let a := t.review.contract
  .all [t.valid,
    .check "Der von der konkreten Gefahr betroffene Gegenstand gehört zur genau bezeichneten Veräußerung"
      (d.parcel.bound t.review && !d.happened.name.isEmpty),
    d.happened.observed a.estate.asOf "Tatsächlicher Untergang oder Verschlechterung des bezeichneten Nachlassgegenstands" [riskSource],
    fact riskSource "Der konkret betroffene Gegenstand gehörte in diesem Umfang tatsächlich zur gekauften Erbschaft" d.thisAssetWasPartOfTheSoldEstate,
    (let separate := t.agreementAlias d.happened riskSource "Vertrag, sein Vollzug und kausal eigener Schadensvorgang teilen eine Ereigniskennung"
     if !separate.established then separate
     else if d.happened.atTime == t.event.atTime then
       fact riskSource "Der Schadensvorgang liegt bei der gemeinsamen Zeitmarke rechtlich zugleich mit oder nach Wirksamkeit"
         d.occurredNoEarlierThanConclusionOnSharedTimeMark
     else .check "Der konkrete Schadensvorgang liegt nach dem für den Gefahrübergang maßgeblichen Ereignis"
       (t.event.atTime < d.happened.atTime)),
    (match d.effect with
     | .deterioration | .destruction => .top
     | .other => .bottom
     | .unknown => gap riskSource "Rechtlich erhebliche Verschlechterung oder Untergang ist festgestellt"
     | .disputed => fact riskSource "Die Art des Schadensvorgangs ist streitig" .disputed),
    fact riskSource "Der konkrete Untergang oder die Verschlechterung ist im ausgeführten Umfang rechtlich als zufällig bewertet"
      d.objectivelyAccidentalLossForThisScope]

def RiskEvent.buyerBears (d : RiskEvent) (r : Review) : Guard := d.buyerBearsWithin (.purchase r)

def RiskEvent.finding (d : RiskEvent) (r : Review) : Branch String :=
  let a := r.contract
  emit "2380-buyer-bears-the-specific-accidental-risk-from-conclusion" (a.deed ++ " · " ++ a.buyer ++ " · " ++ d.parcel.asset ++ " · " ++ d.parcel.extent)
    "Der Käufer trägt für genau diesen konkret eingetretenen zufälligen Untergang oder diese zufällige Verschlechterung die Gefahr seit Abschluss des Kaufs."
    riskSource (d.buyerBears r) (some d.happened.atTime)

structure OutlayKey where
  sale : Key
  position : String
  expense : String
  tookPlace : Tick
  payer : String
  currency : String
  units : Nat
  deriving BEq, Repr

structure EstateValueIncrease where
  key : OutlayKey
  assessedAt : Tick
  increment : Money
  actuallyProducedByThisSpecificOutlayAtTheSale : Evidence := .unknown
  deriving Repr

inductive OutlayKind where
  | necessary (legallyNecessaryForThisEstateAtTheTime : Evidence)
  | other (valuation : EstateValueIncrease)
  | unknown | disputed
  deriving Repr

def OutlayKind.source : OutlayKind → String
  | .other _ => otherExpenseSource
  | _ => neededExpenseSource

structure Outlay where
  sale : Key
  position : String
  buyerRelatesToTheSameInheritedProperty : Evidence := .unknown
  paidBy : String
  made : Occurrence
  reimbursableUnitsActuallySpent : Money
  amountIsConfirmed : Evidence := .unknown
  kind : OutlayKind
  deriving Repr

def Outlay.key (v : Outlay) : OutlayKey := ⟨v.sale,v.position,v.made.name,v.made.atTime,v.paidBy,
  v.reimbursableUnitsActuallySpent.currency,v.reimbursableUnitsActuallySpent.units⟩

def Outlay.withinTransfer (v : Outlay) (t : Transfer) : Guard :=
  let a := t.review.contract
  let s := v.kind.source
  .all [t.valid,
    .check "Aufwendung, Nachlassausschnitt und leistende Person sind demselben Vertrag zugeordnet"
      (v.sale == a.key && v.paidBy == a.seller && !v.position.isEmpty && !v.made.name.isEmpty &&
        !v.reimbursableUnitsActuallySpent.currency.isEmpty && v.reimbursableUnitsActuallySpent.units > 0),
    v.made.observed a.estate.asOf "Tatsächliche Verwendungen oder Aufwendungen des Verkäufers für die konkret bezeichnete Erbschaft" [s],
    strictlyBefore a.opening v.made s "Der Verkäufer nahm die konkret erfasste Aufwendung nach dem Erbfall vor",
    t.agreementAlias v.made s "Die getrennte Aufwendung und die Vereinbarung oder ihr Vollzug sind unter derselben Kennung belegt",
    t.beforeEffect v.made s "Die Aufwendung entstand für den Veräußerer bereits vor der maßgeblichen Wirksamkeit",
    fact s "Die rechtlich erfasste Aufwendung betrifft genau die verkaufte Erbschaft" v.buyerRelatesToTheSameInheritedProperty,
    fact s "Der tatsächliche Betrag der ausgewerteten Aufwendung ist festgestellt" v.amountIsConfirmed]

def Outlay.bound (v : Outlay) (r : Review) : Guard := v.withinTransfer (.purchase r)

def Outlay.increaseAt (v : Outlay) (effective : Tick) (q : EstateValueIncrease) : Guard := .all [
  .check "Wertsteigerung gehört zur gleichen Aufwendung und Währung und ist auf die maßgebliche Wirksamkeit bezogen"
    (q.key == v.key && q.assessedAt == effective && q.increment.currency == v.reimbursableUnitsActuallySpent.currency),
  fact otherExpenseSource "Gerade diese Aufwendung hat den konkret ermittelten höheren Wert der Erbschaft zur Verkaufszeit verursacht"
    q.actuallyProducedByThisSpecificOutlayAtTheSale]

def Outlay.valueIncrease (v : Outlay) (r : Review) (q : EstateValueIncrease) : Guard :=
  v.increaseAt r.contract.agreedAt.atTime q

def Outlay.reimbursementWithin (v : Outlay) (t : Transfer) : Option Money :=
  if (v.withinTransfer t).established then match v.kind with
    | .necessary .yes => some v.reimbursableUnitsActuallySpent
    | .other q => if (v.increaseAt t.event.atTime q).established && q.increment.units > 0 then
      some ⟨min q.increment.units v.reimbursableUnitsActuallySpent.units,q.increment.currency⟩ else none
    | _ => none
  else none

def Outlay.reimbursement (v : Outlay) (r : Review) : Option Money := v.reimbursementWithin (.purchase r)

def Outlay.owedWithin (v : Outlay) (t : Transfer) : Guard := .all [v.withinTransfer t,
  match v.kind with
  | .necessary needed => fact neededExpenseSource "Die konkrete vorvertragliche Verwendung für diese Erbschaft war notwendig" needed
  | .other q => .all [v.increaseAt t.event.atTime q,.check "Kausal gesteigerter Wert ergibt noch einen positiven Erstattungsbetrag" (q.increment.units > 0)]
  | .unknown => gap neededExpenseSource "Notwendigkeit oder konkret wertsteigernder anderer Charakter dieser Aufwendung ist geklärt"
  | .disputed => fact neededExpenseSource "Notwendigkeit oder Umfang der konkreten Aufwendung ist streitig" .disputed]

def Outlay.owed (v : Outlay) (r : Review) : Guard := v.owedWithin (.purchase r)

def Outlay.finding (v : Outlay) (r : Review) : Branch String :=
  let a := r.contract
  emit "2381-buyer-reimburses-the-exact-pre-sale-outlay" (a.deed ++ " · " ++ a.buyer ++ " · " ++ a.seller ++ " · " ++ v.position)
    ((v.reimbursement r).elim "Erstattung für den konkret bezeichneten Aufwand wird im gesetzlichen Umfang geprüft."
      (fun q => "Der Käufer hat für die genau erfasste Aufwendung " ++ q.text ++ " zu erstatten."))
    v.kind.source (v.owed r) (some a.agreedAt.atTime)

namespace Examples

open InheritanceSaleAgreement.Examples (estate sale base happening)
open InheritanceSaleDelivery.Examples (original)

def loanKey : DebtKey := ⟨sale.key,"Nachlassdarlehen J14","Gläubiger Moritz Heise","Konkreter Hauptforderungsanteil J14","EUR"⟩
def sellerPrepayment : AppliedPayment := ⟨loanKey,sale.seller,loanKey.creditor,happening "Teilzahlung zur Darlehensschuld" 281,
  ⟨30000,"EUR"⟩,.yes⟩
def loanAccount : DebtLedger := ⟨loanKey,⟨loanKey.claimId,estate.estate,sale.seller,loanKey.creditor,.decedent,.yes⟩,estate.fallAt,
  ⟨100000,"EUR"⟩,.yes,[sellerPrepayment],estate.asOf,.yes⟩
def standardBalance : InteriorDebt := ⟨loanAccount,.absenceEstablished loanKey .yes,.statutoryAfterReview .yes,loanKey,.generalDebt .yes⟩
def exceptionByAgreement : InteriorDebt := {standardBalance with agreed := .expresslySeller "Interne Freistellungsklausel BG12" .yes}
private def refundedTwice : InteriorDebt := {standardBalance with ledger.payments := [sellerPrepayment,sellerPrepayment]}
private def otherPayment : AppliedPayment := {sellerPrepayment with account.claimId := "Andere Forderung"}
private def sameNameAnotherPayer : AppliedPayment := {sellerPrepayment with payer := "Fremder Zahler"}
private def unallocated : InteriorDebt := {standardBalance with agreed := .unknown}
private def afterward : AppliedPayment := {sellerPrepayment with payment := happening "Besondere spätere Zahlung" 425}
private def laterPaid : InteriorDebt := {standardBalance with ledger.payments := [afterward]}
private def futureUnknownEffect : InteriorDebt :=
  {standardBalance with ledger.payments := [sellerPrepayment,{afterward with legallySatisfiedTheExactlyAllocatedAmount := .unknown}]}

private def legacyDebt : DebtLedger :=
  let key := {loanKey with claimId := "Vermächtnisanspruch ZB22",extent := "Eigener Ausschnitt dieser Vermächtnisforderung"}
  {loanAccount with key := key,debt := {loanAccount.debt with id := key.claimId,origin := .heirAsSuch .legacy},payments := []}
private def sellerGuarantee : LegalDefect := ⟨sale.key,legacyDebt.key.extent,sale.agreedAt.atTime,
  .coveredBurden .legacy "Dokumentierte Befreiung von genau diesem Vermächtnis" .yes⟩
private def sellerExclusivelyAnswers : InteriorDebt := ⟨legacyDebt,.forTheSpecificLiability sellerGuarantee legacyDebt.key .yes,
  .statutoryAfterReview .yes,legacyDebt.key,.generalDebt .yes⟩
private def wrongKind : InteriorDebt :=
  let unrelated := {sellerGuarantee with kind := .coveredBurden .executorAppointment "Andere Testamentsvollstrecker-Beschränkung" .yes}
  {sellerExclusivelyAnswers with sellerAnswers := .forTheSpecificLiability unrelated legacyDebt.key .yes}

private def flowed (name : String) (startAt firstExcluded : Tick) (k : FlowKind) : Flow :=
  ⟨sale.key,name,startAt,firstExcluded,k,.yes,none⟩
private def beforeRent : Flow := flowed "Mietnutzung vor Übergang" 200 350 .benefit
private def beforeCost : Flow := flowed "Laufende Last und Zinsen des Darlehens" 270 350 (.interestOnEstateDebt loanKey.claimId)
private def beforeTaxes : Flow := flowed "Veranlagte Nachlassabgabe" 200 350 (.estateLevy "Spezielle Nachlassabgabe (fiktives Beispiel)")
private def beforeCapital : Flow := flowed "Außerordentliche Stammwertlast" 200 350 (.extraordinaryCapitalBurden "Fallbezogene rechtliche Einordnung der Stammwertlast")
private def afterRent : Flow := flowed "Mietnutzung ab Vertragsabschluss" 350 401 .benefit
private def afterCost : Flow := flowed "Gewöhnliche Last nach Vertragsabschluss" 350 401 .ordinaryBurden
private def unsplit : Flow := flowed "Die Vertragsgrenze übergreifende Erträgnisse" 200 401 .benefit
private def spanningLevy : Flow := flowed "Die Vertragsgrenze übergreifende einheitliche Nachlassabgabe" 280 440
  (.estateLevy "Konkret einheitlich festgestellte Abgabenlast A52")
private def linkedInterestDebt : InteriorDebt :=
  let key := {loanKey with claimId := "Eigene Zinsforderung I33",extent := "Vor Abschluss liegender Zinsabschnitt"}
  let ledger := {loanAccount with key := key,debt.id := key.claimId,payments := []}
  let actual := {beforeCost with debtLink := some key}
  ⟨ledger,.absenceEstablished key .yes,.statutoryAfterReview .yes,key,.periodicCharge actual⟩

private def randomDamage : RiskEvent := ⟨original,happening "Zufällige Beschädigung nach Vertragsschluss" 391,.deterioration,.yes,.yes,.unknown⟩
private def earlierDamage : RiskEvent := {randomDamage with happened := happening "Zufälliger Verlust vor Kauf" 290,effect := .destruction}
private def attributedDamage : RiskEvent := {randomDamage with objectivelyAccidentalLossForThisScope := .no}
private def commonTime : RiskEvent := {randomDamage with happened := happening "Auf derselben Marke eingeordneter Vorgang" sale.agreedAt.atTime}

private def expense : Outlay := ⟨sale.key,"Frühere Verwendung am Nachlassboot",.yes,sale.seller,
  happening "Tatsächlich vorgenommene Aufwendung" 290,⟨10000,"EUR"⟩,.yes,.necessary .yes⟩
private def extraExpense : Outlay := {expense with kind := .other ⟨expense.key,sale.agreedAt.atTime,⟨4000,"EUR"⟩,.yes⟩}
private def expensiveIncreased : Outlay := {expense with kind := .other ⟨expense.key,sale.agreedAt.atTime,⟨13000,"EUR"⟩,.yes⟩}
private def laterIncrease : Outlay := {expense with kind := .other ⟨expense.key,sale.agreedAt.atTime + 10,⟨4000,"EUR"⟩,.yes⟩}
private def foreignExpense : Outlay := {expense with paidBy := "Dritter außerhalb des Vertrags"}
private def changedPayment : Outlay := {extraExpense with reimbursableUnitsActuallySpent.units := 14000}

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem internal_debt_allocation_and_exact_earlier_payment_are_independent_of_original_face_amount :
    standardBalance.outstanding base == some ⟨70000,"EUR"⟩ && (standardBalance.performanceOwed base).established &&
    (standardBalance.priorSellerPayment base sellerPrepayment).established &&
    (standardBalance.priorSellerPayment base otherPayment).established false &&
    (standardBalance.priorSellerPayment base sameNameAnotherPayer).established false &&
    (laterPaid.priorSellerPayment base afterward).established false &&
    (futureUnknownEffect.priorSellerPayment base sellerPrepayment).established &&
    futureUnknownEffect.ledger.remaining base sale.agreedAt.atTime debtSource == some ⟨70000,"EUR"⟩ &&
    (refundedTwice.ledger.eligibleAt base estate.asOf debtSource).gaps.any (·.evidence == .disputed) := by decide +kernel

theorem proper_seller_guarantee_and_private_alteration_change_the_original_internal_allocation :
    (sellerExclusivelyAnswers.performanceOwed base).established false && (exceptionByAgreement.performanceOwed base).established false &&
    !(unallocated.performanceOwed base).established && !(unallocated.performanceOwed base).established false &&
    !(wrongKind.performanceOwed base).established && (linkedInterestDebt.performanceOwed base).established false := by decide +kernel

theorem benefits_burdens_and_capital_exceptions_split_at_the_actual_sale :
    (beforeRent.sellerBenefit base).established && (beforeCost.sellerBurden base).established &&
    (beforeTaxes.buyerExceptional base).established && (beforeCapital.buyerExceptional base).established &&
    (beforeCapital.sellerBurden base).established false && (afterRent.buyerBenefit base).established &&
    (afterCost.buyerBurden base).established && (spanningLevy.buyerExceptional base).established &&
    !(unsplit.buyerBenefit base).established && !(unsplit.sellerBenefit base).established := by decide +kernel

theorem accidental_risk_passes_when_the_sale_is_concluded :
    (randomDamage.buyerBears base).established && (earlierDamage.buyerBears base).established false &&
    (attributedDamage.buyerBears base).established false && !(commonTime.buyerBears base).established &&
    ({commonTime with occurredNoEarlierThanConclusionOnSharedTimeMark := .yes}.buyerBears base).established := by decide +kernel

theorem reimbursement_caps_a_nonnecessary_outlay_at_its_proven_increase_at_the_sale :
    expense.reimbursement base == some ⟨10000,"EUR"⟩ && extraExpense.reimbursement base == some ⟨4000,"EUR"⟩ &&
    expensiveIncreased.reimbursement base == some ⟨10000,"EUR"⟩ &&
    (laterIncrease.reimbursement base).isNone && (foreignExpense.reimbursement base).isNone &&
    (changedPayment.reimbursement base).isNone := by decide +kernel

private def caseRow (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ISIA-" ++ id,description,results,some estate.asOf,[],
   ["Zeitabschnitte sind einschließlich ihres Anfangs und ausschließlich ihrer Endmarke angegeben. Interne Lastverteilung, gesetzlicher Gefahrübergang und Ansprüche außenstehender Gläubiger sind unterschiedliche Prüfungen."]⟩

def cases : List PackageCase := [
  caseRow "PRE-SALE-PART-PAYMENT-AND-SURVIVING-DEBT" "Die Verkäuferin hat vor dem Kauf exakt 300 Euro auf das belegte Darlehen über 1.000 Euro gezahlt. Es bleiben die Innenpflicht in Höhe von 700 Euro und der Erstattungsanspruch für die Zahlung getrennt." (standardBalance.findings base (some sellerPrepayment)),
  caseRow "INTERNALLY-ALLOCATED-TO-SELLER" "Eine im Rahmen dieses Kaufvertrags belegte Klausel weist die konkret bezeichnete Schuld im Innenverhältnis der Verkäuferin zu." (exceptionByAgreement.findings base (some sellerPrepayment)),
  caseRow "SELLER-ANSWERS-FOR-NONEXISTENCE-OF-THIS-DEBT" "Der konkret bestätigte Rechtsmangel betrifft das Vermächtnis und seine im geprüften Kauf dieser Person zugeordnete Verkäuferhaftung." (sellerExclusivelyAnswers.findings base),
  caseRow "OUTSTANDING-DEBT-INTERNAL-ALLOCATION-OPEN" "Vollständiges Konto ermöglicht eine gesicherte Höhe der offenen Schuld. Die interne Lastzuweisung ist für sie noch ungeprüft." (unallocated.findings base),
  caseRow "PRIOR-PAYMENT-RELATES-TO-ANOTHER-DEBT" "Die zur Erstattung vorgelegte Zahlung betrifft nach ihrem identifizierten Konto eine andere Nachlassverbindlichkeit." (standardBalance.findings base (some otherPayment)),
  caseRow "POSSIBLE-DUPLICATE-PAYMENT-RECORD" "Derselbe tatsächliche Zahlungsvorgang wird im selben Konto doppelt eingestellt." (refundedTwice.findings base (some sellerPrepayment)),
  caseRow "AFTER-SALE-PAYMENT-DOES-NOT-QUALIFY-AS-PRIOR" "Die Verkäuferin leistet tatsächlich erst nach Abschluss des Erbschaftskaufs." (laterPaid.findings base (some afterward)),
  caseRow "LATER-UNCERTAIN-TILGUNG-LEAVES-PRIOR-REFUND-ESTABLISHED" "Ein späterer Zahlungsvorgang besitzt eine offene Tilgungswirkung. Die davor tatsächlich bewirkte Teilzahlung bleibt im Erstattungsanspruch belegt." (futureUnknownEffect.findings base (some sellerPrepayment)),
  caseRow "SELLERS-PRE-SALE-BENEFITS" "Die Mieterträge entfallen auf den vor Erbschaftskauf erfassten Zeitraum." (beforeRent.findings base),
  caseRow "SELLERS-PRE-SALE-INTEREST-BURDEN" "Zinsen betreffen genau die konkret zugeordnete Nachlassschuld und fallen im Zeitraum vor Verkauf an." (beforeCost.findings base),
  caseRow "INTEREST-STATUS-BINDS-INTERNAL-ALLOCATION-OF-SAME-DEBT" "Die konkrete Zinsforderung gehört nach ihrem ausgewiesenen Zeitraum zur Last der Verkäuferin. Die § 2378-Rechnung behält diese Zuordnung für dieselbe Forderung bei." (linkedInterestDebt.findings base),
  caseRow "BUYERS-EXCEPTIONAL-PRE-SALE-LEVY" "Der konkrete für den Nachlass festgestellte Aufwand ist als Abgabe der Erbschaft eingeordnet." (beforeTaxes.findings base),
  caseRow "BUYERS-EXTRAORDINARY-CAPITAL-BURDEN" "Die vor dem Kauf entstehende außerordentliche Last betrifft rechtlich den Stammwert der Erbschaftsgegenstände." (beforeCapital.findings base),
  caseRow "ONE-ESTATE-LEVY-SPANS-CONTRACT-CONCLUSION" "Die dem Nachlass zugeordnete einheitliche Abgabe reicht zeitlich über den Abschluss hinaus. Ihre qualitative Zuordnung zur Käuferperson bleibt eindeutig." (spanningLevy.findings base),
  caseRow "BUYERS-BENEFITS-FROM-WHEN-SALE-IS-CONCLUDED" "Die beurteilte Miete entfällt auf den tatsächlich ab dem Kaufabschluss bestimmten Zeitraum." (afterRent.findings base),
  caseRow "BUYERS-ORDINARY-BURDENS-FROM-CONCLUSION" "Der wirtschaftliche Zeitraum dieser Last beginnt mit dem festgestellten Abschluss des Kaufs." (afterCost.findings base),
  caseRow "UNRESOLVED-PERIOD-STRADDLING-CONCLUSION" "Der Zeitabschnitt der Mieterträge reicht über den Abschluss hinaus und ist noch nicht in die maßgeblichen Zeiträume aufgeteilt." (unsplit.findings base),
  caseRow "RANDOM-DAMAGE-AFTER-CONCLUSION" "Der konkret geprüfte Nachlassgegenstand verschlechtert sich nach dem wirksamen Kaufabschluss zufällig." [randomDamage.finding base],
  caseRow "RANDOM-DESTRUCTION-BEFORE-CONCLUSION" "Der konkrete Untergang ist zufällig und schon vor dem Kaufabschluss eingetreten." [earlierDamage.finding base],
  caseRow "DAMAGE-DUE-TO-RESPONSIBLE-ACTION" "Der Gegenstand verschlechtert sich nach Vertragsschluss. Die Zufälligkeit ist für die gerade beurteilte Ursache ausdrücklich verneint." [attributedDamage.finding base],
  caseRow "DAMAGE-WITH-UNORDERED-SAME-TIME-MARK" "Der konkrete Vertragsschluss und der tatsächliche Schaden tragen eine gemeinsame Zeitmarke. Ihre konkrete Reihenfolge bleibt unerhoben." [commonTime.finding base],
  caseRow "REIMBURSEMENT-FOR-NECESSARY-OUTLAY" "Die Verkäuferin hat vor dem Kauf für die Nachlasssache die erforderlich ermittelten 100 Euro tatsächlich aufgewandt." [expense.finding base],
  caseRow "REIMBURSEMENT-CAPPED-BY-INCREASED-ESTATE-VALUE" "Bei den anderen notwendigen Voraussetzungen sind 100 Euro Aufwand und zum Kaufabschluss nur 40 Euro tatsächlich hinzurechenbarer Mehrwert ermittelt." [extraExpense.finding base],
  caseRow "INCREASED-VALUE-ONLY-AT-WRONG-DATE" "Die Wertsteigerungsakte bezieht sich auf einen vom Abschluss verschiedenen Zeitpunkt." [laterIncrease.finding base],
  caseRow "REUSED-VALUATION-FOR-CHANGED-EXPENSE" "Eine nach Betrag veränderte Aufwendung wird mit derselben Kennung geführt. Die Wertsteigerungsakte bindet den ursprünglichen Betrag." [changedPayment.finding base],
  caseRow "NECESSARY-OUTLAY-PAID-BY-THIRD-PARTY" "Die als notwendig beurteilte Aufwendung stammt tatsächlich von einer anderen Person als der Verkäuferin." [foreignExpense.finding base]]

end Examples

def package : Package := ⟨"inheritance-sale-internal-accounts","Nachlassschulden, Nutzungen, Lasten, Gefahr und Aufwand beim Erbschaftskauf",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceSaleInternalAccounts
