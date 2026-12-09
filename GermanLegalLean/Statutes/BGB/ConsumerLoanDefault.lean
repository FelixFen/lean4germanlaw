import GermanLegalLean.Statutes.BGB.ConsumerLoanScope
import GermanLegalLean.Statutes.BGB.DebtorDefaultEffects
import GermanLegalLean.Statutes.BGB.Limitation

namespace GermanLegalLean.BGB.ConsumerLoanDefault

open LoanObligations (LoanRef)
open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open DebtorDefaultEffects (Claim ClaimKey BasisReview)

abbrev rateSource := "bgb.497.1.1.interest-on-delinquent-loan-payments"
abbrev damageSource := "bgb.497.1.2.either-party-may-prove-different-loss"
abbrev accountSource := "bgb.497.2.1.separate-interest-account"
abbrev currentAccountSource := "bgb.497.2.1.no-combination-in-running-account"
abbrev cappedDamageSource := "bgb.497.2.2.delay-loss-on-interest-limited-by-statutory-rate"
abbrev allocationSource := "bgb.497.3.1.allocate-partial-payment-costs-principal-interest"
abbrev acceptanceSource := "bgb.497.3.2.no-rejection-of-partial-payments"
abbrev suspensionSource := "bgb.497.3.3.suspended-from-default-until-qualified-determination"
abbrev capSource := "bgb.497.3.3.ten-year-limit-from-claim-accrual"
abbrev recurringSource := "bgb.497.3.4.section-197-two-inapplicable-to-interest"
abbrev titleSource := "bgb.497.3.5.interest-title-payment-exception"
abbrev mortgageRateSource := "bgb.497.4.1.mortgage-default-margin"
abbrev mortgageScopeSource := "bgb.497.4.2.listed-provisions-inapplicable-to-mortgages"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-- § 491 Abs. 4 und 5 nennen § 497 nicht. Bei den privilegierten
    Immobiliardarlehen des § 491 Abs. 3 Satz 3 bleibt die Sperre erhalten. -/
def loanScope (f : ConsumerLoanScope.Facts) (atTime : Moment) (source : String) : Guard :=
  let start := match f.context.relevantTimeEstablished with
    | .yes => .check "Das Darlehen wurde spätestens zu diesem Zeitpunkt geschlossen"
        (f.context.atTime.noLaterThan atTime)
    | .disputed => fact source "Der Zeitpunkt des maßgeblichen Vertragsschlusses ist streitig" .disputed
    | _ => fact source "Der rechtlich zugeordnete Zeitpunkt des Vertragsschlusses bleibt offen" .unknown
  if !atTime.noLaterThan f.context.asOf then fact source "Die Fallakte reicht nicht bis zum abgefragten Zeitpunkt" .unknown
  else .all [f.context.formed, f.anyConsumerLoan, .deny f.preferentialImmovable, start]

structure PaymentClaim where
  loan : LoanRef
  claim : Claim
  loanContractCausesThisPayment : Evidence := .unknown
  deriving Repr

def PaymentClaim.scope (p : PaymentClaim) (f : ConsumerLoanScope.Facts) (atTime : Moment)
    (source : String) : Guard :=
  f.context.sameLoan p.loan source "Darlehensforderung" (
    if p.claim.key.creditor != p.loan.lender || p.claim.key.debtor != p.loan.borrower then
      fact source "Gläubiger oder Schuldner der Geldforderung sind dem bezeichneten Darlehen nicht zugeordnet" .unknown
    else .all [loanScope f atTime source, p.claim.money source,
      (match atTime.tick? with
      | some time => p.claim.base time source
      | none => fact source "Zeitpunkt der Leistungspflicht liegt nicht auf der unterstützten Zeitachse" .unknown),
      fact source "Gerade die geschuldete Geldzahlung folgt aus diesem Verbraucherdarlehen"
        p.loanContractCausesThisPayment])

structure DefaultStart where
  payment : PaymentClaim
  began : Moment
  review : Option PerformanceBreach.Facts
  statutoryStartIdentified : Evidence := .unknown
  deriving Repr

def DefaultStart.scope (d : DefaultStart) (f : ConsumerLoanScope.Facts) (atTime : Moment)
    (source : String) : Guard :=
  if d.statutoryStartIdentified != .yes then
    fact source "Erster Eintritt des §-286-Verzugs im konkret beurteilten Zeitraum bleibt offen"
      (if d.statutoryStartIdentified == .disputed then .disputed else .unknown)
  else if !d.began.noLaterThan atTime then .check "Verzug beginnt nach dem maßgeblichen Prüfzeitpunkt" false
  else .all [d.payment.scope f d.began source,
    (match d.began.tick? with
    | some time => d.payment.claim.defaultAt d.review time source
    | none => fact source "Eintritt des Schuldnerverzugs ist für die Zeitachse offen" .unknown),
    fact source "Dieser Zeitpunkt ist der erste Eintritt des §-286-Verzugs im konkret beurteilten Zeitraum"
      d.statutoryStartIdentified]

structure InterestReview where
  loan : ConsumerLoanScope.Facts
  payment : PaymentClaim
  atTime : Moment
  defaultReview : Option PerformanceBreach.Facts := none
  basis : Option BasisReview := none
  deriving Repr

def InterestReview.defaultOccurs (f : InterestReview) (source : String) : Guard := .all [
  f.payment.scope f.loan f.atTime source,
  match f.atTime.tick? with
  | some time => f.payment.claim.defaultAt f.defaultReview time source
  | none => fact source "Maßgebliche Zinszeit ist offen" .unknown]

def InterestReview.interestOwed (f : InterestReview) : Guard := .all [
  f.defaultOccurs rateSource,
  .deny (fact rateSource "Die Zahlungsverbindlichkeit besteht selbst in Zinsen (§ 289 Satz 1)"
    f.payment.claim.interestClaim)]

def InterestReview.ordinaryRate (f : InterestReview) : Guard :=
  .all [f.interestOwed, f.loan.general]

def InterestReview.mortgageRate (f : InterestReview) : Guard :=
  .all [f.interestOwed, f.loan.immovable]

def InterestReview.annualMargin (f : InterestReview) : Option Int :=
  match f.ordinaryRate.established, f.mortgageRate.established with
  | true, false => some 500 | false, true => some 250 | _, _ => none

def InterestReview.rateBasis (f : InterestReview) : Option BasisReview :=
  f.basis.filter (fun r => compare r.day f.atTime.day == .eq)

def InterestReview.basisGuard (f : InterestReview) : Guard :=
  match f.atTime.tick?, f.basis with
  | some time, some basis =>
    if compare basis.day f.atTime.day != .eq && basis.atTime == time && basis.representsThisInterestDay == .yes then
      fact rateSource "Kalendertag des Bezugspunkts widerspricht dem ausdrücklich zugeordneten Basiszinsbeleg" .disputed
    else BasisReview.explain f.rateBasis time
  | _, _ => fact rateSource "Bewertungszeitpunkt oder halbjährliche Basiszinsakte bleibt offen" .unknown

def InterestReview.annualBasisPoints (f : InterestReview) : Option Int := do
  let time ← f.atTime.tick?
  let margin ← f.annualMargin
  let base ← (BasisReview.value f.rateBasis time).value?
  return base + margin

inductive Comparator where
  | greater | smaller
  deriving BEq, Repr

structure DifferentLoss where
  loan : LoanRef
  debt : ClaimKey
  claimant : String
  atTime : Moment
  comparison : Comparator
  actualDelayLoss : Evidence := .unknown
  comparisonEstablishedForThisPeriod : Evidence := .unknown
  deriving Repr

def DifferentLoss.proven (d : DifferentLoss) (f : InterestReview) (direction : Comparator) : Guard :=
  if d.loan != f.payment.loan || d.debt != f.payment.claim.key || d.atTime.tick? != f.atTime.tick? then
    fact damageSource "Schadensbeleg gehört nicht zu Forderung, Parteien und Zinszeitpunkt dieser Prüfung" .unknown
  else .all [f.interestOwed,
    .check "Höherer Schaden wird vom Darlehensgeber, niedrigerer vom Darlehensnehmer belegt"
      (d.comparison == direction && d.claimant == (if direction == .greater then d.loan.lender else d.loan.borrower)),
    fact damageSource "Tatsächlicher Schaden wird gerade dem beurteilten Verzug in diesem Zeitraum zugerechnet"
      d.actualDelayLoss,
    fact damageSource "Die rechtlich belegte Vergleichsrechnung ergibt den abweichenden Schaden im konkreten Fall"
      d.comparisonEstablishedForThisPeriod]

structure AccruedInterest where
  loan : LoanRef
  claim : String
  accrued : Observation
  interestForSameDefaultPayment : Evidence := .unknown
  legallyAfterDefaultAtSharedTime : Evidence := .unknown
  deriving Repr

def AccruedInterest.scope (i : AccruedInterest) (d : DefaultStart) (f : ConsumerLoanScope.Facts)
    (source : String) : Guard :=
  if i.loan != d.payment.loan then fact source "Zinsforderung stammt aus einem anderen Darlehen" .unknown
  else .all [
    .check "Betroffener Zinsbetrag ist als eigene Forderung bezeichnet" (!i.claim.isEmpty && i.claim != d.payment.claim.key.id),
    i.accrued.seen f.context.asOf "Genau diese Zinsen sind tatsächlich angefallen" [source],
    (match i.accrued.when? with
    | some time => .all [d.scope f time source,
        if time.tick? == d.began.tick? then
          fact source "Zinsanfall folgte bei gleicher Marke dem Eintritt des Verzugs" i.legallyAfterDefaultAtSharedTime
        else .check "Zinsen sind nach Eintritt des Verzugs angefallen" (d.began.noLaterThan time)]
    | none => fact source "Zeit des Zinsanfalls und seine Reihenfolge bleiben offen" .unknown),
    fact source "Der Zinsanfall fällt rechtlich unter den Bezug zwischen diesem Darlehen und dem konkret geprüften Verzugsfall"
      i.interestForSameDefaultPayment]

structure LedgerReview where
  loan : ConsumerLoanScope.Facts
  defaultStart : DefaultStart
  interest : AccruedInterest
  deriving Repr

def LedgerReview.scope (l : LedgerReview) (source : String) : Guard :=
  .all [l.loan.general, l.interest.scope l.defaultStart l.loan source]

structure InterestDamage where
  loan : LoanRef
  interest : String
  whenSustained : Observation := .unknown
  interestPaymentItselfDelayed : Evidence := .unknown
  damagesCausedByTheInterestPaymentDelay : Evidence := .unknown
  deriving Repr

def InterestDamage.claimableWithinFourPercent (d : InterestDamage) (l : LedgerReview) : Guard :=
  if d.loan != l.interest.loan || d.interest != l.interest.claim then
    fact cappedDamageSource "Schadensbeleg bezieht sich auf eine andere Zinsforderung" .unknown
  else .all [l.scope cappedDamageSource,
    d.whenSustained.seen l.loan.context.asOf "Eigenständig bezifferbarer Verzugsschaden aus der Zinszahlung" [cappedDamageSource],
    (match l.interest.accrued.when?, d.whenSustained.when? with
    | some accrued, some harm => .check "Schadenseintritt liegt nicht vor der betroffenen Zinsforderung" (accrued.noLaterThan harm)
    | _, _ => fact cappedDamageSource "Die zeitliche Beziehung des Schadens zur Zinsforderung bleibt offen" .unknown),
    fact cappedDamageSource "Gerade diese gesonderte Zinsschuld wurde selbst nicht rechtzeitig gezahlt" d.interestPaymentItselfDelayed,
    fact cappedDamageSource "Konkreter Verlust ist durch den Verzug mit genau dieser Zinszahlung verursacht"
      d.damagesCausedByTheInterestPaymentDelay]

structure Outstanding where
  costsOfPursuingRights : Nat
  remainingPrincipal : Nat
  separateInterest : Nat
  unit : String
  exactAndDue : Evidence := .unknown
  deriving Repr

def Outstanding.total (b : Outstanding) : Nat := b.costsOfPursuingRights + b.remainingPrincipal + b.separateInterest

structure Allocation where
  costs : Nat
  principal : Nat
  interest : Nat
  deriving BEq, DecidableEq, Repr

def allocatePartial (b : Outstanding) (amount : Nat) : Allocation :=
  let costs := min amount b.costsOfPursuingRights
  let principal := min (amount - costs) b.remainingPrincipal
  let interest := min (amount - costs - principal) b.separateInterest
  ⟨costs, principal, interest⟩

theorem allocationDoesNotExceedOfferedAmount (b : Outstanding) (amount : Nat) :
    let a := allocatePartial b amount
    a.costs + a.principal + a.interest ≤ amount := by
  simp only [allocatePartial]
  have costs := Nat.min_le_left amount b.costsOfPursuingRights
  have principal := Nat.min_le_left (amount - min amount b.costsOfPursuingRights) b.remainingPrincipal
  have interest := Nat.min_le_left (amount - min amount b.costsOfPursuingRights -
    min (amount - min amount b.costsOfPursuingRights) b.remainingPrincipal) b.separateInterest
  omega

structure PaymentOnTitle where
  loan : LoanRef
  debt : ClaimKey
  payment : String
  title : String
  whenPaid : Observation
  appliesToThisSliceOfDebt : Evidence := .unknown
  enforceableTitle : Evidence := .unknown
  interestIsMainClaim : Evidence := .unknown
  paidInterestMainClaim : Option ClaimKey := none
  deriving Repr

def PaymentOnTitle.exception (t : PaymentOnTitle) (loan : LoanRef) (debt : ClaimKey)
    (payment : String) (atTime : Moment) : Guard :=
  if t.loan != loan || t.debt != debt || t.payment != payment then
    fact titleSource "Vollstreckungstitel erfasst eine andere Forderung, Zahlung oder Darlehensakte" .unknown
  else .all [
    .check "Konkreter Vollstreckungstitel ist bezeichnet" !t.title.isEmpty,
    t.whenPaid.seen atTime "Auf diesen Vollstreckungstitel wurde tatsächlich gezahlt" [titleSource],
    fact titleSource "Genau der geprüfte Zahlungsteil fällt unter den bezeichneten Vollstreckungstitel"
      t.appliesToThisSliceOfDebt,
    fact titleSource "Bezeichneter Titel ist ein Vollstreckungstitel" t.enforceableTitle,
    fact titleSource "Seine Hauptforderung lautet auf Zinsen" t.interestIsMainClaim,
    match t.paidInterestMainClaim with
    | some interest => .check "Bezahlte Zins-Hauptforderung ist als eigene Forderung zwischen denselben Parteien bezeichnet"
        (!interest.id.isEmpty && interest.creditor == loan.lender && interest.debtor == loan.borrower)
    | none => fact titleSource "Die Identität der bezahlten Zins-Hauptforderung bleibt offen" .unknown]

structure PartialPayment where
  loan : ConsumerLoanScope.Facts
  defaultStart : DefaultStart
  payment : String
  tender : Observation
  legallyOfferedAsPartPayment : Evidence := .unknown
  legallyMade : Evidence := .unknown
  amount : Nat
  unit : String
  outstanding : Outstanding
  title : Assessment PaymentOnTitle := .unknown
  deriving Repr

def PartialPayment.titleExcludes (p : PartialPayment) : Guard :=
  p.title.guard titleSource "Zahlung auf einen konkret einschlägigen Vollstreckungstitel mit Zinsen als Hauptforderung" (fun t =>
    match p.tender.when? with
    | none => fact titleSource "Bezug der Titelleistung zum konkret geprüften Teilzahlungszeitpunkt ist offen" .unknown
    | some tender =>
      if !tender.noLaterThan p.loan.context.asOf then fact titleSource "Die Auswertung reicht nicht bis zur Teilzahlung" .unknown
      else match t.whenPaid.when? with
          | some paid =>
            if tender.tick? == paid.tick? then
              .all [p.loan.general, p.defaultStart.scope p.loan tender titleSource,
                t.exception p.defaultStart.payment.loan p.defaultStart.payment.claim.key p.payment tender]
            else fact titleSource "Titelleistung und genau diese Zahlung sind zeitlich nicht als derselbe Vorgang belegt" .unknown
          | none =>
            .all [p.loan.general, p.defaultStart.scope p.loan tender titleSource,
              t.exception p.defaultStart.payment.loan p.defaultStart.payment.claim.key p.payment tender])

def PartialPayment.tenderScope (p : PartialPayment) (source : String) : Guard := .all [
  p.loan.general,
  .check "Konkrete Teilzahlung ist bezeichnet" !p.payment.isEmpty,
  p.tender.seen p.loan.context.asOf "Genau diese Zahlung wurde in dem geprüften Darlehen angeboten" [source],
  match p.tender.when? with
  | some tender => p.defaultStart.scope p.loan tender source
  | none => fact source "Zeitbezug der angebotenen Zahlung zum Eintritt des Verzugs bleibt offen" .unknown,
  fact source "Die bezeugte Zahlung wurde rechtlich auf diese fälligen Darlehensverbindlichkeiten angeboten"
    p.legallyOfferedAsPartPayment,
  fact source "Fällige bezeugte Kosten, übriger geschuldeter Betrag und Zinsen sind für den Zahlungstag vollständig bestimmt"
    p.outstanding.exactAndDue,
  .check "Angebotener positiver Betrag reicht bei einheitlicher Rechnungseinheit für die gesamte fällige Schuld nicht aus"
    (!p.unit.isEmpty && p.unit == p.outstanding.unit && p.amount > 0 && p.amount < p.outstanding.total)]

def PartialPayment.mayNotReject (p : PartialPayment) : Guard :=
  .all [p.tenderScope acceptanceSource, .deny p.titleExcludes]

def PartialPayment.allocationGuard (p : PartialPayment) : Guard := .all [
  p.tenderScope allocationSource, .deny p.titleExcludes,
  fact allocationSource "Die angebotene Teilzahlung wurde tatsächlich und rechtlich beachtlich geleistet" p.legallyMade]

def PartialPayment.computedAllocation (p : PartialPayment) : Option Allocation :=
  if p.allocationGuard.established then some (allocatePartial p.outstanding p.amount) else none

inductive SuspendedClaimKind where
  | repayment | interest | other | unknown | disputed
  deriving Repr

def SuspendedClaimKind.applies : SuspendedClaimKind → Evidence
  | .repayment | .interest => .yes
  | .other => .no | .unknown => .unknown | .disputed => .disputed

structure Determination where
  loan : LoanRef
  debt : ClaimKey
  category : Limitation.Title
  legalTime : Observation
  legallyQualifiedForThisDebt : Evidence := .unknown
  deriving Repr

def Determination.guard (d : Determination) (l : LoanRef) (claim : ClaimKey) (asOf : Moment) : Guard :=
  if d.loan != l || d.debt != claim then fact suspensionSource "Feststellung bezieht sich auf eine andere Forderung" .unknown
  else .all [
    .check "Die Feststellung entspricht § 197 Abs. 1 Nr. 3, 4 oder 5" (d.category != .enforcementCosts),
    d.legalTime.seen asOf "Die qualifizierte Feststellung liegt bis zur Auswertung tatsächlich vor" [suspensionSource],
    fact suspensionSource "Die Feststellung ist genau für den geprüften Anspruch rechtswirksam" d.legallyQualifiedForThisDebt]

structure LimitationReview where
  loan : ConsumerLoanScope.Facts
  defaultStart : DefaultStart
  claim : PaymentClaim
  kind : SuspendedClaimKind
  origin : Moment
  originMode : Deadlines.StartBasis
  debtExactlyCoveredByDefault : Evidence := .unknown
  correctlyCountedWithoutWorkdayExtension : Evidence := .unknown
  determination : Assessment Determination := .unknown
  determinationRecordComplete : Evidence := .unknown
  payment : Option String := none
  title : Assessment PaymentOnTitle := .unknown
  recurringAsSpecifiedIn197Two : Evidence := .unknown
  deriving Repr

def LimitationReview.capLastDay (l : LimitationReview) : Option Deadlines.Date :=
  if l.origin.tick? != some l.claim.claim.aroseAt || l.correctlyCountedWithoutWorkdayExtension != .yes ||
      (match l.originMode with | .dayStart => l.origin.second.val != 0 | _ => false) then none
  else match Deadlines.periodEnd l.origin.day l.originMode (.years 10) with
  | .ok endDay => some endDay.lastDay
  | .error _ => none

def LimitationReview.qualifiedDetermination (l : LimitationReview) : Guard :=
  l.determination.guard suspensionSource "Bis zur Auswertung rechtlich festgestellter konkreter Anspruch nach § 197 Abs. 1 Nr. 3 bis 5"
    (fun d =>
      let candidate := d.guard l.claim.loan l.claim.claim.key l.loan.context.asOf
      if candidate.established false && l.determinationRecordComplete != .yes then
        fact suspensionSource "Eine weitere qualifizierte Feststellung ist in der unvollständigen Titelakte offen"
          (if l.determinationRecordComplete == .disputed then .disputed else .unknown)
      else candidate)

def LimitationReview.currentTitleException (l : LimitationReview) : Guard :=
  .all [l.loan.general, l.claim.scope l.loan l.loan.context.asOf titleSource,
    fact titleSource "Die für den Hemmungszweig konkret geprüfte Forderung ist die in Betracht kommende Zinsforderung"
      (match l.kind with | .interest => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no),
    match l.payment with
    | none => l.title.guard titleSource "Kein zugeordneter Zahlungsteil unter einem Zinstitel festgestellt" (fun _ =>
      fact titleSource "Der Anwendungsumfang der titulierten Zahlung ist für diese Teilprüfung offen" .unknown)
    | some id => l.title.guard titleSource "Feststellung der konkreten geleisteten Zahlung auf den Vollstreckungstitel"
      (fun record =>
        if record.paidInterestMainClaim != some l.claim.claim.key then
          fact titleSource "Der Titel ist für die hier geprüfte Zinsforderung als Hauptforderung nicht zugeordnet" .unknown
        else record.exception l.claim.loan l.claim.claim.key id l.loan.context.asOf)]

def LimitationReview.withinCap (l : LimitationReview) : Guard :=
  match l.capLastDay with
  | some last => .check s!"Die Höchstzeit seit der Entstehung endet mit {Deadlines.dateText last}"
      (compare l.loan.context.asOf.day last != .gt)
  | none =>
    fact capSource "Rechtlich maßgeblicher Entstehungstag, Fristanfang oder Berechnungsweise der Höchstzeit ist offen"
      (if l.correctlyCountedWithoutWorkdayExtension == .disputed then .disputed else .unknown)

def LimitationReview.claimScope (l : LimitationReview) (source : String) : Guard := .all [
  l.claim.scope l.loan l.loan.context.asOf source,
  l.defaultStart.scope l.loan l.loan.context.asOf source,
  (match l.kind, l.claim.claim.interestClaim with
  | .interest, .no | .repayment, .yes =>
    fact source "Angaben zur Art des betroffenen Anspruchs widersprechen sich" .disputed
  | _, _ => .top),
  fact source "Genau dieser Darlehensrückzahlungs- oder Zinsanspruch ist demselben Verzugsfall zugeordnet"
    l.debtExactlyCoveredByDefault]

def LimitationReview.eligible (l : LimitationReview) (source : String) : Guard := .all [
  l.claimScope source,
  fact source "Der betroffene Anspruch ist auf Darlehensrückzahlung oder Zinsen gerichtet" l.kind.applies]

def LimitationReview.suspendedNow (l : LimitationReview) : Guard := .all [
  l.eligible suspensionSource,
  l.withinCap,
  .deny l.qualifiedDetermination,
  .deny l.currentTitleException]

def LimitationReview.excludesRecurringRule (l : LimitationReview) : Guard := .all [
  l.claimScope recurringSource, l.loan.general, .deny l.currentTitleException,
  fact recurringSource "Die konkret geprüfte Forderung ist eine Zinsforderung"
    (match l.kind with | .interest => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

def LimitationReview.recurringRuleWouldMatter (l : LimitationReview) : Guard := .all [
  l.excludesRecurringRule,
  fact recurringSource "Ohne diese Sonderregel käme die Frage künftig fälliger regelmäßig wiederkehrender Titelzinsen auf"
    l.recurringAsSpecifiedIn197Two]

private def finding (id target text : String) (sources : List String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-default-" ++ id, sources, target, text, guard, if guard.established then atTime else none⟩

def InterestReview.rules (f : InterestReview) (damage : Assessment DifferentLoss := .unknown) : List (Branch String) :=
  let target := f.payment.claim.key.id
  let asOf := f.atTime.tick?
  let numeric := match f.annualBasisPoints with
    | some amount => s!"Für den bezeichneten Tag beträgt der gesetzliche Verzugsjahreszinssatz {amount} Basispunkte."
    | none => "Der gesetzliche Jahreszinssatz hängt vom nachgewiesenen Basiszins dieses Halbjahrs ab."
  [finding "ordinary-default-interest" target
      "Die konkret geschuldete Darlehenszahlung ist im geprüften Verzug mit dem Basiszins zuzüglich 5 Prozentpunkten im Jahr zu verzinsen."
      [rateSource] f.ordinaryRate asOf,
   finding "mortgage-default-interest" target
      "Der Verzugszinssatz für das Immobiliar-Verbraucherdarlehen beträgt Basiszins zuzüglich 2,5 Prozentpunkten jährlich."
      [mortgageRateSource] f.mortgageRate asOf,
   finding "computed-annual-default-rate" target numeric [rateSource, mortgageRateSource]
      (.all [f.interestOwed, .any [f.ordinaryRate, f.mortgageRate], f.basisGuard]) asOf,
   finding "greater-lender-loss" target
      "Der Darlehensgeber weist einen höheren Verzugsschaden für diese Forderung nach."
      [damageSource] (damage.guard damageSource "Beleg höheren Schadens des Darlehensgebers" (·.proven f .greater)) asOf,
   finding "smaller-borrower-loss" target
      "Der Darlehensnehmer weist einen niedrigeren Verzugsschaden für diese Forderung nach."
      [damageSource] (damage.guard damageSource "Beleg geringeren Schadens des Darlehensnehmers" (·.proven f .smaller)) asOf,
   finding "mortgage-excludes-listed-general-rules" target
      "§ 497 Abs. 2 und Abs. 3 Sätze 1, 2, 4 und 5 sind für dieses Immobiliar-Verbraucherdarlehen ausgeschlossen."
      [mortgageScopeSource] (.all [loanScope f.loan f.atTime mortgageScopeSource, f.loan.immovable]) asOf]

def LedgerReview.rules (l : LedgerReview) (harm : Assessment InterestDamage := .unknown) : List (Branch String) :=
  let target := l.interest.claim
  [finding "separate-interest-account" target
      "Die nach Eintritt des Verzugs angefallenen Zinsen sind gesondert zu verbuchen."
      [accountSource] (l.scope accountSource) (l.interest.accrued.when?.bind Moment.tick?),
   finding "no-running-account-inclusion" target
      "Die Zinsen dürfen nicht in ein Kontokorrent mit dem geschuldeten Betrag oder anderen Gläubigerforderungen eingestellt werden."
      [currentAccountSource] (l.scope currentAccountSource) (l.interest.accrued.when?.bind Moment.tick?),
   finding "interest-delay-loss-capped" target
      "Für den konkret belegten Verzugsschaden an den Zinsen ist der gesetzliche Zinssatz des § 246 von jährlich vier Prozent die Obergrenze."
      [cappedDamageSource] (harm.guard cappedDamageSource "Konkreter Schaden aus dem Verzug gerade mit diesen Zinsen"
        (·.claimableWithinFourPercent l))]

def PartialPayment.rules (p : PartialPayment) : List (Branch String) :=
  let atTime := p.tender.when?.bind Moment.tick?
  let text := match p.computedAllocation with
    | some a => s!"Anrechnung der geleisteten Teilzahlung in {p.unit}: {a.costs} Kosten, {a.principal} übrige Schuld, {a.interest} Zinsen."
    | none => "Anrechnungsreihenfolge für die beachtliche Teilzahlung: Rechtsverfolgungskosten, übrige Schuld, zuletzt Zinsen."
  [finding "cost-principal-interest-order" p.payment text [allocationSource] p.allocationGuard atTime,
   finding "no-rejection-of-partial-payment" p.payment
      "Der Darlehensgeber darf die konkret angebotene Teilzahlung im gesetzlich bezeichneten Umfang nicht zurückweisen."
      [acceptanceSource] p.mayNotReject atTime,
   finding "paid-interest-enforcement-title" p.payment
      "Die Regeln des § 497 Abs. 3 Sätze 1 bis 4 sind für die zugeordnete Zahlung auf den Vollstreckungstitel mit Zinsen als Hauptforderung ausgeschlossen."
      [titleSource] p.titleExcludes atTime]

def LimitationReview.rules (l : LimitationReview) : List (Branch String) :=
  let target := l.claim.claim.key.id
  let text := match l.capLastDay with
    | some last => s!"Die rechnerische Höchstgrenze der Hemmung endet mit dem {Deadlines.dateText last}."
    | none => "Hemmung höchstens zehn Jahre ab Entstehung gerade des geprüften Anspruchs."
  [finding "loan-claim-limitation-suspended" target
      "Die Verjährung dieses Rückzahlungs- oder Zinsanspruchs ist im geprüften Zeitpunkt seit Eintritt des Verzugs gehemmt."
      [suspensionSource] l.suspendedNow l.loan.context.evaluationMark,
   finding "qualified-determination-ends-special-suspension" target
      "Die genau zugeordnete Feststellung beendet den besonderen Hemmungsweg des § 497 Abs. 3 Satz 3."
      [suspensionSource] (.all [l.eligible suspensionSource, l.qualifiedDetermination, l.withinCap, .deny l.currentTitleException]),
   finding "statutory-ten-year-cap" target text [capSource]
      (.all [l.eligible capSource, fact capSource "Berechnung der Grenze aus bezeugter Entstehung und Zeitbasis ist abgeschlossen"
        (if l.capLastDay.isSome then .yes else .unknown)]),
   finding "interest-not-subject-to-197-two" target "§ 197 Abs. 2 findet in dieser Zinsforderungskonstellation keine Anwendung."
      [recurringSource] l.excludesRecurringRule l.loan.context.evaluationMark,
   finding "recurring-interest-specific-exclusion" target
      "Die konkret bezeichnete künftige wiederkehrende Titelzinsleistung wäre ohne § 497 Abs. 3 Satz 4 ein Fall des § 197 Abs. 2."
      [recurringSource] l.recurringRuleWouldMatter l.loan.context.evaluationMark,
   finding "mortgage-suspension-remains-in-scope" target
      "§ 497 Abs. 3 Satz 3 bleibt auch im Immobiliar-Verbraucherdarlehen geprüft."
      [mortgageScopeSource, suspensionSource]
      (.all [l.eligible suspensionSource, l.loan.immovable]) l.loan.context.evaluationMark]

namespace Examples

def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩

def day (number : Std.Time.Day.Ordinal) : Moment := dated 2026 12 number

def clock (t : Moment) : Tick := t.tick?.getD 0

def ref : LoanRef := ⟨"Verbraucherdarlehen D47", "Geberin G", "Nehmer N"⟩

def context : ConsumerLoanScope.Context :=
  ⟨ref, day 1, day 30, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩

def loan : ConsumerLoanScope.Facts :=
  ⟨context, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩

def mortgage : ConsumerLoanScope.Facts :=
  {loan with security := .recorded ⟨ref, "Grundstück A", .groundLien, .yes⟩}

def key : ClaimKey := ⟨"Forderung P28", ref.lender, ref.borrower⟩
def claim : Claim := ⟨key, .money, clock (day 2), clock (day 30), .yes, .yes, .no, .no, {}⟩
def payment : PaymentClaim := ⟨ref, claim, .yes⟩

/-- Für die synthetische Geldschuld ist das reguläre Verzugsmodell des § 286
    selbst ausführbar, einschließlich der zugehörigen Mahnung. -/
def delayFacts (atTime : Moment) : PerformanceBreach.Facts :=
  let nonperformance := { PerformanceBreach.Examples.nonperformance with fromTime := clock (day 3) }
  let occurrence : PerformanceBreach.Occurrence := ⟨"Mahnung zur Forderung P28", clock (day 5), .yes⟩
  let delay := { PerformanceBreach.Examples.noDelayTrigger with
    reminder := ⟨some occurrence, .yes⟩,
    attributableNonperformance := .yes }
  { PerformanceBreach.Examples.standard with
    asOf := clock atTime
    obligation := key.id
    creditor := key.creditor
    debtor := key.debtor
    aroseAt := claim.aroseAt
    breachAt := some (clock (day 4))
    due := ⟨some (clock (day 4)), .yes, .yes⟩
    performance := nonperformance
    delay := delay }

def start : DefaultStart := ⟨payment, day 5, some (delayFacts (day 5)), .yes⟩

def sampleBasis : BasisReview where
  atTime := clock (day 20)
  day := (day 20).day
  representsThisInterestDay := .yes
  basis := {
    period := ⟨2026, .second⟩
    asOf := (day 20).day
    publication := .found ⟨(dated 2026 7 1).day, -47, .yes, .yes, .yes, .yes⟩ }

def ordinary : InterestReview := ⟨loan, payment, day 20, some (delayFacts (day 20)), some sampleBasis⟩
def secured : InterestReview := {ordinary with loan := mortgage}
def higherLoss : DifferentLoss := ⟨ref, key, ref.lender, day 20, .greater, .yes, .yes⟩
def lowerLoss : DifferentLoss := ⟨ref, key, ref.borrower, day 20, .smaller, .yes, .yes⟩

def accrued : AccruedInterest := ⟨ref, "Zinsen Z1", .occurred (day 10), .yes, .unknown⟩
def ledger : LedgerReview := ⟨loan, start, accrued⟩
def interestHarm : InterestDamage := ⟨ref, accrued.claim, .occurred (day 16), .yes, .yes⟩

def installment : PartialPayment where
  loan := loan
  defaultStart := start
  payment := "Ratenzahlung R1"
  tender := .occurred (day 19)
  legallyOfferedAsPartPayment := .yes
  legallyMade := .yes
  amount := 80
  unit := "EUR"
  outstanding := ⟨10, 60, 20, "EUR", .yes⟩
  title := .absent .yes

def interestKey : ClaimKey := {key with id := "Zinsen Z1"}

def interestTitle : PaymentOnTitle := ⟨ref, key, installment.payment, "Zinstitel T1",
  .occurred (day 19), .yes, .yes, .yes, some interestKey⟩

def limitation : LimitationReview where
  loan := loan
  defaultStart := start
  claim := payment
  kind := .repayment
  origin := day 2
  originMode := .event
  debtExactlyCoveredByDefault := .yes
  correctlyCountedWithoutWorkdayExtension := .yes
  determination := .absent .yes
  title := .absent .yes

def interestClaim : PaymentClaim := ⟨ref, { claim with key := interestKey, aroseAt := clock (day 10), interestClaim := .yes }, .yes⟩

def regularInterestLimit : LimitationReview :=
  {limitation with
    claim := interestClaim
    kind := .interest
    origin := day 10
    recurringAsSpecifiedIn197Two := .yes}

def adjudicated : Determination := ⟨ref, key, .judgment, .occurred (day 23), .yes⟩

def laterCase (point : Moment) : LimitationReview :=
  let laterLoan := {loan with context := {context with asOf := point}}
  let assessed := {payment with claim := {claim with asOf := clock point}}
  {limitation with loan := laterLoan, claim := assessed}

def nonqualifyingTitleInClosedRegister : LimitationReview :=
  {limitation with
    determination := .recorded {adjudicated with category := .enforcementCosts}
    determinationRecordComplete := .yes}

def examinedPaymentOnInterestTitle (l : LimitationReview) : LimitationReview :=
  {l with payment := some installment.payment, title := .recorded {interestTitle with debt := l.claim.claim.key}}

def installmentOfAnotherLoan : PartialPayment :=
  let other := {loan with context := {context with reference := {ref with loan := "Fremdes Darlehen B31"}}}
  {installment with loan := other, title := .recorded interestTitle}

def openGuard (g : Guard) : Bool := !g.established && !(g.established false)

set_option maxRecDepth 10000
set_option maxHeartbeats 3600000

theorem marginsUseProperLoanClassAndActualDefault :
  ordinary.ordinaryRate.established ∧ ordinary.mortgageRate.established false ∧ ordinary.annualBasisPoints = some 453 ∧
  secured.mortgageRate.established ∧ secured.ordinaryRate.established false ∧ secured.annualBasisPoints = some 203 ∧
  ({ordinary with basis := some {sampleBasis with day := (day 19).day}}).annualBasisPoints = none ∧
  (Guard.gaps ({ordinary with basis := some {sampleBasis with day := (day 19).day}}).basisGuard).any
    (fun (p : Premise) => p.evidence == Evidence.disputed) ∧
  openGuard ({ordinary with defaultReview := none}).interestOwed ∧
  ({ordinary with payment := {payment with claim := {claim with interestClaim := .yes}}}).interestOwed.established false ∧
  (higherLoss.proven ordinary .greater).established ∧ (lowerLoss.proven ordinary .smaller).established ∧
  (({lowerLoss with claimant := ref.lender}).proven ordinary .smaller).established false := by decide

theorem accruedInterestAndAdditionalLossNeedTheirOwnChronology :
  (ledger.scope accountSource).established ∧ (interestHarm.claimableWithinFourPercent ledger).established ∧
  (({ledger with interest := {accrued with accrued := .occurred (day 4)}}).scope accountSource).established false ∧
  (({ledger with loan := mortgage}).scope accountSource).established false ∧
  (({interestHarm with whenSustained := .occurred (day 9)}).claimableWithinFourPercent ledger).established false ∧
  (({interestHarm with damagesCausedByTheInterestPaymentDelay := .no}).claimableWithinFourPercent ledger).established false ∧
  openGuard (({interestHarm with interest := "Fremde Zinsen"}).claimableWithinFourPercent ledger) := by decide

theorem partialPaymentAcceptanceAndAllocationAreDistinct :
  installment.mayNotReject.established ∧ installment.computedAllocation = some ⟨10,60,10⟩ ∧
  ({installment with amount := 3}).computedAllocation = some ⟨3,0,0⟩ ∧
  ({installment with amount := 55}).computedAllocation = some ⟨10,45,0⟩ ∧
  ({installment with legallyMade := .no}).mayNotReject.established ∧
  ({installment with legallyMade := .no}).computedAllocation = none ∧
  ({installment with amount := 90}).mayNotReject.established false ∧
  ({installment with loan := mortgage}).allocationGuard.established false := by decide

theorem onlyPaymentOnTheProperInterestTitleTriggersTheException :
  ({installment with title := .recorded interestTitle}).titleExcludes.established ∧
  ({installment with title := .recorded interestTitle}).allocationGuard.established false ∧
  ({installment with title := .recorded {interestTitle with interestIsMainClaim := .no}}).allocationGuard.established ∧
  openGuard ({installment with title := .recorded {interestTitle with payment := "Fremde Zahlung"}}).allocationGuard ∧
  openGuard ({installment with title := .recorded {interestTitle with whenPaid := .occurred (day 20)}}).allocationGuard ∧
  openGuard installmentOfAnotherLoan.titleExcludes := by decide

theorem specialSuspensionUsesTheQualifiedClaimAndItsCreationDate :
  limitation.suspendedNow.established ∧
  (limitation.capLastDay.map Deadlines.dateText) = some "2036-12-02" ∧
  ((laterCase (dated 2036 12 2)).suspendedNow).established ∧
  ((laterCase (dated 2036 12 3)).suspendedNow).established false ∧
  ({limitation with kind := .other}).suspendedNow.established false ∧
  openGuard ({limitation with defaultStart := {start with began := dated 2027 1 2, statutoryStartIdentified := .unknown}}).suspendedNow ∧
  ({limitation with determination := .recorded adjudicated}).suspendedNow.established false ∧
  openGuard ({limitation with determination := .recorded {adjudicated with debt := interestKey}}).suspendedNow ∧
  openGuard ({limitation with determination := .recorded {adjudicated with category := .enforcementCosts}}).suspendedNow ∧
  nonqualifyingTitleInClosedRegister.suspendedNow.established := by decide

theorem mortgageRetainsSuspensionYetExcludesTheOtherListedRules :
  ({limitation with loan := mortgage}).suspendedNow.established ∧
  regularInterestLimit.excludesRecurringRule.established ∧
  ({regularInterestLimit with recurringAsSpecifiedIn197Two := .no}).excludesRecurringRule.established ∧
  ({regularInterestLimit with recurringAsSpecifiedIn197Two := .no}).recurringRuleWouldMatter.established false ∧
  ({regularInterestLimit with loan := mortgage}).excludesRecurringRule.established false ∧
  ({regularInterestLimit with loan := mortgage}).suspendedNow.established ∧
  (examinedPaymentOnInterestTitle {regularInterestLimit with loan := mortgage}).currentTitleException.established false ∧
  (examinedPaymentOnInterestTitle regularInterestLimit).currentTitleException.established ∧
  (examinedPaymentOnInterestTitle limitation).currentTitleException.established false := by decide

private def demo (id description : String) (rules : List (Branch String))
    (when : Moment := context.asOf) : PackageCase :=
  ⟨"cld-" ++ id, description, rules, when.tick?, [], []⟩

def cases : List PackageCase := [
  demo "ordinary-rate" "Auf die fällige Geldforderung wird am 5. Dezember wirksam gemahnt. Die gesetzliche Zinsmarge wird im Dezember geprüft. Für die Rechenprobe ist der Basiszinswert als synthetisch bezeugt vorgegeben." ordinary.rules,
  demo "mortgage-rate" "Beim sonst gleichen Fall ist das entgeltliche Immobiliar-Verbraucherdarlehen tatsächlich durch ein konkret bezeichnetes Grundpfandrecht besichert."
    secured.rules,
  demo "default-unproved" "Die zugeordnete §-286-Akte fehlt. Die Rechtsfolge der Verzinsung bleibt offen."
    ({ordinary with defaultReview := none}.rules),
  demo "basis-day-disputed" "Zum bezeugten Stichtag ist der Basiszinssatz auf einen widersprechenden Kalendertag ausgestellt."
    ({ordinary with basis := some {sampleBasis with day := (day 19).day}}.rules),
  demo "higher-delay-damage" "Die Darlehensgeberin weist einen höheren konkreten kausalen Schaden aus der konkreten Verzögerung nach."
    (ordinary.rules (.recorded higherLoss)),
  demo "lesser-delay-damage" "Der Darlehensnehmer weist einen niedrigeren konkreten Verzögerungsschaden nach."
    (ordinary.rules (.recorded lowerLoss)),
  demo "interest-ledger-and-capped-damage" "Nach Verzugseintritt fallen konkret bezeichnete Zinsen an. Ihre nachgewiesene verspätete Zahlung hat einen eigenständigen kausalen Schaden verursacht."
    (ledger.rules (.recorded interestHarm)),
  demo "interest-before-default" "Die konkret bezeichneten Zinsen fallen noch vor dem bezeugten Beginn des Verzugs an."
    ({ledger with interest := {accrued with accrued := .occurred (day 4)}}.rules),
  demo "interest-loss-unrelated" "Die bezeugte Zinszahlung und der bezeugte Verlust stehen nachweislich in keiner kausalen Beziehung."
    (ledger.rules (.recorded {interestHarm with damagesCausedByTheInterestPaymentDelay := .no})),
  demo "allocation-costs-principal-interest" "Von 90 EUR fälligen Schulden werden 80 EUR wirksam geleistet. 10 EUR entfallen auf Rechtsverfolgungskosten, 60 EUR auf die restliche Hauptschuld, 10 EUR auf Zinsen."
    installment.rules,
  demo "offered-but-not-paid" "Die Teilzahlung wurde als solche wirksam angeboten. Eine nachgewiesene Leistung ist noch ausgeblieben."
    ({installment with legallyMade := .no}.rules),
  demo "interest-title-exception" "Die konkrete wirksame Zahlung betrifft einen Vollstreckungstitel, dessen Hauptforderung auf Zinsen lautet."
    ({installment with title := .recorded interestTitle}.rules),
  demo "interest-only-accessory" "Der festgestellte Titel betrifft gerade diese Zahlung. In ihm sind Zinsen ausschließlich Nebenposition."
    ({installment with title := .recorded {interestTitle with interestIsMainClaim := .no}}.rules),
  demo "unrelated-title" "Für die Teilzahlung wird erkennbar der Vollstreckungstitel eines anderen Zahlungsvorgangs vorgelegt. Ein einschlägiger Titel bleibt offen."
    ({installment with title := .recorded {interestTitle with payment := "Fremde Zahlung"}}.rules),
  demo "pending-limitation" "Die Rückzahlungsforderung entsteht vor dem festgestellten Verzug. Eine qualifizierte Feststellung ist bis zum geprüften Zeitpunkt ausgeschlossen."
    limitation.rules,
  demo "qualified-determination" "Gerade die Darlehensforderung wurde nach Eintritt des Verzugs rechtskräftig festgestellt."
    ({limitation with determination := .recorded adjudicated}.rules),
  demo "cap-last-day" "Der letzte Tag der zehnjährigen Höchstzeit für die zugeordnete am 2. Dezember 2026 entstandene Forderung wird überprüft."
    ((laterCase (dated 2036 12 2)).rules) (dated 2036 12 2),
  demo "cap-following-day" "Der Tag nach Ablauf der Höchstzeit ab Anspruchsentstehung wird geprüft. Die zehn Jahre seit Verzugseintritt sind noch nicht abgelaufen."
    ((laterCase (dated 2036 12 3)).rules) (dated 2036 12 3),
  demo "recurring-interest-exception" "Am Verbraucherdarlehen besteht eine konkret nachgewiesene künftige wiederkehrende Zinsforderung. Der Anwendungsbezug zu § 197 Abs. 2 ist getrennt festgestellt."
    regularInterestLimit.rules,
  demo "mortgage-limitation-continues" "Ein Immobiliar-Verbraucherdarlehen wird im Rückzahlungsfall auch nach § 497 Abs. 3 Satz 3 geprüft."
    ({limitation with loan := mortgage}.rules)]

end Examples

def package : Package :=
  ⟨"consumer-loan-default", "Zahlungsverzug und Verjährungshemmung bei Verbraucherdarlehen (§ 497 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.ConsumerLoanDefault
