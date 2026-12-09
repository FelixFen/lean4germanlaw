import GermanLegalLean.Statutes.BGB.ConsumerLoanPrepayment

namespace GermanLegalLean.BGB.ConsumerLoanPrepaymentCompensation

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanPrecontractInformation (observedConclusion)
open ConsumerLoanPrepayment (ActualPrepayment AdvanceRequest BindingReview LoanCase PrepaymentReview RepaymentTiming)
open ConsumerLoanScope (Assessment)
open LoanObligations (LoanRef)

abbrev claimSource := "bgb.502.1.1.compensate-appropriate-immediate-loss"
abbrev conclusionSource := "bgb.502.1.2.general-loan-fixed-rate-agreed-at-conclusion"
abbrev noClaimSource := "bgb.502.2.1.exclusion-of-compensation"
abbrev insuranceSource := "bgb.502.2.1.1.repayment-from-agreed-insurance"
abbrev informationSource := "bgb.502.2.1.2.insufficient-contract-information"
abbrev bothCeilingsSource := "bgb.502.3.1.both-ceilings-for-general-loans"
abbrev proportionSource := "bgb.502.3.1.1.one-or-half-percent-ceiling"
abbrev interestCeilingSource := "bgb.502.3.1.2.foregone-borrowing-interest-ceiling"

private def fact (s label : String) (value : Evidence) : Guard := .fact label value [s]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

inductive RepaymentBasis where
  | under500 (p : PrepaymentReview) (a : ActualPrepayment)
  | independentlyEstablished (r : AdvanceRequest) (a : ActualPrepayment)
      (legalBasis : String) (qualifiesForThisEarlyRepayment : Evidence)
  deriving Repr

def RepaymentBasis.actual : RepaymentBasis → ActualPrepayment
  | .under500 _ a | .independentlyEstablished _ a _ _ => a

def RepaymentBasis.request : RepaymentBasis → AdvanceRequest
  | .under500 p _ => p.request
  | .independentlyEstablished r _ _ _ => r

def RepaymentBasis.completed (b : RepaymentBasis) (l : LoanCase) : Guard :=
  match b with
  | .under500 p a => a.underSection500 l p
  | .independentlyEstablished r a legal proof => .all [
      r.scope l,
      .check "Eigenständiger Rechtsgrund der bereits erfolgten vorzeitigen Rückzahlung ist bezeichnet" !legal.isEmpty,
      fact claimSource "Rechtlich einschlägige vorzeitige Rückzahlung ist auf der bezeichneten anderweitigen Grundlage belegt" proof,
      a.matches l r]

structure InterestOwed where
  loan : LoanRef
  forPayment : String
  binding : BindingReview
  interestWasActuallyOwedAtRepayment : Evidence := .unknown
  deriving Repr

def InterestOwed.compatibleWithPaymentBasis (i : InterestOwed) (b : RepaymentBasis) (l : LoanCase) : Guard :=
  match b with
  | .independentlyEstablished _ _ _ _ => .top
  | .under500 p _ =>
    let paidBinding := p.binding.fixedAt l p.request
    if !paidBinding.established && !paidBinding.established false then .top
    else if paidBinding.established false then
      fact claimSource "Derselbe Darlehensteil hat in Rückzahlungsakte und Zinsakte widersprüchliche Befunde zur Sollzinsbindung"
        .disputed
    else match p.binding, i.binding with
      | .fixedPeriod a, .fixedPeriod x =>
        let sameAgreement := match a.agreedAt.when?, x.agreedAt.when? with
          | some first, some second => sameMoment first second
          | _, _ => false
        if a.binding == x.binding && sameAgreement &&
            sameMoment a.starts x.starts && sameMoment a.firstUnbound x.firstUnbound then .top
        else fact claimSource "Die konkret geschuldete Zinsbindung ist zwischen Rückzahlungsakte und Zinsakte noch nicht eindeutig zugeordnet" .disputed
      | _, _ => .top

def InterestOwed.scope (i : InterestOwed) (b : RepaymentBasis) (l : LoanCase) : Guard :=
  l.credit.context.sameLoan i.loan claimSource "Sollzins zum Rückzahlungszeitpunkt" (
    if i.forPayment != b.actual.paymentId then fact claimSource "Sollzinsbeleg für genau diese Rückzahlung fehlt" .unknown
    else .all [
      i.binding.fixedAt l b.request,
      i.compatibleWithPaymentBasis b l,
      fact claimSource "Der Darlehensnehmer schuldet zum tatsächlichen Rückzahlungszeitpunkt Zinsen zu diesem gebundenen Sollzinssatz"
        i.interestWasActuallyOwedAtRepayment])

def InterestOwed.originalAgreement (i : InterestOwed) (b : RepaymentBasis) (l : LoanCase) : Guard :=
  let relevant := i.scope b l
  if !relevant.established then relevant else
  .all [relevant, match i.binding, (observedConclusion l.credit.context).when? with
    | .fixedPeriod period, some closed =>
      match period.agreedAt.when? with
      | some agreed => .check "Genau der relevante gebundene Sollzinssatz wurde bei diesem Vertragsschluss vereinbart"
          (sameMoment agreed closed)
      | none => fact conclusionSource "Vereinbarungszeitpunkt des konkret geschuldeten gebundenen Sollzinssatzes" .unknown
    | _, _ => fact conclusionSource "Rechtlich feststehende Vereinbarung des gebundenen Sollzinses bei Vertragsschluss" .unknown]

structure LossAssessment where
  loan : LoanRef
  forPayment : String
  lossCent : Option Nat
  directlyCausedByThisRepayment : Evidence := .unknown
  amountIsLegallyAnAppropriateCompensation : Evidence := .unknown
  deriving Repr

def LossAssessment.scope (d : LossAssessment) (b : RepaymentBasis) (l : LoanCase) : Guard :=
  l.credit.context.sameLoan d.loan claimSource "Unmittelbarer Rückzahlungsschaden" (
    if d.forPayment != b.actual.paymentId then fact claimSource "Schadensbemessung für diese konkrete Rückzahlung bleibt offen" .unknown
    else .all [
      fact claimSource "Dieser konkret beurteilte Schaden hängt unmittelbar gerade mit dieser Rückzahlung zusammen"
        d.directlyCausedByThisRepayment,
      fact claimSource "Die ausgewiesene Schadensbemessung bestimmt eine rechtlich angemessene Entschädigung in Eurocent"
        d.amountIsLegallyAnAppropriateCompensation,
      match d.lossCent with
      | some amount => .check "In Eurocent bezifferter Entschädigungsbetrag ist positiv" (0 < amount)
      | none => fact claimSource "Höhe des rechtlich festgestellten unmittelbaren Schadens" .unknown])

structure InsuranceRepayment where
  loan : LoanRef
  forPayment : String
  insurance : String
  policyWasConcludedAsAgreedToSecureRepayment : Evidence := .unknown
  moneyActuallyProvidedTheRepaymentWithinThisScope : Evidence := .unknown
  deriving Repr

def InsuranceRepayment.applies (i : InsuranceRepayment) (b : RepaymentBasis) (l : LoanCase) : Guard :=
  l.credit.context.sameLoan i.loan insuranceSource "Versicherungsrückzahlung" (
    if i.forPayment != b.actual.paymentId then fact insuranceSource "Einschlägige Versicherungsakte zu genau dieser Rückzahlung" .unknown
    else .all [
      .check "Zur Sicherung bezeichnete konkrete Versicherung ist identifiziert" !i.insurance.isEmpty,
      fact insuranceSource "Gerade diese Versicherung wurde vereinbarungsgemäß zur Sicherung der Rückzahlung abgeschlossen"
        i.policyWasConcludedAsAgreedToSecureRepayment,
      fact insuranceSource "Die Mittel dieser Versicherung bewirkten die konkrete Rückzahlung im beurteilten Umfang"
        i.moneyActuallyProvidedTheRepaymentWithinThisScope])

structure ContractInformation where
  loan : LoanRef
  document : String
  legallyRelevantContractRecord : Evidence := .unknown
  aboutDurationSufficient : Evidence := .unknown
  aboutBorrowerTerminationRightSufficient : Evidence := .unknown
  aboutCompensationCalculationSufficient : Evidence := .unknown
  deriving Repr

def ContractInformation.deficient (i : ContractInformation) (l : LoanCase) : Guard :=
  l.credit.context.sameLoan i.loan informationSource "Maßgebliche Vertragsangaben" (.all [
    .check "Konkret geprüfte Vertragsurkunde ist bezeichnet" !i.document.isEmpty,
    fact informationSource "Vertragsurkunde und die betrachteten Angaben bilden den rechtlich maßgeblichen Befund"
      i.legallyRelevantContractRecord,
    .any [
      .deny (fact informationSource "Angaben zur Vertragslaufzeit sind rechtlich ausreichend" i.aboutDurationSufficient),
      .deny (fact informationSource "Angaben zum Kündigungsrecht des Darlehensnehmers sind rechtlich ausreichend"
        i.aboutBorrowerTerminationRightSufficient),
      .deny (fact informationSource "Angaben zur Berechnung der Vorfälligkeitsentschädigung sind rechtlich ausreichend"
        i.aboutCompensationCalculationSufficient)]])

structure CompensationCase where
  loan : LoanCase
  repayment : RepaymentBasis
  interest : InterestOwed
  loss : LossAssessment
  insurance : Assessment InsuranceRepayment := .unknown
  information : Assessment ContractInformation := .unknown
  notExcludedUnder504OneSentenceTwo : Evidence := .unknown
  deriving Repr

def CompensationCase.insuranceBars (c : CompensationCase) : Guard :=
  c.insurance.guard insuranceSource "Rückzahlung aus zugeordneten Mitteln einer vereinbarungsgemäß zur Sicherung abgeschlossenen Versicherung"
    (·.applies c.repayment c.loan)

def CompensationCase.informationBars (c : CompensationCase) : Guard :=
  c.information.guard informationSource "Mindestens eine konkret zugeordnete Vertragsangabe ist im gesetzlichen Sinn unzureichend"
    (·.deficient c.loan)

def CompensationCase.claimGround (c : CompensationCase) : Guard := .all [
  c.repayment.completed c.loan,
  fact claimSource "Die Überziehungsmöglichkeit unterfällt dem besonderen Ausschluss des § 504 Abs. 1 Satz 2 im beurteilten Umfang nicht"
    c.notExcludedUnder504OneSentenceTwo,
  c.interest.scope c.repayment c.loan, c.loss.scope c.repayment c.loan,
  .any [c.loan.credit.immovable, .all [c.loan.credit.general, c.interest.originalAgreement c.repayment c.loan]],
  .deny (.any [c.insuranceBars, c.informationBars])]

structure AgreedMaturity where
  loan : LoanRef
  forPayment : String
  contractuallyScheduledRepayment : Observation
  isLegallyScheduledForTheExactPortion : Evidence := .unknown
  deriving Repr

def AgreedMaturity.scope (d : AgreedMaturity) (c : CompensationCase) : Guard :=
  let b := c.repayment
  c.loan.credit.context.sameLoan d.loan proportionSource "Für den Höchstbetrag vereinbarte Rückzahlungszeit" (
    if d.forPayment != b.actual.paymentId then
      fact proportionSource "Vereinbarte Rückzahlungszeit für die konkret beurteilte vorzeitige Rückzahlung bleibt offen" .unknown
    else .all [
      fact proportionSource "Der bezeichnete Termin ist die vereinbarte Fälligkeit für genau den vorzeitig zurückgezahlten Betrag"
        d.isLegallyScheduledForTheExactPortion,
      match b.actual.fulfilledAt.when?, d.contractuallyScheduledRepayment.when? with
      | some instant, some contract => .check "Der vereinbarte Rückzahlungstermin liegt nach der tatsächlichen Rückzahlung"
          (instant.noLaterThan contract && !contract.noLaterThan instant)
      | _, _ => fact proportionSource "Tatsächlicher Rückzahlungszeitpunkt und geschuldeter Termin sind zeitlich festzustellen" .unknown,
      match b.request.timing, d.contractuallyScheduledRepayment.when? with
      | .beforeDeterminedRepayment due .yes, some t =>
        match due.when? with
        | some a => if sameMoment a t then .top
          else fact proportionSource "Derselbe Betrag weist in den Rückzahlungsakten verschiedene vereinbarte Termine auf" .disputed
        | none => fact proportionSource "Übereinstimmung der angegebenen vereinbarten Rückzahlungszeiten" .unknown
      | _, _ => .top])

def AgreedMaturity.perMille (d : AgreedMaturity) (b : RepaymentBasis) : Option Nat := do
  let returned ← b.actual.fulfilledAt.when?
  let due ← d.contractuallyScheduledRepayment.when?
  let afterYear ← (Deadlines.evaluate .statute (.period returned.day .event (.years 1) .other)).firstAfter?
  return if due.noLaterThan ⟨afterYear, 0⟩ && !(⟨afterYear, 0⟩ : Moment).noLaterThan due then 5 else 10

structure ForegoneInterest where
  loan : LoanRef
  forPayment : String
  repaidAt : Observation
  wouldRepayAt : Observation
  lawfulContractInterestCent : Option Nat
  amountForThisLoanPortionAndPeriod : Evidence := .unknown
  deriving Repr

def ForegoneInterest.scope (i : ForegoneInterest) (d : AgreedMaturity) (c : CompensationCase) : Guard :=
  c.loan.credit.context.sameLoan i.loan interestCeilingSource "Hypothetische vertragliche Sollzinsen" (
    if i.forPayment != c.repayment.actual.paymentId then
      fact interestCeilingSource "Hypothetische Sollzinsen für gerade diese Rückzahlung bleiben offen" .unknown
    else .all [
      fact interestCeilingSource "Dies sind die bezeugten Sollzinsen in Eurocent, die für diesen Teil bis zur vereinbarten Rückzahlung angefallen wären"
        i.amountForThisLoanPortionAndPeriod,
      match i.repaidAt.when?, i.wouldRepayAt.when?, c.repayment.actual.fulfilledAt.when?,
          d.contractuallyScheduledRepayment.when? with
      | some a, some b, some r, some expected =>
        if sameMoment a r && sameMoment b expected then .top
        else fact interestCeilingSource "Rechtlich ermittelte Sollzinsen für das exakt beurteilte Zeitintervall fehlen" .unknown
      | _, _, _, _ => fact interestCeilingSource "Die Gegenrechnung braucht dieselben beiden zeitlichen Bezugspunkte" .unknown])

structure CompensationAmount where
  maturity : AgreedMaturity
  remainingInterest : ForegoneInterest
  demandedCent : Nat
  deriving Repr

def CompensationAmount.damagesCeiling (a : CompensationAmount) (c : CompensationCase) : Guard :=
  let assessed := c.loss.scope c.repayment c.loan
  .all [assessed, .check "Ein positiver Betrag in Eurocent ist konkret beziffert" (0 < a.demandedCent),
    if !assessed.established then .top else
      match c.loss.lossCent with
      | some maximum => .check "Bezifferte Entschädigung übersteigt den angemessenen unmittelbar verursachten Schaden nicht"
          (a.demandedCent ≤ maximum)
      | none => fact claimSource "Belegter angemessener Betrag des unmittelbaren Schadens" .unknown]

def CompensationAmount.proportionCeiling (a : CompensationAmount) (c : CompensationCase) : Guard :=
  let sr := proportionSource
  let r := c.repayment.actual.amount
  let assessed := a.maturity.scope c
  .all [assessed, .check "Rückzahlungsbetrag ist in Eurocent beziffert" (r.unit == "EUR-Cent"),
    if !assessed.established then .top else
      match a.maturity.perMille c.repayment with
      | some parts => .check s!"Die Entschädigung von {a.demandedCent} Eurocent übersteigt {parts} Promille des Rückzahlungsbetrags von {r.quantity} Eurocent nicht"
          (a.demandedCent * 1000 ≤ parts * r.quantity)
      | none => fact sr "Kalendarischer Abstand zwischen vorzeitiger und vereinbarter Rückzahlung ist offen" .unknown]

def CompensationAmount.interestCeiling (a : CompensationAmount) (c : CompensationCase) : Guard :=
  let assessed := Guard.all [a.maturity.scope c, a.remainingInterest.scope a.maturity c]
  .all [assessed,
    if !assessed.established then .top else
      match a.remainingInterest.lawfulContractInterestCent with
      | some maximum => .check s!"Bezifferte Entschädigung übersteigt hypothetische Sollzinsen von {maximum} Eurocent nicht"
          (a.demandedCent ≤ maximum)
      | none => fact interestCeilingSource "Rechtlich ermittelte Höhe der hypothetischen Sollzinsen fehlt" .unknown]

def CompensationAmount.allows (a : CompensationAmount) (c : CompensationCase) : Guard := .all [
  c.claimGround, a.damagesCeiling c,
  .any [c.loan.credit.immovable, .all [c.loan.credit.general, a.proportionCeiling c, a.interestCeiling c]]]

private def generalCeilingEvidence (c : CompensationCase) (due : AgreedMaturity) (interest : ForegoneInterest) : Guard :=
  .all [c.claimGround, c.loan.credit.general, c.loss.scope c.repayment c.loan, due.scope c,
    interest.scope due c, .check "Rückzahlungsbetrag ist in Eurocent beziffert" (c.repayment.actual.amount.unit == "EUR-Cent")]

private def exactCentLimit (loss repaid parts remainingInterest : Nat) : Nat :=
  min loss (min (parts * repaid / 1000) remainingInterest)

def maximumForGeneralLoan (c : CompensationCase) (due : AgreedMaturity) (interest : ForegoneInterest) : Option Nat :=
  if (generalCeilingEvidence c due interest).established then
    match c.loss.lossCent, due.perMille c.repayment, interest.lawfulContractInterestCent with
    | some loss, some parts, some remainingInterest =>
      some (exactCentLimit loss c.repayment.actual.amount.quantity parts remainingInterest)
    | _, _, _ => none
  else none

theorem maximumForGeneralLoanCharacterizesEveryPositiveAmount (c : CompensationCase) (due : AgreedMaturity)
    (interest : ForegoneInterest) (maximum demand : Nat) (computed : maximumForGeneralLoan c due interest = some maximum) :
    (CompensationAmount.allows ⟨due, interest, demand⟩ c).Holds true ↔ 0 < demand ∧ demand ≤ maximum := by
  unfold maximumForGeneralLoan at computed
  split at computed
  next checked =>
    simp [generalCeilingEvidence, Guard.all, Guard.established, Guard.check, Bool.and_eq_true] at checked
    rcases checked with ⟨claim, general, lossScope, dueScope, interestScope, currency⟩
    have immovable : c.loan.credit.immovable.established = false := by
      cases h : c.loan.credit.immovable.established with
      | false => rfl
      | true =>
        exact False.elim (ConsumerLoanScope.generalAndImmovableConclusionsCannotBothBeSupported c.loan.credit ⟨general, h⟩)
    cases lossValue : c.loss.lossCent <;> cases rate : due.perMille c.repayment <;>
      cases remaining : interest.lawfulContractInterestCent <;> simp_all only [Option.some.injEq, reduceCtorEq]
    subst maximum
    rw [← Guard.established_iff]
    simp [CompensationAmount.allows, CompensationAmount.damagesCeiling, CompensationAmount.proportionCeiling,
      CompensationAmount.interestCeiling, Guard.all, Guard.any, Guard.established, Guard.check,
      claim, general, lossScope, dueScope, interestScope, currency, immovable, lossValue, rate, remaining,
      exactCentLimit, Nat.le_min, Nat.le_div_iff_mul_le (show 0 < (1000 : Nat) by decide), Nat.pos_iff_ne_zero, and_assoc]
  next notChecked => contradiction

private def branch (id text : String) (c : CompensationCase) (sources : List String) (g : Guard) : Branch String :=
  ⟨"consumer-loan-prepayment-compensation-" ++ id, sources, c.loan.credit.context.subject, text, g,
    if g.established then mark c.repayment.actual.fulfilledAt else none⟩

def claimGroundRule (c : CompensationCase) : Branch String :=
  branch "appropriate-compensation-ground" "Der Anspruchsgrund für eine angemessene Vorfälligkeitsentschädigung ist im konkret geprüften Rückzahlungsvorgang belegt. Gesetzliche Höchstbeträge sind eigenständig zu prüfen."
    c [claimSource] c.claimGround

def fixedAgreedAtConclusionRule (c : CompensationCase) : Branch String :=
  branch "general-loan-interest-was-fixed-at-conclusion" "Für dieses Allgemein-Verbraucherdarlehen wurde der aktuell einschlägige gebundene Sollzinssatz bereits bei Vertragsschluss vereinbart."
    c [conclusionSource] (.all [c.repayment.completed c.loan, c.loan.credit.general,
      c.interest.originalAgreement c.repayment c.loan])

def insuranceExclusionRule (c : CompensationCase) : Branch String :=
  branch "insurance-paid-loan-exclusion"
    "Die konkret vorzeitige Rückzahlung aus der vereinbarungsgemäß zur Sicherung abgeschlossenen Versicherung schließt den Anspruch aus."
    c [noClaimSource, insuranceSource] (.all [c.repayment.completed c.loan, c.insuranceBars])

def informationExclusionRule (c : CompensationCase) : Branch String :=
  branch "inadequate-information-exclusion" "Unzureichende gesetzlich benannte Vertragsangaben schließen den Anspruch auf Vorfälligkeitsentschädigung aus."
    c [noClaimSource, informationSource] (.all [c.repayment.completed c.loan, c.informationBars])

def proportionalCeilingRule (c : CompensationCase) (a : CompensationAmount) : Branch String :=
  branch "percentage-ceiling-is-respected" "Der konkret bezifferte Betrag hält die maßgebliche anteilige Obergrenze für dieses Allgemein-Verbraucherdarlehen ein."
    c [bothCeilingsSource, proportionSource] (.all [
      c.repayment.completed c.loan, c.loan.credit.general, a.proportionCeiling c])

def foregoneInterestCeilingRule (c : CompensationCase) (a : CompensationAmount) : Branch String :=
  branch "interest-ceiling-is-respected" "Der konkret bezifferte Betrag liegt höchstens bei den in der bezeichneten verbleibenden Zeit hypothetisch geschuldeten Sollzinsen."
    c [bothCeilingsSource, interestCeilingSource] (.all [
      c.repayment.completed c.loan, c.loan.credit.general, a.interestCeiling c])

def specificAmountRule (c : CompensationCase) (a : CompensationAmount) : Branch String :=
  let refs := if c.loan.credit.general.established then [claimSource, bothCeilingsSource] else [claimSource]
  branch "specific-compensation-amount" s!"Der konkret überprüfte Entschädigungsbetrag von {a.demandedCent} Eurocent erfüllt die ausgewerteten Voraussetzungen und einschlägigen Höchstgrenzen."
    c refs (a.allows c)

def generalLoanMaximumRule (c : CompensationCase) (due : AgreedMaturity) (interest : ForegoneInterest) : Branch String :=
  let refs := [claimSource, bothCeilingsSource, proportionSource, interestCeilingSource]
  let recorded (value : Option Nat) (description : String) (source : String) : Guard :=
    if value.isSome then .top else fact source description .unknown
  let guard := .all [generalCeilingEvidence c due interest,
    recorded c.loss.lossCent "Bezifferter unmittelbarer Schaden" claimSource,
    recorded (due.perMille c.repayment) "Maßgebliche prozentuale Grenze" proportionSource,
    recorded interest.lawfulContractInterestCent "Bezifferte hypothetische Sollzinsen" interestCeilingSource]
  let label := match maximumForGeneralLoan c due interest with
    | some cents => s!"Die im Modell zulässigen positiven Centbeträge enden bei {cents} Eurocent."
    | none => "Der genaue Höchstbetrag hängt von den bezeichneten Anspruchsvoraussetzungen und den drei bezifferten Grenzen ab."
  branch "maximum-for-general-loan" label c refs guard

namespace Examples

private def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d, 0⟩
private def ev (d : Std.Time.Day.Ordinal) : Observation := .occurred (day d)
private def dueOn (d : Std.Time.Day.Ordinal) : Observation :=
  .occurred ⟨Std.Time.PlainDate.ofYearMonthDayClip 2027 12 d, 0⟩
private def loan : LoanRef := ⟨"Darlehen V-95", "Bank O1", "Nina F1"⟩
private def context : ConsumerLoanScope.Context :=
  ⟨loan, day 2, day 26, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def standard : ConsumerLoanScope.Facts :=
  ⟨context, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩
private def common : LoanCase := ⟨standard, .yes⟩
private def mortgage : LoanCase :=
  { common with credit := { standard with security := .recorded ⟨loan, "Hypothek V-95", .groundLien, .yes⟩ } }
private def paidAmount : LoanObligations.Money := ⟨1000000, "EUR-Cent"⟩
private def request (future : Observation := dueOn 10) (money : LoanObligations.Money := paidAmount) : AdvanceRequest :=
  ⟨loan, "Vorzeitige Rückzahlung V-95/A", loan.borrower, ev 10, ⟨money, .part "Darlehensteil A" .yes⟩,
    .beforeDeterminedRepayment future .yes, .yes⟩
private def actual (money : LoanObligations.Money := paidAmount) : ActualPrepayment :=
  ⟨loan, (request).action, "Zahlung V-95/Beleg K", loan.borrower, loan.lender, ev 10, money, .yes⟩
private def fixed : ConsumerLoanPrepayment.FixedRatePeriod :=
  ⟨loan, "Konkreter Festzins V-95/1", day 2, day 24, ev 2, .yes, .yes⟩
private def justified : ConsumerLoanPrepayment.LegitimateInterest :=
  ⟨loan, (request).action, "Berechtigtes Interesse an konkreter Teilerfüllung", .yes⟩
private def repay (future : Observation := dueOn 10) (money : LoanObligations.Money := paidAmount) : RepaymentBasis :=
  .under500 ⟨request future money, .fixedPeriod fixed, .recorded justified⟩ (actual money)
private def interest : InterestOwed := ⟨loan, (actual).paymentId, .fixedPeriod fixed, .yes⟩
private def originalInfo : ContractInformation :=
  ⟨loan, "Rechtlich maßgebliche Darlehensurkunde V-95", .yes, .yes, .yes, .yes⟩
private def loss : LossAssessment := ⟨loan, (actual).paymentId, some 15000, .yes, .yes⟩
private def base : CompensationCase := ⟨common, repay, interest, loss, .absent .yes, .recorded originalInfo, .yes⟩
private def insurer : InsuranceRepayment := ⟨loan, (actual).paymentId, "Sicherungspolice H-95", .yes, .yes⟩
private def ceiling (due : Observation := dueOn 10) (interestCent : Nat := 8000) : CompensationAmount :=
  ⟨⟨loan, (actual).paymentId, due, .yes⟩, ⟨loan, (actual).paymentId, ev 10, due, some interestCent, .yes⟩, 5000⟩
private def lateRate : InterestOwed :=
  { interest with binding := .fixedPeriod { fixed with starts := day 3, agreedAt := ev 3 } }
private def later : CompensationCase :=
  { base with
    repayment := .under500 ⟨request, lateRate.binding, .recorded justified⟩ actual
    interest := lateRate }
private def unpaid : CompensationCase :=
  { base with repayment := .under500 ⟨request, .fixedPeriod fixed, .recorded justified⟩ { actual with fulfilledAt := .absent } }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem actualRepaymentCausalLossAndOriginalRateHaveSeparateRequirements :
    (claimGroundRule base).eventAt = (day 10).tick? ∧
    (fixedAgreedAtConclusionRule base).supported = true ∧
    (fixedAgreedAtConclusionRule later).guard.established false = true ∧
    (claimGroundRule later).guard.established false = true ∧
    (claimGroundRule { later with loan := mortgage }).supported = true ∧
    isOpen (claimGroundRule { base with interest := lateRate }) = true ∧
    (claimGroundRule { base with interest := { interest with interestWasActuallyOwedAtRepayment := .no } }).guard.established false = true ∧
    (claimGroundRule { base with loss := { loss with directlyCausedByThisRepayment := .no } }).guard.established false = true ∧
    (claimGroundRule { base with notExcludedUnder504OneSentenceTwo := .no }).guard.established false = true ∧
    (claimGroundRule unpaid).guard.established false = true ∧
    isOpen (claimGroundRule { base with loss := { loss with amountIsLegallyAnAppropriateCompensation := .unknown } }) = true := by decide

theorem eitherSpecificStatutoryExclusionSuffices :
    (insuranceExclusionRule { base with insurance := .recorded insurer }).supported = true ∧
    (claimGroundRule { base with insurance := .recorded insurer }).guard.established false = true ∧
    (insuranceExclusionRule { base with
      insurance := .recorded { insurer with policyWasConcludedAsAgreedToSecureRepayment := .no } }).guard.established false = true ∧
    (informationExclusionRule { base with
      information := .recorded { originalInfo with aboutBorrowerTerminationRightSufficient := .no } }).supported = true ∧
    (informationExclusionRule { base with
      information := .recorded { originalInfo with aboutDurationSufficient := .no } }).supported = true ∧
    (informationExclusionRule { base with
      information := .recorded { originalInfo with aboutCompensationCalculationSufficient := .no } }).supported = true ∧
    isOpen (claimGroundRule { base with insurance := .unknown }) = true ∧
    (claimGroundRule { base with
      information := .recorded { originalInfo with aboutDurationSufficient := .no, aboutBorrowerTerminationRightSufficient := .unknown } }).guard.established false = true := by decide

theorem exactCalendarYearAndBothCentCeilingsBindTheClaim :
    ((ceiling).maturity.perMille base.repayment) = some 5 ∧
    ((ceiling (dueOn 11)).maturity.perMille (repay (dueOn 11))) = some 10 ∧
    (specificAmountRule base (ceiling)).supported = true ∧
    (specificAmountRule base { (ceiling) with demandedCent := 5001 }).guard.established false = true ∧
    (specificAmountRule { base with repayment := repay (dueOn 11) }
      { ceiling (dueOn 11) 12000 with demandedCent := 10000 }).supported = true ∧
    (specificAmountRule { base with repayment := repay (dueOn 11) }
      { ceiling (dueOn 11) 12000 with demandedCent := 10001 }).guard.established false = true ∧
    (specificAmountRule base (ceiling (dueOn 10) 4500)).guard.established false = true ∧
    (specificAmountRule base { ceiling (dueOn 10) 4500 with demandedCent := 4500 }).supported = true ∧
    isOpen (specificAmountRule base (ceiling (dueOn 11))) = true ∧
    isOpen (specificAmountRule base { (ceiling (dueOn 10) 4500) with
      remainingInterest := { (ceiling (dueOn 10) 4500).remainingInterest with wouldRepayAt := dueOn 11 } }) = true ∧
    (specificAmountRule { base with loan := mortgage }
      { (ceiling) with demandedCent := 10000 }).supported = true := by decide

private def fractionalLimitCase : CompensationCase := {base with repayment := repay (dueOn 10) ⟨34500,"EUR-Cent"⟩}
private def openInterest : ForegoneInterest := {(ceiling).remainingInterest with lawfulContractInterestCent := none}

theorem aFractionalCentLimitAndMissingInterestReceiveDifferentResults :
    maximumForGeneralLoan fractionalLimitCase (ceiling).maturity (ceiling).remainingInterest = some 172 ∧
    (generalLoanMaximumRule fractionalLimitCase (ceiling).maturity (ceiling).remainingInterest).supported ∧
    maximumForGeneralLoan fractionalLimitCase (ceiling).maturity openInterest = none ∧
    isOpen (generalLoanMaximumRule fractionalLimitCase (ceiling).maturity openInterest) := by decide

private def demo (id text : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"VE-" ++ id, text, findings, context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-prepayment-compensation"
  title := "Vorfälligkeitsentschädigung und Höchstgrenzen (§ 502 BGB)"
  cases := [
    demo "URSPRUENGLICHER-FESTZINS-UND-UNMITTELBARER-SCHADEN" "Die vorzeitige Rückzahlung ist tatsächlich bewirkt. Der bei Vertragsabschluss vereinbarte gebundene Sollzins ist zum Zahlungszeitpunkt noch geschuldet. Die angemessene Bemessung des unmittelbaren Schadens ist belegt."
      [claimGroundRule base, fixedAgreedAtConclusionRule base, specificAmountRule base (ceiling)],
    demo "EINVERNEHMLICH-SPAETER-VEREINBARTER-FESTZINS" "Das Allgemein-Verbraucherdarlehen wurde schon vor der Festzinsvereinbarung abgeschlossen. Erst anschließend wurde der bei Zahlung aktuell geschuldete Festzins vereinbart."
      [fixedAgreedAtConclusionRule later, claimGroundRule later],
    demo "IMMOBILIAR-FESTZINS-SPAETER-VEREINBART" "Das Immobiliar-Verbraucherdarlehen trägt bei Rückzahlung den bezeugten später vereinbarten Festzins. Die besondere Grenze für Allgemein-Verbraucherdarlehen wird getrennt geprüft."
      [fixedAgreedAtConclusionRule { later with loan := mortgage }, claimGroundRule { later with loan := mortgage },
        specificAmountRule { later with loan := mortgage } { (ceiling) with demandedCent := 10000 }],
    demo "ABWEICHENDE-BINDUNGSAKTEN-STREITIG" "Für dasselbe vorzeitig erfüllte Darlehen werden unterschiedliche Sollzinsbindungszeiten und Vereinbarungsdaten bezeugt."
      [claimGroundRule { base with interest := lateRate }],
    demo "KEIN-SCHADEN-AUS-GERADE-DIESER-RUECKZAHLUNG" "Ein bezifferter Schaden steht fest. Seine Ursache ist nachweislich ein anderer Vorgang."
      [claimGroundRule { base with loss := { loss with directlyCausedByThisRepayment := .no } }],
    demo "ANGEMESSENHEIT-DER-ENTSCHAEDIGUNG-OFFEN" "Die Rückzahlung und der unmittelbare Schaden sind belegt. Die angemessene rechtliche Bemessung des Schadensausgleichs ist noch zu bestimmen."
      [claimGroundRule { base with loss := { loss with amountIsLegallyAnAppropriateCompensation := .unknown } }],
    demo "ZUGESAGTE-ZAHLUNG-NOCH-NICHT-BEWIRKT" "Die vorzeitige Rückzahlung wurde erwogen. Die konkrete tatsächliche Zahlung ist ausdrücklich verneint."
      [claimGroundRule unpaid],
    demo "VEREINBARTE-VERSICHERUNG-BEWIRKT-RUECKZAHLUNG" "Der bezeichnete Teilbetrag wurde aus den Mitteln der vereinbarungsgemäß zur Sicherung abgeschlossenen Versicherung zurückgezahlt."
      [insuranceExclusionRule { base with insurance := .recorded insurer }, claimGroundRule { base with insurance := .recorded insurer }],
    let c := { base with insurance := .recorded { insurer with policyWasConcludedAsAgreedToSecureRepayment := .no } }
    demo "VERSICHERUNG-OHNE-ENTSPRECHENDE-SICHERUNGSABREDE" "Die Versicherungszahlung ist belegt. Ein vereinbarungsgemäßer Abschluss zur Sicherung der Darlehensrückzahlung ist ausdrücklich widerlegt."
      [insuranceExclusionRule c, claimGroundRule c],
    let c := { base with information := .recorded { originalInfo with aboutDurationSufficient := .no } }
    demo "UNZUREICHENDE-ANGABE-ZUR-LAUFZEIT" "Die Angaben zur Laufzeit in der bezeugten Vertragsurkunde sind rechtlich unzureichend."
      [informationExclusionRule c, claimGroundRule c],
    let c := { base with information := .recorded { originalInfo with aboutBorrowerTerminationRightSufficient := .no } }
    demo "UNZUREICHENDE-ANGABE-ZUM-KUENDIGUNGSRECHT" "Die Angaben zum Kündigungsrecht des Darlehensnehmers in der bezeugten Vertragsurkunde sind rechtlich unzureichend."
      [informationExclusionRule c, claimGroundRule c],
    let c := { base with information := .recorded { originalInfo with aboutCompensationCalculationSufficient := .no } }
    demo "UNZUREICHENDE-ANGABE-ZUR-BERECHNUNG" "Die Angaben zur Berechnung der Vorfälligkeitsentschädigung in der bezeugten Vertragsurkunde sind rechtlich unzureichend."
      [informationExclusionRule c, claimGroundRule c],
    demo "VERSICHERUNG-AKTE-OFFEN" "Ob die Rückzahlung aus Mitteln einer vereinbarungsgemäß zur Sicherung abgeschlossenen Versicherung bewirkt wurde, bleibt offen."
      [insuranceExclusionRule { base with insurance := .unknown }, claimGroundRule { base with insurance := .unknown }],
    demo "GENAU-EIN-KALENDERJAHR-HALBPROZENT" "Zwischen tatsächlicher Rückzahlung und vereinbartem Termin liegt genau ein Kalenderjahr. Beide gesetzlichen Grenzen und die Schadenshöhe sind belegt."
      [proportionalCeilingRule base (ceiling), foregoneInterestCeilingRule base (ceiling),
        specificAmountRule base (ceiling), specificAmountRule base { (ceiling) with demandedCent := 5001 }],
    demo "GENAUER-HOECHSTBETRAG-BEI-HALBEM-CENT" "Aus 345 Euro Rückzahlung bei genau einem Jahr ergibt sich rechnerisch eine Grenze von 172,5 Cent. Die anderen Teilgrenzen sind höher. Der größte ganze Centbetrag ist 172."
      [generalLoanMaximumRule fractionalLimitCase (ceiling).maturity (ceiling).remainingInterest,
        specificAmountRule fractionalLimitCase {(ceiling) with demandedCent := 172},
        specificAmountRule fractionalLimitCase {(ceiling) with demandedCent := 173}],
    demo "HOECHSTBETRAG-BEI-OFFENEN-SOLLZINSEN" "Die Prozentgrenze ist bezifferbar. Die Höhe der hypothetischen Sollzinsen bleibt offen. Damit bleibt auch der exakte Höchstbetrag offen."
      [generalLoanMaximumRule fractionalLimitCase (ceiling).maturity openInterest],
    let c := { base with repayment := repay (dueOn 11) }
    demo "EIN-JAHR-UND-EIN-TAG-EINPROZENT" "Die vereinbarte Rückzahlungszeit liegt ein Jahr und einen weiteren Kalendertag nach der tatsächlichen Rückzahlung. Hypothetische Zinsen überschreiten den anteiligen Höchstbetrag."
      [proportionalCeilingRule c { ceiling (dueOn 11) 12000 with demandedCent := 10000 },
        specificAmountRule c { ceiling (dueOn 11) 12000 with demandedCent := 10000 },
        specificAmountRule c { ceiling (dueOn 11) 12000 with demandedCent := 10001 }],
    demo "SOLLZINSEN-SETZEN-ENGERE-GRENZE" "Die während der Restlaufzeit hypothetisch geschuldeten Sollzinsen betragen weniger als die prozentuale Obergrenze."
      [proportionalCeilingRule base (ceiling (dueOn 10) 4500), foregoneInterestCeilingRule base (ceiling (dueOn 10) 4500),
        specificAmountRule base { ceiling (dueOn 10) 4500 with demandedCent := 4500 }, specificAmountRule base (ceiling (dueOn 10) 4500)],
    demo "ABWEICHENDER-VERTRAGSTERMIN-STREITIG" "Für denselben vorzeitig erfüllten Betrag nennen beide als passend bezeichneten Akten verschiedene ursprünglich vereinbarte Termine."
      [proportionalCeilingRule base (ceiling (dueOn 11)), foregoneInterestCeilingRule base (ceiling (dueOn 11)),
        specificAmountRule base (ceiling (dueOn 11))],
    demo "UEBERZIEHUNGSMOEGLICHKEIT-AUSSCHLUSS" "Die konkret beurteilte Überziehungsmöglichkeit unterfällt dem eigenständigen Ausschluss von § 504 Abs. 1 Satz 2."
      [claimGroundRule { base with notExcludedUnder504OneSentenceTwo := .no }]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerLoanPrepaymentCompensation
