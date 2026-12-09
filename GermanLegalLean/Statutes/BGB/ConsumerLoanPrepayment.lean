import GermanLegalLean.Statutes.BGB.ConsumerLoanPrecontractInformation
import GermanLegalLean.Statutes.BGB.LoanOrdinaryTermination

namespace GermanLegalLean.BGB.ConsumerLoanPrepayment

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanPrecontractInformation (observedConclusion)
open ConsumerLoanScope (Facts Assessment)
open LoanObligations (LoanRef Money)
open LoanOrdinaryTermination (TerminationExtent)

abbrev terminationSource := "bgb.500.1.1.borrower-may-terminate-indefinite-general-loan"
abbrev noticeCapSource := "bgb.500.1.2.contractual-notice-longer-than-one-month-invalid"
abbrev advanceSource := "bgb.500.2.1.borrower-may-prepay-whole-or-part"
abbrev bindingSource := "bgb.500.2.2.fixed-rate-mortgage-requires-legitimate-interest"
abbrev competitionSource := "bgb.500.2.3.section-490-two-not-applicable"

private def fact (sr label : String) (e : Evidence) : Guard := .fact label e [sr]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?

private def atOrAfter (later earlier : Observation) (sr label : String) : Guard :=
  match later.when?, earlier.when? with
  | some l, some e => .check label (e.noLaterThan l)
  | _, _ => fact sr label .unknown

private def equalMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

structure LoanCase where
  credit : Facts
  notExcludedUnder505Four : Evidence := .unknown
  deriving Repr

def LoanCase.scope (c : LoanCase) (atTime : Observation) (sr : String) : Guard := .all [
  c.credit.context.formed, c.credit.anyConsumerLoan, .deny c.credit.preferentialImmovable,
  fact sr "Das konkret betroffene Darlehen wird durch § 505 Abs. 4 nicht vom Anwendungsbereich dieser Folge ausgenommen"
    c.notExcludedUnder505Four,
  atTime.seen c.credit.context.asOf "Der bezeichnete Vorgang liegt bis zum Bewertungszeitpunkt vor" [sr],
  atOrAfter atTime (observedConclusion c.credit.context) sr "Geprüfter Vorgang liegt beim oder nach dem zugeordneten Darlehensabschluss"]

inductive AgreedNoticeLength where
  | atMostOneMonth | exceedsOneMonth | unknown | disputed
  deriving Repr

structure BorrowerNoticeAgreement where
  loan : LoanRef
  clause : String
  bindsThisBorrowersTermination : Evidence := .unknown
  classifiedLength : AgreedNoticeLength := .unknown
  effectiveApartFromTheStatutoryLimit : Evidence := .unknown
  deriving Repr

def BorrowerNoticeAgreement.concerns (a : BorrowerNoticeAgreement) (c : LoanCase) : Guard :=
  c.credit.context.sameLoan a.loan noticeCapSource "Kündigungsfristvereinbarung" (.all [
    .check "Konkrete Fristvereinbarung zu einer Kündigung des Darlehensnehmers ist bezeichnet" !a.clause.isEmpty,
    fact noticeCapSource "Die bezeugte Fristvereinbarung betrifft dieses Kündigungsrecht des Darlehensnehmers"
      a.bindsThisBorrowersTermination])

def BorrowerNoticeAgreement.exceeds (a : BorrowerNoticeAgreement) (c : LoanCase) : Guard := .all [
  a.concerns c,
  fact noticeCapSource "Die konkret vereinbarte Kündigungsfrist überschreitet rechtlich einen Kalendermonat"
    (match a.classifiedLength with
     | .atMostOneMonth => .no | .exceedsOneMonth => .yes | .unknown => .unknown | .disputed => .disputed)]

structure IndefiniteTermination where
  loan : LoanRef
  assessmentAt : Observation
  noTimeForRepaymentDetermined : Evidence := .unknown
  arrangement : Assessment BorrowerNoticeAgreement := .unknown
  otherRequirementsForImmediateTerminationMet : Evidence := .unknown
  deriving Repr

def IndefiniteTermination.scope (t : IndefiniteTermination) (c : LoanCase) (sr : String) : Guard :=
  c.credit.context.sameLoan t.loan sr "Ordentliche Kündigung des Darlehensnehmers" (.all [
    c.scope t.assessmentAt sr, c.credit.general,
    fact sr "Im bezeichneten Allgemeinen-Verbraucherdarlehen ist eine Zeit für die Rückzahlung rechtlich nicht bestimmt"
      t.noTimeForRepaymentDetermined])

def IndefiniteTermination.noEffectivePeriod (t : IndefiniteTermination) (c : LoanCase) : Guard :=
  match t.arrangement with
  | .absent complete => fact terminationSource "Die Regelungsakte zur Kündigungsfrist ist vollständig und enthält keine Fristvereinbarung"
      (match complete with | .yes => .yes | .disputed => .disputed | _ => .unknown)
  | .recorded a => .all [a.concerns c, .any [a.exceeds c,
      .deny (fact noticeCapSource "Die zugeordnete Fristvereinbarung ist abgesehen von der gesetzlichen Monatsgrenze rechtlich wirksam"
        a.effectiveApartFromTheStatutoryLimit)]]
  | .unknown => fact terminationSource "Ob im konkreten Vertrag eine wirksame Kündigungsfrist zu beachten ist, bleibt offen" .unknown
  | .disputed => fact terminationSource "Belege zur Kündigungsfrist sind streitig" .disputed

def IndefiniteTermination.permitsWithoutNoticePeriod (t : IndefiniteTermination) (c : LoanCase)
    (extent : TerminationExtent) : Guard := .all [
  t.scope c terminationSource, extent.scope terminationSource, t.noEffectivePeriod c,
  fact terminationSource "Der Darlehensvertrag und die sonstigen Voraussetzungen des geprüften fristlosen Kündigungswegs bleiben beachtlich"
    t.otherRequirementsForImmediateTerminationMet]

structure RepaymentExtent where
  amount : Money
  part : TerminationExtent
  deriving Repr

def RepaymentExtent.scope (e : RepaymentExtent) : Guard := .all [
  .check "Positiver Betrag und zugeordnete Währung der Rückzahlung sind bestimmt" e.amount.specified,
  match e.part with
  | .all checked => fact advanceSource "Dieser Betrag erfüllt die beurteilten Darlehensverbindlichkeiten insgesamt" checked
  | .part description checked => .all [
      .check "Der rechtlich entscheidende Teil der Darlehensverbindlichkeiten ist bezeichnet" !description.isEmpty,
      fact advanceSource "Der Betrag betrifft genau diesen Teil der Darlehensverbindlichkeiten" checked]
  | .unknown => fact advanceSource "Umfang der vollständigen oder teilweisen Rückzahlung ist offen" .unknown
  | .disputed => fact advanceSource "Umfang der vorzeitigen Rückzahlung ist streitig" .disputed]

inductive RepaymentTiming where
  | beforeDeterminedRepayment (due : Observation) (governsThisDebt : Evidence)
  | noCertainRepaymentTime (legallyEarlyForOutstandingDebt : Evidence)
  | unknown | disputed
  deriving Repr

def RepaymentTiming.early (h : RepaymentTiming) (atTime : Observation) : Guard :=
  let sr := advanceSource
  match h with
  | .beforeDeterminedRepayment due governs => .all [
      fact sr "Die belegte Rückzahlungszeit gilt rechtlich für genau diesen Verbindlichkeitsumfang" governs,
      match atTime.when?, due.when? with
      | some paid, some dueAt =>
        if governs == .yes then .check "Vorgesehene Rückzahlung liegt strikt vor der vereinbarten Rückzahlungszeit"
          (paid.noLaterThan dueAt && !dueAt.noLaterThan paid)
        else .top
      | _, _ => fact sr "Zeitpunkt der geprüften und der vereinbarten Rückzahlung muss bestimmbar sein" .unknown]
  | .noCertainRepaymentTime early => fact sr "Bei unbestimmter Rückzahlungszeit ist dies rechtlich eine vorzeitige Erfüllung dieses noch offenen Betrags" early
  | .unknown => fact sr "Rechtliche Einordnung als vorzeitige Rückzahlung" .unknown
  | .disputed => fact sr "Rechtliche Einordnung als vorzeitige Rückzahlung ist streitig" .disputed

structure AdvanceRequest where
  loan : LoanRef
  action : String
  borrower : String
  assessmentAt : Observation
  extent : RepaymentExtent
  timing : RepaymentTiming
  underlyingDebtEstablished : Evidence := .unknown
  deriving Repr

def AdvanceRequest.scope (r : AdvanceRequest) (c : LoanCase) : Guard :=
  c.credit.context.sameLoan r.loan advanceSource "Vorzeitige Darlehenserfüllung" (.all [
    c.scope r.assessmentAt advanceSource,
    .check "Anliegen und betroffener Darlehensnehmer sind konkret bezeichnet"
      (!r.action.isEmpty && r.borrower == c.credit.context.reference.borrower),
    fact advanceSource "Der konkret beurteilte Darlehensbetrag wird für diesen Vorgang rechtlich geschuldet"
      r.underlyingDebtEstablished,
    r.extent.scope, r.timing.early r.assessmentAt])

structure FixedRatePeriod where
  loan : LoanRef
  binding : String
  starts : Moment
  firstUnbound : Moment
  agreedAt : Observation
  legallyFixedForThisLoan : Evidence := .unknown
  exhaustiveAtAssessment : Evidence := .unknown
  deriving Repr

def FixedRatePeriod.fixedAt (b : FixedRatePeriod) (c : LoanCase) (r : AdvanceRequest) : Guard :=
  let src := bindingSource
  let elsewhere := fact src "Gebundener Satz ist zum beurteilten Zeitpunkt im vollständig abgeglichenen Zeitabschnitt belegt"
    (match b.exhaustiveAtAssessment with | .yes => .no | .disputed => .disputed | _ => .unknown)
  c.credit.context.sameLoan b.loan src "Sollzinsbindungsakte"
    (match r.assessmentAt.when? with
     | some atTime =>
        if b.binding.isEmpty then fact src "Der konkret bezeichnete Sollzinsbindungsabschnitt ist offen" .unknown
        else if b.firstUnbound.noLaterThan b.starts then
          fact src "Beginn und Ende der Zinsbindungsakte widersprechen einander" .disputed
        else if !(b.starts.noLaterThan atTime) || b.firstUnbound.noLaterThan atTime then elsewhere
        else match b.agreedAt with
          | .occurred agreed =>
            if !agreed.noLaterThan atTime || b.legallyFixedForThisLoan == .no then elsewhere
            else .all [b.agreedAt.seen c.credit.context.asOf "Vereinbarung der konkret beurteilten Sollzinsbindung" [src],
              fact src "Der Sollzinssatz ist für diesen Darlehensumfang in diesem Zeitraum nach § 489 Abs. 5 gebunden"
                b.legallyFixedForThisLoan]
          | .absent => elsewhere
          | .unknown => fact src "Rechtlich zugeordnete Vereinbarung dieses Sollzinsbindungszeitraums ist offen" .unknown
          | .disputed => fact src "Vereinbarung dieses Sollzinsbindungszeitraums ist streitig" .disputed
     | none => fact src "Rechtlich maßgeblicher Rückzahlungszeitpunkt zur Sollzinsbindung" .unknown)

inductive BindingReview where
  | fixedPeriod (period : FixedRatePeriod)
  | verifiedNoBinding (loan : LoanRef) (atTime : Moment) (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def BindingReview.fixedAt (b : BindingReview) (c : LoanCase) (r : AdvanceRequest) : Guard :=
  let sr := bindingSource
  match b with
  | .fixedPeriod period => period.fixedAt c r
  | .verifiedNoBinding loan whenChecked established =>
    c.credit.context.sameLoan loan sr "Zeitbezogene bezeugte Sollzinsbindung" (
      match r.assessmentAt.when? with
      | some atTime =>
        if equalMoment atTime whenChecked then
          fact sr "Gebundener Sollzinssatz besteht am konkret beurteilten Zeitpunkt"
            (match established with | .yes => .no | .disputed => .disputed | _ => .unknown)
        else fact sr "Sollzinsbindung bleibt am genau beurteilten Zeitpunkt offen" .unknown
      | none => fact sr "Rechtlich maßgeblicher Rückzahlungszeitpunkt zur Sollzinsbindung" .unknown)
  | .unknown => fact sr "Sollzinsbindung für Rückzahlung zu diesem Zeitpunkt ist ungeklärt" .unknown
  | .disputed => fact sr "Sollzinsbindung für Rückzahlung zu diesem Zeitpunkt ist streitig" .disputed

structure LegitimateInterest where
  loan : LoanRef
  advance : String
  subject : String
  legallyJustifiesThisEarlyPayment : Evidence := .unknown
  deriving Repr

def LegitimateInterest.permits (i : LegitimateInterest) (c : LoanCase) (r : AdvanceRequest) : Guard :=
  c.credit.context.sameLoan i.loan bindingSource "Berechtigtes Interesse" (
    if i.advance != r.action then fact bindingSource "Berechtigtes Interesse an dieser konkreten vorzeitigen Rückzahlung" .unknown
    else .all [
      .check "Das konkret geprüfte Interesse des Darlehensnehmers ist bezeichnet" !i.subject.isEmpty,
      fact bindingSource "Für genau diese vorzeitige Rückzahlung besteht rechtlich ein berechtigtes Interesse"
        i.legallyJustifiesThisEarlyPayment])

structure PrepaymentReview where
  request : AdvanceRequest
  binding : BindingReview := .unknown
  interest : Assessment LegitimateInterest := .unknown
  deriving Repr

def PrepaymentReview.restricted (p : PrepaymentReview) (c : LoanCase) : Guard := .all [
  p.request.scope c, c.credit.immovable, p.binding.fixedAt c p.request]

def PrepaymentReview.hasInterest (p : PrepaymentReview) (c : LoanCase) : Guard :=
  p.interest.guard bindingSource "Berechtigtes Interesse für die konkret vorzeitige Rückzahlung"
    (·.permits c p.request)

def PrepaymentReview.permission (p : PrepaymentReview) (c : LoanCase) : Guard :=
  let branch := .any [c.credit.general,
    .all [c.credit.immovable, .any [.deny (p.binding.fixedAt c p.request), p.hasInterest c]]]
  .all [p.request.scope c, branch]

structure ActualPrepayment where
  loan : LoanRef
  action : String
  paymentId : String
  fromBorrower : String
  toLender : String
  fulfilledAt : Observation
  amount : Money
  actuallyDischargedIdentifiedDebt : Evidence := .unknown
  deriving Repr

def ActualPrepayment.matches (a : ActualPrepayment) (c : LoanCase) (r : AdvanceRequest) : Guard :=
  c.credit.context.sameLoan a.loan advanceSource "Tatsächlich erbrachte Rückzahlung" (.all [
    .check "Tatsächliche Zahlung betrifft genau denselben Rückzahlungsvorgang und dessen Darlehensparteien"
      (a.action == r.action && !a.paymentId.isEmpty && a.fromBorrower == r.borrower &&
        a.toLender == c.credit.context.reference.lender),
    .check "Der Betrag dieser tatsächlich erfolgten Rückzahlung stimmt mit dem beurteilten Umfang und der Währung überein"
      (a.amount == r.extent.amount),
    a.fulfilledAt.seen c.credit.context.asOf "Tatsächliche Erfüllung des zugeordneten Rückzahlungsvorgangs" [advanceSource],
    match a.fulfilledAt.when?, r.assessmentAt.when? with
    | some performance, some assessed => .check "Tatsächliche Erfüllung liegt am beurteilten Rückzahlungszeitpunkt"
        (equalMoment performance assessed)
    | _, _ => fact advanceSource "Zuordnung der Zahlung zur maßgeblichen Rückzahlungszeit" .unknown,
    fact advanceSource "Die Zahlung hat gerade die konkret beurteilte Darlehensverbindlichkeit rechtlich erfüllt"
      a.actuallyDischargedIdentifiedDebt])

def ActualPrepayment.underSection500 (a : ActualPrepayment) (c : LoanCase) (p : PrepaymentReview) : Guard :=
  .all [p.permission c, a.matches c p.request]

private def branch (id text : String) (c : LoanCase) (refs : List String) (guard : Guard)
    (t : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-prepayment-" ++ id, refs, c.credit.context.subject, text, guard, if guard.established then t else none⟩

def excessNoticeInvalidRule (c : LoanCase) (t : IndefiniteTermination) : Branch String :=
  branch "excess-borrower-notice-invalid" "Die konkret vereinbarte Kündigungsfrist von mehr als einem Monat ist nach § 500 Abs. 1 Satz 2 unwirksam."
    c [noticeCapSource] (.all [t.scope c noticeCapSource,
      t.arrangement.guard noticeCapSource "Konkret bezeugte Kündigungsfristvereinbarung" (·.exceeds c)]) (mark t.assessmentAt)

def terminationWithoutNoticeRule (c : LoanCase) (t : IndefiniteTermination) (extent : TerminationExtent) : Branch String :=
  branch "terminate-whole-or-part-without-notice-period"
    "Der Darlehensnehmer darf das Allgemein-Verbraucherdarlehen im angegebenen Umfang nach § 500 Abs. 1 ohne Kündigungsfrist kündigen."
    c [terminationSource] (t.permitsWithoutNoticePeriod c extent) (mark t.assessmentAt)

def prepaymentRightRule (c : LoanCase) (p : PrepaymentReview) : Branch String :=
  branch "entitled-to-prepay-identified-debt" "Der Darlehensnehmer darf den konkret bezeichneten Betrag zum beurteilten Zeitpunkt vorzeitig erfüllen."
    c [advanceSource] (p.permission c) (mark p.request.assessmentAt)

def mortgageRestrictionRule (c : LoanCase) (p : PrepaymentReview) : Branch String :=
  branch "legitimate-interest-required" "Für die vorzeitige Erfüllung in der bereits vereinbarten Sollzinsbindung dieses Immobiliar-Verbraucherdarlehens ist ein berechtigtes Interesse erforderlich."
    c [bindingSource] (p.restricted c) (mark p.request.assessmentAt)

def mortgageInterestRule (c : LoanCase) (p : PrepaymentReview) : Branch String :=
  branch "legitimate-interest-in-fixed-rate-period" "Das konkret bezeugte berechtigte Interesse erfüllt die besondere Voraussetzung für vorzeitige Rückzahlung innerhalb der Sollzinsbindung."
    c [bindingSource] (.all [p.restricted c, p.hasInterest c]) (mark p.request.assessmentAt)

def earlyTerminationDisplacedRule (c : LoanCase) (p : PrepaymentReview) : Branch String :=
  branch "section-490-two-does-not-apply" "Weil die Voraussetzungen der vorzeitigen Rückzahlung für diesen Darlehensumfang vorliegen, findet § 490 Abs. 2 darauf keine Anwendung."
    c [competitionSource] (p.permission c) (mark p.request.assessmentAt)

def paymentPerformedRule (c : LoanCase) (p : PrepaymentReview) (a : ActualPrepayment) : Branch String :=
  branch "prepayment-has-been-performed" "Der bezeugte Betrag wurde für genau diese Darlehensverbindlichkeit tatsächlich im zulässigen Umfang vorzeitig erfüllt."
    c [advanceSource] (a.underSection500 c p) (mark a.fulfilledAt)

namespace Examples

private def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d, 0⟩
private def ev (d : Std.Time.Day.Ordinal) : Observation := .occurred (day d)
private def oldClose : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 11 19, 0⟩
private def reference : LoanRef := ⟨"Darlehen V-38", "Kreditbank N", "Anton V"⟩
private def context : ConsumerLoanScope.Context :=
  ⟨reference, day 2, day 23, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def common : Facts :=
  ⟨context, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩
private def ordinary : LoanCase := ⟨common, .yes⟩
private def mortgage : LoanCase :=
  { ordinary with credit := { common with
    security := .recorded ⟨reference, "Grundschuld G38", .groundLien, .yes⟩ } }
private def old : LoanCase := { ordinary with credit := { common with context := { context with atTime := oldClose } } }
private def excluded : LoanCase := { ordinary with notExcludedUnder505Four := .no }
private def indefinite : IndefiniteTermination := ⟨reference, ev 10, .yes, .absent .yes, .yes⟩
private def notice : BorrowerNoticeAgreement := ⟨reference, "Fristvereinbarung M9", .yes, .exceedsOneMonth, .yes⟩
private def exactMonth : BorrowerNoticeAgreement := { notice with classifiedLength := .atMostOneMonth }
private def whole : TerminationExtent := .all .yes
private def portion : TerminationExtent := .part "Identifizierter Teil des Darlehens A1" .yes
private def advance : AdvanceRequest :=
  ⟨reference, "Vorauszahlung R11", reference.borrower, ev 10, ⟨⟨200000, "EUR-Cent"⟩, portion⟩,
    .beforeDeterminedRepayment (ev 18) .yes, .yes⟩
private def fixed : FixedRatePeriod := ⟨reference, "Bindungsperiode B10", day 2, day 14, ev 2, .yes, .yes⟩
private def fixedReview : PrepaymentReview := ⟨advance, .fixedPeriod fixed, .absent .yes⟩
private def interest : LegitimateInterest := ⟨reference, advance.action, "Konkret geprüfte anderweitige Verwertung", .yes⟩
private def supportedMortgage : PrepaymentReview := { fixedReview with interest := .recorded interest }
private def paid : ActualPrepayment :=
  ⟨reference, advance.action, "Zahlungsbeleg P11", reference.borrower, reference.lender, ev 10, advance.extent.amount, .yes⟩
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 8400000

theorem statutoryTerminationDefaultAndConcreteNoticeAgreementAreDistinct :
    (terminationWithoutNoticeRule ordinary indefinite whole).supported = true ∧
    (terminationWithoutNoticeRule ordinary indefinite portion).supported = true ∧
    (excessNoticeInvalidRule ordinary { indefinite with arrangement := .recorded notice }).supported = true ∧
    (terminationWithoutNoticeRule ordinary { indefinite with arrangement := .recorded notice } portion).supported = true ∧
    (excessNoticeInvalidRule ordinary { indefinite with arrangement := .recorded exactMonth }).guard.established false = true ∧
    (terminationWithoutNoticeRule ordinary { indefinite with arrangement := .recorded exactMonth } whole).guard.established false = true ∧
    isOpen (terminationWithoutNoticeRule ordinary { indefinite with
      arrangement := .recorded { exactMonth with effectiveApartFromTheStatutoryLimit := .unknown } } whole) = true ∧
    isOpen (terminationWithoutNoticeRule ordinary { indefinite with arrangement := .unknown } whole) = true ∧
    (terminationWithoutNoticeRule ordinary { indefinite with noTimeForRepaymentDetermined := .no } whole).guard.established false = true ∧
    (terminationWithoutNoticeRule mortgage indefinite whole).guard.established false = true := by decide

theorem ordinaryAndMortgagePrepaymentHaveDifferentInterestRequirements :
    (prepaymentRightRule ordinary fixedReview).supported = true ∧
    (mortgageRestrictionRule mortgage fixedReview).supported = true ∧
    (prepaymentRightRule mortgage fixedReview).guard.established false = true ∧
    (mortgageInterestRule mortgage supportedMortgage).supported = true ∧
    (prepaymentRightRule mortgage supportedMortgage).supported = true ∧
    isOpen (prepaymentRightRule mortgage { fixedReview with interest := .unknown }) = true ∧
    (prepaymentRightRule mortgage { fixedReview with binding := .verifiedNoBinding reference (day 10) .yes }).supported = true ∧
    (prepaymentRightRule mortgage { fixedReview with request := { advance with assessmentAt := ev 14 } }).supported = true ∧
    isOpen (prepaymentRightRule mortgage { fixedReview with
      request := { advance with assessmentAt := ev 14 }
      binding := .fixedPeriod { fixed with exhaustiveAtAssessment := .unknown } }) = true ∧
    isOpen (prepaymentRightRule mortgage { fixedReview with
      binding := .fixedPeriod { fixed with starts := day 12, agreedAt := ev 11, exhaustiveAtAssessment := .unknown } }) = true ∧
    isOpen (prepaymentRightRule mortgage { fixedReview with
      interest := .recorded { interest with advance := "Andere Vorauszahlung" } }) = true := by decide

theorem actualPaymentAndDisplacementShareTheExactLegalQuestion :
    (earlyTerminationDisplacedRule ordinary fixedReview).eventAt = (day 10).tick? ∧
    (earlyTerminationDisplacedRule mortgage fixedReview).guard.established false = true ∧
    (prepaymentRightRule ordinary { fixedReview with request := { advance with timing := .beforeDeterminedRepayment (ev 10) .yes } }).guard.established false = true ∧
    (prepaymentRightRule ordinary { fixedReview with request := { advance with timing := .noCertainRepaymentTime .yes } }).supported = true ∧
    (prepaymentRightRule old fixedReview).guard.established false = true ∧
    (prepaymentRightRule excluded fixedReview).guard.established false = true ∧
    (paymentPerformedRule ordinary fixedReview paid).eventAt = (day 10).tick? ∧
    (paymentPerformedRule ordinary fixedReview { paid with fulfilledAt := .absent }).guard.established false = true ∧
    (paymentPerformedRule ordinary fixedReview { paid with fulfilledAt := ev 11 }).guard.established false = true ∧
    (paymentPerformedRule ordinary fixedReview { paid with amount := ⟨1, "EUR-Cent"⟩ }).guard.established false = true := by decide

private def demo (id text : String) (c : LoanCase) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"VR-" ++ id, text, findings, c.credit.context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-prepayment"
  title := "Kündigung durch den Darlehensnehmer und vorzeitige Erfüllung (§ 500 BGB)"
  cases := [
    demo "UNBESTIMMTE-RUECKZAHLUNG-VOLLSTAENDIGE-KUENDIGUNG" "Das Allgemein-Verbraucherdarlehen hat keine bestimmte Rückzahlungszeit. Die Fristakte enthält keine Fristvereinbarung. Geprüft wird das Kündigungsrecht für das ganze Darlehen."
      ordinary [terminationWithoutNoticeRule ordinary indefinite whole],
    demo "UNBESTIMMTE-RUECKZAHLUNG-TEILKUENDIGUNG" "Geprüft wird die fristlose Kündigung eines klar abgegrenzten Teils des Allgemein-Verbraucherdarlehens ohne bestimmte Rückzahlungszeit."
      ordinary [terminationWithoutNoticeRule ordinary indefinite portion],
    let t := { indefinite with arrangement := .recorded notice }
    demo "VEREINBARTE-FRIST-UEBER-EINEN-MONAT" "Für diese Kündigung ist eine Frist über einem Monat vereinbart. Der bezeugte Vertrag bleibt im Übrigen rechtlich wirksam."
      ordinary [excessNoticeInvalidRule ordinary t, terminationWithoutNoticeRule ordinary t portion],
    let t := { indefinite with arrangement := .recorded exactMonth }
    demo "WIRKSAME-FRIST-GENAU-EIN-MONAT" "Die genau einen Monat lange Klausel ist aus anderen rechtlichen Gesichtspunkten wirksam. Die Monatsgrenze des § 500 Abs. 1 Satz 2 ist beachtet."
      ordinary [excessNoticeInvalidRule ordinary t, terminationWithoutNoticeRule ordinary t whole],
    demo "VEREINBARUNG-ZUR-KUENDIGUNGSFRIST-OFFEN" "Das bezeugte Allgemein-Verbraucherdarlehen hat keine bestimmte Rückzahlungszeit. Ob eine wirksame Kündigungsfrist vereinbart wurde, bleibt offen."
      ordinary [terminationWithoutNoticeRule ordinary { indefinite with arrangement := .unknown } whole],
    demo "BESTIMMTE-RUECKZAHLUNGSZEIT" "Für das Allgemein-Verbraucherdarlehen ist eine konkrete Rückzahlungszeit fest bestimmt."
      ordinary [terminationWithoutNoticeRule ordinary { indefinite with noTimeForRepaymentDetermined := .no } whole],
    demo "VORZEITIGER-TEILBETRAG-IM-ALLGEMEINDARLEHEN" "Für einen klar bestimmten Teil des Allgemein-Verbraucherdarlehens ist frühere Rückzahlung beabsichtigt. Der tatsächliche Zahlungseingang bleibt unbekannt."
      ordinary [prepaymentRightRule ordinary fixedReview, earlyTerminationDisplacedRule ordinary fixedReview,
        paymentPerformedRule ordinary fixedReview { paid with fulfilledAt := .unknown }],
    demo "VORZEITIGER-TEILBETRAG-TATSAECHLICH-ERFUELLT" "Der rechtlich beurteilte Teilbetrag wurde am genau bezeichneten Zeitpunkt an den zuständigen Darlehensgeber geleistet und hat die bestimmte Verbindlichkeit erfüllt."
      ordinary [prepaymentRightRule ordinary fixedReview, paymentPerformedRule ordinary fixedReview paid],
    let p := { fixedReview with request := { advance with
      extent := ⟨⟨1000000, "EUR-Cent"⟩, whole⟩ } }
    demo "VORZEITIGE-ERFUELLUNG-DES-GESAMTEN-DARLEHENS" "Das Begehren erfasst die gesamte bezeugte Restverbindlichkeit in feststehender Höhe."
      ordinary [prepaymentRightRule ordinary p],
    demo "IMMOBILIAR-FESTZINS-OHNE-BERECHTIGTES-INTERESSE" "Im Immobiliar-Verbraucherdarlehen ist zum beurteilten Zeitpunkt eine Sollzinsbindung vereinbart. Die Prüfung weist ausdrücklich kein berechtigtes Interesse aus."
      mortgage [mortgageRestrictionRule mortgage fixedReview, prepaymentRightRule mortgage fixedReview,
        earlyTerminationDisplacedRule mortgage fixedReview],
    demo "IMMOBILIAR-FESTZINS-MIT-BERECHTIGTEM-INTERESSE" "In der Zinsbindungszeit ist das berechtigte Interesse an genau der vorzeitigen Teilerfüllung konkret festgestellt."
      mortgage [mortgageRestrictionRule mortgage supportedMortgage, mortgageInterestRule mortgage supportedMortgage,
        prepaymentRightRule mortgage supportedMortgage, earlyTerminationDisplacedRule mortgage supportedMortgage],
    demo "IMMOBILIAR-FESTZINS-INTERESSE-OFFEN" "Ein vereinbarter gebundener Sollzins ist belegt. Ob ein berechtigtes Interesse zur Erfüllung dieses konkreten Teilbetrags vorliegt, ist offen."
      mortgage [mortgageRestrictionRule mortgage fixedReview, prepaymentRightRule mortgage { fixedReview with interest := .unknown }],
    let p := { fixedReview with binding := .verifiedNoBinding reference (day 10) .yes }
    demo "IMMOBILIAR-KEIN-GEBUNDENER-ZINS" "Für den konkret geprüften Zeitpunkt ist rechtlich geklärt, dass kein gebundener Sollzinssatz gilt."
      mortgage [mortgageRestrictionRule mortgage p, prepaymentRightRule mortgage p],
    let p := { fixedReview with request := { advance with assessmentAt := ev 14 } }
    demo "ERSTE-RECHTLICH-UNGEBUNDENE-MARKE" "Der abgeglichene Zinsbindungsverlauf erfasst den Zeitraum vollständig. Die Rückzahlung ist an der ersten ungebundenen Zeitmarke vorgesehen."
      mortgage [mortgageRestrictionRule mortgage p, prepaymentRightRule mortgage p],
    let p := { fixedReview with
      binding := .fixedPeriod { fixed with starts := day 12, agreedAt := ev 11, exhaustiveAtAssessment := .unknown } }
    demo "SPAETERE-ZINSBINDUNG-AKTUELL-OFFEN" "Eine erst nach dem beurteilten Zeitpunkt vereinbarte spätere Bindung ist bekannt. Die Bindung zum beurteilten Zeitpunkt bleibt ungeklärt."
      mortgage [mortgageRestrictionRule mortgage p, prepaymentRightRule mortgage p],
    let p := { fixedReview with request := { advance with timing := .beforeDeterminedRepayment (ev 10) .yes } }
    demo "ZAHLUNG-ZUM-VEREINBARTEN-TAG" "Die beurteilte Zahlung und die rechtlich einschlägige vereinbarte Rückzahlung haben genau dieselbe Zeitmarke."
      ordinary [prepaymentRightRule ordinary p, earlyTerminationDisplacedRule ordinary p],
    let p := { fixedReview with request := { advance with timing := .noCertainRepaymentTime .yes } }
    demo "VORZEITIG-BEI-UNBESTIMMTER-RUECKZAHLUNGSZEIT" "Ein bestimmter Rückzahlungszeitpunkt fehlt. Der konkrete Vorgang ist für die noch nicht fällige Verbindlichkeit rechtlich gesondert als vorzeitige Erfüllung eingeordnet."
      ordinary [prepaymentRightRule ordinary p],
    demo "ALTVERTRAG-19-NOVEMBER" "Das Darlehensschuldverhältnis bestand bereits am 19. November 2026. Die Zahlung ist erst im Dezember erwogen."
      old [prepaymentRightRule old fixedReview, earlyTerminationDisplacedRule old fixedReview]
      ["Art. 229 § 71 Abs. 2 EGBGB erfasst § 500 nicht; der Altvertrag ist eigenständig nach der seinerzeitigen Vorschrift zu prüfen."],
    demo "GEDULDETE-UEBERZIEHUNG-ALS-BEREICHSAUSNAHME" "Die bezeugte Kontovereinbarung fällt im konkret geprüften Umfang unter den Ausschluss des § 505 Abs. 4."
      excluded [prepaymentRightRule excluded fixedReview, terminationWithoutNoticeRule excluded indefinite whole]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerLoanPrepayment
