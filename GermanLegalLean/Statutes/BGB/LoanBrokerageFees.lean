import GermanLegalLean.Statutes.BGB.LoanBrokerageContractForm
import GermanLegalLean.Statutes.BGB.ConsumerLoanWithdrawalPeriods

namespace GermanLegalLean.BGB.LoanBrokerageFees

open LoanBrokerageScope
open LoanBrokerageInformation (CommissionNotice)
open LoanBrokerageContractForm (Conditions contractConcluded)
open LoanObligations (LoanRef)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open Std.Internal (Rat)

abbrev remunerationSource := "bgb.655c.1.payment-only-after-attributable-performance-and-end-of-withdrawal"
abbrev reschedulingSource := "bgb.655c.2.no-higher-apr-for-known-early-refinancing"
abbrev priorAprSource := "bgb.655c.2.exclude-original-brokerage-costs-from-old-apr"
abbrev furtherFeesSource := "bgb.655d.1.no-other-connected-remuneration"
abbrev expensesSource := "bgb.655d.2.agreed-reimbursement-of-necessary-incurred-expenses"
abbrev expenseCeilingSource := "bgb.655d.3.expenses-capped-by-disclosed-amount"

inductive ProvidedAs where
  | receivedMoney (loanPaidToConsumer : Evidence)
  | financingAssistance (connectedAssistanceWasActuallyProvided : Evidence)
      (legallyCountsForThisRemunerationRule : Evidence)
  | unavailable | unknown | disputed
  deriving Repr

structure Performance where
  ref : Reference
  performed : Event
  asProvided : ProvidedAs
  resultedFromThisBrokerage : Evidence := .unknown
  deriving Repr

def Performance.qualifies (p : Performance) (c : Case) : Guard := .all [
  .check "Tatsächliche Gewährung betrifft genau die geprüfte Vermittlung und Finanzierung" (p.ref == c.ref),
  c.funding.context.formed,
  p.performed.seen c.chronology.asOf remunerationSource "Tatsächliche Gewährung der Finanzierung an den Verbraucher",
  Event.consistent [p.performed,c.chronology.brokerageConcluded,c.chronology.mediationBegan,c.chronology.futureOrCurrentFinancing]
    remunerationSource,
  match p.performed.observed.when? with
  | none => gap remunerationSource "Zeitpunkt der tatsächlich ausgeführten Finanzierungsleistung"
  | some paid => .all [
    .check "Leistung wird beim oder nach dem konkret festgestellten Finanzierungsabschluss ausgeführt"
      (c.funding.context.atTime.noLaterThan paid),
    match c.chronology.mediationBegan.observed.when? with
    | some work =>
      if work.noLaterThan paid || p.resultedFromThisBrokerage != .yes then .top
      else fact remunerationSource "Der als ursächlich belegte Vermittlungsvorgang begann erst nach der Leistung" .disputed
    | none => .top],
  match p.asProvided,c.funding with
  | .receivedMoney paid,.loan _ => fact remunerationSource "Das konkret vermittelte Darlehen wurde an den Verbraucher geleistet" paid
  | .financingAssistance delivered qualified,.assistance _ => .all [
      fact remunerationSource "Die konkret vermittelte Finanzierungshilfe wurde dem Verbraucher tatsächlich gewährt" delivered,
      fact remunerationSource "Für diese Art von Finanzierungshilfe gilt die festgestellte Gewährung als Leistung im Vergütungstatbestand" qualified]
  | .unavailable,_ => fact remunerationSource "Gegenstand der konkret vermittelten Finanzierung ist geleistet worden" .no
  | .disputed,_ => fact remunerationSource "Gewährung der konkret vermittelten Finanzierung ist streitig" .disputed
  | _,_ => gap remunerationSource "Rechtlich passende und tatsächlich geleistete Darlehens- oder Finanzierungsleistung",
  fact remunerationSource "Tatsächliche Leistung beruht auf genau dieser Vermittlung, diesem Nachweis oder dieser anderen Tätigkeit"
    p.resultedFromThisBrokerage]

inductive WithdrawalStatus where
  | stillAvailable | exercisedInTime
  | excludedByLoanLaw (assessed : ConsumerLoanWithdrawal.Facts)
  | expiredInLoanCalendar (clock : ConsumerLoanWithdrawalPeriods.Clock)
  | specificallyAssessed (ref : LoanRef) (asOf : Moment)
      (unexercisedAndNoLongerLegallyAvailable : Evidence)
  | unknown | disputed
  deriving Repr

def WithdrawalStatus.noLongerAvailable (w : WithdrawalStatus) (c : Case) : Guard :=
  let src := remunerationSource
  let matched := fun (f : ConsumerLoanScope.Facts) =>
    .check "Widerrufsprüfung betrifft dieselbe Finanzierung und denselben Bewertungszeitpunkt"
      (f.context.reference == c.ref.loan && sameMoment f.context.asOf c.chronology.asOf &&
        sameMoment f.context.atTime c.funding.context.atTime)
  match w with
  | .stillAvailable => fact src "Gesetzlicher Widerruf ist für die bezeichnete Finanzierung nicht mehr möglich" .no
  | .exercisedInTime => fact src "Der unwiderruflich verbleibende Vertrag trägt die Vergütungsforderung" .no
  | .excludedByLoanLaw review => .all [matched review.loan,review.excludedRight]
  | .expiredInLoanCalendar clock =>
    let (regular,endAt) := clock.calendarEnd
    let (absolute,lastAt) := clock.absoluteLast
    let limit := fun (rule : Guard) (due : Option Tick) => Guard.all [
      rule,match due,c.chronology.asOf.tick? with
      | some finalTime,some asOf => .check "Der rechtlich berechnete letzte Widerrufszeitpunkt liegt vor der Bewertung" (finalTime < asOf)
      | _,_ => gap src "Rechtlich berechnetes Ende für die konkrete Finanzierung"]
    .all [matched clock.context.loan,.any [limit regular endAt,limit absolute lastAt]]
  | .specificallyAssessed ref atTime conclusion =>
    if ref == c.ref.loan && sameMoment atTime c.chronology.asOf then
      fact src "Eine rechtliche Einzelfeststellung belegt den Wegfall des noch nicht ausgeübten Widerrufsrechts" conclusion
    else gap src "Beurteilung des Widerrufsrechts für genau diese Finanzierung und Zeit"
  | .unknown => gap src "Widerrufsrecht und konkreter Ablauf seiner Frist"
  | .disputed => fact src "Fortbestehen oder Untergang des Widerrufsrechts ist streitig" .disputed

structure AnnualRate where
  credit : LoanRef
  percent : Datum Rat
  effectiveAnnualRateLegallyVerified : Evidence := .unknown
  deriving Repr

structure Refinancing where
  original : LoanRef
  replacement : LoanRef
  prematureRepaymentThroughTheNewFinancing : Evidence := .unknown
  brokerKnowsThisEarlyReplacement : Evidence := .unknown
  previousRate : AnnualRate
  replacementRate : AnnualRate
  previousBrokerageCostsExcluded : Evidence := .unknown
  deriving Repr

def Refinancing.triggered (r : Refinancing) (c : Case) : Guard :=
  if r.replacement != c.ref.loan || r.original.borrower != c.ref.loan.borrower ||
      r.original.loan.isEmpty || r.original.loan == c.ref.loan.loan then
    gap reschedulingSource "Umschuldung ist genau diesem bisherigen und dem neu vermittelten Vertrag zugeordnet"
  else .all [
    fact reschedulingSource "Der vermittelte Verbraucherdarlehensvertrag dient der Ablösung des alten Darlehens vor dessen vereinbartem Ende"
      r.prematureRepaymentThroughTheNewFinancing,
    fact reschedulingSource "Der geprüfte Vermittler weiß, dass es sich um diese vorzeitige Umschuldung handelt"
      r.brokerKnowsThisEarlyReplacement]

def Refinancing.nonIncreasing (r : Refinancing) (c : Case) : Guard := .all [
  r.triggered c,
  .check "Beide effektiven Jahreszinssätze sind ihren jeweiligen Darlehen zugeordnet"
    (r.previousRate.credit == r.original && r.replacementRate.credit == r.replacement),
  fact reschedulingSource "Maßgebliche effektive Jahreszinssätze beider konkreten Verträge sind rechtlich bestimmt"
    (if r.previousRate.effectiveAnnualRateLegallyVerified == .disputed ||
        r.replacementRate.effectiveAnnualRateLegallyVerified == .disputed then .disputed
      else if r.previousRate.effectiveAnnualRateLegallyVerified == .yes &&
          r.replacementRate.effectiveAnnualRateLegallyVerified == .yes then .yes else .unknown),
  fact priorAprSource "Vermittlungskosten des abzulösenden Darlehens sind aus dessen Vergleichszins herausgerechnet"
    r.previousBrokerageCostsExcluded,
  r.previousRate.percent.checked "Effektiver Jahreszins des abzulösenden Darlehens ohne dessen Vermittlungskosten" [priorAprSource] fun previous =>
    r.replacementRate.percent.checked "Effektiver Jahreszins des neuen Darlehens" [reschedulingSource] fun replacement =>
      .check "Neuer effektiver Jahreszins ist höchstens so hoch wie der alte Vergleichszins" (replacement ≤ previous)]

inductive Replacement where
  | none (noQualifyingReplacementKnown : Evidence)
  | assessed (comparison : Refinancing)
  | unknown | disputed
  deriving Repr

def Replacement.allowsCompensation (r : Replacement) (c : Case) : Guard :=
  match r with
  | .none verified =>
    fact reschedulingSource "Eine für den konkreten Verbraucher von diesem Vermittler bekannte vorzeitige Umschuldung ist ausgeschlossen"
      (if verified == .no then .unknown else verified)
  | .assessed comparison => .any [.deny (comparison.triggered c),comparison.nonIncreasing c]
  | .unknown => gap reschedulingSource "Vorzeitige und dem Vermittler bekannte Ablösung eines anderen Darlehens"
  | .disputed => fact reschedulingSource "Bezug dieser Finanzierung zu einer vorzeitigen Umschuldung ist streitig" .disputed

structure FeeClaim where
  ref : Reference
  amountAgreedCents : Datum Nat
  agreedByThisConsumer : Evidence := .unknown
  performance : Performance
  withdrawal : WithdrawalStatus
  noTimelyWithdrawalWasActuallyMade : Evidence := .unknown
  replacement : Replacement
  deriving Repr

def FeeClaim.owed (f : FeeClaim) (c : Case) (contract : Conditions) : Guard := .all [
  contractConcluded c remunerationSource,.deny (contract.void c),
  .check "Die Vergütungsabrede bindet den konkreten Verbraucher und Vermittler für diese Finanzierung" (f.ref == c.ref),
  fact remunerationSource "Der Verbraucher hat die bezeichnete Vermittlungsvergütung selbst vereinbart" f.agreedByThisConsumer,
  if f.amountAgreedCents.value? == some 0 then
    fact remunerationSource "Die konkret vereinbarte Vergütung trägt eine positive Zahlungspflicht" .no
  else .top,
  f.performance.qualifies c,f.withdrawal.noLongerAvailable c,
  fact remunerationSource "Der Verbraucher hat das Recht nicht zuvor rechtzeitig ausgeübt"
    f.noTimelyWithdrawalWasActuallyMade,
  f.replacement.allowsCompensation c]

def FeeClaim.withAmount (f : FeeClaim) (c : Case) (contract : Conditions) : Guard := .all [
  f.owed c contract,
  f.amountAgreedCents.checked "Konkreter Betrag der vereinbarten und geschuldeten Vermittlungsvergütung"
    [remunerationSource] (fun _ => .top)]

def FeeClaim.amount (f : FeeClaim) (c : Case) (contract : Conditions) : Option Nat :=
  if (f.withAmount c contract).established then f.amountAgreedCents.value? else none

inductive FeeKind where
  | agreedBrokerCommission | agreedAdvisoryCharge
  | additionalConnectedCharge | unrelatedCharge | unknown | disputed
  deriving Repr

structure SeparateFee where
  ref : Reference
  burdenedConsumer : String
  clause : String
  kind : FeeKind
  agreementAndMediationOrOpportunityAreLinked : Evidence := .unknown
  deriving Repr

def SeparateFee.prohibited (q : SeparateFee) (c : Case) : Guard := .all [
  c.applies,
  .check "Vergütungsklausel ist für diese Vermittlung und den konkreten Verbraucher bezeichnet"
    (q.ref == c.ref && q.burdenedConsumer == c.ref.loan.borrower && !q.clause.isEmpty),
  fact furtherFeesSource "Die Klausel betrifft eine Leistung im Zusammenhang mit der Vermittlung oder dem Nachweis für den konkreten Verbraucherdarlehensvertrag"
    q.agreementAndMediationOrOpportunityAreLinked,
  fact furtherFeesSource "Vergütung ist ein zusätzliches Entgelt jenseits von § 655c und einer vereinbarten Beratungsvergütung"
    (match q.kind with
     | .additionalConnectedCharge => .yes
     | .agreedBrokerCommission | .agreedAdvisoryCharge | .unrelatedCharge => .no
     | .unknown => .unknown
     | .disputed => .disputed)]

structure Expense where
  receipt : String
  paid : Event
  cents : Datum Nat
  actualExpenditureByThisBroker : Evidence := .unknown
  necessaryForThisAssignment : Evidence := .unknown
  deriving Repr

structure ExpenseClaim where
  ref : Reference
  position : String
  reimbursementAgreed : Evidence := .unknown
  expenses : List Expense
  entireAmountOfThisPositionDetermined : Evidence := .unknown
  deriving Repr

def ExpenseClaim.basis (e : ExpenseClaim) (c : Case) (contract : Conditions) : Guard := .all [
  contractConcluded c expensesSource,.deny (contract.void c),
  .check "Auslagenvereinbarung ist innerhalb dieses Vermittlungsvertrags bestimmt" (e.ref == c.ref && !e.position.isEmpty),
  fact expensesSource "Die Parteien haben die Erstattung der konkret bezeichneten Auslagen vereinbart" e.reimbursementAgreed,
  .check "Tatsächlich entstandene Auslagen sind durch einzelne Belegkennungen bestimmt"
    (!e.expenses.isEmpty && (e.expenses.map (·.receipt)).Nodup &&
      (e.expenses.map (·.paid.name)).Nodup &&
      e.expenses.all fun paid => !paid.receipt.isEmpty),
  Event.consistent (e.expenses.map (·.paid)) expensesSource,
  .all (e.expenses.map fun x => .all [
    x.paid.seen c.chronology.asOf expensesSource "Tatsächlicher Auslagenvorgang",
    fact expensesSource "Auslage ist dem konkret bezeichneten Vermittler entstanden" x.actualExpenditureByThisBroker,
    fact expensesSource "Konkrete Auslage war für diese Vermittlung erforderlich" x.necessaryForThisAssignment])]

def ExpenseClaim.amount (e : ExpenseClaim) (c : Case) (contract : Conditions) : Guard × Option Nat :=
  let amount := e.expenses.foldlM (fun sum x => x.cents.value?.map (sum + ·)) 0
  let applicable (notice : CommissionNotice) := match notice.extras with
    | .identified items _ => items.find? (·.position == e.position)
    | _ => none
  let maximum := contract.ordinaryNotice.value?.join.bind applicable
  let g := Guard.all [
    e.basis c contract,contract.commissionInformation c,
    fact expenseCeilingSource "Auslagenbelege decken die gesamte zu derselben Höchstgrenze zusammengefasste Position ab"
      e.entireAmountOfThisPositionDetermined,
    if amount.isSome then .top else gap expenseCeilingSource "Tatsächlich entstandener Gesamtbetrag der bezeichneten Position",
    contract.ordinaryNotice.checked "Dem Verbraucher rechtzeitig erteilte Angabe über genau diese Auslagenposition" [expenseCeilingSource] fun
      | none => fact expenseCeilingSource "Eine einschlägige Auslagenhöhe wurde mitgeteilt" .no
      | some n =>
        match applicable n with
        | some ceiling => fact expenseCeilingSource "Mitgeteilte Höhe oder mitgeteilter Höchstbetrag betrifft genau diese Position"
            ceiling.correctlyStatesAmountOrApplicableMaximum
        | none =>
          let exhaustive := match n.extras with
            | .none complete | .identified _ complete => complete
            | .disputed => .disputed
            | .unknown => .unknown
          fact expenseCeilingSource "Mitgeteilte Höchstgrenze für genau die konkrete Erstattungsposition"
            (absentEvidence exhaustive)]
  (g,if g.established then do
    let charged ← amount
    let bound ← maximum
    return min charged bound.quotation.cap
  else none)

abbrev mandatorySource := "bgb.655e.1.1.no-deviation-to-consumers-detriment"
abbrev circumventionSource := "bgb.655e.1.2.apply-despite-circumventing-designs"

inductive ProtectedTerm where
  | mediationDuties | contractForm | compensationMaturity | associatedCharges | statutoryProtection
  deriving Repr

structure Deviation where
  ref : Reference
  term : ProtectedTerm
  arrangement : String
  agreed : Event
  ruleAppliesToThisPositionInSubstance : Evidence := .unknown
  statutoryAndAgreedPositionsLegallyComparable : Evidence := .unknown
  worsensConsumersPosition : Evidence := .unknown
  deriving Repr

def Deviation.prohibited (d : Deviation) (c : Case) : Guard := .all [
  c.applies,
  .check "Bestimmte Abrede betrifft genau dieses Vermittlungsverhältnis" (d.ref == c.ref && !d.arrangement.isEmpty),
  d.agreed.seen c.chronology.asOf mandatorySource "Abweichende Vereinbarung mit dem Verbraucher",
  fact mandatorySource "Die bezeichnete Vorschrift des Untertitels gilt für die konkrete Position"
    d.ruleAppliesToThisPositionInSubstance,
  fact mandatorySource "Gesetzliche und vereinbarte Rechtsposition des Verbrauchers sind in ihrem Umfang vergleichbar"
    d.statutoryAndAgreedPositionsLegallyComparable,
  fact mandatorySource "Abrede verschlechtert die Rechtsposition dieses Verbrauchers" d.worsensConsumersPosition]

structure Arrangement where
  ref : Reference
  term : ProtectedTerm
  mechanism : String
  performed : Event
  ruleWouldApplyUnderSubstantiveCharacterization : Evidence := .unknown
  actuallyCircumventsIdentifiedRule : Evidence := .unknown
  deriving Repr

def Arrangement.statuteStillApplies (a : Arrangement) (c : Case) : Guard := .all [
  c.applies,
  .check "Die anderweitige Gestaltung betrifft dieses Vermittlungsverhältnis" (a.ref == c.ref && !a.mechanism.isEmpty),
  a.performed.seen c.chronology.asOf circumventionSource "Tatsächlich eingesetzte anderweitige Gestaltung",
  fact circumventionSource "Die konkret benannte Vorschrift des Untertitels betrifft den Vorgang seinem sachlichen Inhalt nach"
    a.ruleWouldApplyUnderSubstantiveCharacterization,
  fact circumventionSource "Die eingesetzte Gestaltung umgeht diese konkrete Vorschrift"
    a.actuallyCircumventsIdentifiedRule]

end GermanLegalLean.BGB.LoanBrokerageFees
