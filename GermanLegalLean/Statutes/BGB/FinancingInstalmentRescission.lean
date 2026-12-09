import GermanLegalLean.Statutes.BGB.ConsumerFinancingAidScope
import GermanLegalLean.Statutes.BGB.ConsumerLoanDefaultTermination

namespace GermanLegalLean.BGB.FinancingInstalmentRescission

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open ConsumerFinancingAidScope (Facts Money)
open ConsumerLoanDefaultTermination (InstalmentPlan InstalmentDefault AgreedDuration)
open LoanObligations (LoanRef)

abbrev restrictionSource := "bgb.508.1.restricted-rescission-for-consumer-default"
abbrev totalSource := "bgb.508.2.total-amount-as-reference-principal"
abbrev expensesSource := "bgb.508.3.indemnity-for-expenses-caused-by-contract"
abbrev useValueSource := "bgb.508.4.take-depreciation-into-account-in-use-compensation"
abbrev takingSource := "bgb.508.5.1.repossession-deemed-exercise-of-rescission"
abbrev agreementSource := "bgb.508.5.2.exception-for-agreed-ordinary-resale-price"
abbrev connectedTakingSource := "bgb.508.6.1.connected-credit-retaking-rule"
abbrev connectedEffectsSource := "bgb.508.6.2.connected-credit-expenses-and-use-effects"

private def fact (s text : String) (e : Evidence) : Guard := .fact text e [s]
private def mark (e : Observation) : Option Tick := e.when?.bind Moment.tick?
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def atOrAfter (later earlier : Observation) (src label : String) : Guard :=
  match later.when?, earlier.when? with
  | some l, some e => .check label (e.noLaterThan l)
  | _, _ => fact src label .unknown

private def identical (a b : Observation) (src label : String) : Guard :=
  match a.when?, b.when? with
  | some x, some y =>
    if sameMoment x y then .top else fact src label .unknown
  | _, _ => fact src label .unknown

structure SaleReview where
  financing : Facts
  object : String
  plan : String
  caseId : String
  reviewedAt : Observation
  duration : AgreedDuration
  exactTotalAmount : Option Money := none
  restOfRightIsEstablished : Evidence := .unknown
  deriving Repr

def SaleReview.reference (r : SaleReview) : LoanRef := r.financing.context.reference

def SaleReview.conclusion (r : SaleReview) : Observation :=
  ConsumerLoanPrecontractInformation.observedConclusion r.financing.context

def SaleReview.scope (r : SaleReview) : Guard := .all [
  r.financing.ruleFor .instalmentRescission508, r.financing.context.formed,
  r.financing.instalmentFor r.object,
  .check "Rücktrittsprüfung und Teilzahlungsplan für die konkrete Sache oder Leistung sind bezeichnet"
    (!r.object.isEmpty && !r.plan.isEmpty && !r.caseId.isEmpty),
  r.reviewedAt.seen r.financing.context.asOf "Prüfzeitpunkt dieses Rücktrittsfalls" [restrictionSource],
  atOrAfter r.reviewedAt r.conclusion restrictionSource "Rücktrittsprüfung liegt bei oder nach Vertragsschluss"]

def SaleReview.planInput (r : SaleReview) : InstalmentPlan :=
  ⟨r.reference, r.plan, .yes, r.exactTotalAmount.map (·.cent),
    (r.exactTotalAmount.map (·.valueLegallyEstablished)).getD .unknown, r.duration⟩

def SaleReview.referenceTotal (r : SaleReview) : Guard := .all [
  r.scope,
  match r.exactTotalAmount with
  | some value =>
    .all [value.guard totalSource,
      if value.valueLegallyEstablished == .yes then .check "Bezeugter Gesamtbetrag ist positiv" (0 < value.cent) else .top]
  | none => fact totalSource "Rechtlich genau bezeichneter Gesamtbetrag des Teilzahlungsgeschäfts ist offen" .unknown]

structure Arrears where
  loan : LoanRef
  forCase : String
  reviewTime : Observation
  first : InstalmentDefault
  second : InstalmentDefault
  total : Option Money := none
  includesPreciselyThisDefault : Evidence := .unknown
  sameCurrencyForAllObservations : Evidence := .unknown
  deriving Repr

def Arrears.pair (a : Arrears) (r : SaleReview) : Guard :=
  let src := ConsumerLoanDefaultTermination.successiveSource
  r.financing.context.sameLoan a.loan src "Verzugsakte" (
    if a.forCase != r.caseId then fact src "Konkrete Rückstände beim geschützten Teilzahlungsgeschäft bleiben offen" .unknown
    else .all [r.scope,
      identical a.reviewTime r.reviewedAt src "Verzugsbefund ist zum rechtlich maßgeblichen Rücktrittszeitpunkt offen",
      a.first.atTime r.planInput a.reviewTime, a.second.atTime r.planInput a.reviewTime,
      .check "Zwei tatsächlich verschiedene vertragsgemäße Teilzahlungen sind im feststehenden Plan aufeinanderfolgend"
        (a.first.instalment != a.second.instalment && a.first.index + 1 == a.second.index),
      atOrAfter a.second.due a.first.due src "Die Fälligkeiten folgen der bestätigten Reihenfolge im Plan"])

def Arrears.reachesThreshold (a : Arrears) (r : SaleReview) : Guard :=
  let src := ConsumerLoanDefaultTermination.thresholdSource
  let relevant := fact src "Bezifferter Gesamtrückstand besteht bei diesem Teilzahlungsgeschäft im bezeichneten Umfang und Zeitpunkt"
    a.includesPreciselyThisDefault
  .all [r.referenceTotal, a.pair r, r.planInput.durationGuard false, relevant,
    fact src "Einzelrückstände und Gesamtbetrag sind in genau derselben Währung und Recheneinheit bezeugt"
      a.sameCurrencyForAllObservations,
    match r.planInput.requiredPerMille false, r.exactTotalAmount, a.total with
    | some minimum, some base, some partialAmount =>
      let assessed := partialAmount.guard src
      .all [assessed,
        if (r.referenceTotal.established && relevant.established && assessed.established &&
            a.sameCurrencyForAllObservations == .yes) then
          if base.currency != partialAmount.currency || a.first.unpaidCent + a.second.unpaidCent > partialAmount.cent then
            fact restrictionSource "Widersprüchlicher Beleg über Währung, Gesamtrückstand oder darin enthaltene Teilrückstände" .disputed
          else .check s!"Mindestens {minimum} Promille des Gesamtbetrags liegen rechtlich in Verzug"
            (minimum * base.cent ≤ 1000 * partialAmount.cent)
        else .top]
    | _, _, _ => fact src "Gesamtbetrag, bezeugter Rückstand und rechtliche Vertragslaufzeit sind noch offen" .unknown]

structure Demand where
  loan : LoanRef
  forCase : String
  noticeId : String
  givenBy : String
  toConsumer : String
  received : Observation
  firstLate : Observation
  placeOfPerformance : Option String
  holidays : Deadlines.Holidays := []
  legallyDemandsExactOutstandingPayments : Evidence := .unknown
  threatensFullRestInRightFormAndSequence : Evidence := .unknown
  effectiveNoticeForThisCase : Evidence := .unknown
  deadlineActuallyGrantedAsStated : Evidence := .unknown
  arrearsAtReceipt : Assessment Arrears := .unknown
  deriving Repr

def Demand.minimumFirstLate (d : Demand) : Option Moment := do
  let receipt ← d.received.when?
  let firstLate ← (Deadlines.evaluate .statute
    (.period receipt.day .event (.weeks 2) (.performance d.placeOfPerformance)) d.holidays).firstAfter?
  pure ⟨firstLate, 0⟩

def Demand.valid (d : Demand) (r : SaleReview) (a : Arrears) : Guard :=
  let src := ConsumerLoanDefaultTermination.demandSource
  r.financing.context.sameLoan d.loan src "Fristsetzung beim Teilzahlungsgeschäft" (
    if d.forCase != r.caseId then fact src "Die einschlägige Fristsetzung für diesen Verzugsfall ist offen" .unknown
    else .all [r.scope, a.pair r,
      .check "Konkrete Fristsetzung nennt die Parteien und eine eindeutige Kennung"
        (!d.noticeId.isEmpty && d.givenBy == r.reference.lender && d.toConsumer == r.reference.borrower),
      (match r.reviewedAt.when? with
       | some horizon => d.received.seen horizon "Dem Verbraucher zugegangene qualifizierte Zahlungsaufforderung" [src]
       | none => fact src "Prüfhorizont der konkreten Fristsetzung ist offen" .unknown),
      atOrAfter d.received r.conclusion src "Aufforderung liegt bei oder nach Vertragsschluss",
      atOrAfter d.received a.first.due src "Bezeichnete erste Rate war spätestens bei Fristsetzung fällig",
      atOrAfter d.received a.second.due src "Zweite bezeichnete Rate war spätestens bei Fristsetzung fällig",
      fact src "Genauer zu diesem Zeitpunkt rückständiger Betrag ist verlangt und dem beurteilten Rückstand zugeordnet"
        d.legallyDemandsExactOutstandingPayments,
      d.arrearsAtReceipt.guard src "Qualifizierte Verzugs- und Schwellenlage bei Zugang genau dieser Fristsetzung"
        (·.reachesThreshold { r with reviewedAt := d.received }),
      fact src "Der bei Nichtzahlung entstehende Anspruch auf die gesamte Restschuld ist in der rechtlich erforderlichen Weise angekündigt"
        d.threatensFullRestInRightFormAndSequence,
      fact src "Aufforderung ist nach Zugang, gegebenenfalls einschlägiger Form und Reichweite rechtlich wirksam"
        d.effectiveNoticeForThisCase,
      fact src "Die rechtlich bezeugte Frist wurde genau so gewährt" d.deadlineActuallyGrantedAsStated,
      match d.minimumFirstLate, d.firstLate.when? with
      | some legal, some actual => .check s!"Gewährte Frist umfasst das rechtlich einschlägige Zweiwochenende bis vor {legal.display}"
          (legal.noLaterThan actual)
      | _, _ => fact src "Rechtliches Zweiwochenende oder tatsächlich eingeräumtes Ende ist offen" .unknown])

structure PaymentHistory where
  loan : LoanRef
  noticeId : String
  lookedThrough : Observation
  completeConfirmed : Evidence := .unknown
  allArrearsPaidWithinTime : Evidence := .unknown
  deriving Repr

def PaymentHistory.unsuccessful (h : PaymentHistory) (d : Demand) (r : SaleReview) (a : Arrears) : Guard :=
  let src := ConsumerLoanDefaultTermination.demandSource
  r.financing.context.sameLoan h.loan src "Eingänge auf die qualifizierte Aufforderung" (
    if h.noticeId != d.noticeId then fact src "Zahlungsakte für genau diese Aufforderung bleibt offen" .unknown
    else .all [d.valid r a,
      h.lookedThrough.seen r.financing.context.asOf "Die konkrete Zahlungsakte ist bis zur bezeichneten Feststellung erhoben" [src],
      atOrAfter h.lookedThrough d.firstLate src "Die geprüfte Zahlungsakte erfasst die gesamte gewährte Frist",
      atOrAfter r.reviewedAt d.firstLate src "Die gewährte Frist ist beim konkret beurteilten Rücktritt abgelaufen",
      let checked := fact src "Alle maßgeblichen Zahlungseingänge zu dieser Aufforderung sind vollständig bezeugt"
        (match h.completeConfirmed with | .no => .unknown | e => e)
      .all [checked,
        if checked.established then
          .deny (fact src "Bezeichneter Rückstand wurde innerhalb der konkret gewährten Frist vollständig bezahlt"
            h.allArrearsPaidWithinTime)
        else .top]])

structure DefaultReview where
  r : SaleReview
  arrears : Arrears
  demand : Demand
  payments : PaymentHistory
  deriving Repr

def DefaultReview.gate (f : DefaultReview) : Guard := .all [
  f.r.scope, f.arrears.reachesThreshold f.r, f.payments.unsuccessful f.demand f.r f.arrears]

def DefaultReview.entitled (f : DefaultReview) : Guard := .all [
  f.gate,
  fact restrictionSource "Die übrigen Voraussetzungen des konkret geltend gemachten Rücktrittsrechts liegen nach eigener Prüfung vor"
    f.r.restOfRightIsEstablished]

structure ConnectedReview where
  credit : ConsumerLoanScope.Facts
  deliveryContract : String
  supplier : String
  object : String
  caseId : String
  reviewedAt : Observation
  supplyConcludedAt : Observation
  thisLoanFinancesSameDelivery : Evidence := .unknown
  economicUnityProvedUnderSection358Three : Evidence := .unknown
  independentlyEntitledToRescindFromThisLinkedArrangement : Evidence := .unknown
  deriving Repr

def ConnectedReview.scope (c : ConnectedReview) : Guard :=
  let src := connectedTakingSource
  .all [c.credit.context.formed, c.credit.anyConsumerLoan,
    .check "Kredit, Anbieter, Verbraucherin, konkret verbundener Liefervertrag und Sache sind identifiziert"
      (!c.deliveryContract.isEmpty && c.deliveryContract != c.credit.context.reference.loan &&
       !c.supplier.isEmpty && c.supplier != c.credit.context.reference.borrower &&
       !c.object.isEmpty && !c.caseId.isEmpty),
    c.supplyConcludedAt.seen c.credit.context.asOf "Tatsächlicher Abschluss des gekoppelten Liefervertrags" [src],
    (match c.supplyConcludedAt.when? with
     | some supply => .check "Der verknüpfte Liefervertrag fällt in den zeitlichen §-508-Prüfbereich"
         (ConsumerLoanScope.reformCutoff.noLaterThan supply)
     | none => fact src "Zeitliche Fassung für den verknüpften Liefervertrag ist offen" .unknown),
    c.reviewedAt.seen c.credit.context.asOf "Konkreter Zeitpunkt des verbundenen Rücktrittsfalls" [src],
    atOrAfter c.reviewedAt c.supplyConcludedAt src "Bewertung liegt nach Abschluss des zugeordneten Liefervertrags",
    atOrAfter c.reviewedAt (ConsumerLoanPrecontractInformation.observedConclusion c.credit.context)
      src "Bezeichneter Rücktritt folgt auf den Darlehensabschluss",
    fact src "Darlehen dient ganz oder teilweise genau dieser Lieferung an den bezeichneten Verbraucher"
      c.thisLoanFinancesSameDelivery,
    fact src "Genau der Liefervertrag und das Darlehen bilden nach § 358 Abs. 3 eine belegte wirtschaftliche Einheit"
      c.economicUnityProvedUnderSection358Three]

inductive Basis where
  | sale (review : DefaultReview)
  | linked (review : ConnectedReview)
  deriving Repr

def Basis.reference : Basis → LoanRef
  | .sale f => f.r.reference | .linked c => c.credit.context.reference

def Basis.deliveryContract : Basis → String
  | .sale f => f.r.reference.loan | .linked c => c.deliveryContract

def Basis.object : Basis → String
  | .sale f => f.r.object | .linked c => c.object

def Basis.caseId : Basis → String
  | .sale f => f.r.caseId | .linked c => c.caseId

def Basis.reviewed : Basis → Observation
  | .sale f => f.r.reviewedAt | .linked c => c.reviewedAt

def Basis.asOf : Basis → Moment
  | .sale f => f.r.financing.context.asOf | .linked c => c.credit.context.asOf

def Basis.saleConclusion : Basis → Observation
  | .sale f => f.r.conclusion | .linked c => c.supplyConcludedAt

def Basis.scope : Basis → Guard
  | .sale f => f.r.scope | .linked c => c.scope

def Basis.entitled : Basis → Guard
  | .sale f => f.entitled
  | .linked c => .all [c.scope,
    fact connectedEffectsSource "Eigenständiges konkret einschlägiges Rücktrittsrecht aus dem verbundenen Verhältnis liegt rechtlich belegt vor"
      c.independentlyEntitledToRescindFromThisLinkedArrangement]

def Basis.refs (basis : Basis) (sale linked : String) : List String :=
  match basis with | .sale _ => [sale] | .linked _ => [sale, linked]

structure Retaking where
  loan : LoanRef
  deliveryContract : String
  object : String
  takingId : String
  actor : String
  fromConsumer : String
  delivered : Observation
  took : Observation
  isSameThingPreviouslyDelivered : Evidence := .unknown
  actualRecoveryOfPhysicalControl : Evidence := .unknown
  orderedAtSharedTakingTime : Evidence := .unknown
  deriving Repr

def Retaking.occurs (x : Retaking) (b : Basis) : Guard :=
  if x.loan != b.reference || x.deliveryContract != b.deliveryContract || x.object != b.object then
    fact takingSource "Beleg der Rücknahme der konkret aufgrund des passenden Liefervertrags gelieferten Sache ist offen" .unknown
  else .all [b.scope,
    .check "Der berechtigte Unternehmer oder verbundene Darlehensgeber und die konkrete Verbraucherpartei sind bezeichnet"
      (!x.takingId.isEmpty && x.actor == b.reference.lender && x.fromConsumer == b.reference.borrower),
    x.delivered.seen b.asOf "Sache wurde zuvor aus dem bezeichneten Vertrag an den Verbraucher geliefert" [takingSource],
    x.took.seen b.asOf "Der zugeordnete Unternehmer oder Darlehensgeber nahm die konkrete Sache tatsächlich an sich" [takingSource],
    identical x.took b.reviewed takingSource "Beurteilung des Rücktritts zum genauen Rücknahmezeitpunkt bleibt offen",
    atOrAfter x.delivered b.saleConclusion takingSource "Zuordnung der Lieferung zum abgeschlossenen Vertrag in zeitlicher Reihenfolge",
    (match x.delivered.when?, x.took.when? with
     | some delivery, some taking =>
       if sameMoment delivery taking then
         fact takingSource "Lieferung ging derselben Zeitmarke bei tatsächlichem Zugriff nachweislich voraus"
           x.orderedAtSharedTakingTime
       else .check "Die bezeugte Übergabe ging der bezeugten Rücknahme der Sache voraus" (delivery.noLaterThan taking)
     | _, _ => fact takingSource "Zeitliche Reihenfolge von Übergabe und Rücknahme bleibt offen" .unknown),
    (match b with
      | .sale f =>
        f.r.financing.instalments.guard takingSource "Das Rücknahmegeschäft betrifft die bestimmte gelieferte Sache" (fun i =>
          match i.supply with | .specifiedThing t => .check "Identische Kaufsache" (t == x.object) | _ => .bottom)
      | .linked _ => .top),
    fact takingSource "Genau diese physische Sache wurde aufgrund des bezeichneten Vertrags zuvor an den Verbraucher geliefert"
      x.isSameThingPreviouslyDelivered,
    fact takingSource "Der Darlehensgeber oder Unternehmer hat sie tatsächlich wieder an sich genommen"
      x.actualRecoveryOfPhysicalControl]

structure ValueAgreement where
  loan : LoanRef
  forTaking : String
  object : String
  betweenActorAndConsumer : Evidence := .unknown
  accepted : Observation := .unknown
  valuedAt : Observation := .unknown
  paymentObligationAtOrdinarySellingValue : Evidence := .unknown
  legallyExceptsThisTaking : Evidence := .unknown
  deriving Repr

def ValueAgreement.applies (a : ValueAgreement) (x : Retaking) (b : Basis) : Guard :=
  if a.loan != x.loan || a.forTaking != x.takingId || a.object != x.object then
    fact agreementSource "Eine Vereinbarung gerade über die beurteilte Rücknahme und Sache ist noch offen" .unknown
  else .all [x.occurs b,
    fact agreementSource "Unternehmer oder Darlehensgeber und Verbraucher haben sich über die Vergütung geeinigt"
      a.betweenActorAndConsumer,
    a.accepted.seen b.asOf "Tatsächlich zugeordnete Vergütungsvereinbarung" [agreementSource],
    identical a.valuedAt x.took agreementSource "Gewöhnlicher Verkaufswert im konkreten Zeitpunkt der Wegnahme ist noch offen",
    fact agreementSource "Rechtlich vereinbart ist die Zahlung an den Verbraucher in Höhe des gewöhnlichen Verkaufswerts"
      a.paymentObligationAtOrdinarySellingValue,
    fact agreementSource "Die Vergütungsvereinbarung erfasst rechtlich genau dieses Rücknahmeereignis"
      a.legallyExceptsThisTaking]

def Retaking.fiction (x : Retaking) (b : Basis) (a : Assessment ValueAgreement) : Guard := .all [
  x.occurs b,
  .deny (a.guard agreementSource "Wirksame einschlägige Einigung über gewöhnlichen Verkaufswert der Sache"
    (·.applies x b))]

structure Notice where
  loan : LoanRef
  forCase : String
  id : String
  issuer : String
  recipient : String
  reached : Observation
  legallyUnambiguousEffectiveWithdrawal : Evidence := .unknown
  deriving Repr

def Notice.scope (d : Notice) (b : Basis) : Guard :=
  if d.loan != b.reference || d.forCase != b.caseId then
    fact restrictionSource "Ausdrückliche Rücktrittserklärung für das genau zugeordnete Geschäft ist offen" .unknown
  else .all [b.scope,
    .check "Erklärung ist als konkreter Vorgang vom Berechtigten an den anderen Teil zugeordnet"
      (!d.id.isEmpty && d.issuer == b.reference.lender && d.recipient == b.reference.borrower),
    d.reached.seen b.asOf "Rechtlich zugegangene ausdrückliche Rücktrittserklärung" [restrictionSource],
    identical d.reached b.reviewed restrictionSource "Rücktrittserklärung ist am beurteilten Zeitpunkt nicht sicher zugeordnet",
    fact restrictionSource "Die Erklärung erfüllt für genau diesen Fall § 349 einschließlich des maßgeblichen Zugangs"
      d.legallyUnambiguousEffectiveWithdrawal]

inductive Exercise where
  | explicit (notice : Notice)
  | retaking (x : Retaking) (agreement : Assessment ValueAgreement)
  deriving Repr

def Exercise.valid (e : Exercise) (b : Basis) : Guard :=
  .all [b.entitled, match e, b with
    | .explicit d, .sale _ => d.scope b
    | .explicit _, .linked _ => fact connectedEffectsSource
        "Ein erklärter Rücktritt ohne belegtes Wiederansichnehmen bedarf für das verbundene Geschäft eigener Prüfung" .unknown
    | .retaking x a, _ => x.fiction b a]

structure Expense where
  loan : LoanRef
  forCase : String
  id : String
  outlay : Observation
  amount : Money
  madeByEntitledParty : Evidence := .unknown
  actuallyMadeBecauseOfContract : Evidence := .unknown
  deriving Repr

def Expense.recoverable (a : Expense) (b : Basis) (e : Exercise) : Guard :=
  if a.loan != b.reference || a.forCase != b.caseId then
    fact expensesSource "Aufwendung für genau den bezeichneten Rücktrittsfall bleibt offen" .unknown
  else .all [e.valid b,
    .check "Tatsächlich geltend gemachte Aufwendung ist bezeichnet" !a.id.isEmpty,
    a.outlay.seen b.asOf "Konkret geltend gemachte Aufwendung ist bezeugt" [expensesSource],
    a.amount.guard expensesSource,
    fact expensesSource "Aufwendung wurde von dem hier aus dem Rücktritt Berechtigten gemacht" a.madeByEntitledParty,
    fact expensesSource "Konkrete Aufwendung entstand infolge des rechtlich genauen Vertrags" a.actuallyMadeBecauseOfContract]

structure UseCompensation where
  loan : LoanRef
  forCase : String
  object : String
  itemOwedBack : Evidence := .unknown
  benefitCompensable : Evidence := .unknown
  amount : Option Money := none
  amountAccountsForDepreciation : Evidence := .unknown
  deriving Repr

def UseCompensation.duty (v : UseCompensation) (b : Basis) (e : Exercise) : Guard :=
  if v.loan != b.reference || v.forCase != b.caseId || v.object != b.object then
    fact useValueSource "Nutzungsvergütung für genau die beurteilte Sache ist offen" .unknown
  else .all [e.valid b,
    fact useValueSource "Die konkret zu bewertende Sache ist infolge des Rücktritts zurückzugewähren" v.itemOwedBack,
    fact useValueSource "Nutzung der bezeichneten Sache ist dem Grunde nach zu vergüten" v.benefitCompensable]

def UseCompensation.calculation (v : UseCompensation) (b : Basis) (e : Exercise) : Guard := .all [
  v.duty b e,
  (match v.amount with | some m => m.guard useValueSource | none => fact useValueSource "Bemessener Nutzungsbetrag ist offen" .unknown),
  fact useValueSource "Der tatsächlich bemessene Betrag berücksichtigt rechtlich die inzwischen eingetretene Wertminderung"
    v.amountAccountsForDepreciation]

private def branch (id text : String) (refs : List String) (loan : LoanRef) (g : Guard)
    (event : Observation := .unknown) : Branch String :=
  ⟨"instalment-rescission-" ++ id, refs, loan.loan, text, g, if g.established then mark event else none⟩

def restrictedRightRule (f : DefaultReview) : Branch String :=
  branch "default-rescission-statutory-conditions"
    "Die genau geprüften Voraussetzungen aus § 498 Abs. 1 Satz 1 für den Rücktritt wegen Zahlungsverzugs sind erfüllt."
    [restrictionSource] f.r.reference f.gate f.r.reviewedAt

def totalRule (r : SaleReview) : Branch String :=
  branch "total-amount-instead-of-nominal"
    (match r.exactTotalAmount with
     | some m => s!"Für die Verzugsgrenze gilt der Gesamtbetrag von {m.cent} Hundertsteln in {m.currency} als Bezugswert."
     | none => "Für die Verzugsgrenze ist der Gesamtbetrag des Teilzahlungsgeschäfts der rechtliche Bezugswert.")
    [totalSource] r.reference r.referenceTotal

def takingRule (b : Basis) (x : Retaking) (a : Assessment ValueAgreement) : Branch String :=
  branch "retaking-counts-as-exercise" "Das bezeugte Wiederansichnehmen erfüllt die gesetzliche Einordnung als Rücktrittsausübung."
    (b.refs takingSource connectedTakingSource) b.reference (x.fiction b a) x.took

def valueAgreementRule (b : Basis) (x : Retaking) (a : ValueAgreement) : Branch String :=
  branch "ordinary-sales-value-agreement" "Die einschlägige Einigung über den gewöhnlichen Verkaufswert verhindert die Fiktion der Rücktrittsausübung."
    (b.refs agreementSource connectedTakingSource) b.reference (a.applies x b) x.took

def effectiveExerciseRule (b : Basis) (x : Exercise) : Branch String :=
  branch "this-rescission-exercised" "Das getrennt geprüfte konkrete Rücktrittsrecht wurde nach den bezeugten Tatsachen ausgeübt."
    (b.refs restrictionSource connectedEffectsSource) b.reference (x.valid b) b.reviewed

def expenseRule (b : Basis) (x : Exercise) (a : Expense) : Branch String :=
  let combined := match b.reviewed.when?, a.outlay.when? with
    | some rescinded, some incurred => .occurred (if rescinded.noLaterThan incurred then incurred else rescinded)
    | _, _ => .unknown
  branch "identified-contract-expense"
    s!"Der Verbraucher muss die konkret bezeugte vertraglich verursachte Aufwendung von {a.amount.cent} Hundertsteln in {a.amount.currency} dem Berechtigten ersetzen."
    (b.refs expensesSource connectedEffectsSource) b.reference (a.recoverable b x) combined

def useValueDutyRule (b : Basis) (x : Exercise) (a : UseCompensation) : Branch String :=
  branch "account-for-depreciation"
    "Bei der Nutzungsvergütung für die konkret zurückzugewährende Sache ist die zwischenzeitliche Wertminderung zu berücksichtigen."
    (b.refs useValueSource connectedEffectsSource) b.reference (a.duty b x) b.reviewed

def useValueAssessedRule (b : Basis) (x : Exercise) (a : UseCompensation) : Branch String :=
  branch "depreciation-included-in-actual-calculation"
    "Der bezeugte Nutzungsbetrag für die konkret zurückzugewährende Sache berücksichtigt die rechtlich relevante Wertminderung."
    (b.refs useValueSource connectedEffectsSource) b.reference (a.calculation b x) b.reviewed

namespace Examples

open ConsumerFinancingAidScope.Examples (ref ordinary t)

private def jan (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2027 1 d, 0⟩
private def origin : SaleReview :=
  ⟨{ ordinary with context := { ordinary.context with asOf := jan 15 } },
    "Regal R", "Plan R506", "Vorgang A508", .occurred (jan 6), .upToThreeYears, some ⟨100000, "EUR", .yes⟩, .yes⟩
private def r1 : InstalmentDefault := ⟨origin.plan, "Rate 1", 1, .occurred (t 5), 4500, .yes, .yes⟩
private def r2 : InstalmentDefault := ⟨origin.plan, "Rate 2", 2, .occurred (t 10), 4500, .yes, .yes⟩
private def arrears : Arrears := ⟨ref, origin.caseId, origin.reviewedAt, r1, r2, some ⟨10000, "EUR", .yes⟩, .yes, .yes⟩
private def atWarning : Arrears := { arrears with reviewTime := .occurred (t 15) }
private def tooLittleAtWarning : Arrears := { atWarning with
  first := { r1 with unpaidCent := 1 }
  second := { r2 with unpaidCent := 1 }
  total := some ⟨2, "EUR", .yes⟩ }
private def demand : Demand :=
  ⟨ref, origin.caseId, "Frist D-8", ref.lender, ref.borrower, .occurred (t 15), .occurred (t 30),
    some "Berlin", [⟨date("2026-12-29"), "Berlin", .no⟩], .yes, .yes, .yes, .yes, .recorded atWarning⟩
private def payments : PaymentHistory := ⟨ref, demand.noticeId, .occurred (jan 6), .yes, .no⟩
private def full : DefaultReview := ⟨origin, arrears, demand, payments⟩
private def sale : Basis := .sale full
private def backedLoan : LoanRef := ⟨"Verbraucherdarlehen C6", "Leihbank LB", ref.borrower⟩
private def linkedCredit : ConsumerLoanScope.Facts := {
  context := ⟨backedLoan, t 4, jan 15, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
  paid := .yes
  pledge := .absent .yes
  employer := .absent .yes
  publicInterest := .absent .yes
  security := .absent .yes
  landPurpose := .absent .yes
  equity := .absent .yes }
private def linkedCase : ConnectedReview :=
  ⟨linkedCredit, ref.loan, ref.lender, origin.object, "Verbund-Fall CB", .occurred (jan 6), .occurred (t 3),
    .yes, .yes, .yes⟩
private def linked : Basis := .linked linkedCase
private def taking : Retaking :=
  ⟨ref, ref.loan, origin.object, "Rücknahme A", ref.lender, ref.borrower,
    .occurred (t 5), .occurred (jan 6), .yes, .yes, .unknown⟩
private def lenderTaking : Retaking := { taking with loan := backedLoan, actor := backedLoan.lender }
private def valueDeal : ValueAgreement :=
  ⟨ref, taking.takingId, origin.object, .yes, .occurred (jan 5), taking.took, .yes, .yes⟩
private def costs : Expense :=
  ⟨ref, origin.caseId, "Vertragsaufwendung C4", .occurred (t 4), ⟨4150, "EUR", .yes⟩, .yes, .yes⟩
private def lenderCosts : Expense := { costs with loan := backedLoan, forCase := linkedCase.caseId }
private def benefits : UseCompensation :=
  ⟨ref, origin.caseId, origin.object, .yes, .yes, some ⟨8500, "EUR", .yes⟩, .yes⟩
private def lenderBenefits : UseCompensation := { benefits with loan := backedLoan, forCase := linkedCase.caseId }
private def implicit : Exercise := .retaking taking (.absent .yes)
private def linkedImplicit : Exercise := .retaking lenderTaking (.absent .yes)
private def explicit : Exercise := .explicit
  ⟨ref, origin.caseId, "Zugang R1", ref.lender, ref.borrower, origin.reviewedAt, .yes⟩
private def opens (b : Branch String) : Bool := !b.supported && !b.guard.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

theorem twoConsecutiveDefaultsExactTotalAndFullTwoWeeksAreDistinct :
    (restrictedRightRule full).supported = true ∧
    (totalRule origin).supported = true ∧
    (restrictedRightRule { full with arrears := { arrears with total := some ⟨9999, "EUR", .yes⟩ } }).guard.established false = true ∧
    (restrictedRightRule { full with arrears := { arrears with second := { r2 with index := 3 } } }).guard.established false = true ∧
    (restrictedRightRule { full with
      r := { origin with duration := .moreThanThreeYears }
      arrears := { arrears with total := some ⟨9000, "EUR", .yes⟩ } }).supported = true ∧
    (restrictedRightRule { full with demand := { demand with firstLate := .occurred (t 29) } }).guard.established false = true ∧
    (restrictedRightRule { full with demand := { demand with
      arrearsAtReceipt := .recorded tooLittleAtWarning } }).guard.established false = true ∧
    opens (restrictedRightRule { full with demand := { demand with arrearsAtReceipt := .unknown } }) = true ∧
    (restrictedRightRule { full with payments := { payments with allArrearsPaidWithinTime := .yes } }).guard.established false = true ∧
    opens (restrictedRightRule { full with payments := { payments with completeConfirmed := .no } }) = true := by decide

theorem exerciseFictionHasAnExactThingAndSeparateValueAgreement :
    (takingRule sale taking (.absent .yes)).supported = true ∧
    (effectiveExerciseRule sale implicit).supported = true ∧
    (effectiveExerciseRule sale explicit).supported = true ∧
    opens (takingRule sale taking .unknown) = true ∧
    (valueAgreementRule sale taking valueDeal).supported = true ∧
    (takingRule sale taking (.recorded valueDeal)).guard.established false = true ∧
    opens (takingRule sale { taking with object := "Fremdregal" } (.absent .yes)) = true ∧
    opens (valueAgreementRule sale taking { valueDeal with valuedAt := .occurred (jan 5) }) = true := by decide

theorem connectedLenderAndReturnEffectsNeedTheirSeparateGrounds :
    (takingRule linked lenderTaking (.absent .yes)).supported = true ∧
    (takingRule linked { lenderTaking with actor := ref.lender } (.absent .yes)).guard.established false = true ∧
    opens (effectiveExerciseRule (.linked { linkedCase with
      independentlyEntitledToRescindFromThisLinkedArrangement := .unknown }) linkedImplicit) = true ∧
    (expenseRule sale implicit costs).supported = true ∧
    (expenseRule sale implicit { costs with outlay := .occurred (jan 8) }).eventAt = (jan 8).tick? ∧
    (expenseRule linked linkedImplicit lenderCosts).supported = true ∧
    (expenseRule sale implicit { costs with actuallyMadeBecauseOfContract := .no }).guard.established false = true ∧
    (useValueDutyRule linked linkedImplicit lenderBenefits).supported = true ∧
    (useValueAssessedRule sale implicit benefits).supported = true ∧
    (useValueAssessedRule sale implicit { benefits with amountAccountsForDepreciation := .no }).guard.established false = true ∧
    opens (useValueAssessedRule sale implicit { benefits with amount := none }) = true := by decide

private def demo (id text : String) (b : Basis) (findings : List (Branch String)) : PackageCase :=
  ⟨"TZR-" ++ id, text, findings, b.asOf.tick?, [],
    ["Geprüft werden die bezeichneten Voraussetzungen des Rücktritts bei Teilzahlungsgeschäften. Eigentum und Vollstreckung sind getrennte Rechtsfragen."]⟩

def package : Package := {
  id := "financing-instalment-rescission",
  title := "§ 508 BGB: Rücktritt bei Teilzahlungsgeschäften",
  cases := [
    demo "ZWEI-RATEN-GESAMTBETRAG-ZWEI-WOCHEN" "Zwei aufeinanderfolgende Teilzahlungen stehen belegt im Verzug. Bei kurzer Laufzeit sind 10 Prozent des Gesamtbetrags erreicht. Die Zweiwochenfrist blieb vergeblich."
      sale [restrictedRightRule full, totalRule origin],
    demo "UNTER-GESAMTBETRAGSSCHWELLE" "Der bezeugte Rückstand von 99,99 Euro bleibt unter 10 Prozent des Gesamtbetrags von 1000 Euro."
      sale [restrictedRightRule { full with arrears := { arrears with total := some ⟨9999, "EUR", .yes⟩ } }],
    demo "RATEN-NICHT-AUFEINANDERFOLGEND" "Die Prüfung benennt zwei verspätete Raten, zwischen denen eine Rate liegt."
      sale [restrictedRightRule { full with arrears := { arrears with second := { r2 with index := 3 } } }],
    demo "NUR-VERKUERZTE-FRIST" "Die Aufforderung räumt eine kürzere als die rechtlich mindestens nötige Frist ein."
      sale [restrictedRightRule { full with demand := { demand with firstLate := .occurred (t 29) } }],
    demo "BEI-DER-FRISTSETZUNG-NUR-GERINGFUEGIGER-VERZUG" "Bei der Fristsetzung standen zwei Cent im Verzug. Erst bei späterer Prüfung wird die gesetzliche Schwelle erreicht."
      sale [restrictedRightRule { full with demand := { demand with arrearsAtReceipt := .recorded tooLittleAtWarning } }],
    demo "VERZUGSHOEHE-BEI-FRISTSETZUNG-OFFEN" "Die aktuelle qualifizierte Verzugslage steht fest. Der Umfang bei Zugang der damaligen Fristsetzung ist offen."
      sale [restrictedRightRule { full with demand := { demand with arrearsAtReceipt := .unknown } }],
    demo "ZAHLUNG-IN-DER-FRIST" "Die Zahlungshistorie bestätigt die vollständige fristgerechte Nachzahlung."
      sale [restrictedRightRule { full with payments := { payments with allArrearsPaidWithinTime := .yes } }],
    demo "ZAHLUNGSHISTORIE-UNVOLLSTAENDIG" "Die Zahlungshistorie ist ausdrücklich nicht vollständig. Der tatsächliche Misserfolg der Aufforderung bleibt offen."
      sale [restrictedRightRule { full with payments := { payments with completeConfirmed := .no } }],
    demo "TATSAECHLICHE-RUECKNAHME-GLEICHER-SACHE" "Nur die konkrete zuvor gelieferte Sache wird vom Unternehmer wieder an sich genommen. Eine Verkaufswertvereinbarung ist ausdrücklich ausgeschlossen."
      sale [takingRule sale taking (.absent .yes), effectiveExerciseRule sale implicit],
    demo "KEINE-VERKAUFSWERT-AKTE" "Die Rücknahme ist belegt. Ob Unternehmer und Verbraucherin eine einschlägige Verkaufswertvergütung vereinbarten, ist offen."
      sale [takingRule sale taking .unknown],
    demo "VERKAUFSWERT-ZUM-RUECKNAHMETERMIN-VEREINBART" "Unternehmer und Verbraucherin haben sich über Vergütung des gewöhnlichen Verkaufswerts im Wegnahmezeitpunkt geeinigt."
      sale [valueAgreementRule sale taking valueDeal, takingRule sale taking (.recorded valueDeal)],
    demo "VERKAUFSWERT-ZUM-FALSCHEN-TERMIN" "Nur eine Vereinbarung auf Grundlage des Werts vom Vortag ist belegt. Der gewöhnliche Verkaufswert im Wegnahmezeitpunkt bleibt offen."
      sale [valueAgreementRule sale taking { valueDeal with valuedAt := .occurred (jan 5) }],
    demo "AUSDRUECKLICHE-RUECKTRITTSERKLAERUNG" "Die wirksame Rücktrittserklärung ging der anderen Vertragspartei am Prüfzeitpunkt zu."
      sale [effectiveExerciseRule sale explicit],
    demo "VERURSACHTE-AUFWENDUNG-UND-NUTZUNG" "Nach dem wirksamen Rücktritt sind eine kausale Aufwendung und die Nutzungsvergütung für das zurückzugewährende Regal belegt."
      sale [expenseRule sale implicit costs, useValueDutyRule sale implicit benefits, useValueAssessedRule sale implicit benefits],
    demo "AUFWENDUNG-ENTSTEHT-ERST-NACH-RUECKTRITT" "Die eigenständig festgestellte vertraglich verursachte Aufwendung wird erst nach der Ausübung des Rücktritts gemacht."
      sale [expenseRule sale implicit { costs with outlay := .occurred (jan 8) }],
    demo "WERTMINDERUNG-UEBERGANGEN" "Die bezeugte Rechnung zur Nutzungsvergütung berücksichtigt die einschlägige Wertminderung ausdrücklich nicht."
      sale [useValueAssessedRule sale implicit { benefits with amountAccountsForDepreciation := .no }],
    demo "VERBUND-ZUGRIFF-DER-DARLEHENSGEBERIN" "Das wirtschaftlich verbundene Darlehen finanziert dieselbe Sache. Die Darlehensgeberin nahm sie tatsächlich an sich. Die rechtlich bezeugten Folgen treffen ihr Verhältnis zur Verbraucherin."
      linked [takingRule linked lenderTaking (.absent .yes), effectiveExerciseRule linked linkedImplicit,
        expenseRule linked linkedImplicit lenderCosts, useValueDutyRule linked linkedImplicit lenderBenefits,
        useValueAssessedRule linked linkedImplicit lenderBenefits],
    demo "VERBUND-NUR-UNTERNEHMER-HOLT-AB" "Im behaupteten §-508-Abschnitt nahm nur der Lieferant, nicht die verschiedene Darlehensgeberin, das Regal an sich."
      linked [takingRule linked { lenderTaking with actor := ref.lender } (.absent .yes)] ]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.FinancingInstalmentRescission
